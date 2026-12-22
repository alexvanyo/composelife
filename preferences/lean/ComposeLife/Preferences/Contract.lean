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
import ComposeLife.Preferences.Model

namespace ComposeLife.Preferences.Contract

open Preferences.Model

/-- Exact JVM class, method, and descriptor strings for `LoadedComposeLifePreferences`. -/
def loadedPreferencesClass : String :=
  "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences"
def getAlgorithmChoiceMethod : String := "getAlgorithmChoice"
def getAlgorithmChoiceDesc : String := "()Lcom/alexvanyo/composelife/preferences/AlgorithmType;"
def getDarkThemeConfigMethod : String := "getDarkThemeConfig"
def getDarkThemeConfigDesc : String := "()Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;"
def getDisableAGSLMethod : String := "getDisableAGSL"
def getDisableAGSLDesc : String := "()Z"
def getDisableOpenGLMethod : String := "getDisableOpenGL"
def getDisableOpenGLDesc : String := "()Z"
def getDoNotKeepProcessMethod : String := "getDoNotKeepProcess"
def getDoNotKeepProcessDesc : String := "()Z"
def getTouchToolConfigMethod : String := "getTouchToolConfig"
def getTouchToolConfigDesc : String := "()Lcom/alexvanyo/composelife/preferences/ToolConfig;"
def getStylusToolConfigMethod : String := "getStylusToolConfig"
def getStylusToolConfigDesc : String := "()Lcom/alexvanyo/composelife/preferences/ToolConfig;"
def getMouseToolConfigMethod : String := "getMouseToolConfig"
def getMouseToolConfigDesc : String := "()Lcom/alexvanyo/composelife/preferences/ToolConfig;"
def getEnableClipboardWatchingMethod : String := "getEnableClipboardWatching"
def getEnableClipboardWatchingDesc : String := "()Z"
def getCompletedClipboardWatchingOnboardingMethod : String :=
  "getCompletedClipboardWatchingOnboarding"
def getCompletedClipboardWatchingOnboardingDesc : String := "()Z"
def getSynchronizePatternCollectionsOnMeteredNetworkMethod : String :=
  "getSynchronizePatternCollectionsOnMeteredNetwork"
def getSynchronizePatternCollectionsOnMeteredNetworkDesc : String := "()Z"
def getEnableWindowShapeClippingMethod : String := "getEnableWindowShapeClipping"
def getEnableWindowShapeClippingDesc : String := "()Z"
def getCurrentShapeTypeMethod : String := "getCurrentShapeType"
def getCurrentShapeTypeDesc : String := "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;"
def getQuickAccessSettingsMethod : String := "getQuickAccessSettings"
def getQuickAccessSettingsDesc : String := "()Ljava/util/Set;"

/-- Exact JVM class, method, and descriptor strings for `PreferencesProtoTransform`. -/
def protoTransformClass : String :=
  "com/alexvanyo/composelife/preferences/PreferencesProtoTransform"
def setAlgorithmChoiceMethod : String := "setAlgorithmChoice"
def setAlgorithmChoiceDesc : String := "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;)V"
def setDarkThemeConfigMethod : String := "setDarkThemeConfig"
def setDarkThemeConfigDesc : String := "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;)V"
def setDisabledAGSLMethod : String := "setDisabledAGSL"
def setDisabledAGSLDesc : String := "(Z)V"
def setDisableOpenGLMethod : String := "setDisableOpenGL"
def setDisableOpenGLDesc : String := "(Z)V"
def setDoNotKeepProcessMethod : String := "setDoNotKeepProcess"
def setDoNotKeepProcessDesc : String := "(Z)V"
def setTouchToolConfigMethod : String := "setTouchToolConfig"
def setTouchToolConfigDesc : String := "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V"
def setStylusToolConfigMethod : String := "setStylusToolConfig"
def setStylusToolConfigDesc : String := "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V"
def setMouseToolConfigMethod : String := "setMouseToolConfig"
def setMouseToolConfigDesc : String := "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V"
def setCompletedClipboardWatchingOnboardingMethod : String :=
  "setCompletedClipboardWatchingOnboarding"
def setCompletedClipboardWatchingOnboardingDesc : String := "(Z)V"
def setEnableClipboardWatchingMethod : String := "setEnableClipboardWatching"
def setEnableClipboardWatchingDesc : String := "(Z)V"
def setSynchronizePatternCollectionsOnMeteredNetworkMethod : String :=
  "setSynchronizePatternCollectionsOnMeteredNetwork"
def setSynchronizePatternCollectionsOnMeteredNetworkDesc : String := "(Z)V"
def setEnableWindowShapeClippingMethod : String := "setEnableWindowShapeClipping"
def setEnableWindowShapeClippingDesc : String := "(Z)V"
def setCurrentShapeTypeMethod : String := "setCurrentShapeType"
def setCurrentShapeTypeDesc : String := "(Lcom/alexvanyo/composelife/preferences/CurrentShapeType;)V"
def addQuickAccessSettingMethod : String := "addQuickAccessSetting"
def addQuickAccessSettingDesc : String :=
  "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V"
def removeQuickAccessSettingMethod : String := "removeQuickAccessSetting"
def removeQuickAccessSettingDesc : String :=
  "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V"

/-- Cross-module assume-guarantee contract for `LoadedComposeLifePreferences` property getters. -/
structure LoadedPreferencesCalleeContract {Ext : Type}
    (isLoadedPrefsAt : Jvm.JvmHeap Ext → Nat → LoadedPreferencesModel → Prop)
    (extractAlg : Jvm.JvmVal Ext → Option AlgorithmTypeModel)
    (extractDark : Jvm.JvmVal Ext → Option DarkThemeConfigModel)
    (extractTool : Jvm.JvmVal Ext → Option ToolConfigModel)
    (extractShapeType : Jvm.JvmVal Ext → Option CurrentShapeTypeModel)
    (extractQA : Jvm.JvmVal Ext → Option (List QuickAccessSettingModel))
    (invokeGetAlgorithmChoice : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetDarkThemeConfig : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetDisableAGSL : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetDisableOpenGL : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetDoNotKeepProcess : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetTouchToolConfig : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetStylusToolConfig : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetMouseToolConfig : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetEnableClipboardWatching : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetCompletedOnboarding : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetSyncMetered : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetEnableWindowShapeClipping : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetCurrentShapeType : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext))
    (invokeGetQuickAccessSettings : Nat → Jvm.JvmHeap Ext → Option (Jvm.JvmVal Ext)) : Prop where
  getAlgorithmChoice :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      ∃ ret, invokeGetAlgorithmChoice addr jh = some ret ∧ extractAlg ret = some lp.algorithmChoice
  getDarkThemeConfig :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      ∃ ret, invokeGetDarkThemeConfig addr jh = some ret ∧ extractDark ret = some lp.darkThemeConfig
  getDisableAGSL :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      invokeGetDisableAGSL addr jh = some (.i32 (if lp.disableAGSL then 1 else 0))
  getDisableOpenGL :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      invokeGetDisableOpenGL addr jh = some (.i32 (if lp.disableOpenGL then 1 else 0))
  getDoNotKeepProcess :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      invokeGetDoNotKeepProcess addr jh = some (.i32 (if lp.doNotKeepProcess then 1 else 0))
  getTouchToolConfig :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      ∃ ret, invokeGetTouchToolConfig addr jh = some ret ∧ extractTool ret = some lp.touchToolConfig
  getStylusToolConfig :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      ∃ ret, invokeGetStylusToolConfig addr jh = some ret ∧ extractTool ret = some lp.stylusToolConfig
  getMouseToolConfig :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      ∃ ret, invokeGetMouseToolConfig addr jh = some ret ∧ extractTool ret = some lp.mouseToolConfig
  getEnableClipboardWatching :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      invokeGetEnableClipboardWatching addr jh =
        some (.i32 (if lp.enableClipboardWatching then 1 else 0))
  getCompletedOnboarding :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      invokeGetCompletedOnboarding addr jh =
        some (.i32 (if lp.completedClipboardWatchingOnboarding then 1 else 0))
  getSyncMetered :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      invokeGetSyncMetered addr jh =
        some (.i32 (if lp.synchronizePatternCollectionsOnMeteredNetwork then 1 else 0))
  getEnableWindowShapeClipping :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      invokeGetEnableWindowShapeClipping addr jh =
        some (.i32 (if lp.enableWindowShapeClipping then 1 else 0))
  getCurrentShapeType :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      ∃ ret, invokeGetCurrentShapeType addr jh = some ret ∧
        extractShapeType ret = some lp.currentShapeType
  getQuickAccessSettings :
    ∀ addr lp jh, isLoadedPrefsAt jh addr lp →
      ∃ ret, invokeGetQuickAccessSettings addr jh = some ret ∧
        extractQA ret = some lp.quickAccessSettings

/-- Cross-module assume-guarantee contract for `PreferencesProtoTransform` field mutations,
    parametrized by the proto representation `Proto` and its field projections/updates. -/
structure ProtoTransformCalleeContract {Ext Proto : Type}
    (extractProto : Jvm.JvmHeap Ext → Option Proto)
    (withAlg : Proto → AlgorithmProtoModel → Proto)
    (withDark : Proto → DarkThemeConfigProtoModel → Proto)
    (withDisableAGSL : Proto → Bool → Proto)
    (withDisableOpenGL : Proto → Bool → Proto)
    (withDoNotKeepProcess : Proto → Bool → Proto)
    (withTouchTool : Proto → ToolConfigProtoModel → Proto)
    (withStylusTool : Proto → ToolConfigProtoModel → Proto)
    (withMouseTool : Proto → ToolConfigProtoModel → Proto)
    (withCompletedOnboarding : Proto → Bool → Proto)
    (withEnableClipboardWatching : Proto → Bool → Proto)
    (withSyncMetered : Proto → Bool → Proto)
    (withEnableWindowShapeClipping : Proto → Bool → Proto)
    (withQuickAccess : Proto → (List QuickAccessSettingProtoModel → List QuickAccessSettingProtoModel) → Proto)
    (invokeSetAlgorithmChoice : Proto → AlgorithmTypeModel → Option (Jvm.JvmHeap Ext))
    (invokeSetDarkThemeConfig : Proto → DarkThemeConfigModel → Option (Jvm.JvmHeap Ext))
    (invokeSetDisabledAGSL : Proto → Bool → Option (Jvm.JvmHeap Ext))
    (invokeSetDisableOpenGL : Proto → Bool → Option (Jvm.JvmHeap Ext))
    (invokeSetDoNotKeepProcess : Proto → Bool → Option (Jvm.JvmHeap Ext))
    (invokeSetTouchToolConfig : Proto → ToolConfigModel → Option (Jvm.JvmHeap Ext))
    (invokeSetStylusToolConfig : Proto → ToolConfigModel → Option (Jvm.JvmHeap Ext))
    (invokeSetMouseToolConfig : Proto → ToolConfigModel → Option (Jvm.JvmHeap Ext))
    (invokeSetCompletedOnboarding : Proto → Bool → Option (Jvm.JvmHeap Ext))
    (invokeSetEnableClipboardWatching : Proto → Bool → Option (Jvm.JvmHeap Ext))
    (invokeSetSyncMetered : Proto → Bool → Option (Jvm.JvmHeap Ext))
    (invokeSetEnableWindowShapeClipping : Proto → Bool → Option (Jvm.JvmHeap Ext))
    (invokeAddQuickAccessSetting : Proto → QuickAccessSettingModel → Option (Jvm.JvmHeap Ext))
    (invokeRemoveQuickAccessSetting : Proto → QuickAccessSettingModel → Option (Jvm.JvmHeap Ext)) : Prop where
  setAlgorithmChoice :
    ∀ p a, ∃ jh', invokeSetAlgorithmChoice p a = some jh' ∧
      extractProto jh' = some (withAlg p a.toProto)
  setDarkThemeConfig :
    ∀ p d, ∃ jh', invokeSetDarkThemeConfig p d = some jh' ∧
      extractProto jh' = some (withDark p d.toProto)
  setDisabledAGSL :
    ∀ p b, ∃ jh', invokeSetDisabledAGSL p b = some jh' ∧
      extractProto jh' = some (withDisableAGSL p b)
  setDisableOpenGL :
    ∀ p b, ∃ jh', invokeSetDisableOpenGL p b = some jh' ∧
      extractProto jh' = some (withDisableOpenGL p b)
  setDoNotKeepProcess :
    ∀ p b, ∃ jh', invokeSetDoNotKeepProcess p b = some jh' ∧
      extractProto jh' = some (withDoNotKeepProcess p b)
  setTouchToolConfig :
    ∀ p t, ∃ jh', invokeSetTouchToolConfig p t = some jh' ∧
      extractProto jh' = some (withTouchTool p t.toProto)
  setStylusToolConfig :
    ∀ p t, ∃ jh', invokeSetStylusToolConfig p t = some jh' ∧
      extractProto jh' = some (withStylusTool p t.toProto)
  setMouseToolConfig :
    ∀ p t, ∃ jh', invokeSetMouseToolConfig p t = some jh' ∧
      extractProto jh' = some (withMouseTool p t.toProto)
  setCompletedOnboarding :
    ∀ p b, ∃ jh', invokeSetCompletedOnboarding p b = some jh' ∧
      extractProto jh' = some (withCompletedOnboarding p b)
  setEnableClipboardWatching :
    ∀ p b, ∃ jh', invokeSetEnableClipboardWatching p b = some jh' ∧
      extractProto jh' = some (withEnableClipboardWatching p b)
  setSyncMetered :
    ∀ p b, ∃ jh', invokeSetSyncMetered p b = some jh' ∧
      extractProto jh' = some (withSyncMetered p b)
  setEnableWindowShapeClipping :
    ∀ p b, ∃ jh', invokeSetEnableWindowShapeClipping p b = some jh' ∧
      extractProto jh' = some (withEnableWindowShapeClipping p b)
  addQuickAccessSetting :
    ∀ p q, ∃ jh', invokeAddQuickAccessSetting p q = some jh' ∧
      extractProto jh' = some (withQuickAccess p (fun xs => updateQuickAccessList xs true q))
  removeQuickAccessSetting :
    ∀ p q, ∃ jh', invokeRemoveQuickAccessSetting p q = some jh' ∧
      extractProto jh' = some (withQuickAccess p (fun xs => updateQuickAccessList xs false q))

/-- Bundled cross-module assume-guarantee contract for `:preferences` covering both
    `LoadedComposeLifePreferences` getters and `PreferencesProtoTransform` mutations.
    Discharged against compiled `:preferences` JVM bytecode in
    `preferences/lean/proofs/KotlinJvmEquiv/`. -/
def PreferencesCalleeContract (loadedContract protoContract : Prop) : Prop :=
  loadedContract ∧ protoContract

end ComposeLife.Preferences.Contract
