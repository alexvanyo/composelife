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
import models.PreferencesModel

namespace Preferences.KotlinJvmVerification
open Preferences.JvmVerification Preferences.KotlinJvmBytecode Preferences.Model
set_option maxRecDepth 8000

/-! ### Class Name Constants and Canonical Heap Layout -/

private abbrev tcpClsPrefs := "com/alexvanyo/composelife/preferences/TestComposeLifePreferences"
private abbrev tcpClsUpdate21 := "com/alexvanyo/composelife/preferences/TestComposeLifePreferences$update$2$1"
private abbrev tcpClsLoadedPrefs := "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences"
private abbrev tcpClsLoadedPrefsComp := "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences$Companion"
private abbrev tcpClsRSSuccess := "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
private abbrev tcpClsMutState := "androidx/compose/runtime/MutableState"
private abbrev tcpClsState := "androidx/compose/runtime/State"
private abbrev tcpClsSV := "com/alexvanyo/composelife/sessionvalue/SessionValue"

private def tcpDelegateFields (b : Nat) : List (String × PVal) :=
  [ ("enableWindowShapeClipping$delegate", .heapRef (b + 22)), ("cellStatePruningPeriodValueId$delegate", .heapRef (b + 21)), ("cellStatePruningPeriodSessionId$delegate", .heapRef (b + 20)), ("cellStatePruningPeriod$delegate", .heapRef (b + 19))
  , ("patternCollectionsSynchronizationPeriodValueId$delegate", .heapRef (b + 18)), ("patternCollectionsSynchronizationPeriodSessionId$delegate", .heapRef (b + 17)), ("patternCollectionsSynchronizationPeriod$delegate", .heapRef (b + 16)), ("synchronizePatternCollectionsOnMeteredNetwork$delegate", .heapRef (b + 15))
  , ("enableClipboardWatching$delegate", .heapRef (b + 14)), ("completedClipboardWatchingOnboarding$delegate", .heapRef (b + 13)), ("mouseToolConfig$delegate", .heapRef (b + 12)), ("stylusToolConfig$delegate", .heapRef (b + 11)), ("touchToolConfig$delegate", .heapRef (b + 10)), ("doNotKeepProcess$delegate", .heapRef (b + 9))
  , ("disableOpenGL$delegate", .heapRef (b + 8)), ("disableAGSL$delegate", .heapRef (b + 7)), ("darkThemeConfig$delegate", .heapRef (b + 6)), ("roundRectangleValueId$delegate", .heapRef (b + 5)), ("roundRectangleSessionId$delegate", .heapRef (b + 4)), ("roundRectangleConfig$delegate", .heapRef (b + 3)), ("currentShapeType$delegate", .heapRef (b + 2)), ("algorithmChoice$delegate", .heapRef (b + 1)), ("quickAccessSettings$delegate", .heapRef b) ]
private def tcpMut (v : PVal) : Jvm.HeapObj PrefExt := .instance tcpClsMutState [("value", v)]
private def tcpStateObjs (lp : LoadedPrefsModel) : List (Jvm.HeapObj PrefExt) :=
  [ tcpMut (.ext (.qaModelSet lp.quickAccessSettings)), tcpMut (.ext (.alg lp.algorithmChoice)), tcpMut (.ext (.shapeType lp.currentShapeType)), tcpMut (.ext (.rr lp.roundRectangleSessionValue.value)), tcpMut (.ext (.uuid lp.roundRectangleSessionValue.sessionId)), tcpMut (.ext (.uuid lp.roundRectangleSessionValue.valueId))
  , tcpMut (.ext (.dark lp.darkThemeConfig)), tcpMut (.boxedBool lp.disableAGSL), tcpMut (.boxedBool lp.disableOpenGL), tcpMut (.boxedBool lp.doNotKeepProcess), tcpMut (.ext (.tool lp.touchToolConfig)), tcpMut (.ext (.tool lp.stylusToolConfig)), tcpMut (.ext (.tool lp.mouseToolConfig))
  , tcpMut (.boxedBool lp.completedClipboardWatchingOnboarding), tcpMut (.boxedBool lp.enableClipboardWatching), tcpMut (.boxedBool lp.synchronizePatternCollectionsOnMeteredNetwork), tcpMut (.ext (.period lp.syncPeriodSessionValue.value)), tcpMut (.ext (.uuid lp.syncPeriodSessionValue.sessionId)), tcpMut (.ext (.uuid lp.syncPeriodSessionValue.valueId))
  , tcpMut (.ext (.period lp.pruningPeriodSessionValue.value)), tcpMut (.ext (.uuid lp.pruningPeriodSessionValue.sessionId)), tcpMut (.ext (.uuid lp.pruningPeriodSessionValue.valueId)), tcpMut (.boxedBool lp.enableWindowShapeClipping) ]
private def tcpMkHeap (lp : LoadedPrefsModel) (extra : List (Jvm.HeapObj PrefExt) := []) (statics : List (String × String × PVal) := []) : Jvm.JvmHeap PrefExt := { objects := Array.mk (.instance tcpClsPrefs (tcpDelegateFields 1) :: tcpStateObjs lp ++ extra), statics := statics }
private def tcpU21Obj (prevLp : LoadedPrefsModel) (thisAddr : Nat := 0) : Jvm.HeapObj PrefExt := .instance tcpClsUpdate21 [("this$0", .heapRef thisAddr), ("$previousLoadedComposeLifePreferences", .ext (.loadedPrefs prevLp))]
private def tcpGetPrefsShells : List (Jvm.HeapObj PrefExt) := [.instance tcpClsLoadedPrefs [], .instance tcpClsSV [], .instance tcpClsSV [], .instance tcpClsSV []]
private def TcpDel (jh : Jvm.JvmHeap PrefExt) (selfAddr stateAddr : Nat) (field : String) (v : PVal) : Prop := ∃ fs, jh.get? selfAddr = some (.instance tcpClsPrefs fs) ∧ (fs.find? (fun (f, _) => f == field)).map Prod.snd = some (.heapRef stateAddr) ∧ jh.get? stateAddr = some (tcpMut v)

/-! ### Layered JVM Hooks -/

private def tcpIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "androidx/compose/runtime/MutableState", "androidx/compose/runtime/State"
  | "androidx/compose/runtime/snapshots/MutableSnapshot", "androidx/compose/runtime/snapshots/Snapshot"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", "com/alexvanyo/composelife/resourcestate/ResourceState" => true
  | _, _ => prefIsSubtypeOf subCls supCls
private def tcpCheckCast (cls : String) (v : PVal) : Option PVal :=
  match v with
  | .ext (.qaModelSet _) => if cls == "java/util/Set" then some v else prefBaseHooks.checkCast cls v
  | .ext (.alg _) => if cls == "com/alexvanyo/composelife/preferences/AlgorithmType" then some v else prefBaseHooks.checkCast cls v
  | .ext (.shapeType _) => if cls == "com/alexvanyo/composelife/preferences/CurrentShapeType" then some v else prefBaseHooks.checkCast cls v
  | .ext (.rr _) => if cls == "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" then some v else prefBaseHooks.checkCast cls v
  | .ext (.uuid _) => if cls == "kotlin/uuid/Uuid" then some v else prefBaseHooks.checkCast cls v
  | .ext (.dark _) => if cls == "com/alexvanyo/composelife/preferences/DarkThemeConfig" then some v else prefBaseHooks.checkCast cls v
  | .ext (.tool _) => if cls == "com/alexvanyo/composelife/preferences/ToolConfig" then some v else prefBaseHooks.checkCast cls v
  | .ext (.period _) => if cls == "kotlinx/datetime/DateTimePeriod" then some v else prefBaseHooks.checkCast cls v
  | _ => prefBaseHooks.checkCast cls v

private def tcpLoadedGetter? (method desc : String) (lp : LoadedPrefsModel) : Option PVal :=
  match method.utf8ByteSize with
  | 14 => if method == "getDisableAGSL" && desc == "()Z" then some (.bool lp.disableAGSL) else none
  | 16 => if method == "getDisableOpenGL" && desc == "()Z" then some (.bool lp.disableOpenGL) else none
  | 18 => match method with | "getAlgorithmChoice" => if desc == "()Lcom/alexvanyo/composelife/preferences/AlgorithmType;" then some (.ext (.alg lp.algorithmChoice)) else none | "getDarkThemeConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;" then some (.ext (.dark lp.darkThemeConfig)) else none | "getTouchToolConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/ToolConfig;" then some (.ext (.tool lp.touchToolConfig)) else none | "getMouseToolConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/ToolConfig;" then some (.ext (.tool lp.mouseToolConfig)) else none | _ => none
  | 19 => match method with | "getCurrentShapeType" => if desc == "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;" then some (.ext (.shapeType lp.currentShapeType)) else none | "getDoNotKeepProcess" => if desc == "()Z" then some (.bool lp.doNotKeepProcess) else none | "getStylusToolConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/ToolConfig;" then some (.ext (.tool lp.stylusToolConfig)) else none | _ => none
  | 22 => if method == "getQuickAccessSettings" && desc == "()Ljava/util/Set;" then some (.ext (.qaModelSet lp.quickAccessSettings)) else none
  | 26 => if method == "getEnableClipboardWatching" && desc == "()Z" then some (.bool lp.enableClipboardWatching) else none
  | 28 => if method == "getEnableWindowShapeClipping" && desc == "()Z" then some (.bool lp.enableWindowShapeClipping) else none
  | 29 => if method == "getRoundRectangleSessionValue" && desc == "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" then some (.ext (.svRR lp.roundRectangleSessionValue)) else none
  | 37 => if method == "getCellStatePruningPeriodSessionValue" && desc == "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" then some (.ext (.svPeriod lp.pruningPeriodSessionValue)) else none
  | 39 => if method == "getCompletedClipboardWatchingOnboarding" && desc == "()Z" then some (.bool lp.completedClipboardWatchingOnboarding) else none
  | 48 => if method == "getSynchronizePatternCollectionsOnMeteredNetwork" && desc == "()Z" then some (.bool lp.synchronizePatternCollectionsOnMeteredNetwork) else none
  | 54 => if method == "getPatternCollectionsSynchronizationPeriodSessionValue" && desc == "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" then some (.ext (.svPeriod lp.syncPeriodSessionValue)) else none
  | _ => none

private def tcpLeafHooks : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    isSubtypeOf := tcpIsSubtypeOf, checkCast := tcpCheckCast
    stepInvokeSpecial := fun st cls method desc =>
      if cls == tcpClsRSSuccess && method == "<init>" && desc == "(Ljava/lang/Object;)V" then
        match st.stack with | val :: .heapRef a :: rest => (match st.jvmHeap.get? a with | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Success" _) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance tcpClsRSSuccess [("value", val)]) }) | _ => .inr none) | _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      else prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match method, st.stack with
      | "mutableStateOf$default", .null :: .i32 2 :: _ :: initVal :: rest => if cls == "androidx/compose/runtime/SnapshotStateKt" && desc == "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;" then let (a, h') := st.jvmHeap.allocFast (tcpMut initVal); .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' }) else prefBaseHooks.stepInvokeStatic st cls method desc
      | "plus", .ext (.qa q) :: .ext (.qaModelSet xs) :: rest => if cls == "kotlin/collections/SetsKt" && desc == "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;" then .inl (some { st with pc := st.pc + 1, stack := .ext (.qaModelSet (if xs.contains q then xs else xs ++ [q])) :: rest }) else prefBaseHooks.stepInvokeStatic st cls method desc
      | "minus", .ext (.qa q) :: .ext (.qaModelSet xs) :: rest => if cls == "kotlin/collections/SetsKt" && desc == "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;" then .inl (some { st with pc := st.pc + 1, stack := .ext (.qaModelSet (xs.filter (· != q))) :: rest }) else prefBaseHooks.stepInvokeStatic st cls method desc
      | _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if cls == tcpClsLoadedPrefs then
        match st.stack with | .ext (.loadedPrefs lp) :: rest => (match tcpLoadedGetter? method desc lp with | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest }) | none => prefBaseHooks.stepInvokeVirtual st cls method desc) | _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      else if cls == tcpClsLoadedPrefsComp && method == "getDefaults" && desc == "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" then
        match st.stack with | .heapRef a :: rest => (match st.jvmHeap.readField? (.heapRef a) "defaults" with | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest }) | none => .inr none) | _ => .inr none
      else prefBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      if cls == tcpClsState && method == "getValue" && desc == "()Ljava/lang/Object;" then
        match st.stack with | .heapRef a :: rest => (match st.jvmHeap.get? a with | some (.instance "androidx/compose/runtime/MutableState" [("value", v)]) => .inl (some { st with pc := st.pc + 1, stack := v :: rest }) | _ => .inr none) | _ => .inr none
      else if cls == tcpClsMutState && method == "setValue" && desc == "(Ljava/lang/Object;)V" then
        match st.stack with | nv :: .heapRef a :: rest => (match st.jvmHeap.get? a with | some (.instance "androidx/compose/runtime/MutableState" _) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (tcpMut nv) }) | _ => .inr none) | _ => .inr none
      else prefBaseHooks.stepInvokeInterface st cls method desc }

private def tcpResolveGetter? (method desc : String) : Option (List Jvm.JvmInstr) :=
  match method.utf8ByteSize with
  | 14 => if method == "getDisableAGSL" && desc == "()Z" then some TestComposeLifePreferences_getDisableAGSL_prog else none
  | 16 => if method == "getDisableOpenGL" && desc == "()Z" then some TestComposeLifePreferences_getDisableOpenGL_prog else none
  | 18 => match method with | "getAlgorithmChoice" => if desc == "()Lcom/alexvanyo/composelife/preferences/AlgorithmType;" then some TestComposeLifePreferences_getAlgorithmChoice_prog else none | "getDarkThemeConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;" then some TestComposeLifePreferences_getDarkThemeConfig_prog else none | "getTouchToolConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/ToolConfig;" then some TestComposeLifePreferences_getTouchToolConfig_prog else none | "getMouseToolConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/ToolConfig;" then some TestComposeLifePreferences_getMouseToolConfig_prog else none | _ => none
  | 19 => match method with | "getCurrentShapeType" => if desc == "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;" then some TestComposeLifePreferences_getCurrentShapeType_prog else none | "getDoNotKeepProcess" => if desc == "()Z" then some TestComposeLifePreferences_getDoNotKeepProcess_prog else none | "getStylusToolConfig" => if desc == "()Lcom/alexvanyo/composelife/preferences/ToolConfig;" then some TestComposeLifePreferences_getStylusToolConfig_prog else none | _ => none
  | 22 => if method == "getQuickAccessSettings" && desc == "()Ljava/util/Set;" then some TestComposeLifePreferences_getQuickAccessSettings_prog else none
  | 23 => if method == "getRoundRectangleConfig" && desc == "()Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;" then some TestComposeLifePreferences_getRoundRectangleConfig_prog else none
  | 24 => if method == "getRoundRectangleValueId" && desc == "()Lkotlin/uuid/Uuid;" then some TestComposeLifePreferences_getRoundRectangleValueId_prog else none
  | 25 => if method == "getCellStatePruningPeriod" && desc == "()Lkotlinx/datetime/DateTimePeriod;" then some TestComposeLifePreferences_getCellStatePruningPeriod_prog else none
  | 26 => if method == "getRoundRectangleSessionId" && desc == "()Lkotlin/uuid/Uuid;" then some TestComposeLifePreferences_getRoundRectangleSessionId_prog else if method == "getEnableClipboardWatching" && desc == "()Z" then some TestComposeLifePreferences_getEnableClipboardWatching_prog else none
  | 28 => if method == "getEnableWindowShapeClipping" && desc == "()Z" then some TestComposeLifePreferences_getEnableWindowShapeClipping_prog else none
  | 32 => if method == "getCellStatePruningPeriodValueId" && desc == "()Lkotlin/uuid/Uuid;" then some TestComposeLifePreferences_getCellStatePruningPeriodValueId_prog else none
  | 34 => if method == "getCellStatePruningPeriodSessionId" && desc == "()Lkotlin/uuid/Uuid;" then some TestComposeLifePreferences_getCellStatePruningPeriodSessionId_prog else none
  | 39 => if method == "getCompletedClipboardWatchingOnboarding" && desc == "()Z" then some TestComposeLifePreferences_getCompletedClipboardWatchingOnboarding_prog else none
  | 42 => if method == "getPatternCollectionsSynchronizationPeriod" && desc == "()Lkotlinx/datetime/DateTimePeriod;" then some TestComposeLifePreferences_getPatternCollectionsSynchronizationPeriod_prog else none
  | 48 => if method == "getSynchronizePatternCollectionsOnMeteredNetwork" && desc == "()Z" then some TestComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_prog else none
  | 49 => if method == "getPatternCollectionsSynchronizationPeriodValueId" && desc == "()Lkotlin/uuid/Uuid;" then some TestComposeLifePreferences_getPatternCollectionsSynchronizationPeriodValueId_prog else none
  | 51 => if method == "getPatternCollectionsSynchronizationPeriodSessionId" && desc == "()Lkotlin/uuid/Uuid;" then some TestComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionId_prog else none
  | _ => none

private def tcpResolveSetter? (method desc : String) : Option (List Jvm.JvmInstr) :=
  match method.utf8ByteSize with
  | 14 => if method == "setDisableAGSL" && desc == "(Z)V" then some TestComposeLifePreferences_setDisableAGSL_prog else none
  | 16 => if method == "setDisableOpenGL" && desc == "(Z)V" then some TestComposeLifePreferences_setDisableOpenGL_prog else none
  | 18 => match method with | "setAlgorithmChoice" => if desc == "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;)V" then some TestComposeLifePreferences_setAlgorithmChoice_prog else none | "setDarkThemeConfig" => if desc == "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;)V" then some TestComposeLifePreferences_setDarkThemeConfig_prog else none | "setTouchToolConfig" => if desc == "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V" then some TestComposeLifePreferences_setTouchToolConfig_prog else none | "setMouseToolConfig" => if desc == "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V" then some TestComposeLifePreferences_setMouseToolConfig_prog else none | _ => none
  | 19 => match method with | "setCurrentShapeType" => if desc == "(Lcom/alexvanyo/composelife/preferences/CurrentShapeType;)V" then some TestComposeLifePreferences_setCurrentShapeType_prog else none | "setDoNotKeepProcess" => if desc == "(Z)V" then some TestComposeLifePreferences_setDoNotKeepProcess_prog else none | "setStylusToolConfig" => if desc == "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V" then some TestComposeLifePreferences_setStylusToolConfig_prog else none | _ => none
  | 22 => if method == "setQuickAccessSettings" && desc == "(Ljava/util/Set;)V" then some TestComposeLifePreferences_setQuickAccessSettings_prog else none
  | 23 => if method == "setRoundRectangleConfig" && desc == "(Lcom/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle;)V" then some TestComposeLifePreferences_setRoundRectangleConfig_prog else none
  | 24 => if method == "setRoundRectangleValueId" && desc == "(Lkotlin/uuid/Uuid;)V" then some TestComposeLifePreferences_setRoundRectangleValueId_prog else none
  | 25 => if method == "setCellStatePruningPeriod" && desc == "(Lkotlinx/datetime/DateTimePeriod;)V" then some TestComposeLifePreferences_setCellStatePruningPeriod_prog else none
  | 26 => if method == "setRoundRectangleSessionId" && desc == "(Lkotlin/uuid/Uuid;)V" then some TestComposeLifePreferences_setRoundRectangleSessionId_prog else if method == "setEnableClipboardWatching" && desc == "(Z)V" then some TestComposeLifePreferences_setEnableClipboardWatching_prog else none
  | 28 => if method == "setEnableWindowShapeClipping" && desc == "(Z)V" then some TestComposeLifePreferences_setEnableWindowShapeClipping_prog else none
  | 32 => if method == "setCellStatePruningPeriodValueId" && desc == "(Lkotlin/uuid/Uuid;)V" then some TestComposeLifePreferences_setCellStatePruningPeriodValueId_prog else none
  | 34 => if method == "setCellStatePruningPeriodSessionId" && desc == "(Lkotlin/uuid/Uuid;)V" then some TestComposeLifePreferences_setCellStatePruningPeriodSessionId_prog else none
  | 39 => if method == "setCompletedClipboardWatchingOnboarding" && desc == "(Z)V" then some TestComposeLifePreferences_setCompletedClipboardWatchingOnboarding_prog else none
  | 42 => if method == "setPatternCollectionsSynchronizationPeriod" && desc == "(Lkotlinx/datetime/DateTimePeriod;)V" then some TestComposeLifePreferences_setPatternCollectionsSynchronizationPeriod_prog else none
  | 48 => if method == "setSynchronizePatternCollectionsOnMeteredNetwork" && desc == "(Z)V" then some TestComposeLifePreferences_setSynchronizePatternCollectionsOnMeteredNetwork_prog else none
  | 49 => if method == "setPatternCollectionsSynchronizationPeriodValueId" && desc == "(Lkotlin/uuid/Uuid;)V" then some TestComposeLifePreferences_setPatternCollectionsSynchronizationPeriodValueId_prog else none
  | 51 => if method == "setPatternCollectionsSynchronizationPeriodSessionId" && desc == "(Lkotlin/uuid/Uuid;)V" then some TestComposeLifePreferences_setPatternCollectionsSynchronizationPeriodSessionId_prog else none
  | _ => none

private def tcpHooks1 : Jvm.JvmHooks PrefExt Unit :=
  { tcpLeafHooks with
    stepInvokeSpecial := fun st cls method desc =>
      if cls == tcpClsPrefs && method == "<init>" && desc == "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;)V" then
        match st.stack with | ip :: sv :: rest => (match Jvm.runJvmRes tcpLeafHooks 250 TestComposeLifePreferences_init_prog (initPrefJvmState [(0, sv), (1, ip)] st.jvmHeap) with | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap }) | none => .inr none) | _ => tcpLeafHooks.stepInvokeSpecial st cls method desc
      else tcpLeafHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if cls == tcpClsPrefs then
        if method.toByteArray.data[0]! == 103 then
          match tcpResolveGetter? method desc, st.stack with
          | some prog, sv :: rest => match Jvm.runJvmRes tcpLeafHooks 20 prog (initPrefJvmState [(0, sv)] st.jvmHeap) with | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap }) | none => .inr none
          | _, _ => tcpLeafHooks.stepInvokeVirtual st cls method desc
        else
          match tcpResolveSetter? method desc, st.stack with
          | some prog, av :: sv :: rest => match Jvm.runJvmRes tcpLeafHooks 25 prog (initPrefJvmState [(0, sv), (1, av)] st.jvmHeap) with | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap }) | none => .inr none
          | _, _ => tcpLeafHooks.stepInvokeVirtual st cls method desc
      else tcpLeafHooks.stepInvokeVirtual st cls method desc }

private def tcpUpdFs (fs : List (String × PVal)) (k : String) (v : PVal) : List (String × PVal) := (k, v) :: fs.filter (fun (f, _) => f != k)
private def tcpHooks2 : Jvm.JvmHooks PrefExt Unit :=
  { tcpHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      if cls == tcpClsPrefs && method == "<init>" && desc == "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;ILkotlin/jvm/internal/DefaultConstructorMarker;)V" then
        match st.stack with | mk :: ms :: ip :: sv :: rest => (match Jvm.runJvmRes tcpHooks1 25 TestComposeLifePreferences_init_1_prog (initPrefJvmState [(0, sv), (1, ip), (2, ms), (3, mk)] st.jvmHeap) with | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap }) | none => .inr none) | _ => tcpHooks1.stepInvokeSpecial st cls method desc
      else if cls == tcpClsUpdate21 && method == "updateQuickAccessSetting" && desc == "(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V" then
        match st.stack with | qv :: iv :: sv :: rest => (match Jvm.runJvmRes tcpHooks1 30 TestComposeLifePreferences_update_2_1_updateQuickAccessSetting_prog (initPrefJvmState [(0, sv), (1, iv), (2, qv)] st.jvmHeap) with | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap }) | none => .inr none) | _ => tcpHooks1.stepInvokeSpecial st cls method desc
      else if cls == tcpClsUpdate21 && method == "<init>" && desc == "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;Lcom/alexvanyo/composelife/preferences/TestComposeLifePreferences;)V" then
        match st.stack with | tr :: pr :: .heapRef a :: rest => (match Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_update_2_1_init_prog (initPrefJvmState [(0, .heapRef a), (1, pr), (2, tr)] st.jvmHeap) with | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap }) | none => .inr none) | _ => tcpHooks1.stepInvokeSpecial st cls method desc
      else tcpHooks1.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if method == "takeMutableSnapshot$default" && cls == "androidx/compose/runtime/snapshots/Snapshot$Companion" && desc == "(Landroidx/compose/runtime/snapshots/Snapshot$Companion;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/runtime/snapshots/MutableSnapshot;" then
        match st.stack with | .null :: .i32 3 :: .null :: .null :: .heapRef ca :: rest => (match st.jvmHeap.get? ca with | some (.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" _) => let (sa, h') := st.jvmHeap.allocFast (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" [("madeCurrent", .bool false), ("restored", .null), ("applied", .bool false), ("disposed", .bool false)]); .inl (some { st with pc := st.pc + 1, stack := .heapRef sa :: rest, jvmHeap := h' }) | _ => .inr none) | _ => tcpHooks1.stepInvokeStatic st cls method desc
      else tcpHooks1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method.utf8ByteSize, st.stack with
      | 5, .heapRef a :: rest =>
        if method == "apply" && cls == "androidx/compose/runtime/snapshots/MutableSnapshot" && desc == "()Landroidx/compose/runtime/snapshots/SnapshotApplyResult;" then (match st.jvmHeap.get? a with | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) => let (ra, h2) := (st.jvmHeap.setFast a (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" (tcpUpdFs fs "applied" (.bool true)))).allocFast (.instance "androidx/compose/runtime/snapshots/SnapshotApplyResult" [("checked", .bool false)]); .inl (some { st with pc := st.pc + 1, stack := .heapRef ra :: rest, jvmHeap := h2 }) | _ => .inr none)
        else if method == "check" && cls == "androidx/compose/runtime/snapshots/SnapshotApplyResult" && desc == "()V" then (match st.jvmHeap.get? a with | some (.instance "androidx/compose/runtime/snapshots/SnapshotApplyResult" fs) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance "androidx/compose/runtime/snapshots/SnapshotApplyResult" (tcpUpdFs fs "checked" (.bool true))) }) | _ => .inr none)
        else tcpHooks1.stepInvokeVirtual st cls method desc
      | 7, .heapRef a :: rest => if method == "dispose" && cls == "androidx/compose/runtime/snapshots/MutableSnapshot" && desc == "()V" then (match st.jvmHeap.get? a with | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" (tcpUpdFs fs "disposed" (.bool true))) }) | _ => .inr none) else tcpHooks1.stepInvokeVirtual st cls method desc
      | 11, .heapRef a :: rest => if method == "makeCurrent" && cls == "androidx/compose/runtime/snapshots/Snapshot" && desc == "()Landroidx/compose/runtime/snapshots/Snapshot;" then (match st.jvmHeap.get? a with | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) => let (pa, h2) := (st.jvmHeap.setFast a (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" (tcpUpdFs fs "madeCurrent" (.bool true)))).allocFast (.instance "androidx/compose/runtime/snapshots/Snapshot" []); .inl (some { st with pc := st.pc + 1, stack := .heapRef pa :: rest, jvmHeap := h2 }) | _ => .inr none) else tcpHooks1.stepInvokeVirtual st cls method desc
      | 14, sv :: rest =>
        if method == "getPreferences" && cls == tcpClsPrefs && desc == "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" then (match Jvm.runJvmRes tcpHooks1 100 TestComposeLifePreferences_getPreferences_prog (initPrefJvmState [(0, sv)] st.jvmHeap) with | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap }) | none => .inr none)
        else match rest with | .heapRef a :: rest' => if method == "restoreCurrent" && cls == "androidx/compose/runtime/snapshots/Snapshot" && desc == "(Landroidx/compose/runtime/snapshots/Snapshot;)V" then (match st.jvmHeap.get? a with | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) => .inl (some { st with pc := st.pc + 1, stack := rest', jvmHeap := st.jvmHeap.setFast a (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" (tcpUpdFs fs "restored" sv)) }) | _ => .inr none) else tcpHooks1.stepInvokeVirtual st cls method desc | _ => tcpHooks1.stepInvokeVirtual st cls method desc
      | _, _ => tcpHooks1.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      if method == "invoke" && cls == "kotlin/jvm/functions/Function1" && desc == "(Ljava/lang/Object;)Ljava/lang/Object;" then
        match st.stack with | arg :: .heapRef a :: rest => (match st.jvmHeap.get? a with | some (.instance "kotlin/jvm/functions/Function1" fs) => .inl (some { st with pc := st.pc + 1, stack := (st.jvmHeap.getStatic? "kotlin/Unit" "INSTANCE").getD .unit :: rest, jvmHeap := st.jvmHeap.setFast a (.instance "kotlin/jvm/functions/Function1" (tcpUpdFs fs "invokedWith" arg)) }) | _ => .inr none) | _ => tcpHooks1.stepInvokeInterface st cls method desc
      else tcpHooks1.stepInvokeInterface st cls method desc }

private def tcpHooks3 : Jvm.JvmHooks PrefExt Unit :=
  { tcpHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      if cls == tcpClsPrefs && method == "getLoadedPreferencesState" && desc == "()Lcom/alexvanyo/composelife/resourcestate/ResourceState$Success;" then
        match st.stack with | sv :: rest => (match Jvm.runJvmRes tcpHooks2 20 TestComposeLifePreferences_getLoadedPreferencesState_prog (initPrefJvmState [(0, sv)] st.jvmHeap) with | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap }) | none => .inr none) | _ => tcpHooks2.stepInvokeVirtual st cls method desc
      else tcpHooks2.stepInvokeVirtual st cls method desc }

local instance : Jvm.HasDefaultIsZero tcpLeafHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tcpHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tcpHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tcpHooks3 := ⟨rfl⟩

private def tcpUpdateThrowHook (exAddr : Nat) : Jvm.JvmThrowHook PrefExt Unit :=
  fun st instr => match instr with | .invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" => some (.heapRef exAddr, st.jvmHeap, st.heap) | _ => none

/-! ### Fast Stepping Helpers & Generic Pattern Lemmas -/

private theorem tcpBoolI32Bne (b : Bool) : ((if b then (1 : UInt32) else 0) != 0) = b := by cases b <;> rfl
private theorem tcpLeafStep {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {instr : Jvm.JvmInstr} {stk stk' : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt}
    (hNB : Jvm.isBranchInstr instr = false) (hNoI2L : ¬(instr = .i2l ∧ ∃ r', restI = .lconst 4294967295 :: .land :: r'))
    (hS : Jvm.stepInstr tcpLeafHooks instr ⟨pc, stk, locs, jh, ()⟩ = .inl (some ⟨pc + 1, stk', locs, jh', ()⟩)) :
    Jvm.runJvmResFast tcpLeafHooks (fuel + 1) prog pc (instr :: restI) ⟨pc, stk, locs, jh, ()⟩ = Jvm.runJvmResFast tcpLeafHooks fuel prog (pc + 1) restI ⟨pc + 1, stk', locs, jh', ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr tcpLeafHooks hNB hNoI2L hS rfl
private theorem tcpStepGetField {hooks : Jvm.JvmHooks PrefExt Unit} {pc addr : Nat} {cls field desc : String} {fs : List (String × PVal)} {v : PVal} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hObj : jh.get? addr = some (.instance cls fs)) (hF : (fs.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls field desc) ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr; dsimp only; rw [hObj]; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hF]
private theorem tcpStepCheckCast {hooks : Jvm.JvmHooks PrefExt Unit} {pc : Nat} {cls : String} {v v' : PVal} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} (hCast : Jvm.evalCheckCast hooks jh cls v = some v') :
    Jvm.stepInstr hooks (.checkcast cls) ⟨pc, v :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, v' :: rest, locs, jh, ()⟩) := by unfold Jvm.stepInstr; dsimp only; rw [hCast]
private theorem tcpStepStateCast {pc a : Nat} {v : PVal} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} (hS : jh.get? a = some (tcpMut v)) :
    Jvm.stepInstr tcpLeafHooks (.checkcast tcpClsState) ⟨pc, .heapRef a :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, .heapRef a :: rest, locs, jh, ()⟩) :=
  tcpStepCheckCast (by unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf; dsimp only; rw [hS]; rfl)
private theorem tcpStepInstr_IV_prefs (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokevirtual tcpClsPrefs m d) st = hooks.stepInvokeVirtual st tcpClsPrefs m d := rfl
private theorem tcpStepInstr_IS_prefs (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokespecial tcpClsPrefs m d) st = hooks.stepInvokeSpecial st tcpClsPrefs m d := rfl
private theorem tcpStepInstr_II_state (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokeinterface tcpClsState m d) st = hooks.stepInvokeInterface st tcpClsState m d := rfl
private theorem tcpStepInstr_II_mutState (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokeinterface tcpClsMutState m d) st = hooks.stepInvokeInterface st tcpClsMutState m d := rfl
private theorem tcpStepInstr_IS_sv (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokespecial tcpClsSV m d) st = hooks.stepInvokeSpecial st tcpClsSV m d := rfl
private theorem tcpStepInstr_IS_lp (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokespecial tcpClsLoadedPrefs m d) st = hooks.stepInvokeSpecial st tcpClsLoadedPrefs m d := rfl
private theorem tcpStepInstr_IV_lp (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokevirtual tcpClsLoadedPrefs m d) st = hooks.stepInvokeVirtual st tcpClsLoadedPrefs m d := rfl
private theorem tcpStepInstr_IS_u21 (hooks : Jvm.JvmHooks PrefExt Unit) (m d : String) (st : PState) : Jvm.stepInstr hooks (.invokespecial tcpClsUpdate21 m d) st = hooks.stepInvokeSpecial st tcpClsUpdate21 m d := rfl
private theorem tcpHooks1_IS_base (st : PState) (cls m d : String) (h1 : (cls == tcpClsPrefs) = false) (h2 : (cls == tcpClsRSSuccess) = false) :
    tcpHooks1.stepInvokeSpecial st cls m d = prefBaseHooks.stepInvokeSpecial st cls m d := by
  dsimp only [tcpHooks1, tcpLeafHooks]; simp only [h1, h2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
private theorem tcpStepStateGet {pc a : Nat} {v : PVal} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} (hS : jh.get? a = some (tcpMut v)) :
    Jvm.stepInstr tcpLeafHooks (.invokeinterface tcpClsState "getValue" "()Ljava/lang/Object;") ⟨pc, .heapRef a :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  rw [tcpStepInstr_II_state]; dsimp only [tcpLeafHooks]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hS, tcpMut]
private theorem tcpStepStateSet {pc a : Nat} {ov nv : PVal} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} (hS : jh.get? a = some (tcpMut ov)) :
    Jvm.stepInstr tcpLeafHooks (.invokeinterface tcpClsMutState "setValue" "(Ljava/lang/Object;)V") ⟨pc, nv :: .heapRef a :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, rest, locs, jh.setFast a (tcpMut nv), ()⟩) := by
  have hNe : (tcpClsMutState == tcpClsState) = false := rfl
  rw [tcpStepInstr_II_mutState]; dsimp only [tcpLeafHooks]; simp only [hNe, beq_self_eq_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, hS, tcpMut]
private theorem tcpStepCheckNN {hooks : Jvm.JvmHooks PrefExt Unit} {pc : Nat} {param : String} {v : PVal} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} (hNN : v.isNull = false) :
    Jvm.stepInstr hooks (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V") ⟨pc, .str param :: v :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, rest, locs, jh, ()⟩) := by
  change (if v.isNull then Sum.inr none else Sum.inl (some (Jvm.JvmState.mk (pc + 1) rest locs jh ()))) = _; rw [hNN]; rfl
private theorem tcpFast_stepGet {fuel pc s : Nat} {prog restI : List Jvm.JvmInstr} {method desc : String} {subProg : List Jvm.JvmInstr} {retVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hG : (method.toByteArray.data[0]! == 103) = true) (hRes : tcpResolveGetter? method desc = some subProg) (hSub : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 subProg (initPrefJvmState [(0, .heapRef s)] jh) = some (retVal, e) ∧ e.jvmHeap = jh) :
    Jvm.runJvmResFast tcpHooks1 (fuel + 1) prog pc (.invokevirtual tcpClsPrefs method desc :: restI) ⟨pc, .heapRef s :: stk, locs, jh, ()⟩ = Jvm.runJvmResFast tcpHooks1 fuel prog (pc + 1) restI ⟨pc + 1, retVal :: stk, locs, jh, ()⟩ := by
  obtain ⟨e, hRun, hH⟩ := hSub; refine Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) ?_ rfl
  rw [tcpStepInstr_IV_prefs]; dsimp only [tcpHooks1]; simp only [beq_self_eq_true, hG, ↓reduceIte, hRes]; rw [hRun]; dsimp only; rw [hH]
private theorem tcpFast_stepSet {fuel pc s : Nat} {prog restI : List Jvm.JvmInstr} {method desc : String} {subProg : List Jvm.JvmInstr} {argVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt}
    (hS : (method.toByteArray.data[0]! == 103) = false) (hRes : tcpResolveSetter? method desc = some subProg)
    (hSub : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 subProg (initPrefJvmState [(0, .heapRef s), (1, argVal)] jh) = some (.unit, e) ∧ e.jvmHeap = jh') :
    Jvm.runJvmResFast tcpHooks1 (fuel + 1) prog pc (.invokevirtual tcpClsPrefs method desc :: restI) ⟨pc, argVal :: .heapRef s :: stk, locs, jh, ()⟩ = Jvm.runJvmResFast tcpHooks1 fuel prog (pc + 1) restI ⟨pc + 1, stk, locs, jh', ()⟩ := by
  obtain ⟨e, hRun, hH⟩ := hSub; refine Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) ?_ rfl
  rw [tcpStepInstr_IV_prefs]; dsimp only [tcpHooks1]; simp only [beq_self_eq_true, hS, Bool.false_eq_true, ↓reduceIte, hRes]; rw [hRun]; dsimp only; rw [hH]
private theorem tcpFast_stepInit {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {initPrefs selfVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt} {e : PState}
    (h : Jvm.runJvmRes tcpLeafHooks 250 TestComposeLifePreferences_init_prog (initPrefJvmState [(0, selfVal), (1, initPrefs)] jh) = some (.unit, e)) (hH : e.jvmHeap = jh') :
    Jvm.runJvmResFast tcpHooks1 (fuel + 1) prog pc (.invokespecial tcpClsPrefs "<init>" "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;)V" :: restI) ⟨pc, initPrefs :: selfVal :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast tcpHooks1 fuel prog (pc + 1) restI ⟨pc + 1, stk, locs, jh', ()⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) ?_ rfl
  rw [tcpStepInstr_IS_prefs]; dsimp only [tcpHooks1]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, h, hH]
private theorem tcpFast_stepInit1 {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {marker mask initPrefs selfVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt} {e : PState}
    (h : Jvm.runJvmRes tcpHooks1 25 TestComposeLifePreferences_init_1_prog (initPrefJvmState [(0, selfVal), (1, initPrefs), (2, mask), (3, marker)] jh) = some (.unit, e)) (hH : e.jvmHeap = jh') :
    Jvm.runJvmResFast tcpHooks2 (fuel + 1) prog pc (.invokespecial tcpClsPrefs "<init>" "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;ILkotlin/jvm/internal/DefaultConstructorMarker;)V" :: restI) ⟨pc, marker :: mask :: initPrefs :: selfVal :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast tcpHooks2 fuel prog (pc + 1) restI ⟨pc + 1, stk, locs, jh', ()⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr tcpHooks2 rfl (by simp) ?_ rfl
  rw [tcpStepInstr_IS_prefs]; dsimp only [tcpHooks2]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, h, hH]
private theorem tcpFast_stepGetPrefs {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {selfVal retVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt} {e : PState}
    (h : Jvm.runJvmRes tcpHooks1 100 TestComposeLifePreferences_getPreferences_prog (initPrefJvmState [(0, selfVal)] jh) = some (retVal, e)) (hH : e.jvmHeap = jh') :
    Jvm.runJvmResFast tcpHooks2 (fuel + 1) prog pc (.invokevirtual tcpClsPrefs "getPreferences" "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" :: restI) ⟨pc, selfVal :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast tcpHooks2 fuel prog (pc + 1) restI ⟨pc + 1, retVal :: stk, locs, jh', ()⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr tcpHooks2 rfl (by simp) ?_ rfl
  have hLen : "getPreferences".utf8ByteSize = 14 := rfl
  rw [tcpStepInstr_IV_prefs]; dsimp only [tcpHooks2]; simp only [hLen, beq_self_eq_true, Bool.and_self, ↓reduceIte, h, hH]
private theorem tcpHFast_stepGetPrefs {handlers : List Jvm.JvmExceptionHandler} {th : Jvm.JvmThrowHook PrefExt Unit} {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {selfVal retVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt} {e : PState}
    (hNT : th ⟨pc, selfVal :: stk, locs, jh, ()⟩ (.invokevirtual tcpClsPrefs "getPreferences" "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;") = none)
    (h : Jvm.runJvmRes tcpHooks1 100 TestComposeLifePreferences_getPreferences_prog (initPrefJvmState [(0, selfVal)] jh) = some (retVal, e)) (hH : e.jvmHeap = jh') :
    Jvm.runJvmResWithHandlersFast tcpHooks2 handlers th (fuel + 1) prog pc (.invokevirtual tcpClsPrefs "getPreferences" "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" :: restI) ⟨pc, selfVal :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResWithHandlersFast tcpHooks2 handlers th fuel prog (pc + 1) restI ⟨pc + 1, retVal :: stk, locs, jh', ()⟩ := by
  have hLen : "getPreferences".utf8ByteSize = 14 := rfl
  have hS : Jvm.stepInstr tcpHooks2 (.invokevirtual tcpClsPrefs "getPreferences" "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;") ⟨pc, selfVal :: stk, locs, jh, ()⟩ = .inl (some ⟨pc + 1, retVal :: stk, locs, jh', ()⟩) := by
    rw [tcpStepInstr_IV_prefs]; dsimp only [tcpHooks2]; simp only [hLen, beq_self_eq_true, Bool.and_self, ↓reduceIte, h, hH]
  have hCT : Jvm.canThrowInstr (.invokevirtual tcpClsPrefs "getPreferences" "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;") = true := rfl
  have hNB : Jvm.isBranchInstr (.invokevirtual tcpClsPrefs "getPreferences" "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;") = false := rfl
  rw [Jvm.runJvmResWithHandlersFast]; dsimp only; rw [hCT, hNT, hNB, hS]; simp only [Bool.false_eq_true, ↓reduceIte]; intro h; cases h
private theorem tcpFast_stepGetLoaded {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {selfVal retVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt} {e : PState}
    (h : Jvm.runJvmRes tcpHooks2 20 TestComposeLifePreferences_getLoadedPreferencesState_prog (initPrefJvmState [(0, selfVal)] jh) = some (retVal, e)) (hH : e.jvmHeap = jh') :
    Jvm.runJvmResFast tcpHooks3 (fuel + 1) prog pc (.invokevirtual tcpClsPrefs "getLoadedPreferencesState" "()Lcom/alexvanyo/composelife/resourcestate/ResourceState$Success;" :: restI) ⟨pc, selfVal :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast tcpHooks3 fuel prog (pc + 1) restI ⟨pc + 1, retVal :: stk, locs, jh', ()⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr tcpHooks3 rfl (by simp) ?_ rfl
  rw [tcpStepInstr_IV_prefs]; dsimp only [tcpHooks3]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, h, hH]
private theorem tcpStepSVRRInit {pc addr : Nat} {sid vid : String} {rr : RoundRectangleModel} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hO : jh.get? addr = some (.instance tcpClsSV [])) (hMap : rest.map (fun x => match x with | .heapRef a => if a == addr then .ext (.svRR ⟨sid, vid, rr⟩) else x | _ => x) = rest) :
    Jvm.stepInstr tcpHooks1 (.invokespecial tcpClsSV "<init>" "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V") ⟨pc, .ext (.rr rr) :: .ext (.uuid vid) :: .ext (.uuid sid) :: .heapRef addr :: .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, .ext (.svRR ⟨sid, vid, rr⟩) :: rest, locs, jh, ()⟩) := by
  rw [tcpStepInstr_IS_sv, tcpHooks1_IS_base _ _ _ _ rfl rfl]; change (if (match jh.get? addr with | some (.instance c _) => c == tcpClsSV | _ => false) then Sum.inl (some (Jvm.JvmState.mk (pc + 1) (List.map (fun x => match x with | .heapRef a => if a == addr then .ext (.svRR ⟨sid, vid, rr⟩) else x | _ => x) (.heapRef addr :: rest)) locs jh ())) else Sum.inr none) = _; rw [hO]; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, hMap]
private theorem tcpStepSVPeriodInit {pc addr : Nat} {sid vid p : String} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hO : jh.get? addr = some (.instance tcpClsSV [])) (hMap : rest.map (fun x => match x with | .heapRef a => if a == addr then .ext (.svPeriod ⟨sid, vid, p⟩) else x | _ => x) = rest) :
    Jvm.stepInstr tcpHooks1 (.invokespecial tcpClsSV "<init>" "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V") ⟨pc, .ext (.period p) :: .ext (.uuid vid) :: .ext (.uuid sid) :: .heapRef addr :: .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, .ext (.svPeriod ⟨sid, vid, p⟩) :: rest, locs, jh, ()⟩) := by
  rw [tcpStepInstr_IS_sv, tcpHooks1_IS_base _ _ _ _ rfl rfl]; change (if (match jh.get? addr with | some (.instance c _) => c == tcpClsSV | _ => false) then Sum.inl (some (Jvm.JvmState.mk (pc + 1) (List.map (fun x => match x with | .heapRef a => if a == addr then .ext (.svPeriod ⟨sid, vid, p⟩) else x | _ => x) (.heapRef addr :: rest)) locs jh ())) else Sum.inr none) = _; rw [hO]; simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, hMap]
private theorem tcpStepLPInit {pc addr : Nat} {qa : List QuickAccessSettingModel} {alg : AlgorithmTypeModel} {st : CurrentShapeTypeModel} {rr : PrefSessionValue RoundRectangleModel} {dk : DarkThemeConfigModel}
    {b1 b2 b3 b4 b5 b6 b7 : Bool} {t1 t2 t3 : ToolConfigModel} {sp pp : PrefSessionValue String} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} (hO : jh.get? addr = some (.instance tcpClsLoadedPrefs [])) :
    Jvm.stepInstr tcpHooks1 (.invokespecial tcpClsLoadedPrefs "<init>" loadedPrefsInitDesc) ⟨pc, .ext (.svPeriod pp) :: .i32 (if b7 then 1 else 0) :: .ext (.svPeriod sp) :: .i32 (if b6 then 1 else 0) :: .i32 (if b5 then 1 else 0) :: .i32 (if b4 then 1 else 0) :: .ext (.tool t3) :: .ext (.tool t2) :: .ext (.tool t1) :: .i32 (if b3 then 1 else 0) :: .i32 (if b2 then 1 else 0) :: .i32 (if b1 then 1 else 0) :: .ext (.dark dk) :: .ext (.svRR rr) :: .ext (.shapeType st) :: .ext (.alg alg) :: .ext (.qaModelSet qa) :: .heapRef addr :: [.heapRef addr], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.ext (.loadedPrefs ⟨qa, alg, st, rr, dk, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, b7, pp⟩)], locs, jh, ()⟩) := by
  let stk : List PVal := .ext (.svPeriod pp) :: .i32 (if b7 then 1 else 0) :: .ext (.svPeriod sp) :: .i32 (if b6 then 1 else 0) :: .i32 (if b5 then 1 else 0) :: .i32 (if b4 then 1 else 0) :: .ext (.tool t3) :: .ext (.tool t2) :: .ext (.tool t1) :: .i32 (if b3 then 1 else 0) :: .i32 (if b2 then 1 else 0) :: .i32 (if b1 then 1 else 0) :: .ext (.dark dk) :: .ext (.svRR rr) :: .ext (.shapeType st) :: .ext (.alg alg) :: .ext (.qaModelSet qa) :: .heapRef addr :: [.heapRef addr]
  have hgen : ∀ d : String, d = loadedPrefsInitDesc → Jvm.stepInstr tcpHooks1 (.invokespecial tcpClsLoadedPrefs "<init>" d) ⟨pc, stk, locs, jh, ()⟩ = .inl (some ⟨pc + 1, [.ext (.loadedPrefs ⟨qa, alg, st, rr, dk, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, b7, pp⟩)], locs, jh, ()⟩) := by
    intro d hd; rw [tcpStepInstr_IS_lp, tcpHooks1_IS_base _ _ _ _ rfl rfl]
    change (if (d == loadedPrefsInitDesc && match jh.get? addr with | some (.instance c _) => c == tcpClsLoadedPrefs | _ => false) then Sum.inl (some (Jvm.JvmState.mk (pc + 1) (List.map (fun x : PVal => match x with | Jvm.JvmVal.heapRef a => if a == addr then .ext (.loadedPrefs ⟨qa, alg, st, rr, dk, ((if b1 then (1 : UInt32) else 0) != 0), ((if b2 then (1 : UInt32) else 0) != 0), ((if b3 then (1 : UInt32) else 0) != 0), t1, t2, t3, ((if b4 then (1 : UInt32) else 0) != 0), ((if b5 then (1 : UInt32) else 0) != 0), ((if b6 then (1 : UInt32) else 0) != 0), sp, ((if b7 then (1 : UInt32) else 0) != 0), pp⟩) else x | _ => x) [.heapRef addr]) locs jh ())) else Sum.inr none) = _
    rw [hd, hO]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, List.map_cons, List.map_nil, tcpBoolI32Bne]
  exact hgen loadedPrefsInitDesc rfl
private theorem tcpStepAreEq {pc : Nat} (e1 e2 : PrefExt) {b : Bool} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} (hm1 : prefBeqExt e1 e1 = true) (hm2 : prefBeqExt e2 e2 = true) (heq : prefBeqExt e1 e2 = b) :
    Jvm.stepInstr tcpHooks1 (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z") ⟨pc, .ext e2 :: .ext e1 :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, .bool b :: rest, locs, jh, ()⟩) := by
  rw [Jvm.stepInstr_areEqual tcpHooks1 (pc := pc) (a := .ext e1) (b := .ext e2) (stkRest := rest) (locs := locs) (jh := jh) (hp := ()) hm1 hm2]
  change Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.bool (prefBeqExt e1 e2) :: rest) locs jh ())) = _; rw [heq]
private theorem tcpInit_stepGet {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {m d : String} {val : PVal} {locs : Nat → PVal} {lp : LoadedPrefsModel} {jh : Jvm.JvmHeap PrefExt}
    (h0 : locs 0 = .heapRef 0) (h1 : locs 1 = .ext (.loadedPrefs lp)) (hG : tcpLoadedGetter? m d lp = some val) :
    Jvm.runJvmResFast tcpLeafHooks (fuel + 3) prog pc (.aload 0 :: .aload 1 :: .invokevirtual tcpClsLoadedPrefs m d :: restI) ⟨pc, [], locs, jh, ()⟩ =
      Jvm.runJvmResFast tcpLeafHooks fuel prog (pc + 3) restI ⟨pc + 3, val :: .heapRef 0 :: [], locs, jh, ()⟩ := by
  have hS : Jvm.stepInstr tcpLeafHooks (.invokevirtual tcpClsLoadedPrefs m d) ⟨pc + 2, .ext (.loadedPrefs lp) :: .heapRef 0 :: [], locs, jh, ()⟩ = .inl (some ⟨pc + 3, val :: .heapRef 0 :: [], locs, jh, ()⟩) := by
    rw [tcpStepInstr_IV_lp]; dsimp only [tcpLeafHooks]; simp only [beq_self_eq_true, ↓reduceIte, hG]
  rw [tcpLeafStep rfl (by simp) (by rfl : Jvm.stepInstr tcpLeafHooks (.aload 0) ⟨pc, [], locs, jh, ()⟩ = .inl (some ⟨pc + 1, [locs 0], locs, jh, ()⟩))]
  rw [tcpLeafStep rfl (by simp) (by rfl : Jvm.stepInstr tcpLeafHooks (.aload 1) ⟨pc + 1, [locs 0], locs, jh, ()⟩ = .inl (some ⟨pc + 2, [locs 1, locs 0], locs, jh, ()⟩)), h0, h1, tcpLeafStep rfl (by simp) hS]
private theorem tcpInit_stepTail {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {field : String} {val : PVal} {locs : Nat → PVal}
    {fs : List (String × PVal)} {prefObjs acc : List (Jvm.HeapObj PrefExt)} {statics : List (String × String × PVal)} (hFilt : fs.filter (fun (f, _) => f != field) = fs) :
    Jvm.runJvmResFast tcpLeafHooks (fuel + 5) prog pc (.aconstNull :: .iconst 2 :: .aconstNull ::
        .invokestatic "androidx/compose/runtime/SnapshotStateKt" "mutableStateOf$default" "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;" ::
        .putfield tcpClsPrefs field "Landroidx/compose/runtime/MutableState;" :: restI)
      ⟨pc, val :: .heapRef 0 :: [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩ =
    Jvm.runJvmResFast tcpLeafHooks fuel prog (pc + 5) restI
      ⟨pc + 5, [], locs, { objects := Array.mk (.instance tcpClsPrefs ((field, .heapRef (1 + prefObjs.length + acc.length)) :: fs) :: (prefObjs ++ (acc ++ [tcpMut val]))), statics := statics }, ()⟩ := by
  let jh : Jvm.JvmHeap PrefExt := { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }
  have hLen : (Jvm.HeapObj.instance tcpClsPrefs fs :: (prefObjs ++ acc)).length = 1 + prefObjs.length + acc.length := by simp; omega
  have hApp : (Jvm.HeapObj.instance tcpClsPrefs fs :: (prefObjs ++ acc)) ++ [tcpMut val] = .instance tcpClsPrefs fs :: (prefObjs ++ (acc ++ [tcpMut val])) := by simp [List.append_assoc]
  have hAlloc : Jvm.stepInstr tcpLeafHooks (.invokestatic "androidx/compose/runtime/SnapshotStateKt" "mutableStateOf$default" "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;")
      ⟨pc + 3, .null :: .i32 2 :: .null :: val :: .heapRef 0 :: [], locs, jh, ()⟩ = .inl (some ⟨pc + 4, .heapRef (1 + prefObjs.length + acc.length) :: .heapRef 0 :: [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ (acc ++ [tcpMut val]))), statics := statics }, ()⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk (pc + 4) [.heapRef (Jvm.HeapObj.instance tcpClsPrefs fs :: (prefObjs ++ acc)).length, .heapRef 0] locs { objects := Array.mk ((.instance tcpClsPrefs fs :: (prefObjs ++ acc)) ++ [tcpMut val]), statics := statics } ())) = _; rw [hLen, hApp]
  have hPut : Jvm.stepInstr tcpLeafHooks (.putfield tcpClsPrefs field "Landroidx/compose/runtime/MutableState;")
      ⟨pc + 4, .heapRef (1 + prefObjs.length + acc.length) :: .heapRef 0 :: [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ (acc ++ [tcpMut val]))), statics := statics }, ()⟩ =
      .inl (some ⟨pc + 5, [], locs, { objects := Array.mk (.instance tcpClsPrefs ((field, .heapRef (1 + prefObjs.length + acc.length)) :: fs) :: (prefObjs ++ (acc ++ [tcpMut val]))), statics := statics }, ()⟩) := by
    unfold Jvm.stepInstr; dsimp only [Jvm.narrowForFieldDesc, Jvm.updateInstanceFieldInList]; simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hFilt]; rfl
  rw [tcpLeafStep rfl (by simp) (by rfl : Jvm.stepInstr tcpLeafHooks .aconstNull ⟨pc, val :: .heapRef 0 :: [], locs, jh, ()⟩ = .inl (some ⟨pc + 1, .null :: val :: .heapRef 0 :: [], locs, jh, ()⟩))]
  rw [tcpLeafStep rfl (by simp) (by rfl : Jvm.stepInstr tcpLeafHooks (.iconst 2) ⟨pc + 1, .null :: val :: .heapRef 0 :: [], locs, jh, ()⟩ = .inl (some ⟨pc + 2, .i32 2 :: .null :: val :: .heapRef 0 :: [], locs, jh, ()⟩))]
  rw [tcpLeafStep rfl (by simp) (by rfl : Jvm.stepInstr tcpLeafHooks .aconstNull ⟨pc + 2, .i32 2 :: .null :: val :: .heapRef 0 :: [], locs, jh, ()⟩ = .inl (some ⟨pc + 3, .null :: .i32 2 :: .null :: val :: .heapRef 0 :: [], locs, jh, ()⟩))]
  rw [tcpLeafStep rfl (by simp) hAlloc, tcpLeafStep rfl (by simp) hPut]
private theorem tcp_refGet (fieldName targetCls : String) (s a : Nat) (v : PVal) (jh : Jvm.JvmHeap PrefExt) (hDel : TcpDel jh s a fieldName v) (hCast : Jvm.evalCheckCast tcpLeafHooks jh targetCls v = some v) :
    ∃ e, Jvm.runJvmRes tcpLeafHooks 20 [ .aload 0, .getfield tcpClsPrefs fieldName "Landroidx/compose/runtime/MutableState;", .checkcast tcpClsState, .astore 1, .aload 0, .astore 2, .aconstNull, .astore 3,
      .iconst 0, .istore 4, .aload 1, .invokeinterface tcpClsState "getValue" "()Ljava/lang/Object;", .checkcast targetCls, .areturn ] (initPrefJvmState [(0, .heapRef s)] jh) = some (v, e) ∧ e.jvmHeap = jh := by
  obtain ⟨fs, hSelf, hField, hState⟩ := hDel; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 1; simp only [setLocal, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepGetField hSelf hField), tcpLeafStep rfl (by simp) (tcpStepStateCast hState)]; jvm_auto_step 8; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepStateGet hState), tcpLeafStep rfl (by simp) (tcpStepCheckCast hCast)]; jvm_auto_step }; rfl
private theorem tcp_refSet (fieldName : String) (s a : Nat) (ov nv : PVal) (jh : Jvm.JvmHeap PrefExt) (hNN : nv.isNull = false) (hDel : TcpDel jh s a fieldName ov) :
    ∃ e, Jvm.runJvmRes tcpLeafHooks 25 [ .aload 1, .ldcStr "<set-?>", .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
      .aload 0, .getfield tcpClsPrefs fieldName "Landroidx/compose/runtime/MutableState;", .astore 2, .aload 0, .astore 3, .aconstNull, .astore 4, .aload 1, .astore 5,
      .iconst 0, .istore 6, .aload 2, .aload 5, .invokeinterface tcpClsMutState "setValue" "(Ljava/lang/Object;)V", .nop, .vreturn ] (initPrefJvmState [(0, .heapRef s), (1, nv)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut nv) := by
  obtain ⟨fs, hSelf, hField, hState⟩ := hDel; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 2; simp only [setLocal, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepCheckNN hNN)]; jvm_auto_step 1; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepGetField hSelf hField)]; jvm_auto_step 11; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepStateSet hState)]; jvm_auto_step }; rfl
private theorem tcp_boolGet (fieldName : String) (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (hDel : TcpDel jh s a fieldName (.boxedBool b)) :
    ∃ e, Jvm.runJvmRes tcpLeafHooks 20 [ .aload 0, .getfield tcpClsPrefs fieldName "Landroidx/compose/runtime/MutableState;", .checkcast tcpClsState, .astore 1, .aload 0, .astore 2, .aconstNull, .astore 3,
      .iconst 0, .istore 4, .aload 1, .invokeinterface tcpClsState "getValue" "()Ljava/lang/Object;", .checkcast "java/lang/Boolean", .invokevirtual "java/lang/Boolean" "booleanValue" "()Z", .ireturn ]
      (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := by
  obtain ⟨fs, hSelf, hField, hState⟩ := hDel; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 1; simp only [setLocal, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepGetField hSelf hField), tcpLeafStep rfl (by simp) (tcpStepStateCast hState)]; jvm_auto_step 8; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepStateGet hState)]; jvm_auto_step }; rfl
private theorem tcp_boolSet (fieldName : String) (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (hDel : TcpDel jh s a fieldName ov) :
    ∃ e, Jvm.runJvmRes tcpLeafHooks 25 [ .aload 0, .getfield tcpClsPrefs fieldName "Landroidx/compose/runtime/MutableState;", .astore 2, .aload 0, .astore 3, .aconstNull, .astore 4, .iload 1,
      .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;", .astore 5, .iconst 0, .istore 6, .aload 2, .aload 5, .invokeinterface tcpClsMutState "setValue" "(Ljava/lang/Object;)V", .nop, .vreturn ]
      (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := by
  obtain ⟨fs, hSelf, hField, hState⟩ := hDel; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 1; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepGetField hSelf hField)]; jvm_auto_step 12; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte, tcpBoolI32Bne]; rw [tcpLeafStep rfl (by simp) (tcpStepStateSet hState)]; jvm_auto_step }; rfl
private theorem tcp_u21_refSet (paramName setterName setterDesc : String) (setterProg : List Jvm.JvmInstr) (lp prevLp : LoadedPrefsModel) (argVal : PVal) (jh' : Jvm.JvmHeap PrefExt)
    (hNN : argVal.isNull = false) (hS : (setterName.toByteArray.data[0]! == 103) = false) (hRes : tcpResolveSetter? setterName setterDesc = some setterProg)
    (hSub : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 setterProg (initPrefJvmState [(0, .heapRef 0), (1, argVal)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = jh') :
    ∃ e, Jvm.runJvmRes tcpHooks1 15 [ .aload 1, .ldcStr paramName, .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
      .aload 0, .getfield tcpClsUpdate21 "this$0" "Lcom/alexvanyo/composelife/preferences/TestComposeLifePreferences;", .aload 1, .invokevirtual tcpClsPrefs setterName setterDesc, .vreturn ]
      (initPrefJvmState [(0, .heapRef 24), (1, argVal)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = jh' := by
  jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 2; dsimp only; rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepCheckNN hNN) rfl]; jvm_auto_step 3; simp only [setLocal, ↓reduceIte]; rw [tcpFast_stepSet hS hRes hSub]; jvm_auto_step }; rfl
private theorem tcp_u21_boolSet (setterName : String) (setterProg : List Jvm.JvmInstr) (lp prevLp : LoadedPrefsModel) (b : Bool) (jh' : Jvm.JvmHeap PrefExt)
    (hS : (setterName.toByteArray.data[0]! == 103) = false) (hRes : tcpResolveSetter? setterName "(Z)V" = some setterProg)
    (hSub : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 setterProg (initPrefJvmState [(0, .heapRef 0), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = jh') :
    ∃ e, Jvm.runJvmRes tcpHooks1 10 [ .aload 0, .getfield tcpClsUpdate21 "this$0" "Lcom/alexvanyo/composelife/preferences/TestComposeLifePreferences;", .iload 1, .invokevirtual tcpClsPrefs setterName "(Z)V", .vreturn ]
      (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = jh' := by
  jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 3; simp only [setLocal, ↓reduceIte]; rw [tcpFast_stepSet hS hRes hSub]; jvm_auto_step }; rfl

/-! ### `TestComposeLifePreferences` Constructors, Static Init & Accessors (54 progs) -/

theorem testComposeLifePreferences_clinit_equiv :
    ∃ endSt, Jvm.runJvmRes tcpLeafHooks 5 TestComposeLifePreferences_clinit_prog (initPrefJvmState []) = some (.unit, endSt) := ⟨_, rfl⟩

private theorem tcpInit_r {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {m d field : String} {val : PVal} {locs : Nat → PVal} {lp : LoadedPrefsModel}
    {fs : List (String × PVal)} {prefObjs acc : List (Jvm.HeapObj PrefExt)} {statics : List (String × String × PVal)}
    (h0 : locs 0 = .heapRef 0) (h1 : locs 1 = .ext (.loadedPrefs lp)) (hG : tcpLoadedGetter? m d lp = some val) (hFilt : fs.filter (fun (f, _) => f != field) = fs) :
    Jvm.runJvmResFast tcpLeafHooks (fuel + 8) prog pc (.aload 0 :: .aload 1 :: .invokevirtual tcpClsLoadedPrefs m d :: .aconstNull :: .iconst 2 :: .aconstNull ::
        .invokestatic "androidx/compose/runtime/SnapshotStateKt" "mutableStateOf$default" "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;" ::
        .putfield tcpClsPrefs field "Landroidx/compose/runtime/MutableState;" :: restI) ⟨pc, [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩ =
      Jvm.runJvmResFast tcpLeafHooks fuel prog (pc + 8) restI ⟨pc + 8, [], locs, { objects := Array.mk (.instance tcpClsPrefs ((field, .heapRef (1 + prefObjs.length + acc.length)) :: fs) :: (prefObjs ++ (acc ++ [tcpMut val]))), statics := statics }, ()⟩ := by
  rw [show fuel + 8 = (fuel + 5) + 3 by omega, tcpInit_stepGet h0 h1 hG, tcpInit_stepTail hFilt]
private theorem tcpInit_b {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {m field : String} {b : Bool} {locs : Nat → PVal} {lp : LoadedPrefsModel}
    {fs : List (String × PVal)} {prefObjs acc : List (Jvm.HeapObj PrefExt)} {statics : List (String × String × PVal)}
    (h0 : locs 0 = .heapRef 0) (h1 : locs 1 = .ext (.loadedPrefs lp)) (hG : tcpLoadedGetter? m "()Z" lp = some (.bool b)) (hFilt : fs.filter (fun (f, _) => f != field) = fs) :
    Jvm.runJvmResFast tcpLeafHooks (fuel + 9) prog pc (.aload 0 :: .aload 1 :: .invokevirtual tcpClsLoadedPrefs m "()Z" :: .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;" ::
        .aconstNull :: .iconst 2 :: .aconstNull :: .invokestatic "androidx/compose/runtime/SnapshotStateKt" "mutableStateOf$default" "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;" ::
        .putfield tcpClsPrefs field "Landroidx/compose/runtime/MutableState;" :: restI) ⟨pc, [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩ =
      Jvm.runJvmResFast tcpLeafHooks fuel prog (pc + 9) restI ⟨pc + 9, [], locs, { objects := Array.mk (.instance tcpClsPrefs ((field, .heapRef (1 + prefObjs.length + acc.length)) :: fs) :: (prefObjs ++ (acc ++ [tcpMut (.boxedBool b)]))), statics := statics }, ()⟩ := by
  have hBox : Jvm.stepInstr tcpLeafHooks (.invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;") ⟨pc + 3, .bool b :: .heapRef 0 :: [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩ =
      .inl (some ⟨pc + 4, .boxedBool b :: .heapRef 0 :: [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩) := by
    change Sum.inl (some (Jvm.JvmState.mk (pc + 4) (.boxedBool ((if b then (1 : UInt32) else 0) != 0) :: .heapRef 0 :: []) locs _ ())) = _; rw [tcpBoolI32Bne]
  rw [show fuel + 9 = (fuel + 6) + 3 by omega, tcpInit_stepGet h0 h1 hG, tcpLeafStep rfl (by simp) hBox, tcpInit_stepTail hFilt]
private theorem tcpInit_s {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {m svM svD field : String} {svVal resVal : PVal} {locs : Nat → PVal} {lp : LoadedPrefsModel}
    {fs : List (String × PVal)} {prefObjs acc : List (Jvm.HeapObj PrefExt)} {statics : List (String × String × PVal)}
    (h0 : locs 0 = .heapRef 0) (h1 : locs 1 = .ext (.loadedPrefs lp)) (hG : tcpLoadedGetter? m "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" lp = some svVal)
    (hSV : Jvm.stepInstr tcpLeafHooks (.invokevirtual tcpClsSV svM svD) ⟨pc + 3, svVal :: .heapRef 0 :: [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩ =
      .inl (some ⟨pc + 4, resVal :: .heapRef 0 :: [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩))
    (hFilt : fs.filter (fun (f, _) => f != field) = fs) :
    Jvm.runJvmResFast tcpLeafHooks (fuel + 9) prog pc (.aload 0 :: .aload 1 :: .invokevirtual tcpClsLoadedPrefs m "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;" :: .invokevirtual tcpClsSV svM svD ::
        .aconstNull :: .iconst 2 :: .aconstNull :: .invokestatic "androidx/compose/runtime/SnapshotStateKt" "mutableStateOf$default" "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;" ::
        .putfield tcpClsPrefs field "Landroidx/compose/runtime/MutableState;" :: restI) ⟨pc, [], locs, { objects := Array.mk (.instance tcpClsPrefs fs :: (prefObjs ++ acc)), statics := statics }, ()⟩ =
      Jvm.runJvmResFast tcpLeafHooks fuel prog (pc + 9) restI ⟨pc + 9, [], locs, { objects := Array.mk (.instance tcpClsPrefs ((field, .heapRef (1 + prefObjs.length + acc.length)) :: fs) :: (prefObjs ++ (acc ++ [tcpMut resVal]))), statics := statics }, ()⟩ := by
  rw [show fuel + 9 = (fuel + 6) + 3 by omega, tcpInit_stepGet h0 h1 hG, tcpLeafStep rfl (by simp) hSV, tcpInit_stepTail hFilt]

private theorem tcp_init_with_prefix (lp : LoadedPrefsModel) (prefObjs : List (Jvm.HeapObj PrefExt)) (statics : List (String × String × PVal)) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := Array.mk (.instance tcpClsPrefs [] :: prefObjs), statics := statics }
    ∃ endSt, Jvm.runJvmRes tcpLeafHooks 250 TestComposeLifePreferences_init_prog (initPrefJvmState [(0, .heapRef 0), (1, .ext (.loadedPrefs lp))] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap = { objects := Array.mk (.instance tcpClsPrefs (tcpDelegateFields (1 + prefObjs.length)) :: (prefObjs ++ tcpStateObjs lp)), statics := statics } := by
  let locs := setLocal (setLocal (fun _ : Nat => (Jvm.JvmVal.i32 0 : PVal)) 0 (.heapRef 0)) 1 (.ext (.loadedPrefs lp))
  have h0 : locs 0 = .heapRef 0 := rfl; have h1 : locs 1 = .ext (.loadedPrefs lp) := rfl
  have hObj0 : Jvm.stepInstr tcpLeafHooks (.invokespecial "java/lang/Object" "<init>" "()V") ⟨4, [.heapRef 0], locs, { objects := Array.mk (.instance tcpClsPrefs [] :: prefObjs), statics := statics }, ()⟩ =
      .inl (some ⟨5, [], locs, { objects := Array.mk (.instance tcpClsPrefs [] :: (prefObjs ++ [])), statics := statics }, ()⟩) := by
    have hGet0 : ({ objects := Array.mk (.instance tcpClsPrefs [] :: prefObjs), statics := statics } : Jvm.JvmHeap PrefExt).get? 0 = some (.instance tcpClsPrefs []) := by
      change (Array.mk (.instance tcpClsPrefs [] :: prefObjs))[0]? = _; rw [List.getElem?_toArray]; rfl
    change (if (match ({ objects := Array.mk (.instance tcpClsPrefs [] :: prefObjs), statics := statics } : Jvm.JvmHeap PrefExt).get? 0 with | some (.instance _ _) => true | _ => false) then Sum.inl (some (Jvm.JvmState.mk 5 [] locs _ ())) else Sum.inr none) = _
    rw [hGet0]; simp only [↓reduceIte, List.append_nil]
  dsimp only; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, TestComposeLifePreferences_init_prog]
    jvm_auto_step 4; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) hObj0]
    rw [tcpInit_r h0 h1 rfl rfl, tcpInit_r h0 h1 rfl rfl, tcpInit_r h0 h1 rfl rfl, tcpInit_s h0 h1 rfl rfl rfl, tcpInit_s h0 h1 rfl rfl rfl, tcpInit_s h0 h1 rfl rfl rfl,
      tcpInit_r h0 h1 rfl rfl, tcpInit_b h0 h1 rfl rfl, tcpInit_b h0 h1 rfl rfl, tcpInit_b h0 h1 rfl rfl, tcpInit_r h0 h1 rfl rfl, tcpInit_r h0 h1 rfl rfl,
      tcpInit_r h0 h1 rfl rfl, tcpInit_b h0 h1 rfl rfl, tcpInit_b h0 h1 rfl rfl, tcpInit_b h0 h1 rfl rfl, tcpInit_s h0 h1 rfl rfl rfl, tcpInit_s h0 h1 rfl rfl rfl,
      tcpInit_s h0 h1 rfl rfl rfl, tcpInit_s h0 h1 rfl rfl rfl, tcpInit_s h0 h1 rfl rfl rfl, tcpInit_s h0 h1 rfl rfl rfl, tcpInit_b h0 h1 rfl rfl]
    jvm_auto_step
  · simp only [tcpDelegateFields, tcpStateObjs, List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.add_zero]

theorem testComposeLifePreferences_init_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance tcpClsPrefs []], statics := [] }
    ∃ endSt, Jvm.runJvmRes tcpLeafHooks 250 TestComposeLifePreferences_init_prog (initPrefJvmState [(0, .heapRef 0), (1, .ext (.loadedPrefs lp))] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap = tcpMkHeap lp := by simpa [tcpMkHeap] using tcp_init_with_prefix lp [] []

theorem testComposeLifePreferences_init_1_equiv (passedLp defLp : LoadedPrefsModel) (useDefault : Bool) :
    let mask : UInt32 := if useDefault then 1 else 0
    let compObj : Jvm.HeapObj PrefExt := .instance tcpClsLoadedPrefsComp [("defaults", .ext (.loadedPrefs defLp))]
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance tcpClsPrefs [], compObj], statics := [(tcpClsLoadedPrefs, "Companion", .heapRef 1)] }
    let chosenLp := if useDefault then defLp else passedLp
    ∃ endSt, Jvm.runJvmRes tcpHooks1 25 TestComposeLifePreferences_init_1_prog (initPrefJvmState [(0, .heapRef 0), (1, .ext (.loadedPrefs passedLp)), (2, .i32 mask), (3, .null)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap = Jvm.JvmHeap.mk (Array.mk (.instance tcpClsPrefs (tcpDelegateFields 2) :: compObj :: tcpStateObjs chosenLp)) [(tcpClsLoadedPrefs, "Companion", .heapRef 1)] := by
  let compObj : Jvm.HeapObj PrefExt := .instance tcpClsLoadedPrefsComp [("defaults", .ext (.loadedPrefs defLp))]
  let statics : List (String × String × PVal) := [(tcpClsLoadedPrefs, "Companion", .heapRef 1)]
  cases useDefault with
  | false =>
    obtain ⟨subSt, hSub, hSubH⟩ := tcp_init_with_prefix passedLp [compObj] statics; dsimp only at hSub hSubH ⊢; jvm_to_fast
    · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 6; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpFast_stepInit hSub hSubH]; jvm_auto_step
    · rfl
  | true =>
    obtain ⟨subSt, hSub, hSubH⟩ := tcp_init_with_prefix defLp [compObj] statics; dsimp only at hSub hSubH ⊢; jvm_to_fast
    · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 9; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpFast_stepInit hSub hSubH]; jvm_auto_step
    · rfl

theorem testComposeLifePreferences_init_2_equiv (defLp : LoadedPrefsModel) :
    let compObj : Jvm.HeapObj PrefExt := .instance tcpClsLoadedPrefsComp [("defaults", .ext (.loadedPrefs defLp))]
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance tcpClsPrefs [], compObj], statics := [(tcpClsLoadedPrefs, "Companion", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes tcpHooks2 15 TestComposeLifePreferences_init_2_prog (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap = Jvm.JvmHeap.mk (Array.mk (.instance tcpClsPrefs (tcpDelegateFields 2) :: compObj :: tcpStateObjs defLp)) [(tcpClsLoadedPrefs, "Companion", .heapRef 1)] := by
  let compObj : Jvm.HeapObj PrefExt := .instance tcpClsLoadedPrefsComp [("defaults", .ext (.loadedPrefs defLp))]
  let statics : List (String × String × PVal) := [(tcpClsLoadedPrefs, "Companion", .heapRef 1)]
  obtain ⟨subSt, hSub, hSubH⟩ := tcp_init_with_prefix defLp [compObj] statics
  have h1 : ∃ s1, Jvm.runJvmRes tcpHooks1 25 TestComposeLifePreferences_init_1_prog (initPrefJvmState [(0, .heapRef 0), (1, .null), (2, .i32 1), (3, .null)] { objects := #[.instance tcpClsPrefs [], compObj], statics := statics }) =
      some (.unit, s1) ∧ s1.jvmHeap = Jvm.JvmHeap.mk (Array.mk (.instance tcpClsPrefs (tcpDelegateFields 2) :: compObj :: tcpStateObjs defLp)) statics := by
    jvm_to_fast
    · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 9; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpFast_stepInit hSub hSubH]; jvm_auto_step
    · rfl
  obtain ⟨s1, h1Run, h1H⟩ := h1; dsimp only; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 4; simp only [setLocal, ↓reduceIte]; rw [tcpFast_stepInit1 h1Run h1H]; jvm_auto_step
  · rfl

/-! #### 46 `mutableStateOf` Property Getters & Setters (16 Ref + 7 Bool) -/

theorem testComposeLifePreferences_getQuickAccessSettings_equiv (s a : Nat) (x : List QuickAccessSettingModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "quickAccessSettings$delegate" (.ext (.qaModelSet x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getQuickAccessSettings_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.qaModelSet x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setQuickAccessSettings_equiv (s a : Nat) (ov : PVal) (x : List QuickAccessSettingModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "quickAccessSettings$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setQuickAccessSettings_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.qaModelSet x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.qaModelSet x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getAlgorithmChoice_equiv (s a : Nat) (x : AlgorithmTypeModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "algorithmChoice$delegate" (.ext (.alg x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getAlgorithmChoice_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.alg x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setAlgorithmChoice_equiv (s a : Nat) (ov : PVal) (x : AlgorithmTypeModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "algorithmChoice$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setAlgorithmChoice_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.alg x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.alg x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getCurrentShapeType_equiv (s a : Nat) (x : CurrentShapeTypeModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "currentShapeType$delegate" (.ext (.shapeType x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getCurrentShapeType_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.shapeType x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setCurrentShapeType_equiv (s a : Nat) (ov : PVal) (x : CurrentShapeTypeModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "currentShapeType$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setCurrentShapeType_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.shapeType x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.shapeType x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getRoundRectangleConfig_equiv (s a : Nat) (x : RoundRectangleModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "roundRectangleConfig$delegate" (.ext (.rr x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getRoundRectangleConfig_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.rr x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setRoundRectangleConfig_equiv (s a : Nat) (ov : PVal) (x : RoundRectangleModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "roundRectangleConfig$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setRoundRectangleConfig_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.rr x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.rr x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getRoundRectangleSessionId_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "roundRectangleSessionId$delegate" (.ext (.uuid x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getRoundRectangleSessionId_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.uuid x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setRoundRectangleSessionId_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "roundRectangleSessionId$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setRoundRectangleSessionId_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.uuid x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.uuid x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getRoundRectangleValueId_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "roundRectangleValueId$delegate" (.ext (.uuid x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getRoundRectangleValueId_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.uuid x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setRoundRectangleValueId_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "roundRectangleValueId$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setRoundRectangleValueId_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.uuid x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.uuid x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getDarkThemeConfig_equiv (s a : Nat) (x : DarkThemeConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "darkThemeConfig$delegate" (.ext (.dark x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getDarkThemeConfig_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.dark x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setDarkThemeConfig_equiv (s a : Nat) (ov : PVal) (x : DarkThemeConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "darkThemeConfig$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setDarkThemeConfig_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.dark x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.dark x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getTouchToolConfig_equiv (s a : Nat) (x : ToolConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "touchToolConfig$delegate" (.ext (.tool x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getTouchToolConfig_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.tool x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setTouchToolConfig_equiv (s a : Nat) (ov : PVal) (x : ToolConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "touchToolConfig$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setTouchToolConfig_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.tool x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.tool x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getStylusToolConfig_equiv (s a : Nat) (x : ToolConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "stylusToolConfig$delegate" (.ext (.tool x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getStylusToolConfig_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.tool x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setStylusToolConfig_equiv (s a : Nat) (ov : PVal) (x : ToolConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "stylusToolConfig$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setStylusToolConfig_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.tool x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.tool x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getMouseToolConfig_equiv (s a : Nat) (x : ToolConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "mouseToolConfig$delegate" (.ext (.tool x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getMouseToolConfig_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.tool x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setMouseToolConfig_equiv (s a : Nat) (ov : PVal) (x : ToolConfigModel) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "mouseToolConfig$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setMouseToolConfig_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.tool x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.tool x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getPatternCollectionsSynchronizationPeriod_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "patternCollectionsSynchronizationPeriod$delegate" (.ext (.period x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getPatternCollectionsSynchronizationPeriod_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.period x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setPatternCollectionsSynchronizationPeriod_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "patternCollectionsSynchronizationPeriod$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setPatternCollectionsSynchronizationPeriod_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.period x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.period x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionId_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "patternCollectionsSynchronizationPeriodSessionId$delegate" (.ext (.uuid x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionId_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.uuid x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setPatternCollectionsSynchronizationPeriodSessionId_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "patternCollectionsSynchronizationPeriodSessionId$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setPatternCollectionsSynchronizationPeriodSessionId_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.uuid x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.uuid x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodValueId_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "patternCollectionsSynchronizationPeriodValueId$delegate" (.ext (.uuid x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getPatternCollectionsSynchronizationPeriodValueId_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.uuid x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setPatternCollectionsSynchronizationPeriodValueId_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "patternCollectionsSynchronizationPeriodValueId$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setPatternCollectionsSynchronizationPeriodValueId_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.uuid x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.uuid x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getCellStatePruningPeriod_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "cellStatePruningPeriod$delegate" (.ext (.period x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getCellStatePruningPeriod_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.period x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setCellStatePruningPeriod_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "cellStatePruningPeriod$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setCellStatePruningPeriod_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.period x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.period x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getCellStatePruningPeriodSessionId_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "cellStatePruningPeriodSessionId$delegate" (.ext (.uuid x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getCellStatePruningPeriodSessionId_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.uuid x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setCellStatePruningPeriodSessionId_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "cellStatePruningPeriodSessionId$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setCellStatePruningPeriodSessionId_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.uuid x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.uuid x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getCellStatePruningPeriodValueId_equiv (s a : Nat) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "cellStatePruningPeriodValueId$delegate" (.ext (.uuid x))) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getCellStatePruningPeriodValueId_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.ext (.uuid x), e) ∧ e.jvmHeap = jh := tcp_refGet _ _ s a _ jh h rfl
theorem testComposeLifePreferences_setCellStatePruningPeriodValueId_equiv (s a : Nat) (ov : PVal) (x : String) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "cellStatePruningPeriodValueId$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setCellStatePruningPeriodValueId_prog (initPrefJvmState [(0, .heapRef s), (1, .ext (.uuid x))] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.ext (.uuid x))) := tcp_refSet _ s a ov _ jh rfl h
theorem testComposeLifePreferences_getDisableAGSL_equiv (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "disableAGSL$delegate" (.boxedBool b)) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getDisableAGSL_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := tcp_boolGet _ s a b jh h
theorem testComposeLifePreferences_setDisableAGSL_equiv (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "disableAGSL$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setDisableAGSL_prog (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := tcp_boolSet _ s a ov b jh h
theorem testComposeLifePreferences_getDisableOpenGL_equiv (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "disableOpenGL$delegate" (.boxedBool b)) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getDisableOpenGL_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := tcp_boolGet _ s a b jh h
theorem testComposeLifePreferences_setDisableOpenGL_equiv (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "disableOpenGL$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setDisableOpenGL_prog (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := tcp_boolSet _ s a ov b jh h
theorem testComposeLifePreferences_getDoNotKeepProcess_equiv (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "doNotKeepProcess$delegate" (.boxedBool b)) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getDoNotKeepProcess_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := tcp_boolGet _ s a b jh h
theorem testComposeLifePreferences_setDoNotKeepProcess_equiv (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "doNotKeepProcess$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setDoNotKeepProcess_prog (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := tcp_boolSet _ s a ov b jh h
theorem testComposeLifePreferences_getCompletedClipboardWatchingOnboarding_equiv (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "completedClipboardWatchingOnboarding$delegate" (.boxedBool b)) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getCompletedClipboardWatchingOnboarding_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := tcp_boolGet _ s a b jh h
theorem testComposeLifePreferences_setCompletedClipboardWatchingOnboarding_equiv (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "completedClipboardWatchingOnboarding$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setCompletedClipboardWatchingOnboarding_prog (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := tcp_boolSet _ s a ov b jh h
theorem testComposeLifePreferences_getEnableClipboardWatching_equiv (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "enableClipboardWatching$delegate" (.boxedBool b)) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getEnableClipboardWatching_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := tcp_boolGet _ s a b jh h
theorem testComposeLifePreferences_setEnableClipboardWatching_equiv (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "enableClipboardWatching$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setEnableClipboardWatching_prog (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := tcp_boolSet _ s a ov b jh h
theorem testComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_equiv (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "synchronizePatternCollectionsOnMeteredNetwork$delegate" (.boxedBool b)) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := tcp_boolGet _ s a b jh h
theorem testComposeLifePreferences_setSynchronizePatternCollectionsOnMeteredNetwork_equiv (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "synchronizePatternCollectionsOnMeteredNetwork$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setSynchronizePatternCollectionsOnMeteredNetwork_prog (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := tcp_boolSet _ s a ov b jh h
theorem testComposeLifePreferences_getEnableWindowShapeClipping_equiv (s a : Nat) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "enableWindowShapeClipping$delegate" (.boxedBool b)) : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_getEnableWindowShapeClipping_prog (initPrefJvmState [(0, .heapRef s)] jh) = some (.i32 (if b then 1 else 0), e) ∧ e.jvmHeap = jh := tcp_boolGet _ s a b jh h
theorem testComposeLifePreferences_setEnableWindowShapeClipping_equiv (s a : Nat) (ov : PVal) (b : Bool) (jh : Jvm.JvmHeap PrefExt) (h : TcpDel jh s a "enableWindowShapeClipping$delegate" ov) : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 TestComposeLifePreferences_setEnableWindowShapeClipping_prog (initPrefJvmState [(0, .heapRef s), (1, .bool b)] jh) = some (.unit, e) ∧ e.jvmHeap = jh.setFast a (tcpMut (.boxedBool b)) := tcp_boolSet _ s a ov b jh h

/-! #### `getPreferences`, `getLoadedPreferencesState` (and bridge), and `update` (4 progs) -/

private theorem tcpFast_stepGetA0 {fuel pc s : Nat} {prog restI : List Jvm.JvmInstr} {method desc : String} {subProg : List Jvm.JvmInstr} {retVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (h0 : locs 0 = .heapRef s) (hG : (method.toByteArray.data[0]! == 103) = true) (hRes : tcpResolveGetter? method desc = some subProg) (hSub : ∃ e, Jvm.runJvmRes tcpLeafHooks 20 subProg (initPrefJvmState [(0, .heapRef s)] jh) = some (retVal, e) ∧ e.jvmHeap = jh) :
    Jvm.runJvmResFast tcpHooks1 (fuel + 2) prog pc (.invokevirtual tcpClsPrefs method desc :: .aload 0 :: restI) ⟨pc, .heapRef s :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast tcpHooks1 fuel prog (pc + 2) restI ⟨pc + 2, .heapRef s :: retVal :: stk, locs, jh, ()⟩ := by
  rw [tcpFast_stepGet hG hRes hSub, Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (by rfl : Jvm.stepInstr tcpHooks1 (.aload 0) ⟨pc + 1, retVal :: stk, locs, jh, ()⟩ = .inl (some ⟨pc + 2, locs 0 :: retVal :: stk, locs, jh, ()⟩)) rfl, h0]

private theorem tcp_getPreferences_general (lp : LoadedPrefsModel) (extra : List (Jvm.HeapObj PrefExt)) (statics : List (String × String × PVal)) :
    ∃ endSt, Jvm.runJvmRes tcpHooks1 100 TestComposeLifePreferences_getPreferences_prog (initPrefJvmState [(0, .heapRef 0)] (tcpMkHeap lp extra statics)) =
      some (.ext (.loadedPrefs lp), endSt) ∧ endSt.jvmHeap = tcpMkHeap lp (extra ++ tcpGetPrefsShells) statics := by
  have hAlloc : ∀ (xs : List (Jvm.HeapObj PrefExt)) (obj : Jvm.HeapObj PrefExt), (tcpMkHeap lp xs statics).alloc obj = (24 + xs.length, tcpMkHeap lp (xs ++ [obj]) statics) := by
    intro xs obj; have hLen : (tcpStateObjs lp).length = 23 := rfl
    unfold Jvm.JvmHeap.alloc tcpMkHeap; refine Prod.ext (by simp [hLen]; omega) ?_; dsimp only; congr 1; apply Array.toList_inj.mp; simp [List.append_assoc]
  have hNew : ∀ (pc : Nat) (cls : String) (stk : List PVal) (locs : Nat → PVal) (xs : List (Jvm.HeapObj PrefExt)), (cls == "java/lang/StringBuilder") = false →
      Jvm.stepInstr tcpHooks1 (.newClass cls) ⟨pc, stk, locs, tcpMkHeap lp xs statics, ()⟩ = .inl (some ⟨pc + 1, .heapRef (24 + xs.length) :: stk, locs, tcpMkHeap lp (xs ++ [.instance cls []]) statics, ()⟩) := by
    intro pc cls stk locs xs hNoSB; unfold Jvm.stepInstr tcpHooks1 tcpLeafHooks prefBaseHooks; simp only [hNoSB, Bool.false_eq_true, ↓reduceIte, hAlloc]
  have hGetNew : ∀ (xs : List (Jvm.HeapObj PrefExt)) (cls : String), (tcpMkHeap lp (xs ++ [.instance cls []]) statics).get? (24 + xs.length) = some (.instance cls []) := by
    intro xs cls; have hSelf := Jvm.jvmHeap_get?_alloc_self (tcpMkHeap lp xs statics) (.instance cls [])
    have hSz : (tcpMkHeap lp xs statics).objects.size = 24 + xs.length := by simpa [Jvm.JvmHeap.alloc] using congrArg Prod.fst (hAlloc xs (.instance cls []))
    rw [hAlloc xs (.instance cls []), hSz] at hSelf; exact hSelf
  have hDel : ∀ (xs : List (Jvm.HeapObj PrefExt)) (k : Nat) (fld : String) (v : PVal),
      ((tcpDelegateFields 1).find? (fun (f, _) => f == fld)).map Prod.snd = some (.heapRef (k + 1)) → (tcpStateObjs lp)[k]? = some (tcpMut v) → TcpDel (tcpMkHeap lp xs statics) 0 (k + 1) fld v := by
    intro xs k fld v hF hS; refine ⟨tcpDelegateFields 1, rfl, hF, ?_⟩
    have hLt : k < (tcpStateObjs lp).length := by cases hK : (tcpStateObjs lp)[k]? with | none => rw [hK] at hS; cases hS | some _ => exact (List.getElem?_eq_some_iff.mp hK).1
    change (Array.mk (.instance tcpClsPrefs (tcpDelegateFields 1) :: (tcpStateObjs lp ++ xs)))[k + 1]? = _; rw [List.getElem?_toArray, List.getElem?_cons_succ, List.getElem?_append_left hLt, hS]
  have h0 : (setLocal (fun _ : Nat => (Jvm.JvmVal.i32 0 : PVal)) 0 (.heapRef 0)) 0 = .heapRef 0 := rfl
  cases lp with | mk qa alg st rr dk b1 b2 b3 t1 t2 t3 b4 b5 b6 sp b7 pp =>
  cases rr with | mk rrSid rrVid rrVal => cases sp with | mk spSid spVid spVal => cases pp with | mk ppSid ppVid ppVal =>
  let lp0 : LoadedPrefsModel := ⟨qa, alg, st, ⟨rrSid, rrVid, rrVal⟩, dk, b1, b2, b3, t1, t2, t3, b4, b5, b6, ⟨spSid, spVid, spVal⟩, b7, ⟨ppSid, ppVid, ppVal⟩⟩
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, TestComposeLifePreferences_getPreferences_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (hNew 0 tcpClsLoadedPrefs [] _ extra rfl) rfl]; jvm_auto_step 2; simp only [setLocal, ↓reduceIte]
    rw [tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getQuickAccessSettings_equiv 0 1 qa _ (hDel _ 0 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getAlgorithmChoice_equiv 0 2 alg _ (hDel _ 1 _ _ rfl rfl)),
      tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCurrentShapeType_equiv 0 3 st _ (hDel _ 2 _ _ rfl rfl)),
      Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (hNew 8 tcpClsSV _ _ _ rfl) rfl]; jvm_auto_step 2; simp only [setLocal, ↓reduceIte]
    rw [tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getRoundRectangleSessionId_equiv 0 5 rrSid _ (hDel _ 4 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getRoundRectangleValueId_equiv 0 6 rrVid _ (hDel _ 5 _ _ rfl rfl)),
      tcpFast_stepGet rfl rfl (testComposeLifePreferences_getRoundRectangleConfig_equiv 0 4 rrVal _ (hDel _ 3 _ _ rfl rfl)),
      Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepSVRRInit (hGetNew _ _) (by simp)) rfl]; jvm_auto_step 1; simp only [setLocal, ↓reduceIte]
    rw [tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getDarkThemeConfig_equiv 0 7 dk _ (hDel _ 6 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getDisableAGSL_equiv 0 8 b1 _ (hDel _ 7 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getDisableOpenGL_equiv 0 9 b2 _ (hDel _ 8 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getDoNotKeepProcess_equiv 0 10 b3 _ (hDel _ 9 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getTouchToolConfig_equiv 0 11 t1 _ (hDel _ 10 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getStylusToolConfig_equiv 0 12 t2 _ (hDel _ 11 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getMouseToolConfig_equiv 0 13 t3 _ (hDel _ 12 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getCompletedClipboardWatchingOnboarding_equiv 0 14 b4 _ (hDel _ 13 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getEnableClipboardWatching_equiv 0 15 b5 _ (hDel _ 14 _ _ rfl rfl)),
      tcpFast_stepGet rfl rfl (testComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_equiv 0 16 b6 _ (hDel _ 15 _ _ rfl rfl)),
      Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (hNew 37 tcpClsSV _ _ _ rfl) rfl]; jvm_auto_step 2; simp only [setLocal, ↓reduceIte]
    rw [tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionId_equiv 0 18 spSid _ (hDel _ 17 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodValueId_equiv 0 19 spVid _ (hDel _ 18 _ _ rfl rfl)),
      tcpFast_stepGet rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriod_equiv 0 17 spVal _ (hDel _ 16 _ _ rfl rfl)),
      Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepSVPeriodInit (hGetNew _ _) (by simp)) rfl]; jvm_auto_step 1; simp only [setLocal, ↓reduceIte]
    rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getEnableWindowShapeClipping_equiv 0 23 b7 _ (hDel _ 22 _ _ rfl rfl)),
      Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (hNew 48 tcpClsSV _ _ _ rfl) rfl]; jvm_auto_step 2; simp only [setLocal, ↓reduceIte]
    rw [tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getCellStatePruningPeriodSessionId_equiv 0 21 ppSid _ (hDel _ 20 _ _ rfl rfl)),
      tcpFast_stepGetA0 h0 rfl rfl (testComposeLifePreferences_getCellStatePruningPeriodValueId_equiv 0 22 ppVid _ (hDel _ 21 _ _ rfl rfl)),
      tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCellStatePruningPeriod_equiv 0 20 ppVal _ (hDel _ 19 _ _ rfl rfl)),
      Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepSVPeriodInit (hGetNew _ _) (by simp)) rfl]
    have hLP : (tcpMkHeap lp0 (((extra ++ [.instance tcpClsLoadedPrefs []]) ++ [.instance tcpClsSV []]) ++ [.instance tcpClsSV []] ++ [.instance tcpClsSV []]) statics).get? (24 + extra.length) = some (.instance tcpClsLoadedPrefs []) := by
      have hLen : (tcpStateObjs lp0).length = 23 := rfl
      change (Array.mk (.instance tcpClsPrefs (tcpDelegateFields 1) :: (tcpStateObjs lp0 ++ _)))[24 + extra.length]? = _
      rw [List.getElem?_toArray, show 24 + extra.length = (23 + extra.length) + 1 by omega, List.getElem?_cons_succ]; simp only [List.append_assoc]
      rw [← List.append_assoc (tcpStateObjs lp0) extra, List.getElem?_append_right (by rw [List.length_append, hLen]; omega), List.length_append, hLen, show 23 + extra.length - (23 + extra.length) = 0 by omega]; rfl
    rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepLPInit hLP) rfl]; jvm_auto_step
  · simp only [lp0, tcpGetPrefsShells, tcpMkHeap, List.append_assoc, List.cons_append, List.nil_append]

theorem testComposeLifePreferences_getPreferences_equiv (lp : LoadedPrefsModel) :
    ∃ endSt, Jvm.runJvmRes tcpHooks1 100 TestComposeLifePreferences_getPreferences_prog (initPrefJvmState [(0, .heapRef 0)] (tcpMkHeap lp)) =
      some (.ext (.loadedPrefs lp), endSt) ∧ endSt.jvmHeap = tcpMkHeap lp tcpGetPrefsShells := tcp_getPreferences_general lp [] []

theorem testComposeLifePreferences_getLoadedPreferencesState_equiv (lp : LoadedPrefsModel) :
    ∃ endSt, Jvm.runJvmRes tcpHooks2 20 TestComposeLifePreferences_getLoadedPreferencesState_prog (initPrefJvmState [(0, .heapRef 0)] (tcpMkHeap lp)) =
      some (.heapRef 24, endSt) ∧ endSt.jvmHeap.get? 24 = some (.instance tcpClsRSSuccess [("value", .ext (.loadedPrefs lp))]) := by
  obtain ⟨subSt, hSub, hSubH⟩ := tcp_getPreferences_general lp [.instance tcpClsRSSuccess []] []
  have hPush : ({ objects := (tcpMkHeap lp).objects.push (.instance tcpClsRSSuccess []), statics := (tcpMkHeap lp).statics } : Jvm.JvmHeap PrefExt) = tcpMkHeap lp [.instance tcpClsRSSuccess []] := rfl
  have hSz : (tcpMkHeap lp).objects.size = 24 := rfl; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 3; simp only [setLocal, ↓reduceIte]; rw [hPush, hSz, tcpFast_stepGetPrefs hSub hSubH]; jvm_auto_step
  · rfl

theorem testComposeLifePreferences_getLoadedPreferencesState_1_equiv (lp : LoadedPrefsModel) :
    ∃ endSt, Jvm.runJvmRes tcpHooks3 15 TestComposeLifePreferences_getLoadedPreferencesState_1_prog (initPrefJvmState [(0, .heapRef 0)] (tcpMkHeap lp)) =
      some (.heapRef 24, endSt) ∧ endSt.jvmHeap.get? 24 = some (.instance tcpClsRSSuccess [("value", .ext (.loadedPrefs lp))]) := by
  obtain ⟨subSt, hSub, hSubGet⟩ := testComposeLifePreferences_getLoadedPreferencesState_equiv lp; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 1; simp only [setLocal, ↓reduceIte]; rw [tcpFast_stepGetLoaded hSub rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks3 rfl (by simp) (tcpStepCheckCast (by unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf; dsimp only; rw [hSubGet]; rfl)) rfl]; jvm_auto_step
  · exact hSubGet

theorem testComposeLifePreferences_update_equiv (lp : LoadedPrefsModel) :
    let extra : List (Jvm.HeapObj PrefExt) := [.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" [], .instance "kotlin/Unit" [], .instance "kotlin/jvm/functions/Function1" []]
    let statics : List (String × String × PVal) := [("androidx/compose/runtime/snapshots/Snapshot", "Companion", .heapRef 24), ("kotlin/Unit", "INSTANCE", .heapRef 25)]
    ∃ endSt, Jvm.runJvmResWithHandlers tcpHooks2 TestComposeLifePreferences_update_handlers (fun _ _ => none) 120 TestComposeLifePreferences_update_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 26), (2, .null)] (tcpMkHeap lp extra statics)) = some (.returned (.heapRef 25), endSt) ∧
      endSt.jvmHeap = tcpMkHeap lp ([.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" [], .instance "kotlin/Unit" [], .instance "kotlin/jvm/functions/Function1" [("invokedWith", .heapRef 33)]] ++ tcpGetPrefsShells ++
        [.instance "androidx/compose/runtime/snapshots/MutableSnapshot" [("disposed", .bool true), ("applied", .bool true), ("restored", .heapRef 32), ("madeCurrent", .bool true)],
         .instance "androidx/compose/runtime/snapshots/Snapshot" [], tcpU21Obj lp 0, .instance "androidx/compose/runtime/snapshots/SnapshotApplyResult" [("checked", .bool true)]]) statics := by
  let extra : List (Jvm.HeapObj PrefExt) := [.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" [], .instance "kotlin/Unit" [], .instance "kotlin/jvm/functions/Function1" []]
  let statics : List (String × String × PVal) := [("androidx/compose/runtime/snapshots/Snapshot", "Companion", .heapRef 24), ("kotlin/Unit", "INSTANCE", .heapRef 25)]
  obtain ⟨subSt, hSub, hSubH⟩ := tcp_getPreferences_general lp extra statics; dsimp only; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 1; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpHFast_stepGetPrefs rfl hSub hSubH]; jvm_auto_step
  · rfl
theorem testComposeLifePreferences_update_throws_equiv (lp : LoadedPrefsModel) :
    let extra : List (Jvm.HeapObj PrefExt) := [.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" [], .instance "kotlin/Unit" [], .instance "kotlin/jvm/functions/Function1" [], .instance "java/lang/Throwable" []]
    let statics : List (String × String × PVal) := [("androidx/compose/runtime/snapshots/Snapshot", "Companion", .heapRef 24), ("kotlin/Unit", "INSTANCE", .heapRef 25)]
    ∃ endSt, Jvm.runJvmResWithHandlers tcpHooks2 TestComposeLifePreferences_update_handlers (tcpUpdateThrowHook 27) 120 TestComposeLifePreferences_update_prog
        (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 26), (2, .null)] (tcpMkHeap lp extra statics)) = some (.thrown (.heapRef 27), endSt) ∧
      endSt.jvmHeap = tcpMkHeap lp ([.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" [], .instance "kotlin/Unit" [], .instance "kotlin/jvm/functions/Function1" [], .instance "java/lang/Throwable" []] ++ tcpGetPrefsShells ++
        [.instance "androidx/compose/runtime/snapshots/MutableSnapshot" [("disposed", .bool true), ("restored", .heapRef 33), ("madeCurrent", .bool true), ("applied", .bool false)],
         .instance "androidx/compose/runtime/snapshots/Snapshot" [], tcpU21Obj lp 0]) statics := by
  let extra : List (Jvm.HeapObj PrefExt) := [.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" [], .instance "kotlin/Unit" [], .instance "kotlin/jvm/functions/Function1" [], .instance "java/lang/Throwable" []]
  let statics : List (String × String × PVal) := [("androidx/compose/runtime/snapshots/Snapshot", "Companion", .heapRef 24), ("kotlin/Unit", "INSTANCE", .heapRef 25)]
  obtain ⟨subSt, hSub, hSubH⟩ := tcp_getPreferences_general lp extra statics; dsimp only; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 1; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpHFast_stepGetPrefs rfl hSub hSubH]; jvm_auto_step
  · rfl

/-! ### `TestComposeLifePreferences$update$2$1` Methods (21 progs) -/

theorem testComposeLifePreferences_update_2_1_init_equiv (prevLp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance tcpClsUpdate21 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes tcpLeafHooks 20 TestComposeLifePreferences_update_2_1_init_prog (initPrefJvmState [(0, .heapRef 0), (1, .ext (.loadedPrefs prevLp)), (2, .heapRef 7)] jh0) =
      some (.unit, endSt) ∧ endSt.jvmHeap = { objects := #[tcpU21Obj prevLp 7], statics := [] } := ⟨_, rfl, rfl⟩

theorem testComposeLifePreferences_update_2_1_getPreviousLoadedComposeLifePreferences_equiv (u21Addr : Nat) (prevLp : LoadedPrefsModel) (thisAddr : Nat)
    (jh : Jvm.JvmHeap PrefExt) (hU21 : jh.get? u21Addr = some (tcpU21Obj prevLp thisAddr)) :
    ∃ endSt, Jvm.runJvmRes tcpLeafHooks 10 TestComposeLifePreferences_update_2_1_getPreviousLoadedComposeLifePreferences_prog (initPrefJvmState [(0, .heapRef u21Addr)] jh) =
      some (.ext (.loadedPrefs prevLp), endSt) ∧ endSt.jvmHeap = jh := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 1; simp only [setLocal, ↓reduceIte]; rw [tcpLeafStep rfl (by simp) (tcpStepGetField hU21 rfl)]; jvm_auto_step
  · rfl

theorem testComposeLifePreferences_update_2_1_setAlgorithmChoice_equiv (lp prevLp : LoadedPrefsModel) (x : AlgorithmTypeModel) : ∃ e, Jvm.runJvmRes tcpHooks1 15 TestComposeLifePreferences_update_2_1_setAlgorithmChoice_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.alg x))] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with algorithmChoice := x } [tcpU21Obj prevLp] := tcp_u21_refSet _ _ _ _ lp prevLp _ _ rfl rfl rfl (testComposeLifePreferences_setAlgorithmChoice_equiv 0 2 _ x _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setCurrentShapeType_equiv (lp prevLp : LoadedPrefsModel) (x : CurrentShapeTypeModel) : ∃ e, Jvm.runJvmRes tcpHooks1 15 TestComposeLifePreferences_update_2_1_setCurrentShapeType_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.shapeType x))] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with currentShapeType := x } [tcpU21Obj prevLp] := tcp_u21_refSet _ _ _ _ lp prevLp _ _ rfl rfl rfl (testComposeLifePreferences_setCurrentShapeType_equiv 0 3 _ x _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setDarkThemeConfig_equiv (lp prevLp : LoadedPrefsModel) (x : DarkThemeConfigModel) : ∃ e, Jvm.runJvmRes tcpHooks1 15 TestComposeLifePreferences_update_2_1_setDarkThemeConfig_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.dark x))] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with darkThemeConfig := x } [tcpU21Obj prevLp] := tcp_u21_refSet _ _ _ _ lp prevLp _ _ rfl rfl rfl (testComposeLifePreferences_setDarkThemeConfig_equiv 0 7 _ x _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setTouchToolConfig_equiv (lp prevLp : LoadedPrefsModel) (x : ToolConfigModel) : ∃ e, Jvm.runJvmRes tcpHooks1 15 TestComposeLifePreferences_update_2_1_setTouchToolConfig_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.tool x))] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with touchToolConfig := x } [tcpU21Obj prevLp] := tcp_u21_refSet _ _ _ _ lp prevLp _ _ rfl rfl rfl (testComposeLifePreferences_setTouchToolConfig_equiv 0 11 _ x _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setStylusToolConfig_equiv (lp prevLp : LoadedPrefsModel) (x : ToolConfigModel) : ∃ e, Jvm.runJvmRes tcpHooks1 15 TestComposeLifePreferences_update_2_1_setStylusToolConfig_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.tool x))] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with stylusToolConfig := x } [tcpU21Obj prevLp] := tcp_u21_refSet _ _ _ _ lp prevLp _ _ rfl rfl rfl (testComposeLifePreferences_setStylusToolConfig_equiv 0 12 _ x _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setMouseToolConfig_equiv (lp prevLp : LoadedPrefsModel) (x : ToolConfigModel) : ∃ e, Jvm.runJvmRes tcpHooks1 15 TestComposeLifePreferences_update_2_1_setMouseToolConfig_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.tool x))] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with mouseToolConfig := x } [tcpU21Obj prevLp] := tcp_u21_refSet _ _ _ _ lp prevLp _ _ rfl rfl rfl (testComposeLifePreferences_setMouseToolConfig_equiv 0 13 _ x _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setDisabledAGSL_equiv (lp prevLp : LoadedPrefsModel) (b : Bool) : ∃ e, Jvm.runJvmRes tcpHooks1 10 TestComposeLifePreferences_update_2_1_setDisabledAGSL_prog (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with disableAGSL := b } [tcpU21Obj prevLp] := tcp_u21_boolSet _ _ lp prevLp b _ rfl rfl (testComposeLifePreferences_setDisableAGSL_equiv 0 8 _ b _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setDisableOpenGL_equiv (lp prevLp : LoadedPrefsModel) (b : Bool) : ∃ e, Jvm.runJvmRes tcpHooks1 10 TestComposeLifePreferences_update_2_1_setDisableOpenGL_prog (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with disableOpenGL := b } [tcpU21Obj prevLp] := tcp_u21_boolSet _ _ lp prevLp b _ rfl rfl (testComposeLifePreferences_setDisableOpenGL_equiv 0 9 _ b _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setDoNotKeepProcess_equiv (lp prevLp : LoadedPrefsModel) (b : Bool) : ∃ e, Jvm.runJvmRes tcpHooks1 10 TestComposeLifePreferences_update_2_1_setDoNotKeepProcess_prog (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with doNotKeepProcess := b } [tcpU21Obj prevLp] := tcp_u21_boolSet _ _ lp prevLp b _ rfl rfl (testComposeLifePreferences_setDoNotKeepProcess_equiv 0 10 _ b _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setCompletedClipboardWatchingOnboarding_equiv (lp prevLp : LoadedPrefsModel) (b : Bool) : ∃ e, Jvm.runJvmRes tcpHooks1 10 TestComposeLifePreferences_update_2_1_setCompletedClipboardWatchingOnboarding_prog (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with completedClipboardWatchingOnboarding := b } [tcpU21Obj prevLp] := tcp_u21_boolSet _ _ lp prevLp b _ rfl rfl (testComposeLifePreferences_setCompletedClipboardWatchingOnboarding_equiv 0 14 _ b _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setEnableClipboardWatching_equiv (lp prevLp : LoadedPrefsModel) (b : Bool) : ∃ e, Jvm.runJvmRes tcpHooks1 10 TestComposeLifePreferences_update_2_1_setEnableClipboardWatching_prog (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with enableClipboardWatching := b } [tcpU21Obj prevLp] := tcp_u21_boolSet _ _ lp prevLp b _ rfl rfl (testComposeLifePreferences_setEnableClipboardWatching_equiv 0 15 _ b _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setSynchronizePatternCollectionsOnMeteredNetwork_equiv (lp prevLp : LoadedPrefsModel) (b : Bool) : ∃ e, Jvm.runJvmRes tcpHooks1 10 TestComposeLifePreferences_update_2_1_setSynchronizePatternCollectionsOnMeteredNetwork_prog (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with synchronizePatternCollectionsOnMeteredNetwork := b } [tcpU21Obj prevLp] := tcp_u21_boolSet _ _ lp prevLp b _ rfl rfl (testComposeLifePreferences_setSynchronizePatternCollectionsOnMeteredNetwork_equiv 0 16 _ b _ ⟨_, rfl, rfl, rfl⟩)
theorem testComposeLifePreferences_update_2_1_setEnableWindowShapeClipping_equiv (lp prevLp : LoadedPrefsModel) (b : Bool) : ∃ e, Jvm.runJvmRes tcpHooks1 10 TestComposeLifePreferences_update_2_1_setEnableWindowShapeClipping_prog (initPrefJvmState [(0, .heapRef 24), (1, .bool b)] (tcpMkHeap lp [tcpU21Obj prevLp])) = some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with enableWindowShapeClipping := b } [tcpU21Obj prevLp] := tcp_u21_boolSet _ _ lp prevLp b _ rfl rfl (testComposeLifePreferences_setEnableWindowShapeClipping_equiv 0 23 _ b _ ⟨_, rfl, rfl, rfl⟩)

theorem testComposeLifePreferences_update_2_1_updateQuickAccessSetting_equiv (lp prevLp : LoadedPrefsModel) (inc : Bool) (qa : QuickAccessSettingModel) :
    let xs := lp.quickAccessSettings; let xs' := if inc then (if xs.contains qa then xs else xs ++ [qa]) else xs.filter (· != qa)
    ∃ e, Jvm.runJvmRes tcpHooks1 30 TestComposeLifePreferences_update_2_1_updateQuickAccessSetting_prog (initPrefJvmState [(0, .heapRef 24), (1, .i32 (if inc then 1 else 0)), (2, .ext (.qa qa))] (tcpMkHeap lp [tcpU21Obj prevLp])) =
      some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with quickAccessSettings := xs' } [tcpU21Obj prevLp] := by
  cases inc <;> (dsimp only; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 6; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getQuickAccessSettings_equiv 0 1 _ _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepSet rfl rfl (testComposeLifePreferences_setQuickAccessSettings_equiv 0 1 _ _ _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step }; rfl)
private theorem tcpFast_stepU21QA {fuel pc : Nat} {prog restI : List Jvm.JvmInstr} {qaVal incVal selfVal : PVal} {stk : List PVal} {locs : Nat → PVal} {jh jh' : Jvm.JvmHeap PrefExt} {e : PState}
    (h : Jvm.runJvmRes tcpHooks1 30 TestComposeLifePreferences_update_2_1_updateQuickAccessSetting_prog (initPrefJvmState [(0, selfVal), (1, incVal), (2, qaVal)] jh) = some (.unit, e)) (hH : e.jvmHeap = jh') :
    Jvm.runJvmResFast tcpHooks2 (fuel + 1) prog pc (.invokespecial tcpClsUpdate21 "updateQuickAccessSetting" "(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V" :: restI) ⟨pc, qaVal :: incVal :: selfVal :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast tcpHooks2 fuel prog (pc + 1) restI ⟨pc + 1, stk, locs, jh', ()⟩ := by
  have hNe : (tcpClsUpdate21 == tcpClsPrefs) = false := rfl
  refine Jvm.runJvmResFast_step_of_stepInstr tcpHooks2 rfl (by simp) ?_ rfl
  rw [tcpStepInstr_IS_u21]; dsimp only [tcpHooks2]; simp only [hNe, beq_self_eq_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte, h, hH]
theorem testComposeLifePreferences_update_2_1_addQuickAccessSetting_equiv (lp prevLp : LoadedPrefsModel) (qa : QuickAccessSettingModel) :
    let xs := lp.quickAccessSettings; let xs' := if xs.contains qa then xs else xs ++ [qa]
    ∃ e, Jvm.runJvmRes tcpHooks2 20 TestComposeLifePreferences_update_2_1_addQuickAccessSetting_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.qa qa))] (tcpMkHeap lp [tcpU21Obj prevLp])) =
      some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with quickAccessSettings := xs' } [tcpU21Obj prevLp] := by
  obtain ⟨uSt, hU, hUH⟩ := testComposeLifePreferences_update_2_1_updateQuickAccessSetting_equiv lp prevLp true qa; simp only [↓reduceIte] at hU hUH; dsimp only; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 6; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpFast_stepU21QA hU hUH]; jvm_auto_step
  · rfl
theorem testComposeLifePreferences_update_2_1_removeQuickAccessSetting_equiv (lp prevLp : LoadedPrefsModel) (qa : QuickAccessSettingModel) :
    let xs' := lp.quickAccessSettings.filter (· != qa)
    ∃ e, Jvm.runJvmRes tcpHooks2 20 TestComposeLifePreferences_update_2_1_removeQuickAccessSetting_prog (initPrefJvmState [(0, .heapRef 24), (1, .ext (.qa qa))] (tcpMkHeap lp [tcpU21Obj prevLp])) =
      some (.unit, e) ∧ e.jvmHeap = tcpMkHeap { lp with quickAccessSettings := xs' } [tcpU21Obj prevLp] := by
  obtain ⟨uSt, hU, hUH⟩ := testComposeLifePreferences_update_2_1_updateQuickAccessSetting_equiv lp prevLp false qa; simp only [Bool.false_eq_true, ↓reduceIte] at hU hUH; dsimp only; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 6; simp only [setLocal, Nat.reduceEqDiff, ↓reduceIte]; rw [tcpFast_stepU21QA hU hUH]; jvm_auto_step
  · rfl
private theorem tcpCas_stepSet3 {fuel pc : Nat} {prog : List Jvm.JvmInstr} {m1 d1 m2 m3 : String} {p1 p2 p3 : List Jvm.JvmInstr} {v1 : PVal} {nsid nvid : String} {newSv : PVal} {prevLp : LoadedPrefsModel} {locs : Nat → PVal} {jh jh1 jh2 jh3 : Jvm.JvmHeap PrefExt}
    (h0 : locs 0 = .heapRef 24) (h2 : locs 2 = newSv) (hU1 : jh1.get? 24 = some (tcpU21Obj prevLp)) (hU2 : jh2.get? 24 = some (tcpU21Obj prevLp))
    (hGetSid : Jvm.stepInstr tcpHooks1 (.invokevirtual tcpClsSV "getSessionId" "()Lkotlin/uuid/Uuid;") ⟨pc + 4, newSv :: .heapRef 0 :: [], locs, jh1, ()⟩ = .inl (some ⟨pc + 5, .ext (.uuid nsid) :: .heapRef 0 :: [], locs, jh1, ()⟩))
    (hGetVid : Jvm.stepInstr tcpHooks1 (.invokevirtual tcpClsSV "getValueId" "()Lkotlin/uuid/Uuid;") ⟨pc + 9, newSv :: .heapRef 0 :: [], locs, jh2, ()⟩ = .inl (some ⟨pc + 10, .ext (.uuid nvid) :: .heapRef 0 :: [], locs, jh2, ()⟩))
    (hNG1 : (m1.toByteArray.data[0]! == 103) = false) (hR1 : tcpResolveSetter? m1 d1 = some p1) (hS1 : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 p1 (initPrefJvmState [(0, .heapRef 0), (1, v1)] jh) = some (.unit, e) ∧ e.jvmHeap = jh1)
    (hNG2 : (m2.toByteArray.data[0]! == 103) = false) (hR2 : tcpResolveSetter? m2 "(Lkotlin/uuid/Uuid;)V" = some p2) (hS2 : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 p2 (initPrefJvmState [(0, .heapRef 0), (1, .ext (.uuid nsid))] jh1) = some (.unit, e) ∧ e.jvmHeap = jh2)
    (hNG3 : (m3.toByteArray.data[0]! == 103) = false) (hR3 : tcpResolveSetter? m3 "(Lkotlin/uuid/Uuid;)V" = some p3) (hS3 : ∃ e, Jvm.runJvmRes tcpLeafHooks 25 p3 (initPrefJvmState [(0, .heapRef 0), (1, .ext (.uuid nvid))] jh2) = some (.unit, e) ∧ e.jvmHeap = jh3) :
    Jvm.runJvmResFast tcpHooks1 (fuel + 12) prog pc [ .invokevirtual tcpClsPrefs m1 d1, .aload 0, .getfield tcpClsUpdate21 "this$0" "Lcom/alexvanyo/composelife/preferences/TestComposeLifePreferences;", .aload 2, .invokevirtual tcpClsSV "getSessionId" "()Lkotlin/uuid/Uuid;", .invokevirtual tcpClsPrefs m2 "(Lkotlin/uuid/Uuid;)V",
      .aload 0, .getfield tcpClsUpdate21 "this$0" "Lcom/alexvanyo/composelife/preferences/TestComposeLifePreferences;", .aload 2, .invokevirtual tcpClsSV "getValueId" "()Lkotlin/uuid/Uuid;", .invokevirtual tcpClsPrefs m3 "(Lkotlin/uuid/Uuid;)V", .vreturn ]
      ⟨pc, v1 :: .heapRef 0 :: [], locs, jh, ()⟩ = some (.unit, ⟨pc + 11, [], locs, jh3, ()⟩) := by
  rw [tcpFast_stepSet hNG1 hR1 hS1, Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (by rfl : Jvm.stepInstr tcpHooks1 (.aload 0) ⟨pc + 1, [], locs, jh1, ()⟩ = .inl (some ⟨pc + 2, [locs 0], locs, jh1, ()⟩)) rfl, h0,
    Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepGetField hU1 rfl) rfl, Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (by rfl : Jvm.stepInstr tcpHooks1 (.aload 2) ⟨pc + 3, [.heapRef 0], locs, jh1, ()⟩ = .inl (some ⟨pc + 4, [locs 2, .heapRef 0], locs, jh1, ()⟩)) rfl, h2,
    Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) hGetSid rfl, tcpFast_stepSet hNG2 hR2 hS2,
    Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (by rfl : Jvm.stepInstr tcpHooks1 (.aload 0) ⟨pc + 6, [], locs, jh2, ()⟩ = .inl (some ⟨pc + 7, [locs 0], locs, jh2, ()⟩)) rfl, h0,
    Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepGetField hU2 rfl) rfl, Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (by rfl : Jvm.stepInstr tcpHooks1 (.aload 2) ⟨pc + 8, [.heapRef 0], locs, jh2, ()⟩ = .inl (some ⟨pc + 9, [locs 2, .heapRef 0], locs, jh2, ()⟩)) rfl, h2,
    Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) hGetVid rfl, tcpFast_stepSet hNG3 hR3 hS3]; rfl
theorem testComposeLifePreferences_update_2_1_setRoundRectangleConfig_equiv (lp prevLp : LoadedPrefsModel) (expected : Option (PrefSessionValue RoundRectangleModel)) (newVal : PrefSessionValue RoundRectangleModel) :
    let expVal : PVal := match expected with | none => .null | some sv => .ext (.svRR sv)
    let matched : Bool := match expected with | none => true | some sv => svRRJavaEq sv lp.roundRectangleSessionValue
    ∃ e, Jvm.runJvmRes tcpHooks1 50 TestComposeLifePreferences_update_2_1_setRoundRectangleConfig_prog (initPrefJvmState [(0, .heapRef 24), (1, expVal), (2, .ext (.svRR newVal))] (tcpMkHeap lp [tcpU21Obj prevLp])) =
      some (.unit, e) ∧ e.jvmHeap = tcpMkHeap (if matched then { lp with roundRectangleSessionValue := newVal } else lp) (match expected with | none => [tcpU21Obj prevLp] | some _ => [tcpU21Obj prevLp, .instance tcpClsSV []]) := by
  cases newVal with | mk nsid nvid nv => cases expected with
  | none =>
    dsimp only; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; exact tcpCas_stepSet3 rfl rfl rfl rfl rfl rfl rfl rfl (testComposeLifePreferences_setRoundRectangleConfig_equiv 0 4 _ nv _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setRoundRectangleSessionId_equiv 0 5 _ nsid _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setRoundRectangleValueId_equiv 0 6 _ nvid _ ⟨_, rfl, rfl, rfl⟩) }; rfl
  | some exp =>
    cases lp with | mk qa alg st rr dk b1 b2 b3 t1 t2 t3 b4 b5 b6 sp b7 pp => cases rr with | mk rrSid rrVid rrVal =>
    dsimp only; cases hEq : svRRJavaEq exp ⟨rrSid, rrVid, rrVal⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getRoundRectangleSessionId_equiv 0 5 rrSid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getRoundRectangleValueId_equiv 0 6 rrVid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getRoundRectangleConfig_equiv 0 4 rrVal _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 1; dsimp only; rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepAreEq (.svRR exp) (.svRR _) (svRRJavaEq_refl _) (svRRJavaEq_refl _) hEq) rfl]; jvm_auto_step }; rfl
    · simp only [↓reduceIte]; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getRoundRectangleSessionId_equiv 0 5 rrSid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getRoundRectangleValueId_equiv 0 6 rrVid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getRoundRectangleConfig_equiv 0 4 rrVal _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 1; dsimp only; rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepAreEq (.svRR exp) (.svRR _) (svRRJavaEq_refl _) (svRRJavaEq_refl _) hEq) rfl]; jvm_auto_step 6; exact tcpCas_stepSet3 rfl rfl rfl rfl rfl rfl rfl rfl (testComposeLifePreferences_setRoundRectangleConfig_equiv 0 4 _ nv _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setRoundRectangleSessionId_equiv 0 5 _ nsid _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setRoundRectangleValueId_equiv 0 6 _ nvid _ ⟨_, rfl, rfl, rfl⟩) }; rfl
theorem testComposeLifePreferences_update_2_1_setPatternCollectionsSynchronizationPeriod_equiv (lp prevLp : LoadedPrefsModel) (expected : Option (PrefSessionValue String)) (newVal : PrefSessionValue String) :
    let expVal : PVal := match expected with | none => .null | some sv => .ext (.svPeriod sv)
    let matched : Bool := match expected with | none => true | some sv => sv == lp.syncPeriodSessionValue
    ∃ e, Jvm.runJvmRes tcpHooks1 50 TestComposeLifePreferences_update_2_1_setPatternCollectionsSynchronizationPeriod_prog (initPrefJvmState [(0, .heapRef 24), (1, expVal), (2, .ext (.svPeriod newVal))] (tcpMkHeap lp [tcpU21Obj prevLp])) =
      some (.unit, e) ∧ e.jvmHeap = tcpMkHeap (if matched then { lp with syncPeriodSessionValue := newVal } else lp) (match expected with | none => [tcpU21Obj prevLp] | some _ => [tcpU21Obj prevLp, .instance tcpClsSV []]) := by
  cases newVal with | mk nsid nvid nv => cases expected with
  | none =>
    dsimp only; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; exact tcpCas_stepSet3 rfl rfl rfl rfl rfl rfl rfl rfl (testComposeLifePreferences_setPatternCollectionsSynchronizationPeriod_equiv 0 17 _ nv _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setPatternCollectionsSynchronizationPeriodSessionId_equiv 0 18 _ nsid _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setPatternCollectionsSynchronizationPeriodValueId_equiv 0 19 _ nvid _ ⟨_, rfl, rfl, rfl⟩) }; rfl
  | some exp =>
    cases lp with | mk qa alg st rr dk b1 b2 b3 t1 t2 t3 b4 b5 b6 sp b7 pp => cases sp with | mk spSid spVid spVal =>
    dsimp only; cases hEq : (exp == ⟨spSid, spVid, spVal⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte]; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionId_equiv 0 18 spSid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodValueId_equiv 0 19 spVid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriod_equiv 0 17 spVal _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 1; dsimp only; rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepAreEq (.svPeriod exp) (.svPeriod _) (by simp [prefBeqExt]) (by simp [prefBeqExt]) hEq) rfl]; jvm_auto_step }; rfl
    · simp only [↓reduceIte]; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionId_equiv 0 18 spSid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriodValueId_equiv 0 19 spVid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getPatternCollectionsSynchronizationPeriod_equiv 0 17 spVal _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 1; dsimp only; rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepAreEq (.svPeriod exp) (.svPeriod _) (by simp [prefBeqExt]) (by simp [prefBeqExt]) hEq) rfl]; jvm_auto_step 6; exact tcpCas_stepSet3 rfl rfl rfl rfl rfl rfl rfl rfl (testComposeLifePreferences_setPatternCollectionsSynchronizationPeriod_equiv 0 17 _ nv _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setPatternCollectionsSynchronizationPeriodSessionId_equiv 0 18 _ nsid _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setPatternCollectionsSynchronizationPeriodValueId_equiv 0 19 _ nvid _ ⟨_, rfl, rfl, rfl⟩) }; rfl
theorem testComposeLifePreferences_update_2_1_setCellStatePruningPeriod_equiv (lp prevLp : LoadedPrefsModel) (expected : Option (PrefSessionValue String)) (newVal : PrefSessionValue String) :
    let expVal : PVal := match expected with | none => .null | some sv => .ext (.svPeriod sv)
    let matched : Bool := match expected with | none => true | some sv => sv == lp.pruningPeriodSessionValue
    ∃ e, Jvm.runJvmRes tcpHooks1 50 TestComposeLifePreferences_update_2_1_setCellStatePruningPeriod_prog (initPrefJvmState [(0, .heapRef 24), (1, expVal), (2, .ext (.svPeriod newVal))] (tcpMkHeap lp [tcpU21Obj prevLp])) =
      some (.unit, e) ∧ e.jvmHeap = tcpMkHeap (if matched then { lp with pruningPeriodSessionValue := newVal } else lp) (match expected with | none => [tcpU21Obj prevLp] | some _ => [tcpU21Obj prevLp, .instance tcpClsSV []]) := by
  cases newVal with | mk nsid nvid nv => cases expected with
  | none =>
    dsimp only; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; exact tcpCas_stepSet3 rfl rfl rfl rfl rfl rfl rfl rfl (testComposeLifePreferences_setCellStatePruningPeriod_equiv 0 20 _ nv _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setCellStatePruningPeriodSessionId_equiv 0 21 _ nsid _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setCellStatePruningPeriodValueId_equiv 0 22 _ nvid _ ⟨_, rfl, rfl, rfl⟩) }; rfl
  | some exp =>
    cases lp with | mk qa alg st rr dk b1 b2 b3 t1 t2 t3 b4 b5 b6 sp b7 pp => cases pp with | mk ppSid ppVid ppVal =>
    dsimp only; cases hEq : (exp == ⟨ppSid, ppVid, ppVal⟩)
    · simp only [Bool.false_eq_true, ↓reduceIte]; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCellStatePruningPeriodSessionId_equiv 0 21 ppSid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCellStatePruningPeriodValueId_equiv 0 22 ppVid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCellStatePruningPeriod_equiv 0 20 ppVal _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 1; dsimp only; rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepAreEq (.svPeriod exp) (.svPeriod _) (by simp [prefBeqExt]) (by simp [prefBeqExt]) hEq) rfl]; jvm_auto_step }; rfl
    · simp only [↓reduceIte]; jvm_to_fast; { dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step 10; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCellStatePruningPeriodSessionId_equiv 0 21 ppSid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCellStatePruningPeriodValueId_equiv 0 22 ppVid _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 2; rw [tcpFast_stepGet rfl rfl (testComposeLifePreferences_getCellStatePruningPeriod_equiv 0 20 ppVal _ ⟨_, rfl, rfl, rfl⟩)]; jvm_auto_step 1; dsimp only; rw [Jvm.runJvmResFast_step_of_stepInstr tcpHooks1 rfl (by simp) (tcpStepAreEq (.svPeriod exp) (.svPeriod _) (by simp [prefBeqExt]) (by simp [prefBeqExt]) hEq) rfl]; jvm_auto_step 6; exact tcpCas_stepSet3 rfl rfl rfl rfl rfl rfl rfl rfl (testComposeLifePreferences_setCellStatePruningPeriod_equiv 0 20 _ nv _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setCellStatePruningPeriodSessionId_equiv 0 21 _ nsid _ ⟨_, rfl, rfl, rfl⟩) rfl rfl (testComposeLifePreferences_setCellStatePruningPeriodValueId_equiv 0 22 _ nvid _ ⟨_, rfl, rfl, rfl⟩) }; rfl

end Preferences.KotlinJvmVerification
