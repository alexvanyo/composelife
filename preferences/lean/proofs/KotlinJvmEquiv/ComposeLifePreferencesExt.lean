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
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import models.PreferencesModel

namespace Preferences.KotlinJvmVerification

open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode
open Preferences.Model
open Jvm

set_option maxRecDepth 8000

/-! ### Class Name Constants and Models for `CurrentShapeType.Companion` & `ComposeLifePreferencesKt` -/

private abbrev clpeClsCurrentShapeType : String :=
  "com/alexvanyo/composelife/preferences/CurrentShapeType"

private abbrev clpeClsCurrentShapeTypeCompanion : String :=
  "com/alexvanyo/composelife/preferences/CurrentShapeType$Companion"

private abbrev clpeClsCurrentShapeTypeRoundRect : String :=
  "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle"

private abbrev clpeClsObjectSerializer : String :=
  "kotlinx/serialization/internal/ObjectSerializer"

private abbrev clpeClsSealedClassSerializer : String :=
  "kotlinx/serialization/SealedClassSerializer"

private abbrev clpeClsKSerializer : String :=
  "kotlinx/serialization/KSerializer"

private abbrev clpeClsKClass : String :=
  "kotlin/reflect/KClass"

private abbrev clpeClsPrefs : String :=
  "com/alexvanyo/composelife/preferences/ComposeLifePreferences"

private abbrev clpeClsTransform : String :=
  "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform"

private abbrev clpeClsLoadedPrefs : String :=
  "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences"

private abbrev clpeClsResourceState : String :=
  "com/alexvanyo/composelife/resourcestate/ResourceState"

private abbrev clpeClsResourceStateLoading : String :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"

private abbrev clpeClsResourceStateSuccess : String :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Success"

private abbrev clpeClsResourceStateFailure : String :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"

/-- Pure model of `ResourceState<LoadedComposeLifePreferences>` for `ComposeLifePreferencesKt` state getters. -/
inductive ClpeResourceState where
  | loading
  | success (lp : LoadedPrefsModel)
  | failure (throwable : PVal)
  deriving Inhabited

/-- Runtime environment configuring singleton addresses, loaded state, and `update` suspension behavior
for `ComposeLifePreferencesKt` and `CurrentShapeType$Companion`. -/
structure ClpeEnv where
  loadingAddr : Nat := 0
  unitAddr : Nat := 1
  suspAddr : Nat := 2
  loadedStateVal : PVal := .heapRef 0
  transformAddr : Nat := 3
  suspendUpdate : Bool := false
  deriving Inhabited

/-- Heap predicate matching a JVM `ResourceState<LoadedComposeLifePreferences>` value against `ClpeResourceState`. -/
def clpeResourceStateMatches (jh : JvmHeap PrefExt) (loadingAddr : Nat)
    (rs : ClpeResourceState) (v : PVal) : Prop :=
  match rs with
  | .loading => v = .heapRef loadingAddr
  | .success lp =>
    ∃ addr, v = .heapRef addr ∧
      jh.get? addr = some (.instance clpeClsResourceStateSuccess [("value", .ext (.loadedPrefs lp))])
  | .failure t =>
    ∃ addr, v = .heapRef addr ∧
      jh.get? addr = some (.instance clpeClsResourceStateFailure [("throwable", t)])

/-- Heap predicate matching a mapped JVM `ResourceState<R>` value after `ResourceState.map f`. -/
def clpeMappedResourceStateMatches (jh : JvmHeap PrefExt) (loadingAddr : Nat)
    (rs : ClpeResourceState) (f : LoadedPrefsModel → PVal) (v : PVal) : Prop :=
  match rs with
  | .loading => v = .heapRef loadingAddr
  | .success lp =>
    ∃ addr, v = .heapRef addr ∧
      jh.get? addr = some (.instance clpeClsResourceStateSuccess [("value", f lp)])
  | .failure t =>
    ∃ addr, v = .heapRef addr ∧
      jh.get? addr = some (.instance clpeClsResourceStateFailure [("throwable", t)])

/-- Recorded transform operation on a `ComposeLifePreferencesTransform` heap instance. -/
def clpeTransformRecord (op : String) (args : List PVal) : HeapObj PrefExt :=
  match args with
  | [a1] => .instance clpeClsTransform [("op", .str op), ("arg1", a1)]
  | [a1, a2] => .instance clpeClsTransform [("op", .str op), ("arg1", a1), ("arg2", a2)]
  | _ => .instance clpeClsTransform [("op", .str op)]

/-! ### Subtype Relation, Lambda Resolver, and JVM Hooks -/

private def clpeIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/SealedClassSerializer",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading",
      "com/alexvanyo/composelife/resourcestate/ResourceState" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success",
      "com/alexvanyo/composelife/resourcestate/ResourceState" => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure",
      "com/alexvanyo/composelife/resourcestate/ResourceState" => true
  | _, _ => prefIsSubtypeOf subCls supCls

/-- Base hooks for `CurrentShapeType$Companion`, `ComposeLifePreferencesKt` state getters, and
`ComposeLifePreferencesKt` update lambda bodies. -/
def clpeBaseHooks (env : ClpeEnv := {}) : JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    isSubtypeOf := clpeIsSubtypeOf
    checkCast := fun cls v =>
      match cls, v with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", .ext (.loadedPrefs _) => some v
      | _, _ => prefBaseHooks.checkCast cls v
    resolveStatic := fun st cls field desc =>
      match cls, field with
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", "INSTANCE" =>
        some (.heapRef env.loadingAddr)
      | "kotlin/Unit", "INSTANCE" =>
        some (.heapRef env.unitAddr)
      | _, _ => prefBaseHooks.resolveStatic st cls field desc
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/CurrentShapeType$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef addr :: rest =>
          match runJvmRes prefBaseHooks 10 CurrentShapeType_Companion_init_prog
              (initPrefJvmState [(0, .heapRef addr)] st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "kotlinx/serialization/internal/ObjectSerializer" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
            annVal :: objInst :: .str serialName :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _) =>
            let h' := st.jvmHeap.set addr
              (.instance clpeClsObjectSerializer
                [("serialName", .str serialName), ("objectInstance", objInst), ("classAnnotations", annVal)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "kotlinx/serialization/SealedClassSerializer" =>
        match method, desc, st.stack with
        | "<init>",
            "(Ljava/lang/String;Lkotlin/reflect/KClass;[Lkotlin/reflect/KClass;[Lkotlinx/serialization/KSerializer;[Ljava/lang/annotation/Annotation;)V",
            annVal :: subSers :: subClasses :: baseClass :: .str serialName :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "kotlinx/serialization/SealedClassSerializer" _) =>
            let h' := st.jvmHeap.set addr
              (.instance clpeClsSealedClassSerializer
                [ ("serialName", .str serialName)
                , ("baseClass", baseClass)
                , ("subclasses", subClasses)
                , ("subclassSerializers", subSers)
                , ("classAnnotations", annVal) ])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/Object;)V", val :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Success" _) =>
            let h' := st.jvmHeap.set addr (.instance clpeClsResourceStateSuccess [("value", val)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/Throwable;)V", thr :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" _) =>
            let h' := st.jvmHeap.set addr (.instance clpeClsResourceStateFailure [("throwable", thr)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      | _ => prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "kotlin/jvm/internal/Reflection" =>
        match method, desc, st.stack with
        | "getOrCreateKotlinClass", "(Ljava/lang/Class;)Lkotlin/reflect/KClass;", .classRef targetCls :: rest =>
          let (addr, h') := st.jvmHeap.alloc (.instance clpeClsKClass [("className", .str targetCls)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, desc, st.stack with
        | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", .heapRef bAddr :: .heapRef aAddr :: rest =>
          match st.jvmHeap.get? aAddr, st.jvmHeap.get? bAddr with
          | some (.instance clsA _), some (.instance clsB _) =>
            if clsB == clpeClsResourceStateLoading then
              .inl (some { st with pc := st.pc + 1, stack := .bool (clsA == clpeClsResourceStateLoading) :: rest })
            else .inr none
          | _, _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt" =>
        match method, desc, st.stack with
        | "getCurrentShape",
            "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;)Lcom/alexvanyo/composelife/preferences/CurrentShape;",
            v :: rest =>
          match runJvmRes prefBaseHooks 25 LoadedComposeLifePreferencesKt_getCurrentShape_prog
              (initPrefJvmState [(0, v)] {}) with
          | some (retVal, _) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest })
          | none => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
      | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
        match method, desc, st.stack with
        | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .heapRef env.suspAddr :: rest })
        | _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
      | _ => prefBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
        match method, desc, st.stack with
        | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Success" fields) =>
            match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
        match method, desc, st.stack with
        | "getThrowable", "()Ljava/lang/Throwable;", .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" fields) =>
            match (fields.find? (fun (f, _) => f == "throwable")).map Prod.snd with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
        match method, desc, st.stack with
        | "getQuickAccessSettings", "()Ljava/util/Set;", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.qaModelSet lp.quickAccessSettings) :: rest })
        | "getAlgorithmChoice", "()Lcom/alexvanyo/composelife/preferences/AlgorithmType;",
            .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.alg lp.algorithmChoice) :: rest })
        | "getDarkThemeConfig", "()Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;",
            .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.dark lp.darkThemeConfig) :: rest })
        | "getDisableAGSL", "()Z", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool lp.disableAGSL :: rest })
        | "getDisableOpenGL", "()Z", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool lp.disableOpenGL :: rest })
        | "getDoNotKeepProcess", "()Z", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool lp.doNotKeepProcess :: rest })
        | "getTouchToolConfig", "()Lcom/alexvanyo/composelife/preferences/ToolConfig;",
            .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.tool lp.touchToolConfig) :: rest })
        | "getStylusToolConfig", "()Lcom/alexvanyo/composelife/preferences/ToolConfig;",
            .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.tool lp.stylusToolConfig) :: rest })
        | "getMouseToolConfig", "()Lcom/alexvanyo/composelife/preferences/ToolConfig;",
            .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.tool lp.mouseToolConfig) :: rest })
        | "getCompletedClipboardWatchingOnboarding", "()Z", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool lp.completedClipboardWatchingOnboarding :: rest })
        | "getEnableClipboardWatching", "()Z", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool lp.enableClipboardWatching :: rest })
        | "getSynchronizePatternCollectionsOnMeteredNetwork", "()Z", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool lp.synchronizePatternCollectionsOnMeteredNetwork :: rest })
        | "getPatternCollectionsSynchronizationPeriodSessionValue",
            "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.svPeriod lp.syncPeriodSessionValue) :: rest })
        | "getEnableWindowShapeClipping", "()Z", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .bool lp.enableWindowShapeClipping :: rest })
        | "getCellStatePruningPeriodSessionValue",
            "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.loadedPrefs lp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.svPeriod lp.pruningPeriodSessionValue) :: rest })
        | _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
      | _ => prefBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferences" =>
        match method, desc, st.stack with
        | "getLoadedPreferencesState", "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
            .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := env.loadedStateVal :: rest })
        | _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" =>
        match method, desc, st.stack with
        | "setAlgorithmChoice", "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;)V",
            (.ext (.alg a)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setAlgorithmChoice" [.ext (.alg a)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "setCurrentShapeType", "(Lcom/alexvanyo/composelife/preferences/CurrentShapeType;)V",
            (.ext (.shapeType c)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setCurrentShapeType" [.ext (.shapeType c)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "setDarkThemeConfig", "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;)V",
            (.ext (.dark d)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setDarkThemeConfig" [.ext (.dark d)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "setRoundRectangleConfig",
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
            (.ext (.svRR nv)) :: expVal :: .heapRef txAddr :: rest =>
          match expVal with
          | .null | .ext (.svRR _) =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setRoundRectangleConfig" [expVal, .ext (.svRR nv)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | _ => .inr none
        | "addQuickAccessSetting", "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V",
            (.ext (.qa q)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "addQuickAccessSetting" [.ext (.qa q)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "removeQuickAccessSetting", "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V",
            (.ext (.qa q)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "removeQuickAccessSetting" [.ext (.qa q)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "setDisabledAGSL", "(Z)V", v :: .heapRef txAddr :: rest =>
          match v.asI32? with
          | some x =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setDisabledAGSL" [.bool (x != 0)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | none => .inr none
        | "setDisableOpenGL", "(Z)V", v :: .heapRef txAddr :: rest =>
          match v.asI32? with
          | some x =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setDisableOpenGL" [.bool (x != 0)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | none => .inr none
        | "setDoNotKeepProcess", "(Z)V", v :: .heapRef txAddr :: rest =>
          match v.asI32? with
          | some x =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setDoNotKeepProcess" [.bool (x != 0)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | none => .inr none
        | "setTouchToolConfig", "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V",
            (.ext (.tool t)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setTouchToolConfig" [.ext (.tool t)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "setStylusToolConfig", "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V",
            (.ext (.tool t)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setStylusToolConfig" [.ext (.tool t)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "setMouseToolConfig", "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)V",
            (.ext (.tool t)) :: .heapRef txAddr :: rest =>
          match st.jvmHeap.get? txAddr with
          | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
            let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setMouseToolConfig" [.ext (.tool t)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "setCompletedClipboardWatchingOnboarding", "(Z)V", v :: .heapRef txAddr :: rest =>
          match v.asI32? with
          | some x =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr
                (clpeTransformRecord "setCompletedClipboardWatchingOnboarding" [.bool (x != 0)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | none => .inr none
        | "setEnableClipboardWatching", "(Z)V", v :: .heapRef txAddr :: rest =>
          match v.asI32? with
          | some x =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setEnableClipboardWatching" [.bool (x != 0)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | none => .inr none
        | "setSynchronizePatternCollectionsOnMeteredNetwork", "(Z)V", v :: .heapRef txAddr :: rest =>
          match v.asI32? with
          | some x =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr
                (clpeTransformRecord "setSynchronizePatternCollectionsOnMeteredNetwork" [.bool (x != 0)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | none => .inr none
        | "setPatternCollectionsSynchronizationPeriod",
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
            (.ext (.svPeriod nv)) :: expVal :: .heapRef txAddr :: rest =>
          match expVal with
          | .null | .ext (.svPeriod _) =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr
                (clpeTransformRecord "setPatternCollectionsSynchronizationPeriod" [expVal, .ext (.svPeriod nv)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | _ => .inr none
        | "setEnableWindowShapeClipping", "(Z)V", v :: .heapRef txAddr :: rest =>
          match v.asI32? with
          | some x =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr (clpeTransformRecord "setEnableWindowShapeClipping" [.bool (x != 0)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | none => .inr none
        | "setCellStatePruningPeriod",
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
            (.ext (.svPeriod nv)) :: expVal :: .heapRef txAddr :: rest =>
          match expVal with
          | .null | .ext (.svPeriod _) =>
            match st.jvmHeap.get? txAddr with
            | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
              let h' := st.jvmHeap.set txAddr
                (clpeTransformRecord "setCellStatePruningPeriod" [expVal, .ext (.svPeriod nv)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          | _ => .inr none
        | _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
      | _ => prefBaseHooks.stepInvokeInterface st cls method desc }

/-- Full hooks for a `ComposeLifePreferencesKt` suspend setter, extending `clpeBaseHooks` with
`LambdaMetafactory` closure creation and `ComposeLifePreferences.update` dispatch into the exact
lifted `ComposeLifePreferencesKt_*_lambda_0_prog` body for `expectedBsmArg`. -/
def clpeSetterHooks (env : ClpeEnv := {}) (expectedBsmArg expectedIndyDesc : String)
    (arity : Nat) (lamProg : List JvmInstr) : JvmHooks PrefExt Unit :=
  let base := clpeBaseHooks env
  { base with
    stepInvokeDynamic := fun st bsmKind bsmArg desc =>
      if bsmKind == "LambdaMetafactory" then
        if desc == expectedIndyDesc then
          match arity, st.stack with
          | 1, cap0 :: rest =>
            let (fnAddr, h') := st.jvmHeap.alloc
              (.instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", cap0)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef fnAddr :: rest, jvmHeap := h' })
          | 2, cap1 :: cap0 :: rest =>
            let (fnAddr, h') := st.jvmHeap.alloc
              (.instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", cap0), ("cap1", cap1)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef fnAddr :: rest, jvmHeap := h' })
          | _, _ => .inr none
        else .inr none
      else .inr none
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferences" =>
        match method, desc, st.stack with
        | "update", "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: .heapRef fnAddr :: .heapRef _prefsAddr :: rest =>
          if env.suspendUpdate then
            .inl (some { st with pc := st.pc + 1, stack := .heapRef env.suspAddr :: rest })
          else
            match st.jvmHeap.get? fnAddr with
            | some (.instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", cap0)]) =>
              if bsmArg == expectedBsmArg then
                match runJvmRes base 15 lamProg
                    (initPrefJvmState [(0, cap0), (1, .heapRef env.transformAddr)] st.jvmHeap) with
                | some (retVal, endSt) =>
                  .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
                | none => .inr none
              else .inr none
            | some (.instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", cap0), ("cap1", cap1)]) =>
              if bsmArg == expectedBsmArg then
                match runJvmRes base 15 lamProg
                    (initPrefJvmState [(0, cap0), (1, cap1), (2, .heapRef env.transformAddr)] st.jvmHeap) with
                | some (retVal, endSt) =>
                  .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
                | none => .inr none
              else .inr none
            | _ => .inr none
        | _, _, _ => base.stepInvokeInterface st cls method desc
      | _ => base.stepInvokeInterface st cls method desc }

/-! ### Reusable Heap and Flat-State Stepping Lemmas -/

private theorem clpe_jvmHeap_get?_alloc_of_some {Ext : Type} {h : JvmHeap Ext} {addr : Nat}
    {obj newObj : HeapObj Ext} (hget : h.get? addr = some obj) :
    (h.alloc newObj).2.get? addr = some obj := by
  rcases h with ⟨objs, statics⟩
  simp only [JvmHeap.get?, JvmHeap.alloc] at hget ⊢
  by_cases hlt : addr < objs.size
  · rw [Array.getElem?_push_lt hlt]
    rwa [Array.getElem?_eq_getElem hlt] at hget
  · have hnone : objs[addr]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt)
    rw [hnone] at hget
    contradiction

private theorem clpe_jvmHeap_set_alloc_self {Ext : Type} (h : JvmHeap Ext) (o1 o2 : HeapObj Ext) :
    (h.alloc o1).2.set h.objects.size o2 = (h.alloc o2).2 := by
  rcases h with ⟨objs, statics⟩
  simp only [JvmHeap.alloc, JvmHeap.set, Array.size_push, Nat.lt_succ_self, ↓reduceDIte]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < objs.size
    · have hne : objs.size ≠ i := Nat.ne_of_gt hlt
      simp [Array.getElem_set, Array.getElem_push, hlt, hne]
    · have heq : i = objs.size := by simp at hi1; omega
      subst heq
      simp [Array.getElem_push]

private theorem clpe_jvmHeap_get?_set_self {Ext : Type} {h : JvmHeap Ext} {addr : Nat}
    {oldObj newObj : HeapObj Ext} (hget : h.get? addr = some oldObj) :
    (h.set addr newObj).get? addr = some newObj := by
  rcases h with ⟨objs, statics⟩
  simp only [JvmHeap.get?, JvmHeap.set] at hget ⊢
  by_cases hlt : addr < objs.size
  · simp [hlt]
  · have hnone : objs[addr]? = none := Array.getElem?_eq_none (Nat.le_of_not_lt hlt)
    rw [hnone] at hget
    contradiction

private theorem clpe_jvmHeap_get?_set_ne {Ext : Type} {h : JvmHeap Ext} {addr i : Nat}
    {newObj : HeapObj Ext} (hne : i ≠ addr) :
    (h.set addr newObj).get? i = h.get? i := by
  rcases h with ⟨objs, statics⟩
  simp only [JvmHeap.get?, JvmHeap.set]
  split
  · rename_i hlt
    rw [Array.getElem?_set_ne hlt (Ne.symm hne)]
  · rfl

private theorem clpe_jvmHeap_size_alloc {Ext : Type} (h : JvmHeap Ext) (obj : HeapObj Ext) :
    (h.alloc obj).2.objects.size = h.objects.size + 1 := by
  rcases h with ⟨objs, statics⟩
  simp [JvmHeap.alloc]

private theorem clpe_jvmHeap_size_set {Ext : Type} (h : JvmHeap Ext) (addr : Nat) (obj : HeapObj Ext) :
    (h.set addr obj).objects.size = h.objects.size := by
  rcases h with ⟨objs, statics⟩
  simp only [JvmHeap.set]
  split <;> simp

private theorem clpe_jvmHeap_getStatic?_alloc {Ext : Type} (h : JvmHeap Ext) (obj : HeapObj Ext)
    (cls field : String) :
    (h.alloc obj).2.getStatic? cls field = h.getStatic? cls field := rfl

private theorem clpe_jvmHeap_getStatic?_set {Ext : Type} (h : JvmHeap Ext) (addr : Nat) (obj : HeapObj Ext)
    (cls field : String) :
    (h.set addr obj).getStatic? cls field = h.getStatic? cls field := by
  rcases h with ⟨objs, statics⟩
  simp only [JvmHeap.set, JvmHeap.getStatic?]
  split <;> rfl

private theorem clpe_runJvmRes_step_inl {hooks : JvmHooks PrefExt Unit}
    {fuel : Nat} {prog : List JvmInstr} {st st' : PState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : isBranchInstr instr = false)
    (hstep : stepInstr hooks instr st = .inl (some st')) :
    runJvmRes hooks (fuel + 1) prog st = runJvmRes hooks fuel prog st' := by
  rw [runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem clpe_runJvmRes_step_inr {hooks : JvmHooks PrefExt Unit}
    {fuel : Nat} {prog : List JvmInstr} {st : PState} {instr : JvmInstr} {v : PVal}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : isBranchInstr instr = false)
    (hstep : stepInstr hooks instr st = .inr (some v)) :
    runJvmRes hooks (fuel + 1) prog st = some (v, st) := by
  rw [runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem clpe_step_aload {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' slot : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.aload slot)) (hl : locs slot = v) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', v :: stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks (.aload slot) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, ()⟩) := by
    change Sum.inl (some (JvmState.mk (pc + 1) (locs slot :: stk) locs jh ())) = _
    rw [hl]
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_iload {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' slot : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.iload slot)) (hl : locs slot = v) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', v :: stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks (.iload slot) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, ()⟩) := by
    change Sum.inl (some (JvmState.mk (pc + 1) (locs slot :: stk) locs jh ())) = _
    rw [hl]
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_astore {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' slot : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.astore slot)) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', stk, setLocal locs slot v, jh, ()⟩ := by
  subst hpc
  exact clpe_runJvmRes_step_inl hf rfl rfl

private theorem clpe_step_istore {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' slot : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.istore slot)) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', stk, setLocal locs slot v, jh, ()⟩ := by
  subst hpc
  exact clpe_runJvmRes_step_inl hf rfl rfl

private theorem clpe_step_iconst {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {n : UInt32} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.iconst n)) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', .i32 n :: stk, locs, jh, ()⟩ := by
  subst hpc
  exact clpe_runJvmRes_step_inl hf rfl rfl

private theorem clpe_step_ldcStr {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {s : String} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.ldcStr s)) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', .str s :: stk, locs, jh, ()⟩ := by
  subst hpc
  exact clpe_runJvmRes_step_inl hf rfl rfl

private theorem clpe_step_ldcClass {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {cls : String} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.ldcClass cls)) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', .classRef cls :: stk, locs, jh, ()⟩ := by
  subst hpc
  exact clpe_runJvmRes_step_inl hf rfl rfl

private theorem clpe_step_dup {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some .dup) (hcat : v.isCat2 = false := by rfl) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', v :: v :: stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks .dup ⟨pc, v :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: v :: stk, locs, jh, ()⟩) := by
    change (if v.isCat2 = true then Sum.inr none else Sum.inl (some (JvmState.mk (pc + 1) (v :: v :: stk) locs jh ()))) = _
    rw [hcat]; rfl
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_pop {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some .pop) (hcat : v.isCat2 = false := by rfl) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks .pop ⟨pc, v :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, stk, locs, jh, ()⟩) := by
    change (if v.isCat2 = true then Sum.inr none else Sum.inl (some (JvmState.mk (pc + 1) stk locs jh ()))) = _
    rw [hcat]; rfl
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_nop {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some .nop) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', stk, locs, jh, ()⟩ := by
  subst hpc
  exact clpe_runJvmRes_step_inl hf rfl rfl

private theorem clpe_step_checkNotNullParam {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {msg : String} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
      "(Ljava/lang/Object;Ljava/lang/String;)V"))
    (hnn : v.isNull = false := by rfl) (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, .str msg :: v :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc, .str msg :: v :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, stk, locs, jh, ()⟩) := by
    change (if v.isNull = true then Sum.inr none else Sum.inl (some (JvmState.mk (pc + 1) stk locs jh ()))) = _
    rw [hnn]; rfl
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_newClass {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {cls : String} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.newClass cls))
    (hne : (cls == "java/lang/StringBuilder") = false := by decide)
    (hnew : hooks.stepNewClass = prefBaseHooks.stepNewClass := by rfl)
    (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', .heapRef jh.objects.size :: stk, locs, (jh.alloc (.instance cls [])).2, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks (.newClass cls) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stk, locs, (jh.alloc (.instance cls [])).2, ()⟩) := by
    change (if cls == "java/lang/StringBuilder" then
      let (addr, h') := jh.alloc (.stringBuilder "")
      Sum.inl (some (JvmState.mk (pc + 1) (.heapRef addr :: stk) locs h' ()))
      else hooks.stepNewClass (JvmState.mk pc stk locs jh ()) cls) = _
    rw [hne, hnew]; rfl
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_anewarray {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {cls : String} {len : UInt32} {arr : Array PVal} {stk : List PVal}
    {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.anewarray cls))
    (hslt : len.toBitVec.slt 0#32 = false := by decide)
    (harr : Array.replicate len.toNat .null = arr := by rfl)
    (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 len :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog
      ⟨pc', .heapRef jh.objects.size :: stk, locs,
        (jh.alloc (.objArray cls arr)).2, ()⟩ := by
  subst hpc; subst harr
  have hs : stepInstr hooks (.anewarray cls) ⟨pc, .i32 len :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef jh.objects.size :: stk, locs,
        (jh.alloc (.objArray cls (Array.replicate len.toNat .null))).2, ()⟩) := by
    change (if len.toBitVec.slt 0#32 = true then Sum.inr none
      else Sum.inl (some (JvmState.mk (pc + 1) (.heapRef jh.objects.size :: stk) locs
        (jh.alloc (.objArray cls (Array.replicate len.toNat .null))).2 ()))) = _
    rw [hslt]; rfl
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_getstatic_none {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' : Nat} {cls field desc : String} {v : PVal} {stk : List PVal}
    {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.getstatic cls field desc))
    (hstat : jh.getStatic? cls field = none)
    (hres : hooks.resolveStatic ⟨pc, stk, locs, jh, ()⟩ cls field desc = some v)
    (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', v :: stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks (.getstatic cls field desc) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, ()⟩) := by
    unfold stepInstr
    dsimp only
    rw [hstat]
    dsimp only
    rw [hres]
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_checkcast_heap (env : ClpeEnv) {pc addr : Nat} {cls objCls : String}
    {fields : List (String × PVal)} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || clpeIsSubtypeOf objCls cls) = true := by rfl) :
    stepInstr (clpeBaseHooks env) (.checkcast cls) ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, .heapRef addr :: stk, locs, jh, ()⟩) := by
  have hchk : jh.checkCast cls addr (clpeBaseHooks env).isSubtypeOf = some (.heapRef addr) := by
    unfold JvmHeap.checkCast JvmHeap.checkInstanceOf
    rw [hget]
    change (if (cls == objCls || cls == "java/lang/Object" || clpeIsSubtypeOf objCls cls) = true then
      some (JvmVal.heapRef addr) else none) = _
    rw [hsub]; rfl
  unfold stepInstr evalCheckCast
  dsimp only
  rw [hchk]

private theorem clpe_step_instanceof_heap (env : ClpeEnv) {pc addr : Nat} {cls objCls : String}
    {fields : List (String × PVal)} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    {res : Bool}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || clpeIsSubtypeOf objCls cls) = res := by rfl) :
    stepInstr (clpeBaseHooks env) (.instanceof cls) ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, .i32 (if res then 1 else 0) :: stk, locs, jh, ()⟩) := by
  unfold stepInstr evalInstanceOf?
  dsimp only
  rw [hget]
  change Sum.inl (some (JvmState.mk (pc + 1)
    (.i32 (if (cls == objCls || cls == "java/lang/Object" || clpeIsSubtypeOf objCls cls) then 1 else 0) :: stk)
    locs jh ())) = _
  rw [hsub]

private theorem clpe_step_aastore_inst0 (env : ClpeEnv) {pc elemAddr arrAddr : Nat}
    {arrCls elemCls : String} {fields : List (String × PVal)} {oldElem : PVal}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hElem : jh.get? elemAddr = some (.instance elemCls fields))
    (hArr : jh.get? arrAddr = some (.objArray arrCls #[oldElem]))
    (hNotObj : (arrCls == "java/lang/Object") = false := by decide)
    (hsub : (arrCls == elemCls || arrCls == "java/lang/Object" || clpeIsSubtypeOf elemCls arrCls) = true := by rfl) :
    stepInstr (clpeBaseHooks env) .aastore
      ⟨pc, .heapRef elemAddr :: .i32 0 :: .heapRef arrAddr :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, stk, locs, jh.set arrAddr (.objArray arrCls #[.heapRef elemAddr]), ()⟩) := by
  have hcompat : isArrayElemCompat (clpeBaseHooks env) jh arrCls (.heapRef elemAddr) = true := by
    unfold isArrayElemCompat
    dsimp only
    rw [hNotObj]
    dsimp only [JvmHeap.checkInstanceOf]
    rw [hElem]
    change (arrCls == elemCls || arrCls == "java/lang/Object" || clpeIsSubtypeOf elemCls arrCls) = true
    exact hsub
  exact stepInstr_aastore (clpeBaseHooks env) (idx := 0) hcompat hArr (by decide) Nat.zero_lt_one

private theorem clpe_step_aastore_obj {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' arrAddr : Nat} {idx : UInt32} {v : PVal} {elems elems' : Array PVal}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some .aastore)
    (hcompat : isArrayElemCompat hooks jh "java/lang/Object" v = true)
    (hArr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hNonNeg : idx.toBitVec.slt 0#32 = false := by decide)
    (hLt : idx.toNat < elems.size := by simp)
    (hSet : elems.set idx.toNat v hLt = elems' := by rfl)
    (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: .i32 idx :: .heapRef arrAddr :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog
      ⟨pc', stk, locs, jh.set arrAddr (.objArray "java/lang/Object" elems'), ()⟩ := by
  subst hpc; subst hSet
  exact clpe_runJvmRes_step_inl hf rfl (stepInstr_aastore hooks hcompat hArr hNonNeg hLt)

private theorem clpe_step_wrapContinuation {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' arrAddr : Nat} {declCls mName fName : String} {line : UInt32} {contVal : PVal}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some (.invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
      "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;"))
    (hCont : contVal.isNull = false)
    (hpc : pc + 1 = pc' := by rfl) :
    runJvmRes hooks (fuel + 1) prog
      ⟨pc, contVal :: .heapRef arrAddr :: .i32 line :: .str fName :: .str mName :: .str declCls :: stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc', contVal :: stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : stepInstr hooks
      (.invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
      ⟨pc, contVal :: .heapRef arrAddr :: .i32 line :: .str fName :: .str mName :: .str declCls :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, contVal :: stk, locs, jh, ()⟩) := by
    change (if ((JvmVal.str declCls).isNull || (JvmVal.str mName).isNull || (JvmVal.str fName).isNull ||
        (JvmVal.i32 line).asI32?.isNone || (JvmVal.heapRef arrAddr).isNull || contVal.isNull) = true then
      Sum.inr none else Sum.inl (some (JvmState.mk (pc + 1) (contVal :: stk) locs jh ()))) = _
    rw [hCont]
    rfl
  exact clpe_runJvmRes_step_inl hf rfl hs

private theorem clpe_step_getOrCreateKClass (env : ClpeEnv) {pc a : Nat} {targetCls : String}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hsize : jh.objects.size = a) :
    stepInstr (clpeBaseHooks env)
      (.invokestatic "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass" "(Ljava/lang/Class;)Lkotlin/reflect/KClass;")
      ⟨pc, .classRef targetCls :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, .heapRef a :: stk, locs,
      (jh.alloc (.instance clpeClsKClass [("className", .str targetCls)])).2, ()⟩) := by
  change Sum.inl (some (JvmState.mk (pc + 1) (.heapRef jh.objects.size :: stk) locs
    (jh.alloc (.instance clpeClsKClass [("className", .str targetCls)])).2 ())) = _
  rw [hsize]

private theorem clpe_step_objSer_init (env : ClpeEnv) {pc addr : Nat}
    {serialName : String} {objInst annVal : PVal} {fields : List (String × PVal)}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clpeClsObjectSerializer fields)) :
    stepInstr (clpeBaseHooks env)
      (.invokespecial clpeClsObjectSerializer "<init>"
        "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V")
      ⟨pc, annVal :: objInst :: .str serialName :: .heapRef addr :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, stk, locs,
      jh.set addr (.instance clpeClsObjectSerializer
        [("serialName", .str serialName), ("objectInstance", objInst), ("classAnnotations", annVal)]), ()⟩) := by
  change (match jh.get? addr with
    | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _) =>
      Sum.inl (some (JvmState.mk (pc + 1) stk locs
        (jh.set addr (.instance clpeClsObjectSerializer
          [("serialName", .str serialName), ("objectInstance", objInst), ("classAnnotations", annVal)])) ()))
    | _ => Sum.inr none) = _
  rw [hget]; rfl

private theorem clpe_step_sealedSer_init (env : ClpeEnv) {pc addr : Nat}
    {serialName : String} {baseClass subClasses subSers annVal : PVal} {fields : List (String × PVal)}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clpeClsSealedClassSerializer fields)) :
    stepInstr (clpeBaseHooks env)
      (.invokespecial clpeClsSealedClassSerializer "<init>"
        "(Ljava/lang/String;Lkotlin/reflect/KClass;[Lkotlin/reflect/KClass;[Lkotlinx/serialization/KSerializer;[Ljava/lang/annotation/Annotation;)V")
      ⟨pc, annVal :: subSers :: subClasses :: baseClass :: .str serialName :: .heapRef addr :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, stk, locs,
      jh.set addr (.instance clpeClsSealedClassSerializer
        [ ("serialName", .str serialName)
        , ("baseClass", baseClass)
        , ("subclasses", subClasses)
        , ("subclassSerializers", subSers)
        , ("classAnnotations", annVal) ]), ()⟩) := by
  change (match jh.get? addr with
    | some (.instance "kotlinx/serialization/SealedClassSerializer" _) =>
      Sum.inl (some (JvmState.mk (pc + 1) stk locs
        (jh.set addr (.instance clpeClsSealedClassSerializer
          [ ("serialName", .str serialName)
          , ("baseClass", baseClass)
          , ("subclasses", subClasses)
          , ("subclassSerializers", subSers)
          , ("classAnnotations", annVal) ])) ()))
    | _ => Sum.inr none) = _
  rw [hget]; rfl

private theorem clpe_step_areturn {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some .areturn) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
    some (v, ⟨pc, v :: stk, locs, jh, ()⟩) :=
  clpe_runJvmRes_step_inr hf rfl rfl

private theorem clpe_step_vreturn {hooks : JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc : Nat} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hf : prog[pc]? = some .vreturn) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    some (.unit, ⟨pc, stk, locs, jh, ()⟩) :=
  clpe_runJvmRes_step_inr hf rfl rfl

private theorem clpe_runJvmRes_step_goto {hooks : JvmHooks PrefExt Unit}
    {fuel pc target : Nat} {prog : List JvmInstr} {stk : List PVal}
    {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hfetch : prog[pc]? = some (.goto target)) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨target, stk, locs, jh, ()⟩ := by
  rw [runJvmRes, hfetch]; rfl

private theorem clpe_runJvmRes_step_ifeq_zero {hooks : JvmHooks PrefExt Unit}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PVal} {rest : List PVal}
    {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hz : hooks.isZero? v = some true) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨target, rest, locs, jh, ()⟩ := by
  rw [runJvmRes, hfetch]; dsimp only; rw [hz]

private theorem clpe_runJvmRes_step_ifeq_nonzero {hooks : JvmHooks PrefExt Unit}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PVal} {rest : List PVal}
    {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hz : hooks.isZero? v = some false) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, ()⟩ := by
  rw [runJvmRes, hfetch]; dsimp only; rw [hz]

private theorem clpe_runJvmRes_step_if_acmpne_true {hooks : JvmHooks PrefExt Unit}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PVal} {rest : List PVal}
    {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hfetch : prog[pc]? = some (.if_acmpne target))
    (href : JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some true) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, ()⟩ := by
  rw [runJvmRes, hfetch]; dsimp only; rw [href]

private theorem clpe_runJvmRes_step_if_acmpne_false {hooks : JvmHooks PrefExt Unit}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PVal} {rest : List PVal}
    {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hfetch : prog[pc]? = some (.if_acmpne target))
    (href : JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, ()⟩ =
    runJvmRes hooks fuel prog ⟨target, rest, locs, jh, ()⟩ := by
  rw [runJvmRes, hfetch]; dsimp only; rw [href]

private theorem clpe_bool_asI32_bne_zero (b : Bool) :
    ((if b then (1 : UInt32) else 0) != 0) = b := by
  cases b <;> rfl

/-! ### Section 1: `CurrentShapeType$Companion` (3 methods) -/

theorem currentShapeType_Companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PVal)) (jh : JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clpeClsCurrentShapeTypeCompanion fields)) :
    ∃ endSt,
      runJvmRes prefBaseHooks 10 CurrentShapeType_Companion_init_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, .heapRef selfAddr)] jh).locals
  have h1 : stepInstr prefBaseHooks (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨1, [.heapRef selfAddr], locs, jh, ()⟩ = .inl (some ⟨2, [], locs, jh, ()⟩) := by
    conv => lhs; whnf
    rw [hget]
  refine ⟨⟨2, [], locs, jh, ()⟩, ?_, rfl⟩
  change runJvmRes prefBaseHooks 10 CurrentShapeType_Companion_init_prog ⟨0, [], locs, jh, ()⟩ = _
  rw [clpe_step_aload (fuel := 9) (pc' := 1) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 8) (instr := .invokespecial "java/lang/Object" "<init>" "()V") rfl rfl h1]
  exact clpe_step_vreturn (fuel := 7) rfl

theorem currentShapeType_Companion_clinit_equiv (env : ClpeEnv) (jh : JvmHeap PrefExt) :
    let compAddr := jh.objects.size
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 CurrentShapeType_Companion_clinit_prog
        (initPrefJvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? compAddr = some (.instance clpeClsCurrentShapeTypeCompanion []) ∧
      endSt.jvmHeap.getStatic? clpeClsCurrentShapeTypeCompanion "$$INSTANCE" = some (.heapRef compAddr) := by
  dsimp only
  let compAddr := jh.objects.size
  let jh1 := (jh.alloc (.instance clpeClsCurrentShapeTypeCompanion [])).2
  let jh2 := jh1.setStatic clpeClsCurrentShapeTypeCompanion "$$INSTANCE" (.heapRef compAddr)
  let locs := (initPrefJvmState [] jh).locals
  have hget1 : jh1.get? compAddr = some (.instance clpeClsCurrentShapeTypeCompanion []) :=
    jvmHeap_get?_alloc_self jh (.instance clpeClsCurrentShapeTypeCompanion [])
  obtain ⟨endInit, hInitRun, hInitHeap⟩ :=
    currentShapeType_Companion_init_equiv compAddr [] jh1 hget1
  have hStepInit : stepInstr (clpeBaseHooks env)
      (.invokespecial clpeClsCurrentShapeTypeCompanion "<init>" "()V")
      ⟨2, [.heapRef compAddr, .heapRef compAddr], locs, jh1, ()⟩ =
      .inl (some ⟨3, [.heapRef compAddr], locs, jh1, ()⟩) := by
    change (match runJvmRes prefBaseHooks 10 CurrentShapeType_Companion_init_prog
        (initPrefJvmState [(0, .heapRef compAddr)] jh1) with
      | some (_, endSt) => Sum.inl (some (JvmState.mk 3 [.heapRef compAddr] locs endSt.jvmHeap ()))
      | none => Sum.inr none) = _
    rw [hInitRun]; dsimp only; rw [hInitHeap]
  have hStepPut : stepInstr (clpeBaseHooks env)
      (.putstatic clpeClsCurrentShapeTypeCompanion "$$INSTANCE"
        "Lcom/alexvanyo/composelife/preferences/CurrentShapeType$Companion;")
      ⟨3, [.heapRef compAddr], locs, jh1, ()⟩ =
      .inl (some ⟨4, [], locs, jh2, ()⟩) := rfl
  refine ⟨⟨4, [], locs, jh2, ()⟩, ?_, hget1, ?_⟩
  · change runJvmRes (clpeBaseHooks env) 15 CurrentShapeType_Companion_clinit_prog ⟨0, [], locs, jh, ()⟩ = _
    rw [clpe_step_newClass (fuel := 14) (pc' := 1) rfl]
    rw [clpe_step_dup (fuel := 13) (pc' := 2) rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 12)
      (instr := .invokespecial clpeClsCurrentShapeTypeCompanion "<init>" "()V") rfl rfl hStepInit]
    rw [clpe_runJvmRes_step_inl (fuel := 11)
      (instr := .putstatic clpeClsCurrentShapeTypeCompanion "$$INSTANCE"
        "Lcom/alexvanyo/composelife/preferences/CurrentShapeType$Companion;") rfl rfl hStepPut]
    exact clpe_step_vreturn (fuel := 10) rfl
  · simp only [jh2, JvmHeap.setStatic, JvmHeap.getStatic?]; rfl

theorem currentShapeType_Companion_serializer_equiv
    (selfAddr : Nat) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hStat : jh.getStatic? clpeClsCurrentShapeTypeRoundRect "INSTANCE" = none) :
    let sealedAddr := jh.objects.size
    let baseKClsAddr := jh.objects.size + 1
    let subKClsArrAddr := jh.objects.size + 2
    let rrKClsAddr := jh.objects.size + 3
    let subSerArrAddr := jh.objects.size + 4
    let objSerAddr := jh.objects.size + 5
    let objAnnAddr := jh.objects.size + 6
    let sealedAnnAddr := jh.objects.size + 7
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 50 CurrentShapeType_Companion_serializer_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.heapRef sealedAddr, endSt) ∧
      endSt.jvmHeap.get? sealedAddr = some (.instance clpeClsSealedClassSerializer
        [ ("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShapeType")
        , ("baseClass", .heapRef baseKClsAddr)
        , ("subclasses", .heapRef subKClsArrAddr)
        , ("subclassSerializers", .heapRef subSerArrAddr)
        , ("classAnnotations", .heapRef sealedAnnAddr) ]) ∧
      endSt.jvmHeap.get? baseKClsAddr = some (.instance clpeClsKClass [("className", .str clpeClsCurrentShapeType)]) ∧
      endSt.jvmHeap.get? subKClsArrAddr = some (.objArray clpeClsKClass #[.heapRef rrKClsAddr]) ∧
      endSt.jvmHeap.get? rrKClsAddr =
        some (.instance clpeClsKClass [("className", .str clpeClsCurrentShapeTypeRoundRect)]) ∧
      endSt.jvmHeap.get? subSerArrAddr = some (.objArray clpeClsKSerializer #[.heapRef objSerAddr]) ∧
      endSt.jvmHeap.get? objSerAddr = some (.instance clpeClsObjectSerializer
        [ ("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShapeType.RoundRectangle")
        , ("objectInstance", .ext (.shapeType .roundRectangle))
        , ("classAnnotations", .heapRef objAnnAddr) ]) := by
  dsimp only
  let a0 := jh.objects.size
  let a1 := a0 + 1
  let a2 := a0 + 2
  let a3 := a0 + 3
  let a4 := a0 + 4
  let a5 := a0 + 5
  let a6 := a0 + 6
  let a7 := a0 + 7
  let oBaseKCls : HeapObj PrefExt := .instance clpeClsKClass [("className", .str clpeClsCurrentShapeType)]
  let oRrKCls : HeapObj PrefExt := .instance clpeClsKClass [("className", .str clpeClsCurrentShapeTypeRoundRect)]
  let oObjSerInit : HeapObj PrefExt := .instance clpeClsObjectSerializer
    [ ("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShapeType.RoundRectangle")
    , ("objectInstance", .ext (.shapeType .roundRectangle))
    , ("classAnnotations", .heapRef a6) ]
  let oSealedInit : HeapObj PrefExt := .instance clpeClsSealedClassSerializer
    [ ("serialName", .str "com.alexvanyo.composelife.preferences.CurrentShapeType")
    , ("baseClass", .heapRef a1)
    , ("subclasses", .heapRef a2)
    , ("subclassSerializers", .heapRef a4)
    , ("classAnnotations", .heapRef a7) ]
  obtain ⟨jh1, hjh1⟩ : ∃ h, h = (jh.alloc (.instance clpeClsSealedClassSerializer [])).2 := ⟨_, rfl⟩
  obtain ⟨jh2, hjh2⟩ : ∃ h, h = (jh1.alloc oBaseKCls).2 := ⟨_, rfl⟩
  obtain ⟨jh3, hjh3⟩ : ∃ h, h = (jh2.alloc (.objArray clpeClsKClass #[.null])).2 := ⟨_, rfl⟩
  obtain ⟨jh4, hjh4⟩ : ∃ h, h = (jh3.alloc oRrKCls).2 := ⟨_, rfl⟩
  obtain ⟨jh5, hjh5⟩ : ∃ h, h = jh4.set a2 (.objArray clpeClsKClass #[.heapRef a3]) := ⟨_, rfl⟩
  obtain ⟨jh6, hjh6⟩ : ∃ h, h = (jh5.alloc (.objArray clpeClsKSerializer #[.null])).2 := ⟨_, rfl⟩
  obtain ⟨jh7, hjh7⟩ : ∃ h, h = (jh6.alloc (.instance clpeClsObjectSerializer [])).2 := ⟨_, rfl⟩
  obtain ⟨jh8, hjh8⟩ : ∃ h, h = (jh7.alloc (.objArray "java/lang/annotation/Annotation" #[])).2 := ⟨_, rfl⟩
  obtain ⟨jh9, hjh9⟩ : ∃ h, h = jh8.set a5 oObjSerInit := ⟨_, rfl⟩
  obtain ⟨jh10, hjh10⟩ : ∃ h, h = jh9.set a4 (.objArray clpeClsKSerializer #[.heapRef a5]) := ⟨_, rfl⟩
  obtain ⟨jh11, hjh11⟩ : ∃ h, h = (jh10.alloc (.objArray "java/lang/annotation/Annotation" #[])).2 := ⟨_, rfl⟩
  obtain ⟨jh12, hjh12⟩ : ∃ h, h = jh11.set a0 oSealedInit := ⟨_, rfl⟩
  have hs1 : jh1.objects.size = a1 := by rw [hjh1]; exact clpe_jvmHeap_size_alloc jh _
  have hs2 : jh2.objects.size = a2 := by rw [hjh2, clpe_jvmHeap_size_alloc, hs1]
  have hs3 : jh3.objects.size = a3 := by rw [hjh3, clpe_jvmHeap_size_alloc, hs2]
  have hs4 : jh4.objects.size = a4 := by rw [hjh4, clpe_jvmHeap_size_alloc, hs3]
  have hs5 : jh5.objects.size = a4 := by rw [hjh5, clpe_jvmHeap_size_set, hs4]
  have hs6 : jh6.objects.size = a5 := by rw [hjh6, clpe_jvmHeap_size_alloc, hs5]
  have hs7 : jh7.objects.size = a6 := by rw [hjh7, clpe_jvmHeap_size_alloc, hs6]
  have hs8 : jh8.objects.size = a7 := by rw [hjh8, clpe_jvmHeap_size_alloc, hs7]
  have hs9 : jh9.objects.size = a7 := by rw [hjh9, clpe_jvmHeap_size_set, hs8]
  have hs10 : jh10.objects.size = a7 := by rw [hjh10, clpe_jvmHeap_size_set, hs9]
  have hg1_a0 : jh1.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh1]; exact jvmHeap_get?_alloc_self jh _
  have hg2_a0 : jh2.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh2]; exact clpe_jvmHeap_get?_alloc_of_some hg1_a0
  have hg2_a1 : jh2.get? a1 = some oBaseKCls := by
    rw [hjh2, ← hs1]; exact jvmHeap_get?_alloc_self jh1 oBaseKCls
  have hg3_a0 : jh3.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh3]; exact clpe_jvmHeap_get?_alloc_of_some hg2_a0
  have hg3_a1 : jh3.get? a1 = some oBaseKCls := by
    rw [hjh3]; exact clpe_jvmHeap_get?_alloc_of_some hg2_a1
  have hg3_a2 : jh3.get? a2 = some (.objArray clpeClsKClass #[.null]) := by
    rw [hjh3, ← hs2]; exact jvmHeap_get?_alloc_self jh2 _
  have hg4_a0 : jh4.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh4]; exact clpe_jvmHeap_get?_alloc_of_some hg3_a0
  have hg4_a1 : jh4.get? a1 = some oBaseKCls := by
    rw [hjh4]; exact clpe_jvmHeap_get?_alloc_of_some hg3_a1
  have hg4_a2 : jh4.get? a2 = some (.objArray clpeClsKClass #[.null]) := by
    rw [hjh4]; exact clpe_jvmHeap_get?_alloc_of_some hg3_a2
  have hg4_a3 : jh4.get? a3 = some oRrKCls := by
    rw [hjh4, ← hs3]; exact jvmHeap_get?_alloc_self jh3 oRrKCls
  have hg5_a0 : jh5.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh5, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg4_a0
  have hg5_a1 : jh5.get? a1 = some oBaseKCls := by
    rw [hjh5, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg4_a1
  have hg5_a2 : jh5.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh5]; exact clpe_jvmHeap_get?_set_self hg4_a2
  have hg5_a3 : jh5.get? a3 = some oRrKCls := by
    rw [hjh5, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg4_a3
  have hg6_a0 : jh6.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh6]; exact clpe_jvmHeap_get?_alloc_of_some hg5_a0
  have hg6_a1 : jh6.get? a1 = some oBaseKCls := by
    rw [hjh6]; exact clpe_jvmHeap_get?_alloc_of_some hg5_a1
  have hg6_a2 : jh6.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh6]; exact clpe_jvmHeap_get?_alloc_of_some hg5_a2
  have hg6_a3 : jh6.get? a3 = some oRrKCls := by
    rw [hjh6]; exact clpe_jvmHeap_get?_alloc_of_some hg5_a3
  have hg6_a4 : jh6.get? a4 = some (.objArray clpeClsKSerializer #[.null]) := by
    rw [hjh6, ← hs5]; exact jvmHeap_get?_alloc_self jh5 _
  have hg7_a0 : jh7.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh7]; exact clpe_jvmHeap_get?_alloc_of_some hg6_a0
  have hg7_a1 : jh7.get? a1 = some oBaseKCls := by
    rw [hjh7]; exact clpe_jvmHeap_get?_alloc_of_some hg6_a1
  have hg7_a2 : jh7.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh7]; exact clpe_jvmHeap_get?_alloc_of_some hg6_a2
  have hg7_a3 : jh7.get? a3 = some oRrKCls := by
    rw [hjh7]; exact clpe_jvmHeap_get?_alloc_of_some hg6_a3
  have hg7_a4 : jh7.get? a4 = some (.objArray clpeClsKSerializer #[.null]) := by
    rw [hjh7]; exact clpe_jvmHeap_get?_alloc_of_some hg6_a4
  have hg7_a5 : jh7.get? a5 = some (.instance clpeClsObjectSerializer []) := by
    rw [hjh7, ← hs6]; exact jvmHeap_get?_alloc_self jh6 _
  have hg8_a0 : jh8.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh8]; exact clpe_jvmHeap_get?_alloc_of_some hg7_a0
  have hg8_a1 : jh8.get? a1 = some oBaseKCls := by
    rw [hjh8]; exact clpe_jvmHeap_get?_alloc_of_some hg7_a1
  have hg8_a2 : jh8.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh8]; exact clpe_jvmHeap_get?_alloc_of_some hg7_a2
  have hg8_a3 : jh8.get? a3 = some oRrKCls := by
    rw [hjh8]; exact clpe_jvmHeap_get?_alloc_of_some hg7_a3
  have hg8_a4 : jh8.get? a4 = some (.objArray clpeClsKSerializer #[.null]) := by
    rw [hjh8]; exact clpe_jvmHeap_get?_alloc_of_some hg7_a4
  have hg8_a5 : jh8.get? a5 = some (.instance clpeClsObjectSerializer []) := by
    rw [hjh8]; exact clpe_jvmHeap_get?_alloc_of_some hg7_a5
  have hg9_a0 : jh9.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh9, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg8_a0
  have hg9_a1 : jh9.get? a1 = some oBaseKCls := by
    rw [hjh9, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg8_a1
  have hg9_a2 : jh9.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh9, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg8_a2
  have hg9_a3 : jh9.get? a3 = some oRrKCls := by
    rw [hjh9, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg8_a3
  have hg9_a4 : jh9.get? a4 = some (.objArray clpeClsKSerializer #[.null]) := by
    rw [hjh9, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg8_a4
  have hg9_a5 : jh9.get? a5 = some oObjSerInit := by
    rw [hjh9]; exact clpe_jvmHeap_get?_set_self hg8_a5
  have hg10_a0 : jh10.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh10, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg9_a0
  have hg10_a1 : jh10.get? a1 = some oBaseKCls := by
    rw [hjh10, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg9_a1
  have hg10_a2 : jh10.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh10, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg9_a2
  have hg10_a3 : jh10.get? a3 = some oRrKCls := by
    rw [hjh10, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg9_a3
  have hg10_a4 : jh10.get? a4 = some (.objArray clpeClsKSerializer #[.heapRef a5]) := by
    rw [hjh10]; exact clpe_jvmHeap_get?_set_self hg9_a4
  have hg10_a5 : jh10.get? a5 = some oObjSerInit := by
    rw [hjh10, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg9_a5
  have hg11_a0 : jh11.get? a0 = some (.instance clpeClsSealedClassSerializer []) := by
    rw [hjh11]; exact clpe_jvmHeap_get?_alloc_of_some hg10_a0
  have hg11_a1 : jh11.get? a1 = some oBaseKCls := by
    rw [hjh11]; exact clpe_jvmHeap_get?_alloc_of_some hg10_a1
  have hg11_a2 : jh11.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh11]; exact clpe_jvmHeap_get?_alloc_of_some hg10_a2
  have hg11_a3 : jh11.get? a3 = some oRrKCls := by
    rw [hjh11]; exact clpe_jvmHeap_get?_alloc_of_some hg10_a3
  have hg11_a4 : jh11.get? a4 = some (.objArray clpeClsKSerializer #[.heapRef a5]) := by
    rw [hjh11]; exact clpe_jvmHeap_get?_alloc_of_some hg10_a4
  have hg11_a5 : jh11.get? a5 = some oObjSerInit := by
    rw [hjh11]; exact clpe_jvmHeap_get?_alloc_of_some hg10_a5
  have hg12_a0 : jh12.get? a0 = some oSealedInit := by
    rw [hjh12]; exact clpe_jvmHeap_get?_set_self hg11_a0
  have hg12_a1 : jh12.get? a1 = some oBaseKCls := by
    rw [hjh12, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg11_a1
  have hg12_a2 : jh12.get? a2 = some (.objArray clpeClsKClass #[.heapRef a3]) := by
    rw [hjh12, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg11_a2
  have hg12_a3 : jh12.get? a3 = some oRrKCls := by
    rw [hjh12, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg11_a3
  have hg12_a4 : jh12.get? a4 = some (.objArray clpeClsKSerializer #[.heapRef a5]) := by
    rw [hjh12, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg11_a4
  have hg12_a5 : jh12.get? a5 = some oObjSerInit := by
    rw [hjh12, clpe_jvmHeap_get?_set_ne (by omega)]; exact hg11_a5
  have hStat7 : jh7.getStatic? clpeClsCurrentShapeTypeRoundRect "INSTANCE" = none := by
    rw [hjh7, clpe_jvmHeap_getStatic?_alloc, hjh6, clpe_jvmHeap_getStatic?_alloc,
      hjh5, clpe_jvmHeap_getStatic?_set, hjh4, clpe_jvmHeap_getStatic?_alloc,
      hjh3, clpe_jvmHeap_getStatic?_alloc, hjh2, clpe_jvmHeap_getStatic?_alloc,
      hjh1, clpe_jvmHeap_getStatic?_alloc, hStat]
  let locs0 := (initPrefJvmState [(0, .heapRef selfAddr)] jh).locals
  let locs1 := setLocal locs0 1 (.heapRef a2)
  let locs2 := setLocal locs1 1 (.heapRef a4)
  refine ⟨⟨32, [.heapRef a0], locs2, jh12, ()⟩, ?_, hg12_a0, hg12_a1, hg12_a2, hg12_a3, hg12_a4, hg12_a5⟩
  change runJvmRes (clpeBaseHooks env) 50 CurrentShapeType_Companion_serializer_prog ⟨0, [], locs0, jh, ()⟩ = _
  rw [clpe_step_newClass (fuel := 49) (pc' := 1) rfl, ← hjh1]
  rw [clpe_step_dup (fuel := 48) (pc' := 2) rfl]
  rw [clpe_step_ldcStr (fuel := 47) (pc' := 3) rfl]
  rw [clpe_step_ldcClass (fuel := 46) (pc' := 4) rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 45)
    (instr := .invokestatic "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
      "(Ljava/lang/Class;)Lkotlin/reflect/KClass;") rfl rfl (clpe_step_getOrCreateKClass env hs1), ← hjh2]
  rw [clpe_step_iconst (fuel := 44) (pc' := 6) rfl]
  rw [clpe_step_anewarray (fuel := 43) (pc' := 7) (arr := #[.null]) rfl, hs2, ← hjh3]
  rw [clpe_step_astore (fuel := 42) (pc' := 8) rfl]
  rw [clpe_step_aload (fuel := 41) (pc' := 9) (locs := locs1) (v := .heapRef a2) rfl rfl]
  rw [clpe_step_iconst (fuel := 40) (pc' := 10) rfl]
  rw [clpe_step_ldcClass (fuel := 39) (pc' := 11) rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 38)
    (instr := .invokestatic "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
      "(Ljava/lang/Class;)Lkotlin/reflect/KClass;") rfl rfl (clpe_step_getOrCreateKClass env hs3), ← hjh4]
  rw [clpe_runJvmRes_step_inl (fuel := 37) (instr := .aastore) rfl rfl
    (clpe_step_aastore_inst0 env hg4_a3 hg4_a2), ← hjh5]
  rw [clpe_step_aload (fuel := 36) (pc' := 14) (locs := locs1) (v := .heapRef a2) rfl rfl]
  rw [clpe_step_iconst (fuel := 35) (pc' := 15) rfl]
  rw [clpe_step_anewarray (fuel := 34) (pc' := 16) (arr := #[.null]) rfl, hs5, ← hjh6]
  rw [clpe_step_astore (fuel := 33) (pc' := 17) rfl]
  rw [clpe_step_aload (fuel := 32) (pc' := 18) (locs := locs2) (v := .heapRef a4) rfl rfl]
  rw [clpe_step_iconst (fuel := 31) (pc' := 19) rfl]
  rw [clpe_step_newClass (fuel := 30) (pc' := 20) rfl, hs6, ← hjh7]
  rw [clpe_step_dup (fuel := 29) (pc' := 21) rfl]
  rw [clpe_step_ldcStr (fuel := 28) (pc' := 22) rfl]
  rw [clpe_step_getstatic_none (fuel := 27) (pc' := 23) (v := .ext (.shapeType .roundRectangle)) rfl hStat7 rfl]
  rw [clpe_step_iconst (fuel := 26) (pc' := 24) rfl]
  rw [clpe_step_anewarray (fuel := 25) (pc' := 25) (arr := #[]) rfl, hs7, ← hjh8]
  rw [clpe_runJvmRes_step_inl (fuel := 24)
    (instr := .invokespecial clpeClsObjectSerializer "<init>"
      "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V") rfl rfl
    (clpe_step_objSer_init env hg8_a5), ← hjh9]
  rw [clpe_runJvmRes_step_inl (fuel := 23) (instr := .aastore) rfl rfl
    (clpe_step_aastore_inst0 env hg9_a5 hg9_a4), ← hjh10]
  rw [clpe_step_aload (fuel := 22) (pc' := 28) (locs := locs2) (v := .heapRef a4) rfl rfl]
  rw [clpe_step_iconst (fuel := 21) (pc' := 29) rfl]
  rw [clpe_step_anewarray (fuel := 20) (pc' := 30) (arr := #[]) rfl, hs10, ← hjh11]
  rw [clpe_runJvmRes_step_inl (fuel := 19)
    (instr := .invokespecial clpeClsSealedClassSerializer "<init>"
      "(Ljava/lang/String;Lkotlin/reflect/KClass;[Lkotlin/reflect/KClass;[Lkotlinx/serialization/KSerializer;[Ljava/lang/annotation/Annotation;)V")
    rfl rfl (clpe_step_sealedSer_init env hg11_a0), ← hjh12]
  rw [clpe_runJvmRes_step_inl (fuel := 18) (instr := .checkcast clpeClsKSerializer) rfl rfl
    (clpe_step_checkcast_heap env hg12_a0)]
  exact clpe_step_areturn (fuel := 17) rfl

/-! ### Section 2: `ComposeLifePreferencesKt` State Getters (18 methods) -/

private def clpeRefStateGetterProg (extractInstr : JvmInstr) : List JvmInstr :=
  [ .aload 0, .ldcStr "<this>",
    .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
    .aload 0,
    .invokeinterface clpeClsPrefs "getLoadedPreferencesState" "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
    .astore 1, .iconst 0, .istore 2, .aload 1, .astore 3,
    .aload 3,
    .getstatic clpeClsResourceStateLoading "INSTANCE" "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;",
    .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z",
    .ifeq 17,
    .getstatic clpeClsResourceStateLoading "INSTANCE" "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;",
    .checkcast clpeClsResourceState, .goto 54,
    .aload 3, .instanceof clpeClsResourceStateSuccess, .ifeq 36,
    .aload 1, .checkcast clpeClsResourceStateSuccess,
    .invokevirtual clpeClsResourceStateSuccess "getValue" "()Ljava/lang/Object;",
    .checkcast clpeClsLoadedPrefs,
    .astore 4, .iconst 0, .istore 5, .aload 4,
    extractInstr,
    .astore 6,
    .newClass clpeClsResourceStateSuccess, .dup, .aload 6,
    .invokespecial clpeClsResourceStateSuccess "<init>" "(Ljava/lang/Object;)V",
    .checkcast clpeClsResourceState, .goto 54,
    .aload 3, .instanceof clpeClsResourceStateFailure, .ifeq 47,
    .newClass clpeClsResourceStateFailure, .dup, .aload 1,
    .checkcast clpeClsResourceStateFailure,
    .invokevirtual clpeClsResourceStateFailure "getThrowable" "()Ljava/lang/Throwable;",
    .invokespecial clpeClsResourceStateFailure "<init>" "(Ljava/lang/Throwable;)V",
    .checkcast clpeClsResourceState, .goto 54,
    .aload 3,
    .invokestatic "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" "throwNoWhenBranchMatchedException"
      "(Ljava/lang/Object;)Ljava/lang/Void;",
    .pop,
    .newClass "kotlin/KotlinNothingValueException", .dup,
    .invokespecial "kotlin/KotlinNothingValueException" "<init>" "()V",
    .athrow, .nop, .areturn ]

private def clpeBoolStateGetterProg (extractInstr : JvmInstr) : List JvmInstr :=
  [ .aload 0, .ldcStr "<this>",
    .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
    .aload 0,
    .invokeinterface clpeClsPrefs "getLoadedPreferencesState" "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
    .astore 1, .iconst 0, .istore 2, .aload 1, .astore 3,
    .aload 3,
    .getstatic clpeClsResourceStateLoading "INSTANCE" "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;",
    .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z",
    .ifeq 17,
    .getstatic clpeClsResourceStateLoading "INSTANCE" "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;",
    .checkcast clpeClsResourceState, .goto 55,
    .aload 3, .instanceof clpeClsResourceStateSuccess, .ifeq 37,
    .aload 1, .checkcast clpeClsResourceStateSuccess,
    .invokevirtual clpeClsResourceStateSuccess "getValue" "()Ljava/lang/Object;",
    .checkcast clpeClsLoadedPrefs,
    .astore 4, .iconst 0, .istore 5, .aload 4,
    extractInstr,
    .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;",
    .astore 6,
    .newClass clpeClsResourceStateSuccess, .dup, .aload 6,
    .invokespecial clpeClsResourceStateSuccess "<init>" "(Ljava/lang/Object;)V",
    .checkcast clpeClsResourceState, .goto 55,
    .aload 3, .instanceof clpeClsResourceStateFailure, .ifeq 48,
    .newClass clpeClsResourceStateFailure, .dup, .aload 1,
    .checkcast clpeClsResourceStateFailure,
    .invokevirtual clpeClsResourceStateFailure "getThrowable" "()Ljava/lang/Throwable;",
    .invokespecial clpeClsResourceStateFailure "<init>" "(Ljava/lang/Throwable;)V",
    .checkcast clpeClsResourceState, .goto 55,
    .aload 3,
    .invokestatic "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" "throwNoWhenBranchMatchedException"
      "(Ljava/lang/Object;)Ljava/lang/Void;",
    .pop,
    .newClass "kotlin/KotlinNothingValueException", .dup,
    .invokespecial "kotlin/KotlinNothingValueException" "<init>" "()V",
    .athrow, .nop, .areturn ]

private theorem clpe_step_areEqual_loading (env : ClpeEnv) {pc aAddr : Nat} {clsA : String}
    {fieldsA : List (String × PVal)} {rest : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hA : jh.get? aAddr = some (.instance clsA fieldsA))
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading [])) :
    stepInstr (clpeBaseHooks env)
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .heapRef env.loadingAddr :: .heapRef aAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .bool (clsA == clpeClsResourceStateLoading) :: rest, locs, jh, ()⟩) := by
  have h : stepInstr (clpeBaseHooks env)
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, .heapRef env.loadingAddr :: .heapRef aAddr :: rest, locs, jh, ()⟩ =
      if ((JvmVal.heapRef aAddr).equalsModeled jh (fun e => (clpeBaseHooks env).beqExt e e) &&
          (JvmVal.heapRef env.loadingAddr).equalsModeled jh (fun e => (clpeBaseHooks env).beqExt e e)) = true then
        .inl (some ⟨pc + 1,
          .bool (JvmVal.beqVal (clpeBaseHooks env).beqExt (.heapRef aAddr) (.heapRef env.loadingAddr)) :: rest,
          locs, jh, ()⟩)
      else (clpeBaseHooks env).stepInvokeStatic
        ⟨pc, .heapRef env.loadingAddr :: .heapRef aAddr :: rest, locs, jh, ()⟩
        "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" := rfl
  have ha : (JvmVal.heapRef aAddr).equalsModeled jh (fun e => (clpeBaseHooks env).beqExt e e) = false := by
    unfold JvmVal.equalsModeled; rw [hA]
  rw [h, ha]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  change (match jh.get? aAddr, jh.get? env.loadingAddr with
    | some (.instance cA _), some (.instance cB _) =>
      if cB == clpeClsResourceStateLoading then
        Sum.inl (some (JvmState.mk (pc + 1) (.bool (cA == clpeClsResourceStateLoading) :: rest) locs jh ()))
      else Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hA, hLoad]; rfl

private theorem clpe_step_rs_getValue (env : ClpeEnv) {pc addr : Nat} {v : PVal}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clpeClsResourceStateSuccess [("value", v)])) :
    stepInstr (clpeBaseHooks env)
      (.invokevirtual clpeClsResourceStateSuccess "getValue" "()Ljava/lang/Object;")
      ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, v :: stk, locs, jh, ()⟩) := by
  change (match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Success" fields) =>
      match (fields.find? (fun p : String × PVal => p.1 == "value")).map Prod.snd with
      | some w => Sum.inl (some (JvmState.mk (pc + 1) (w :: stk) locs jh ()))
      | none => Sum.inr none
    | _ => Sum.inr none) = _
  rw [hget]; rfl

private theorem clpe_step_rs_getThrowable (env : ClpeEnv) {pc addr : Nat} {t : PVal}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance clpeClsResourceStateFailure [("throwable", t)])) :
    stepInstr (clpeBaseHooks env)
      (.invokevirtual clpeClsResourceStateFailure "getThrowable" "()Ljava/lang/Throwable;")
      ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
    .inl (some ⟨pc + 1, t :: stk, locs, jh, ()⟩) := by
  change (match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" fields) =>
      match (fields.find? (fun p : String × PVal => p.1 == "throwable")).map Prod.snd with
      | some w => Sum.inl (some (JvmState.mk (pc + 1) (w :: stk) locs jh ()))
      | none => Sum.inr none
    | _ => Sum.inr none) = _
  rw [hget]; rfl

private theorem clpe_step_rs_success_init (env : ClpeEnv) {pc : Nat} {v : PVal}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt} :
    stepInstr (clpeBaseHooks env)
      (.invokespecial clpeClsResourceStateSuccess "<init>" "(Ljava/lang/Object;)V")
      ⟨pc, v :: .heapRef jh.objects.size :: stk, locs, (jh.alloc (.instance clpeClsResourceStateSuccess [])).2, ()⟩ =
    .inl (some ⟨pc + 1, stk, locs, (jh.alloc (.instance clpeClsResourceStateSuccess [("value", v)])).2, ()⟩) := by
  let h1 := (jh.alloc (.instance clpeClsResourceStateSuccess [])).2
  have hg : h1.get? jh.objects.size = some (.instance clpeClsResourceStateSuccess []) :=
    jvmHeap_get?_alloc_self jh _
  change (match h1.get? jh.objects.size with
    | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Success" _) =>
      Sum.inl (some (JvmState.mk (pc + 1) stk locs
        (h1.set jh.objects.size (.instance clpeClsResourceStateSuccess [("value", v)])) ()))
    | _ => Sum.inr none) = _
  rw [hg]; dsimp only [clpeClsResourceStateSuccess]; rw [clpe_jvmHeap_set_alloc_self]; rfl

private theorem clpe_step_rs_failure_init (env : ClpeEnv) {pc : Nat} {t : PVal}
    {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt} :
    stepInstr (clpeBaseHooks env)
      (.invokespecial clpeClsResourceStateFailure "<init>" "(Ljava/lang/Throwable;)V")
      ⟨pc, t :: .heapRef jh.objects.size :: stk, locs, (jh.alloc (.instance clpeClsResourceStateFailure [])).2, ()⟩ =
    .inl (some ⟨pc + 1, stk, locs, (jh.alloc (.instance clpeClsResourceStateFailure [("throwable", t)])).2, ()⟩) := by
  let h1 := (jh.alloc (.instance clpeClsResourceStateFailure [])).2
  have hg : h1.get? jh.objects.size = some (.instance clpeClsResourceStateFailure []) :=
    jvmHeap_get?_alloc_self jh _
  change (match h1.get? jh.objects.size with
    | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" _) =>
      Sum.inl (some (JvmState.mk (pc + 1) stk locs
        (h1.set jh.objects.size (.instance clpeClsResourceStateFailure [("throwable", t)])) ()))
    | _ => Sum.inr none) = _
  rw [hg]; dsimp only [clpeClsResourceStateFailure]; rw [clpe_jvmHeap_set_alloc_self]; rfl

private theorem clpe_step_ref_state_getter
    {prog : List JvmInstr} {extractInstr : JvmInstr} {f : LoadedPrefsModel → PVal}
    (hprog : prog = clpeRefStateGetterProg extractInstr)
    (hnobr : isBranchInstr extractInstr = false)
    (hextract : ∀ (env : ClpeEnv) (lp : LoadedPrefsModel) (locs : Nat → PVal) (jh : JvmHeap PrefExt),
      stepInstr (clpeBaseHooks env) extractInstr ⟨28, [.ext (.loadedPrefs lp)], locs, jh, ()⟩ =
      .inl (some ⟨29, [f lp], locs, jh, ()⟩))
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs f retVal := by
  subst hprog
  let locs0 := (initPrefJvmState [(0, .heapRef prefsAddr)] jh).locals
  let locs1 := setLocal locs0 1 env.loadedStateVal
  let locs2 := setLocal locs1 2 (.i32 0)
  let locs3 := setLocal locs2 3 env.loadedStateVal
  have hGetLoaded4 : stepInstr (clpeBaseHooks env)
      (.invokeinterface clpeClsPrefs "getLoadedPreferencesState"
        "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;")
      ⟨4, [.heapRef prefsAddr], locs0, jh, ()⟩ =
      .inl (some ⟨5, [env.loadedStateVal], locs0, jh, ()⟩) := rfl
  have hPrefix : ∀ (r : Option (PVal × PState)),
      runJvmRes (clpeBaseHooks env) 48 (clpeRefStateGetterProg extractInstr)
        ⟨12, [.heapRef env.loadingAddr, env.loadedStateVal], locs3, jh, ()⟩ = r →
      runJvmRes (clpeBaseHooks env) 60 (clpeRefStateGetterProg extractInstr)
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = r := by
    intro r hr
    change runJvmRes (clpeBaseHooks env) 60 (clpeRefStateGetterProg extractInstr) ⟨0, [], locs0, jh, ()⟩ = r
    rw [clpe_step_aload (fuel := 59) (pc' := 1) (locs := locs0) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_ldcStr (fuel := 58) (pc' := 2) rfl]
    rw [clpe_step_checkNotNullParam (fuel := 57) (pc' := 3) rfl]
    rw [clpe_step_aload (fuel := 56) (pc' := 4) (locs := locs0) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 55)
      (instr := .invokeinterface clpeClsPrefs "getLoadedPreferencesState"
        "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;") rfl rfl hGetLoaded4]
    rw [clpe_step_astore (fuel := 54) (pc' := 6) rfl]
    rw [clpe_step_iconst (fuel := 53) (pc' := 7) rfl]
    rw [clpe_step_istore (fuel := 52) (pc' := 8) rfl]
    rw [clpe_step_aload (fuel := 51) (pc' := 9) (locs := locs2) (v := env.loadedStateVal) rfl rfl]
    rw [clpe_step_astore (fuel := 50) (pc' := 10) rfl]
    rw [clpe_step_aload (fuel := 49) (pc' := 11) (locs := locs3) (v := env.loadedStateVal) rfl rfl]
    rw [clpe_step_getstatic_none (fuel := 48) (pc' := 12) (v := .heapRef env.loadingAddr) rfl hStatLoad rfl]
    exact hr
  cases rs with
  | loading =>
    dsimp only [clpeResourceStateMatches] at hRs
    have hEq := clpe_step_areEqual_loading env (pc := 12) (rest := []) (locs := locs3) hLoad hLoad
    refine ⟨.heapRef env.loadingAddr, ⟨55, [.heapRef env.loadingAddr], locs3, jh, ()⟩, hPrefix _ ?_, rfl⟩
    rw [hRs]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl rfl hEq]
    rw [clpe_runJvmRes_step_ifeq_nonzero (fuel := 46) (target := 17) rfl rfl]
    rw [clpe_step_getstatic_none (fuel := 45) (pc' := 15) (v := .heapRef env.loadingAddr) rfl hStatLoad rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 44) (instr := .checkcast clpeClsResourceState) rfl rfl
      (clpe_step_checkcast_heap env hLoad)]
    rw [clpe_runJvmRes_step_goto (fuel := 43) (target := 54) rfl]
    rw [clpe_step_nop (fuel := 42) (pc' := 55) rfl]
    exact clpe_step_areturn (fuel := 41) rfl
  | success lp =>
    rcases hRs with ⟨rsAddr, hVal, hGetRs⟩
    let outAddr := jh.objects.size
    let jh2 := (jh.alloc (.instance clpeClsResourceStateSuccess [("value", f lp)])).2
    let locs4 := setLocal locs3 4 (.ext (.loadedPrefs lp))
    let locs5 := setLocal locs4 5 (.i32 0)
    let locs6 := setLocal locs5 6 (f lp)
    have hEq := clpe_step_areEqual_loading env (pc := 12) (rest := []) (locs := locs3) hGetRs hLoad
    have hCast23 : stepInstr (clpeBaseHooks env) (.checkcast clpeClsLoadedPrefs)
        ⟨23, [.ext (.loadedPrefs lp)], locs3, jh, ()⟩ =
        .inl (some ⟨24, [.ext (.loadedPrefs lp)], locs3, jh, ()⟩) := rfl
    have hGetOut2 : jh2.get? outAddr = some (.instance clpeClsResourceStateSuccess [("value", f lp)]) :=
      jvmHeap_get?_alloc_self jh _
    have hLoc3_1 : locs3 1 = .heapRef rsAddr := by
      dsimp only [locs3, locs2, locs1, setLocal]; exact hVal
    have hLoc3_3 : locs3 3 = .heapRef rsAddr := by
      dsimp only [locs3, setLocal]; exact hVal
    refine ⟨.heapRef outAddr, ⟨55, [.heapRef outAddr], locs6, jh2, ()⟩, hPrefix _ ?_, ⟨outAddr, rfl, hGetOut2⟩⟩
    rw [hVal]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl rfl hEq]
    rw [clpe_runJvmRes_step_ifeq_zero (fuel := 46) (target := 17) rfl rfl]
    rw [clpe_step_aload (fuel := 45) (pc' := 18) (locs := locs3) rfl hLoc3_3]
    rw [clpe_runJvmRes_step_inl (fuel := 44) (instr := .instanceof clpeClsResourceStateSuccess) rfl rfl
      (clpe_step_instanceof_heap env hGetRs (res := true))]
    rw [clpe_runJvmRes_step_ifeq_nonzero (fuel := 43) (target := 36) rfl rfl]
    rw [clpe_step_aload (fuel := 42) (pc' := 21) (locs := locs3) rfl hLoc3_1]
    rw [clpe_runJvmRes_step_inl (fuel := 41) (instr := .checkcast clpeClsResourceStateSuccess) rfl rfl
      (clpe_step_checkcast_heap env hGetRs)]
    rw [clpe_runJvmRes_step_inl (fuel := 40)
      (instr := .invokevirtual clpeClsResourceStateSuccess "getValue" "()Ljava/lang/Object;") rfl rfl
      (clpe_step_rs_getValue env hGetRs)]
    rw [clpe_runJvmRes_step_inl (fuel := 39) (instr := .checkcast clpeClsLoadedPrefs) rfl rfl hCast23]
    rw [clpe_step_astore (fuel := 38) (pc' := 25) rfl]
    rw [clpe_step_iconst (fuel := 37) (pc' := 26) rfl]
    rw [clpe_step_istore (fuel := 36) (pc' := 27) rfl]
    rw [clpe_step_aload (fuel := 35) (pc' := 28) (locs := locs5) (v := .ext (.loadedPrefs lp)) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 34) (instr := extractInstr) rfl hnobr (hextract env lp locs5 jh)]
    rw [clpe_step_astore (fuel := 33) (pc' := 30) rfl]
    rw [clpe_step_newClass (fuel := 32) (pc' := 31) rfl]
    rw [clpe_step_dup (fuel := 31) (pc' := 32) rfl]
    rw [clpe_step_aload (fuel := 30) (pc' := 33) (locs := locs6) (v := f lp) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 29)
      (instr := .invokespecial clpeClsResourceStateSuccess "<init>" "(Ljava/lang/Object;)V") rfl rfl
      (clpe_step_rs_success_init env)]
    rw [clpe_runJvmRes_step_inl (fuel := 28) (instr := .checkcast clpeClsResourceState) rfl rfl
      (clpe_step_checkcast_heap env hGetOut2)]
    rw [clpe_runJvmRes_step_goto (fuel := 27) (target := 54) rfl]
    rw [clpe_step_nop (fuel := 26) (pc' := 55) rfl]
    exact clpe_step_areturn (fuel := 25) rfl
  | failure t =>
    rcases hRs with ⟨rsAddr, hVal, hGetRs⟩
    let outAddr := jh.objects.size
    let jh1 := (jh.alloc (.instance clpeClsResourceStateFailure [])).2
    let jh2 := (jh.alloc (.instance clpeClsResourceStateFailure [("throwable", t)])).2
    have hEq := clpe_step_areEqual_loading env (pc := 12) (rest := []) (locs := locs3) hGetRs hLoad
    have hGetRs1 : jh1.get? rsAddr = some (.instance clpeClsResourceStateFailure [("throwable", t)]) :=
      clpe_jvmHeap_get?_alloc_of_some hGetRs
    have hGetOut2 : jh2.get? outAddr = some (.instance clpeClsResourceStateFailure [("throwable", t)]) :=
      jvmHeap_get?_alloc_self jh _
    have hLoc3_1 : locs3 1 = .heapRef rsAddr := by
      dsimp only [locs3, locs2, locs1, setLocal]; exact hVal
    have hLoc3_3 : locs3 3 = .heapRef rsAddr := by
      dsimp only [locs3, setLocal]; exact hVal
    refine ⟨.heapRef outAddr, ⟨55, [.heapRef outAddr], locs3, jh2, ()⟩, hPrefix _ ?_, ⟨outAddr, rfl, hGetOut2⟩⟩
    rw [hVal]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl rfl hEq]
    rw [clpe_runJvmRes_step_ifeq_zero (fuel := 46) (target := 17) rfl rfl]
    rw [clpe_step_aload (fuel := 45) (pc' := 18) (locs := locs3) rfl hLoc3_3]
    rw [clpe_runJvmRes_step_inl (fuel := 44) (instr := .instanceof clpeClsResourceStateSuccess) rfl rfl
      (clpe_step_instanceof_heap env hGetRs (res := false))]
    rw [clpe_runJvmRes_step_ifeq_zero (fuel := 43) (target := 36) rfl rfl]
    rw [clpe_step_aload (fuel := 42) (pc' := 37) (locs := locs3) rfl hLoc3_3]
    rw [clpe_runJvmRes_step_inl (fuel := 41) (instr := .instanceof clpeClsResourceStateFailure) rfl rfl
      (clpe_step_instanceof_heap env hGetRs (res := true))]
    rw [clpe_runJvmRes_step_ifeq_nonzero (fuel := 40) (target := 47) rfl rfl]
    rw [clpe_step_newClass (fuel := 39) (pc' := 40) rfl]
    rw [clpe_step_dup (fuel := 38) (pc' := 41) rfl]
    rw [clpe_step_aload (fuel := 37) (pc' := 42) (locs := locs3) rfl hLoc3_1]
    rw [clpe_runJvmRes_step_inl (fuel := 36) (instr := .checkcast clpeClsResourceStateFailure) rfl rfl
      (clpe_step_checkcast_heap env hGetRs1)]
    rw [clpe_runJvmRes_step_inl (fuel := 35)
      (instr := .invokevirtual clpeClsResourceStateFailure "getThrowable" "()Ljava/lang/Throwable;") rfl rfl
      (clpe_step_rs_getThrowable env hGetRs1)]
    rw [clpe_runJvmRes_step_inl (fuel := 34)
      (instr := .invokespecial clpeClsResourceStateFailure "<init>" "(Ljava/lang/Throwable;)V") rfl rfl
      (clpe_step_rs_failure_init env)]
    rw [clpe_runJvmRes_step_inl (fuel := 33) (instr := .checkcast clpeClsResourceState) rfl rfl
      (clpe_step_checkcast_heap env hGetOut2)]
    rw [clpe_runJvmRes_step_goto (fuel := 32) (target := 54) rfl]
    rw [clpe_step_nop (fuel := 31) (pc' := 55) rfl]
    exact clpe_step_areturn (fuel := 30) rfl

private theorem clpe_step_bool_state_getter
    {prog : List JvmInstr} {extractInstr : JvmInstr} {f : LoadedPrefsModel → Bool}
    (hprog : prog = clpeBoolStateGetterProg extractInstr)
    (hnobr : isBranchInstr extractInstr = false)
    (hextract : ∀ (env : ClpeEnv) (lp : LoadedPrefsModel) (locs : Nat → PVal) (jh : JvmHeap PrefExt),
      stepInstr (clpeBaseHooks env) extractInstr ⟨28, [.ext (.loadedPrefs lp)], locs, jh, ()⟩ =
      .inl (some ⟨29, [.bool (f lp)], locs, jh, ()⟩))
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs (fun lp => .boxedBool (f lp)) retVal := by
  subst hprog
  let locs0 := (initPrefJvmState [(0, .heapRef prefsAddr)] jh).locals
  let locs1 := setLocal locs0 1 env.loadedStateVal
  let locs2 := setLocal locs1 2 (.i32 0)
  let locs3 := setLocal locs2 3 env.loadedStateVal
  have hGetLoaded4 : stepInstr (clpeBaseHooks env)
      (.invokeinterface clpeClsPrefs "getLoadedPreferencesState"
        "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;")
      ⟨4, [.heapRef prefsAddr], locs0, jh, ()⟩ =
      .inl (some ⟨5, [env.loadedStateVal], locs0, jh, ()⟩) := rfl
  have hPrefix : ∀ (r : Option (PVal × PState)),
      runJvmRes (clpeBaseHooks env) 48 (clpeBoolStateGetterProg extractInstr)
        ⟨12, [.heapRef env.loadingAddr, env.loadedStateVal], locs3, jh, ()⟩ = r →
      runJvmRes (clpeBaseHooks env) 60 (clpeBoolStateGetterProg extractInstr)
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = r := by
    intro r hr
    change runJvmRes (clpeBaseHooks env) 60 (clpeBoolStateGetterProg extractInstr) ⟨0, [], locs0, jh, ()⟩ = r
    rw [clpe_step_aload (fuel := 59) (pc' := 1) (locs := locs0) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_ldcStr (fuel := 58) (pc' := 2) rfl]
    rw [clpe_step_checkNotNullParam (fuel := 57) (pc' := 3) rfl]
    rw [clpe_step_aload (fuel := 56) (pc' := 4) (locs := locs0) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 55)
      (instr := .invokeinterface clpeClsPrefs "getLoadedPreferencesState"
        "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;") rfl rfl hGetLoaded4]
    rw [clpe_step_astore (fuel := 54) (pc' := 6) rfl]
    rw [clpe_step_iconst (fuel := 53) (pc' := 7) rfl]
    rw [clpe_step_istore (fuel := 52) (pc' := 8) rfl]
    rw [clpe_step_aload (fuel := 51) (pc' := 9) (locs := locs2) (v := env.loadedStateVal) rfl rfl]
    rw [clpe_step_astore (fuel := 50) (pc' := 10) rfl]
    rw [clpe_step_aload (fuel := 49) (pc' := 11) (locs := locs3) (v := env.loadedStateVal) rfl rfl]
    rw [clpe_step_getstatic_none (fuel := 48) (pc' := 12) (v := .heapRef env.loadingAddr) rfl hStatLoad rfl]
    exact hr
  cases rs with
  | loading =>
    dsimp only [clpeResourceStateMatches] at hRs
    have hEq := clpe_step_areEqual_loading env (pc := 12) (rest := []) (locs := locs3) hLoad hLoad
    refine ⟨.heapRef env.loadingAddr, ⟨56, [.heapRef env.loadingAddr], locs3, jh, ()⟩, hPrefix _ ?_, rfl⟩
    rw [hRs]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl rfl hEq]
    rw [clpe_runJvmRes_step_ifeq_nonzero (fuel := 46) (target := 17) rfl rfl]
    rw [clpe_step_getstatic_none (fuel := 45) (pc' := 15) (v := .heapRef env.loadingAddr) rfl hStatLoad rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 44) (instr := .checkcast clpeClsResourceState) rfl rfl
      (clpe_step_checkcast_heap env hLoad)]
    rw [clpe_runJvmRes_step_goto (fuel := 43) (target := 55) rfl]
    rw [clpe_step_nop (fuel := 42) (pc' := 56) rfl]
    exact clpe_step_areturn (fuel := 41) rfl
  | success lp =>
    rcases hRs with ⟨rsAddr, hVal, hGetRs⟩
    let outAddr := jh.objects.size
    let jh2 := (jh.alloc (.instance clpeClsResourceStateSuccess [("value", .boxedBool (f lp))])).2
    let locs4 := setLocal locs3 4 (.ext (.loadedPrefs lp))
    let locs5 := setLocal locs4 5 (.i32 0)
    let locs6 := setLocal locs5 6 (.boxedBool (f lp))
    have hEq := clpe_step_areEqual_loading env (pc := 12) (rest := []) (locs := locs3) hGetRs hLoad
    have hCast23 : stepInstr (clpeBaseHooks env) (.checkcast clpeClsLoadedPrefs)
        ⟨23, [.ext (.loadedPrefs lp)], locs3, jh, ()⟩ =
        .inl (some ⟨24, [.ext (.loadedPrefs lp)], locs3, jh, ()⟩) := rfl
    have hBox29 : stepInstr (clpeBaseHooks env)
        (.invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;")
        ⟨29, [.bool (f lp)], locs5, jh, ()⟩ = .inl (some ⟨30, [.boxedBool (f lp)], locs5, jh, ()⟩) := by
      change Sum.inl (some (JvmState.mk 30 [.boxedBool ((if f lp then (1 : UInt32) else 0) != 0)] locs5 jh ())) = _
      rw [clpe_bool_asI32_bne_zero]
    have hGetOut2 : jh2.get? outAddr = some (.instance clpeClsResourceStateSuccess [("value", .boxedBool (f lp))]) :=
      jvmHeap_get?_alloc_self jh _
    have hLoc3_1 : locs3 1 = .heapRef rsAddr := by
      dsimp only [locs3, locs2, locs1, setLocal]; exact hVal
    have hLoc3_3 : locs3 3 = .heapRef rsAddr := by
      dsimp only [locs3, setLocal]; exact hVal
    refine ⟨.heapRef outAddr, ⟨56, [.heapRef outAddr], locs6, jh2, ()⟩, hPrefix _ ?_, ⟨outAddr, rfl, hGetOut2⟩⟩
    rw [hVal]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl rfl hEq]
    rw [clpe_runJvmRes_step_ifeq_zero (fuel := 46) (target := 17) rfl rfl]
    rw [clpe_step_aload (fuel := 45) (pc' := 18) (locs := locs3) rfl hLoc3_3]
    rw [clpe_runJvmRes_step_inl (fuel := 44) (instr := .instanceof clpeClsResourceStateSuccess) rfl rfl
      (clpe_step_instanceof_heap env hGetRs (res := true))]
    rw [clpe_runJvmRes_step_ifeq_nonzero (fuel := 43) (target := 37) rfl rfl]
    rw [clpe_step_aload (fuel := 42) (pc' := 21) (locs := locs3) rfl hLoc3_1]
    rw [clpe_runJvmRes_step_inl (fuel := 41) (instr := .checkcast clpeClsResourceStateSuccess) rfl rfl
      (clpe_step_checkcast_heap env hGetRs)]
    rw [clpe_runJvmRes_step_inl (fuel := 40)
      (instr := .invokevirtual clpeClsResourceStateSuccess "getValue" "()Ljava/lang/Object;") rfl rfl
      (clpe_step_rs_getValue env hGetRs)]
    rw [clpe_runJvmRes_step_inl (fuel := 39) (instr := .checkcast clpeClsLoadedPrefs) rfl rfl hCast23]
    rw [clpe_step_astore (fuel := 38) (pc' := 25) rfl]
    rw [clpe_step_iconst (fuel := 37) (pc' := 26) rfl]
    rw [clpe_step_istore (fuel := 36) (pc' := 27) rfl]
    rw [clpe_step_aload (fuel := 35) (pc' := 28) (locs := locs5) (v := .ext (.loadedPrefs lp)) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 34) (instr := extractInstr) rfl hnobr (hextract env lp locs5 jh)]
    rw [clpe_runJvmRes_step_inl (fuel := 33)
      (instr := .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;") rfl rfl hBox29]
    rw [clpe_step_astore (fuel := 32) (pc' := 31) rfl]
    rw [clpe_step_newClass (fuel := 31) (pc' := 32) rfl]
    rw [clpe_step_dup (fuel := 30) (pc' := 33) rfl]
    rw [clpe_step_aload (fuel := 29) (pc' := 34) (locs := locs6) (v := .boxedBool (f lp)) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 28)
      (instr := .invokespecial clpeClsResourceStateSuccess "<init>" "(Ljava/lang/Object;)V") rfl rfl
      (clpe_step_rs_success_init env)]
    rw [clpe_runJvmRes_step_inl (fuel := 27) (instr := .checkcast clpeClsResourceState) rfl rfl
      (clpe_step_checkcast_heap env hGetOut2)]
    rw [clpe_runJvmRes_step_goto (fuel := 26) (target := 55) rfl]
    rw [clpe_step_nop (fuel := 25) (pc' := 56) rfl]
    exact clpe_step_areturn (fuel := 24) rfl
  | failure t =>
    rcases hRs with ⟨rsAddr, hVal, hGetRs⟩
    let outAddr := jh.objects.size
    let jh1 := (jh.alloc (.instance clpeClsResourceStateFailure [])).2
    let jh2 := (jh.alloc (.instance clpeClsResourceStateFailure [("throwable", t)])).2
    have hEq := clpe_step_areEqual_loading env (pc := 12) (rest := []) (locs := locs3) hGetRs hLoad
    have hGetRs1 : jh1.get? rsAddr = some (.instance clpeClsResourceStateFailure [("throwable", t)]) :=
      clpe_jvmHeap_get?_alloc_of_some hGetRs
    have hGetOut2 : jh2.get? outAddr = some (.instance clpeClsResourceStateFailure [("throwable", t)]) :=
      jvmHeap_get?_alloc_self jh _
    have hLoc3_1 : locs3 1 = .heapRef rsAddr := by
      dsimp only [locs3, locs2, locs1, setLocal]; exact hVal
    have hLoc3_3 : locs3 3 = .heapRef rsAddr := by
      dsimp only [locs3, setLocal]; exact hVal
    refine ⟨.heapRef outAddr, ⟨56, [.heapRef outAddr], locs3, jh2, ()⟩, hPrefix _ ?_, ⟨outAddr, rfl, hGetOut2⟩⟩
    rw [hVal]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z") rfl rfl hEq]
    rw [clpe_runJvmRes_step_ifeq_zero (fuel := 46) (target := 17) rfl rfl]
    rw [clpe_step_aload (fuel := 45) (pc' := 18) (locs := locs3) rfl hLoc3_3]
    rw [clpe_runJvmRes_step_inl (fuel := 44) (instr := .instanceof clpeClsResourceStateSuccess) rfl rfl
      (clpe_step_instanceof_heap env hGetRs (res := false))]
    rw [clpe_runJvmRes_step_ifeq_zero (fuel := 43) (target := 37) rfl rfl]
    rw [clpe_step_aload (fuel := 42) (pc' := 38) (locs := locs3) rfl hLoc3_3]
    rw [clpe_runJvmRes_step_inl (fuel := 41) (instr := .instanceof clpeClsResourceStateFailure) rfl rfl
      (clpe_step_instanceof_heap env hGetRs (res := true))]
    rw [clpe_runJvmRes_step_ifeq_nonzero (fuel := 40) (target := 48) rfl rfl]
    rw [clpe_step_newClass (fuel := 39) (pc' := 41) rfl]
    rw [clpe_step_dup (fuel := 38) (pc' := 42) rfl]
    rw [clpe_step_aload (fuel := 37) (pc' := 43) (locs := locs3) rfl hLoc3_1]
    rw [clpe_runJvmRes_step_inl (fuel := 36) (instr := .checkcast clpeClsResourceStateFailure) rfl rfl
      (clpe_step_checkcast_heap env hGetRs1)]
    rw [clpe_runJvmRes_step_inl (fuel := 35)
      (instr := .invokevirtual clpeClsResourceStateFailure "getThrowable" "()Ljava/lang/Throwable;") rfl rfl
      (clpe_step_rs_getThrowable env hGetRs1)]
    rw [clpe_runJvmRes_step_inl (fuel := 34)
      (instr := .invokespecial clpeClsResourceStateFailure "<init>" "(Ljava/lang/Throwable;)V") rfl rfl
      (clpe_step_rs_failure_init env)]
    rw [clpe_runJvmRes_step_inl (fuel := 33) (instr := .checkcast clpeClsResourceState) rfl rfl
      (clpe_step_checkcast_heap env hGetOut2)]
    rw [clpe_runJvmRes_step_goto (fuel := 32) (target := 55) rfl]
    rw [clpe_step_nop (fuel := 31) (pc' := 56) rfl]
    exact clpe_step_areturn (fuel := 30) rfl

private theorem clpe_step_invokeVirtual_loadedPrefs (env : ClpeEnv) {pc : Nat}
    {method desc : String} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt} :
    stepInstr (clpeBaseHooks env) (.invokevirtual clpeClsLoadedPrefs method desc) ⟨pc, stk, locs, jh, ()⟩ =
    (clpeBaseHooks env).stepInvokeVirtual ⟨pc, stk, locs, jh, ()⟩ clpeClsLoadedPrefs method desc := rfl

private theorem clpe_step_invokeStatic_loadedPrefsKt (env : ClpeEnv) {pc : Nat}
    {method desc : String} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt} :
    stepInstr (clpeBaseHooks env)
      (.invokestatic "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt" method desc)
      ⟨pc, stk, locs, jh, ()⟩ =
    (clpeBaseHooks env).stepInvokeStatic ⟨pc, stk, locs, jh, ()⟩
      "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesKt" method desc := rfl

private theorem clpe_step_invokeInterface_transform (env : ClpeEnv) {pc : Nat}
    {method desc : String} {stk : List PVal} {locs : Nat → PVal} {jh : JvmHeap PrefExt} :
    stepInstr (clpeBaseHooks env) (.invokeinterface clpeClsTransform method desc) ⟨pc, stk, locs, jh, ()⟩ =
    (clpeBaseHooks env).stepInvokeInterface ⟨pc, stk, locs, jh, ()⟩ clpeClsTransform method desc := rfl

theorem composeLifePreferencesKt_getQuickAccessSettingsState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getQuickAccessSettingsState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.qaModelSet lp.quickAccessSettings)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getAlgorithmChoiceState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getAlgorithmChoiceState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.alg lp.algorithmChoice)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getCurrentShapeTypeState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getCurrentShapeTypeState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.shapeType lp.currentShapeType)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getRoundRectangleSessionState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getRoundRectangleSessionState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.svRR lp.roundRectangleSessionValue)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

private theorem clpe_run_getCurrentShape (lp : LoadedPrefsModel) :
    ∃ endSt,
      runJvmRes prefBaseHooks 25 LoadedComposeLifePreferencesKt_getCurrentShape_prog
        (initPrefJvmState [(0, .ext (.loadedPrefs lp))] {}) =
      some (.ext (.rr lp.roundRectangleSessionValue.value), endSt) := by
  let locs := (initPrefJvmState [(0, .ext (.loadedPrefs lp))] ({} : JvmHeap PrefExt)).locals
  let locs1 := setLocal locs 1 (.ext (.shapeType lp.currentShapeType))
  have hShape : lp.currentShapeType = .roundRectangle := by cases lp.currentShapeType; rfl
  have hAreEq : stepInstr prefBaseHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨8, [.ext (.shapeType .roundRectangle), .ext (.shapeType lp.currentShapeType)], locs1, {}, ()⟩ =
      .inl (some ⟨9, [.bool true], locs1, {}, ()⟩) := by
    rw [hShape]
    exact stepInstr_areEqual prefBaseHooks rfl rfl
  refine ⟨⟨22, [.ext (.rr lp.roundRectangleSessionValue.value)], locs1, {}, ()⟩, ?_⟩
  change runJvmRes prefBaseHooks 25 LoadedComposeLifePreferencesKt_getCurrentShape_prog ⟨0, [], locs, {}, ()⟩ = _
  rw [clpe_step_aload (fuel := 24) (pc' := 1) (locs := locs) (v := .ext (.loadedPrefs lp)) rfl rfl]
  rw [clpe_step_ldcStr (fuel := 23) (pc' := 2) rfl]
  rw [clpe_step_checkNotNullParam (fuel := 22) (pc' := 3) rfl]
  rw [clpe_step_aload (fuel := 21) (pc' := 4) (locs := locs) (v := .ext (.loadedPrefs lp)) rfl rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 20)
    (instr := .invokevirtual clpeClsLoadedPrefs "getCurrentShapeType"
      "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;") rfl rfl rfl]
  rw [clpe_step_astore (fuel := 19) (pc' := 6) rfl]
  rw [clpe_step_aload (fuel := 18) (pc' := 7) (locs := locs1) (v := .ext (.shapeType lp.currentShapeType)) rfl rfl]
  rw [clpe_step_getstatic_none (fuel := 17) (pc' := 8) (v := .ext (.shapeType .roundRectangle)) rfl rfl rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 16)
    (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
    rfl rfl hAreEq]
  rw [clpe_runJvmRes_step_ifeq_nonzero (fuel := 15) (target := 15) rfl rfl]
  rw [clpe_step_aload (fuel := 14) (pc' := 11) (locs := locs1) (v := .ext (.loadedPrefs lp)) rfl rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 13)
    (instr := .invokevirtual clpeClsLoadedPrefs "getRoundRectangleSessionValue"
      "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;") rfl rfl rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 12)
    (instr := .invokevirtual "com/alexvanyo/composelife/sessionvalue/SessionValue" "getValue"
      "()Ljava/lang/Object;") rfl rfl rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 11)
    (instr := .checkcast "com/alexvanyo/composelife/preferences/CurrentShape") rfl rfl rfl]
  rw [clpe_runJvmRes_step_goto (fuel := 10) (target := 22) rfl]
  exact clpe_step_areturn (fuel := 9) rfl

theorem composeLifePreferencesKt_getCurrentShapeState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getCurrentShapeState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.rr lp.roundRectangleSessionValue.value)) retVal := by
  refine clpe_step_ref_state_getter rfl rfl (fun env' lp locs' jh' => ?_) prefsAddr env rs jh hLoad hStatLoad hRs
  rw [clpe_step_invokeStatic_loadedPrefsKt env']
  obtain ⟨endSt, hRun⟩ := clpe_run_getCurrentShape lp
  change (match runJvmRes prefBaseHooks 25 LoadedComposeLifePreferencesKt_getCurrentShape_prog
      (initPrefJvmState [(0, .ext (.loadedPrefs lp))] {}) with
    | some (rv, _) => Sum.inl (some (JvmState.mk 29 [rv] locs' jh' ()))
    | none => Sum.inr none) = _
  rw [hRun]

theorem composeLifePreferencesKt_getDarkThemeConfigState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getDarkThemeConfigState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.dark lp.darkThemeConfig)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getDisableAGSLState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getDisableAGSLState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .boxedBool lp.disableAGSL) retVal :=
  clpe_step_bool_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getDisableOpenGLState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getDisableOpenGLState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .boxedBool lp.disableOpenGL) retVal :=
  clpe_step_bool_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getDoNotKeepProcessState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getDoNotKeepProcessState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .boxedBool lp.doNotKeepProcess) retVal :=
  clpe_step_bool_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getTouchToolConfigState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getTouchToolConfigState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.tool lp.touchToolConfig)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getStylusToolConfigState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getStylusToolConfigState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.tool lp.stylusToolConfig)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getMouseToolConfigState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getMouseToolConfigState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.tool lp.mouseToolConfig)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getCompletedClipboardWatchingOnboardingState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getCompletedClipboardWatchingOnboardingState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .boxedBool lp.completedClipboardWatchingOnboarding) retVal :=
  clpe_step_bool_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getEnableClipboardWatchingState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getEnableClipboardWatchingState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .boxedBool lp.enableClipboardWatching) retVal :=
  clpe_step_bool_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getSynchronizePatternCollectionsOnMeteredNetwork_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getSynchronizePatternCollectionsOnMeteredNetwork_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .boxedBool lp.synchronizePatternCollectionsOnMeteredNetwork) retVal :=
  clpe_step_bool_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.svPeriod lp.syncPeriodSessionValue)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getEnableWindowShapeClippingState_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getEnableWindowShapeClippingState_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .boxedBool lp.enableWindowShapeClipping) retVal :=
  clpe_step_bool_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

theorem composeLifePreferencesKt_getCellStatePruningPeriodSessionValue_equiv
    (prefsAddr : Nat) (env : ClpeEnv) (rs : ClpeResourceState) (jh : JvmHeap PrefExt)
    (hLoad : jh.get? env.loadingAddr = some (.instance clpeClsResourceStateLoading []))
    (hStatLoad : jh.getStatic? clpeClsResourceStateLoading "INSTANCE" = none)
    (hRs : clpeResourceStateMatches jh env.loadingAddr rs env.loadedStateVal) :
    ∃ retVal endSt,
      runJvmRes (clpeBaseHooks env) 60 ComposeLifePreferencesKt_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .heapRef prefsAddr)] jh) = some (retVal, endSt) ∧
      clpeMappedResourceStateMatches endSt.jvmHeap env.loadingAddr rs
        (fun lp => .ext (.svPeriod lp.pruningPeriodSessionValue)) retVal :=
  clpe_step_ref_state_getter rfl rfl (fun env' _ _ _ => by rw [clpe_step_invokeVirtual_loadedPrefs env']; rfl)
    prefsAddr env rs jh hLoad hStatLoad hRs

/-! ### Section 3: `ComposeLifePreferencesKt` Update Lambda Bodies (18 methods) -/

private def clpeLambda1Prog (loadArg : JvmInstr) (method desc : String) : List JvmInstr :=
  [ .aload 1, .ldcStr "$this$update",
    .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
    .aload 1, loadArg,
    .invokeinterface clpeClsTransform method desc,
    .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;",
    .areturn ]

private def clpeLambda2Prog (method desc : String) : List JvmInstr :=
  [ .aload 2, .ldcStr "$this$update",
    .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
    .aload 2, .aload 0, .aload 1,
    .invokeinterface clpeClsTransform method desc,
    .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;",
    .areturn ]

private theorem clpe_step_lambda1
    {prog : List JvmInstr} {loadArg : JvmInstr} {method desc : String}
    {argVal recVal : PVal} {txAddr : Nat} {env : ClpeEnv} {jh : JvmHeap PrefExt}
    (hprog : prog = clpeLambda1Prog loadArg method desc)
    (hload : loadArg = .aload 0 ∨ loadArg = .iload 0)
    (hcall : ∀ (locs : Nat → PVal),
      (clpeBaseHooks env).stepInvokeInterface ⟨5, [argVal, .heapRef txAddr], locs, jh, ()⟩
        clpeClsTransform method desc =
      .inl (some ⟨6, [], locs, jh.set txAddr (clpeTransformRecord method [recVal]), ()⟩))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 prog
        (initPrefJvmState [(0, argVal), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord method [recVal]) := by
  subst hprog
  let locs := (initPrefJvmState [(0, argVal), (1, .heapRef txAddr)] jh).locals
  let jh' := jh.set txAddr (clpeTransformRecord method [recVal])
  have hStatUnit' : jh'.getStatic? "kotlin/Unit" "INSTANCE" = none := by
    rw [clpe_jvmHeap_getStatic?_set]; exact hStatUnit
  have hcall' : stepInstr (clpeBaseHooks env) (.invokeinterface clpeClsTransform method desc)
      ⟨5, [argVal, .heapRef txAddr], locs, jh, ()⟩ =
      .inl (some ⟨6, [], locs, jh', ()⟩) := by
    rw [clpe_step_invokeInterface_transform env]; exact hcall locs
  rcases hload with rfl | rfl
  · refine ⟨⟨7, [.heapRef env.unitAddr], locs, jh', ()⟩, ?_, rfl⟩
    change runJvmRes (clpeBaseHooks env) 15 (clpeLambda1Prog (.aload 0) method desc) ⟨0, [], locs, jh, ()⟩ = _
    rw [clpe_step_aload (fuel := 14) (pc' := 1) (locs := locs) (v := .heapRef txAddr) rfl rfl]
    rw [clpe_step_ldcStr (fuel := 13) (pc' := 2) rfl]
    rw [clpe_step_checkNotNullParam (fuel := 12) (pc' := 3) rfl]
    rw [clpe_step_aload (fuel := 11) (pc' := 4) (locs := locs) (v := .heapRef txAddr) rfl rfl]
    rw [clpe_step_aload (fuel := 10) (pc' := 5) (locs := locs) (v := argVal) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 9)
      (instr := .invokeinterface clpeClsTransform method desc) rfl rfl hcall']
    rw [clpe_step_getstatic_none (fuel := 8) (pc' := 7) (v := .heapRef env.unitAddr) rfl hStatUnit' rfl]
    exact clpe_step_areturn (fuel := 7) rfl
  · refine ⟨⟨7, [.heapRef env.unitAddr], locs, jh', ()⟩, ?_, rfl⟩
    change runJvmRes (clpeBaseHooks env) 15 (clpeLambda1Prog (.iload 0) method desc) ⟨0, [], locs, jh, ()⟩ = _
    rw [clpe_step_aload (fuel := 14) (pc' := 1) (locs := locs) (v := .heapRef txAddr) rfl rfl]
    rw [clpe_step_ldcStr (fuel := 13) (pc' := 2) rfl]
    rw [clpe_step_checkNotNullParam (fuel := 12) (pc' := 3) rfl]
    rw [clpe_step_aload (fuel := 11) (pc' := 4) (locs := locs) (v := .heapRef txAddr) rfl rfl]
    rw [clpe_step_iload (fuel := 10) (pc' := 5) (locs := locs) (v := argVal) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 9)
      (instr := .invokeinterface clpeClsTransform method desc) rfl rfl hcall']
    rw [clpe_step_getstatic_none (fuel := 8) (pc' := 7) (v := .heapRef env.unitAddr) rfl hStatUnit' rfl]
    exact clpe_step_areturn (fuel := 7) rfl

private theorem clpe_step_lambda2
    {prog : List JvmInstr} {method desc : String}
    {arg0 arg1 : PVal} {txAddr : Nat} {env : ClpeEnv} {jh : JvmHeap PrefExt}
    (hprog : prog = clpeLambda2Prog method desc)
    (hcall : ∀ (locs : Nat → PVal),
      (clpeBaseHooks env).stepInvokeInterface ⟨6, [arg1, arg0, .heapRef txAddr], locs, jh, ()⟩
        clpeClsTransform method desc =
      .inl (some ⟨7, [], locs, jh.set txAddr (clpeTransformRecord method [arg0, arg1]), ()⟩))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 prog
        (initPrefJvmState [(0, arg0), (1, arg1), (2, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord method [arg0, arg1]) := by
  subst hprog
  let locs := (initPrefJvmState [(0, arg0), (1, arg1), (2, .heapRef txAddr)] jh).locals
  let jh' := jh.set txAddr (clpeTransformRecord method [arg0, arg1])
  have hStatUnit' : jh'.getStatic? "kotlin/Unit" "INSTANCE" = none := by
    rw [clpe_jvmHeap_getStatic?_set]; exact hStatUnit
  have hcall' : stepInstr (clpeBaseHooks env) (.invokeinterface clpeClsTransform method desc)
      ⟨6, [arg1, arg0, .heapRef txAddr], locs, jh, ()⟩ =
      .inl (some ⟨7, [], locs, jh', ()⟩) := by
    rw [clpe_step_invokeInterface_transform env]; exact hcall locs
  refine ⟨⟨8, [.heapRef env.unitAddr], locs, jh', ()⟩, ?_, rfl⟩
  change runJvmRes (clpeBaseHooks env) 15 (clpeLambda2Prog method desc) ⟨0, [], locs, jh, ()⟩ = _
  rw [clpe_step_aload (fuel := 14) (pc' := 1) (locs := locs) (v := .heapRef txAddr) rfl rfl]
  rw [clpe_step_ldcStr (fuel := 13) (pc' := 2) rfl]
  rw [clpe_step_checkNotNullParam (fuel := 12) (pc' := 3) rfl]
  rw [clpe_step_aload (fuel := 11) (pc' := 4) (locs := locs) (v := .heapRef txAddr) rfl rfl]
  rw [clpe_step_aload (fuel := 10) (pc' := 5) (locs := locs) (v := arg0) rfl rfl]
  rw [clpe_step_aload (fuel := 9) (pc' := 6) (locs := locs) (v := arg1) rfl rfl]
  rw [clpe_runJvmRes_step_inl (fuel := 8)
    (instr := .invokeinterface clpeClsTransform method desc) rfl rfl hcall']
  rw [clpe_step_getstatic_none (fuel := 7) (pc' := 8) (v := .heapRef env.unitAddr) rfl hStatUnit' rfl]
  exact clpe_step_areturn (fuel := 6) rfl

theorem composeLifePreferencesKt_setAlgorithmChoice_lambda_0_equiv
    (a : AlgorithmTypeModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setAlgorithmChoice_lambda_0_prog
        (initPrefJvmState [(0, .ext (.alg a)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setAlgorithmChoice" [.ext (.alg a)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setAlgorithmChoice" [.ext (.alg a)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_setCurrentShapeType_lambda_0_equiv
    (c : CurrentShapeTypeModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setCurrentShapeType_lambda_0_prog
        (initPrefJvmState [(0, .ext (.shapeType c)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setCurrentShapeType" [.ext (.shapeType c)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setCurrentShapeType" [.ext (.shapeType c)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_setDarkThemeConfig_lambda_0_equiv
    (d : DarkThemeConfigModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setDarkThemeConfig_lambda_0_prog
        (initPrefJvmState [(0, .ext (.dark d)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setDarkThemeConfig" [.ext (.dark d)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setDarkThemeConfig" [.ext (.dark d)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_setRoundRectangleConfig_lambda_0_equiv
    (expected : Option (PrefSessionValue RoundRectangleModel))
    (newVal : PrefSessionValue RoundRectangleModel)
    (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setRoundRectangleConfig_lambda_0_prog
        (initPrefJvmState [(0, optSvRRToVal expected), (1, .ext (.svRR newVal)), (2, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap =
        jh.set txAddr (clpeTransformRecord "setRoundRectangleConfig" [optSvRRToVal expected, .ext (.svRR newVal)]) :=
  clpe_step_lambda2 rfl (fun locs => by
    cases expected with
    | none =>
      change (match jh.get? txAddr with
        | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
          Sum.inl (some (JvmState.mk 7 [] locs
            (jh.set txAddr (clpeTransformRecord "setRoundRectangleConfig" [.null, .ext (.svRR newVal)])) ()))
        | _ => Sum.inr none) = _
      rw [hTx]; rfl
    | some ev =>
      change (match jh.get? txAddr with
        | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
          Sum.inl (some (JvmState.mk 7 [] locs
            (jh.set txAddr (clpeTransformRecord "setRoundRectangleConfig" [.ext (.svRR ev), .ext (.svRR newVal)])) ()))
        | _ => Sum.inr none) = _
      rw [hTx]; rfl)
    hStatUnit

theorem composeLifePreferencesKt_addQuickAccessSetting_lambda_0_equiv
    (q : QuickAccessSettingModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_addQuickAccessSetting_lambda_0_prog
        (initPrefJvmState [(0, .ext (.qa q)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "addQuickAccessSetting" [.ext (.qa q)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "addQuickAccessSetting" [.ext (.qa q)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_removeQuickAccessSetting_lambda_0_equiv
    (q : QuickAccessSettingModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_removeQuickAccessSetting_lambda_0_prog
        (initPrefJvmState [(0, .ext (.qa q)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "removeQuickAccessSetting" [.ext (.qa q)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "removeQuickAccessSetting" [.ext (.qa q)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_setDisabledAGSL_lambda_0_equiv
    (b : Bool) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setDisabledAGSL_lambda_0_prog
        (initPrefJvmState [(0, .bool b), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setDisabledAGSL" [.bool b]) :=
  clpe_step_lambda1 rfl (.inr rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setDisabledAGSL" [.bool ((if b then (1 : UInt32) else 0) != 0)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx, clpe_bool_asI32_bne_zero]; rfl) hStatUnit

theorem composeLifePreferencesKt_setDisableOpenGL_lambda_0_equiv
    (b : Bool) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setDisableOpenGL_lambda_0_prog
        (initPrefJvmState [(0, .bool b), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setDisableOpenGL" [.bool b]) :=
  clpe_step_lambda1 rfl (.inr rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setDisableOpenGL" [.bool ((if b then (1 : UInt32) else 0) != 0)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx, clpe_bool_asI32_bne_zero]; rfl) hStatUnit

theorem composeLifePreferencesKt_setDoNotKeepProcess_lambda_0_equiv
    (b : Bool) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setDoNotKeepProcess_lambda_0_prog
        (initPrefJvmState [(0, .bool b), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setDoNotKeepProcess" [.bool b]) :=
  clpe_step_lambda1 rfl (.inr rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setDoNotKeepProcess" [.bool ((if b then (1 : UInt32) else 0) != 0)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx, clpe_bool_asI32_bne_zero]; rfl) hStatUnit

theorem composeLifePreferencesKt_setTouchToolConfig_lambda_0_equiv
    (t : ToolConfigModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setTouchToolConfig_lambda_0_prog
        (initPrefJvmState [(0, .ext (.tool t)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setTouchToolConfig" [.ext (.tool t)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setTouchToolConfig" [.ext (.tool t)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_setStylusToolConfig_lambda_0_equiv
    (t : ToolConfigModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setStylusToolConfig_lambda_0_prog
        (initPrefJvmState [(0, .ext (.tool t)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setStylusToolConfig" [.ext (.tool t)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setStylusToolConfig" [.ext (.tool t)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_setMouseToolConfig_lambda_0_equiv
    (t : ToolConfigModel) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setMouseToolConfig_lambda_0_prog
        (initPrefJvmState [(0, .ext (.tool t)), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setMouseToolConfig" [.ext (.tool t)]) :=
  clpe_step_lambda1 rfl (.inl rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setMouseToolConfig" [.ext (.tool t)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx]; rfl) hStatUnit

theorem composeLifePreferencesKt_setCompletedClipboardWatchingOnboarding_lambda_0_equiv
    (b : Bool) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setCompletedClipboardWatchingOnboarding_lambda_0_prog
        (initPrefJvmState [(0, .bool b), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setCompletedClipboardWatchingOnboarding" [.bool b]) :=
  clpe_step_lambda1 rfl (.inr rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setCompletedClipboardWatchingOnboarding"
            [.bool ((if b then (1 : UInt32) else 0) != 0)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx, clpe_bool_asI32_bne_zero]; rfl) hStatUnit

theorem composeLifePreferencesKt_setEnableClipboardWatching_lambda_0_equiv
    (b : Bool) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setEnableClipboardWatching_lambda_0_prog
        (initPrefJvmState [(0, .bool b), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setEnableClipboardWatching" [.bool b]) :=
  clpe_step_lambda1 rfl (.inr rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setEnableClipboardWatching"
            [.bool ((if b then (1 : UInt32) else 0) != 0)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx, clpe_bool_asI32_bne_zero]; rfl) hStatUnit

theorem composeLifePreferencesKt_setSynchronizePatternCollectionsOnMeteredNetwork_lambda_0_equiv
    (b : Bool) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15
        ComposeLifePreferencesKt_setSynchronizePatternCollectionsOnMeteredNetwork_lambda_0_prog
        (initPrefJvmState [(0, .bool b), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap =
        jh.set txAddr (clpeTransformRecord "setSynchronizePatternCollectionsOnMeteredNetwork" [.bool b]) :=
  clpe_step_lambda1 rfl (.inr rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setSynchronizePatternCollectionsOnMeteredNetwork"
            [.bool ((if b then (1 : UInt32) else 0) != 0)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx, clpe_bool_asI32_bne_zero]; rfl) hStatUnit

theorem composeLifePreferencesKt_setPatternCollectionsSynchronizationPeriod_lambda_0_equiv
    (expected : Option (PrefSessionValue String))
    (newVal : PrefSessionValue String)
    (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15
        ComposeLifePreferencesKt_setPatternCollectionsSynchronizationPeriod_lambda_0_prog
        (initPrefJvmState [(0, optSvPeriodToVal expected), (1, .ext (.svPeriod newVal)), (2, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr
        (clpeTransformRecord "setPatternCollectionsSynchronizationPeriod"
          [optSvPeriodToVal expected, .ext (.svPeriod newVal)]) :=
  clpe_step_lambda2 rfl (fun locs => by
    cases expected with
    | none =>
      change (match jh.get? txAddr with
        | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
          Sum.inl (some (JvmState.mk 7 [] locs
            (jh.set txAddr (clpeTransformRecord "setPatternCollectionsSynchronizationPeriod"
              [.null, .ext (.svPeriod newVal)])) ()))
        | _ => Sum.inr none) = _
      rw [hTx]; rfl
    | some ev =>
      change (match jh.get? txAddr with
        | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
          Sum.inl (some (JvmState.mk 7 [] locs
            (jh.set txAddr (clpeTransformRecord "setPatternCollectionsSynchronizationPeriod"
              [.ext (.svPeriod ev), .ext (.svPeriod newVal)])) ()))
        | _ => Sum.inr none) = _
      rw [hTx]; rfl)
    hStatUnit

theorem composeLifePreferencesKt_setEnableWindowShapeClipping_lambda_0_equiv
    (b : Bool) (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setEnableWindowShapeClipping_lambda_0_prog
        (initPrefJvmState [(0, .bool b), (1, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr (clpeTransformRecord "setEnableWindowShapeClipping" [.bool b]) :=
  clpe_step_lambda1 rfl (.inr rfl) (fun locs => by
    change (match jh.get? txAddr with
      | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
        Sum.inl (some (JvmState.mk 6 [] locs
          (jh.set txAddr (clpeTransformRecord "setEnableWindowShapeClipping"
            [.bool ((if b then (1 : UInt32) else 0) != 0)])) ()))
      | _ => Sum.inr none) = _
    rw [hTx, clpe_bool_asI32_bne_zero]; rfl) hStatUnit

theorem composeLifePreferencesKt_setCellStatePruningPeriod_lambda_0_equiv
    (expected : Option (PrefSessionValue String))
    (newVal : PrefSessionValue String)
    (txAddr : Nat) (fields : List (String × PVal))
    (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hTx : jh.get? txAddr = some (.instance clpeClsTransform fields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes (clpeBaseHooks env) 15 ComposeLifePreferencesKt_setCellStatePruningPeriod_lambda_0_prog
        (initPrefJvmState [(0, optSvPeriodToVal expected), (1, .ext (.svPeriod newVal)), (2, .heapRef txAddr)] jh) =
        some (.heapRef env.unitAddr, endSt) ∧
      endSt.jvmHeap = jh.set txAddr
        (clpeTransformRecord "setCellStatePruningPeriod"
          [optSvPeriodToVal expected, .ext (.svPeriod newVal)]) :=
  clpe_step_lambda2 rfl (fun locs => by
    cases expected with
    | none =>
      change (match jh.get? txAddr with
        | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
          Sum.inl (some (JvmState.mk 7 [] locs
            (jh.set txAddr (clpeTransformRecord "setCellStatePruningPeriod"
              [.null, .ext (.svPeriod newVal)])) ()))
        | _ => Sum.inr none) = _
      rw [hTx]; rfl
    | some ev =>
      change (match jh.get? txAddr with
        | some (.instance "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" _) =>
          Sum.inl (some (JvmState.mk 7 [] locs
            (jh.set txAddr (clpeTransformRecord "setCellStatePruningPeriod"
              [.ext (.svPeriod ev), .ext (.svPeriod newVal)])) ()))
        | _ => Sum.inr none) = _
      rw [hTx]; rfl)
    hStatUnit

/-! ### Section 4: `ComposeLifePreferencesKt` Suspend Setters (18 methods) -/

private def clpeSetter1RefProg (fnName argName : String) (line : UInt32) (bsmArg indyDesc : String) : List JvmInstr :=
  [ .aload 0, .aload 1,
    .invokedynamic "LambdaMetafactory" bsmArg indyDesc,
    .ldcStr "com.alexvanyo.composelife.preferences.ComposeLifePreferencesKt",
    .ldcStr fnName,
    .ldcStr "ComposeLifePreferences.kt",
    .iconst line,
    .iconst 4, .anewarray "java/lang/Object",
    .dup, .iconst 0, .ldcStr ("$this$" ++ fnName), .aastore,
    .dup, .iconst 1, .aload 0, .aastore,
    .dup, .iconst 2, .ldcStr argName, .aastore,
    .dup, .iconst 3, .aload 1, .aastore,
    .aload 2,
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
      "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
    .invokeinterface clpeClsPrefs "update"
      "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
    .dup,
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;",
    .if_acmpne 32,
    .areturn,
    .pop,
    .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;",
    .areturn ]

private def clpeSetter1BoolProg (fnName argName : String) (line : UInt32) (bsmArg indyDesc : String) : List JvmInstr :=
  [ .aload 0, .iload 1,
    .invokedynamic "LambdaMetafactory" bsmArg indyDesc,
    .ldcStr "com.alexvanyo.composelife.preferences.ComposeLifePreferencesKt",
    .ldcStr fnName,
    .ldcStr "ComposeLifePreferences.kt",
    .iconst line,
    .iconst 4, .anewarray "java/lang/Object",
    .dup, .iconst 0, .ldcStr ("$this$" ++ fnName), .aastore,
    .dup, .iconst 1, .aload 0, .aastore,
    .dup, .iconst 2, .ldcStr argName, .aastore,
    .dup, .iconst 3, .iload 1,
    .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;",
    .aastore,
    .aload 2,
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
      "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
    .invokeinterface clpeClsPrefs "update"
      "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
    .dup,
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;",
    .if_acmpne 33,
    .areturn,
    .pop,
    .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;",
    .areturn ]

private def clpeSetter2Prog (fnName : String) (line : UInt32) (bsmArg indyDesc : String) : List JvmInstr :=
  [ .aload 0, .aload 1, .aload 2,
    .invokedynamic "LambdaMetafactory" bsmArg indyDesc,
    .ldcStr "com.alexvanyo.composelife.preferences.ComposeLifePreferencesKt",
    .ldcStr fnName,
    .ldcStr "ComposeLifePreferences.kt",
    .iconst line,
    .iconst 6, .anewarray "java/lang/Object",
    .dup, .iconst 0, .ldcStr ("$this$" ++ fnName), .aastore,
    .dup, .iconst 1, .aload 0, .aastore,
    .dup, .iconst 2, .ldcStr "expected", .aastore,
    .dup, .iconst 3, .aload 1, .aastore,
    .dup, .iconst 4, .ldcStr "newValue", .aastore,
    .dup, .iconst 5, .aload 2, .aastore,
    .aload 3,
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
      "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
    .invokeinterface clpeClsPrefs "update"
      "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
    .dup,
    .invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;",
    .if_acmpne 41,
    .areturn,
    .pop,
    .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;",
    .areturn ]

private theorem clpe_step_setter_tail
    {prog lamProg : List JvmInstr} {bsmArg indyDesc : String}
    {arity fuel uPc prefsAddr fnAddr : Nat} {contVal : PVal}
    {locs : Nat → PVal} {txFields : List (String × PVal)} {recObj : HeapObj PrefExt}
    {env : ClpeEnv} {jhArr : JvmHeap PrefExt}
    (hfuel : 8 ≤ fuel)
    (hf0 : prog[uPc]? = some (.invokeinterface clpeClsPrefs "update"
      "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"))
    (hf1 : prog[uPc + 1]? = some .dup)
    (hf2 : prog[uPc + 2]? = some (.invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;"))
    (hf3 : prog[uPc + 3]? = some (.if_acmpne (uPc + 5)))
    (hf4 : prog[uPc + 4]? = some .areturn)
    (hf5 : prog[uPc + 5]? = some .pop)
    (hf6 : prog[uPc + 6]? = some (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;"))
    (hf7 : prog[uPc + 7]? = some .areturn)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jhArr.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jhArr.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hUpdateOk : env.suspendUpdate = false →
      stepInstr (clpeSetterHooks env bsmArg indyDesc arity lamProg)
        (.invokeinterface clpeClsPrefs "update"
          "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨uPc, [contVal, .heapRef fnAddr, .heapRef prefsAddr], locs, jhArr, ()⟩ =
        .inl (some ⟨uPc + 1, [.heapRef env.unitAddr], locs, jhArr.set env.transformAddr recObj, ()⟩)) :
    ∃ endSt,
      runJvmRes (clpeSetterHooks env bsmArg indyDesc arity lamProg) fuel prog
        ⟨uPc, [contVal, .heapRef fnAddr, .heapRef prefsAddr], locs, jhArr, ()⟩ =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false → endSt.jvmHeap.get? env.transformAddr = some recObj) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := clpeSetterHooks env bsmArg indyDesc arity lamProg
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true env.suspendUpdate)) (fun hSusp => ?_) (fun hSusp => ?_)
  · let jh2 := jhArr.set env.transformAddr recObj
    have hUpdate := hUpdateOk hSusp
    have hGetSusp : stepInstr hooks
        (.invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;")
        ⟨uPc + 2, [.heapRef env.unitAddr, .heapRef env.unitAddr], locs, jh2, ()⟩ =
        .inl (some ⟨uPc + 3, [.heapRef env.suspAddr, .heapRef env.unitAddr, .heapRef env.unitAddr], locs, jh2, ()⟩) := rfl
    have hStatUnit2 : jh2.getStatic? "kotlin/Unit" "INSTANCE" = none := by
      rw [clpe_jvmHeap_getStatic?_set]; exact hStatUnit
    have hRefNe : JvmVal.refEq? hooks.beqRefExt (.heapRef env.unitAddr) (.heapRef env.suspAddr)
        hooks.extDisjointFromHeap = some false := by
      change some (env.unitAddr == env.suspAddr) = some false
      rw [beq_eq_false_iff_ne.mpr hUnitNeSusp]
    refine ⟨⟨uPc + 7, [.heapRef env.unitAddr], locs, jh2, ()⟩, ?_, fun _ => clpe_jvmHeap_get?_set_self hTx⟩
    rw [hSusp]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show k + 8 = (k + 7) + 1 by omega, clpe_runJvmRes_step_inl (fuel := k + 7) hf0 rfl hUpdate]
    rw [show k + 7 = (k + 6) + 1 by omega, clpe_step_dup (fuel := k + 6) (pc' := uPc + 2) hf1 (hpc := by omega)]
    rw [show k + 6 = (k + 5) + 1 by omega, clpe_runJvmRes_step_inl (fuel := k + 5) hf2 rfl hGetSusp]
    rw [show k + 5 = (k + 4) + 1 by omega, clpe_runJvmRes_step_if_acmpne_false (fuel := k + 4) (target := uPc + 5) hf3 hRefNe]
    rw [show k + 4 = (k + 3) + 1 by omega, clpe_step_pop (fuel := k + 3) (pc' := uPc + 6) hf5 (hpc := by omega)]
    rw [show k + 3 = (k + 2) + 1 by omega, clpe_step_getstatic_none (fuel := k + 2) (pc' := uPc + 7) (v := .heapRef env.unitAddr) hf6 hStatUnit2 rfl (hpc := by omega)]
    rw [show k + 2 = (k + 1) + 1 by omega]
    exact clpe_step_areturn (fuel := k + 1) hf7
  · have hUpdate : stepInstr hooks
        (.invokeinterface clpeClsPrefs "update"
          "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨uPc, [contVal, .heapRef fnAddr, .heapRef prefsAddr], locs, jhArr, ()⟩ =
        .inl (some ⟨uPc + 1, [.heapRef env.suspAddr], locs, jhArr, ()⟩) := by
      change (if env.suspendUpdate = true then
        Sum.inl (some (JvmState.mk (uPc + 1) [.heapRef env.suspAddr] locs jhArr ())) else _) = _
      rw [hSusp]; simp only [↓reduceIte]
    have hGetSusp : stepInstr hooks
        (.invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;")
        ⟨uPc + 2, [.heapRef env.suspAddr, .heapRef env.suspAddr], locs, jhArr, ()⟩ =
        .inl (some ⟨uPc + 3, [.heapRef env.suspAddr, .heapRef env.suspAddr, .heapRef env.suspAddr], locs, jhArr, ()⟩) := rfl
    refine ⟨⟨uPc + 4, [.heapRef env.suspAddr], locs, jhArr, ()⟩, ?_, fun hf => by rw [hSusp] at hf; contradiction⟩
    rw [hSusp]; simp only [↓reduceIte]
    rw [show k + 8 = (k + 7) + 1 by omega, clpe_runJvmRes_step_inl (fuel := k + 7) hf0 rfl hUpdate]
    rw [show k + 7 = (k + 6) + 1 by omega, clpe_step_dup (fuel := k + 6) (pc' := uPc + 2) hf1 (hpc := by omega)]
    rw [show k + 6 = (k + 5) + 1 by omega, clpe_runJvmRes_step_inl (fuel := k + 5) hf2 rfl hGetSusp]
    rw [show k + 5 = (k + 4) + 1 by omega, clpe_runJvmRes_step_if_acmpne_true (fuel := k + 4) (target := uPc + 5) hf3
      (by change some (env.suspAddr == env.suspAddr) = some true; rw [beq_self_eq_true])]
    rw [show k + 4 = (k + 3) + 1 by omega]
    exact clpe_step_areturn (fuel := k + 3) hf4

private theorem clpe_step_setter1_ref
    {prog lamProg : List JvmInstr} {fnName argName bsmArg indyDesc op : String} {line : UInt32}
    {argVal contVal : PVal} {prefsAddr : Nat} {txFields : List (String × PVal)}
    {env : ClpeEnv} {jh : JvmHeap PrefExt}
    (hprog : prog = clpeSetter1RefProg fnName argName line bsmArg indyDesc)
    (hArgCompat : ∀ (h : JvmHooks PrefExt Unit) (jx : JvmHeap PrefExt),
      isArrayElemCompat h jx "java/lang/Object" argVal = true)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hLam : ∀ (jh1 : JvmHeap PrefExt),
      jh1.get? env.transformAddr = some (.instance clpeClsTransform txFields) →
      jh1.getStatic? "kotlin/Unit" "INSTANCE" = none →
      ∃ endLam,
        runJvmRes (clpeBaseHooks env) 15 lamProg
          (initPrefJvmState [(0, argVal), (1, .heapRef env.transformAddr)] jh1) =
          some (.heapRef env.unitAddr, endLam) ∧
        endLam.jvmHeap = jh1.set env.transformAddr (clpeTransformRecord op [argVal])) :
    ∃ endSt,
      runJvmRes (clpeSetterHooks env bsmArg indyDesc 1 lamProg) 50 prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, argVal), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord op [argVal])) := by
  subst hprog
  rcases hPrefs with ⟨prefsObj, hPrefsGet⟩
  let hooks := clpeSetterHooks env bsmArg indyDesc 1 lamProg
  let locs := (initPrefJvmState [(0, .heapRef prefsAddr), (1, argVal), (2, contVal)] jh).locals
  let fnAddr := jh.objects.size
  let fnObj : HeapObj PrefExt := .instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", argVal)]
  let jh1 := (jh.alloc fnObj).2
  let arrObj : HeapObj PrefExt := .objArray "java/lang/Object" #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str argName, argVal]
  let jhArr := (jh1.alloc arrObj).2
  have hGetFn1 : jh1.get? fnAddr = some fnObj := jvmHeap_get?_alloc_self jh fnObj
  have hGetFn : jhArr.get? fnAddr = some fnObj := clpe_jvmHeap_get?_alloc_of_some hGetFn1
  have hTxArr : jhArr.get? env.transformAddr = some (.instance clpeClsTransform txFields) :=
    clpe_jvmHeap_get?_alloc_of_some (clpe_jvmHeap_get?_alloc_of_some hTx)
  have hPrefs1 : jh1.get? prefsAddr = some prefsObj := clpe_jvmHeap_get?_alloc_of_some hPrefsGet
  have hPrefsCompat : ∀ o, isArrayElemCompat hooks (jh1.alloc o).2 "java/lang/Object" (.heapRef prefsAddr) = true := by
    intro o; unfold isArrayElemCompat; dsimp only; rw [clpe_jvmHeap_get?_alloc_of_some hPrefs1]; rfl
  have hStepIndy : stepInstr hooks (.invokedynamic "LambdaMetafactory" bsmArg indyDesc)
      ⟨2, [argVal, .heapRef prefsAddr], locs, jh, ()⟩ =
      .inl (some ⟨3, [.heapRef fnAddr, .heapRef prefsAddr], locs, jh1, ()⟩) := by
    change (if (indyDesc == indyDesc) = true then
      let (a, h') := jh.alloc (.instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", argVal)])
      Sum.inl (some (JvmState.mk 3 [.heapRef a, .heapRef prefsAddr] locs h' ()))
      else Sum.inr none) = _
    rw [beq_self_eq_true]; simp only [↓reduceIte]; rfl
  have hPrefix :
      runJvmRes hooks 50 (clpeSetter1RefProg fnName argName line bsmArg indyDesc)
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, argVal), (2, contVal)] jh) =
      runJvmRes hooks 23 (clpeSetter1RefProg fnName argName line bsmArg indyDesc)
        ⟨27, [contVal, .heapRef fnAddr, .heapRef prefsAddr], locs, jhArr, ()⟩ := by
    change runJvmRes hooks 50 (clpeSetter1RefProg fnName argName line bsmArg indyDesc) ⟨0, [], locs, jh, ()⟩ = _
    rw [clpe_step_aload (fuel := 49) (pc' := 1) (locs := locs) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_aload (fuel := 48) (pc' := 2) (locs := locs) (v := argVal) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokedynamic "LambdaMetafactory" bsmArg indyDesc) rfl rfl hStepIndy]
    rw [clpe_step_ldcStr (fuel := 46) (pc' := 4) rfl]
    rw [clpe_step_ldcStr (fuel := 45) (pc' := 5) rfl]
    rw [clpe_step_ldcStr (fuel := 44) (pc' := 6) rfl]
    rw [clpe_step_iconst (fuel := 43) (pc' := 7) rfl]
    rw [clpe_step_iconst (fuel := 42) (pc' := 8) rfl]
    rw [clpe_step_anewarray (fuel := 41) (pc' := 9) (arr := #[.null, .null, .null, .null]) rfl]
    rw [clpe_step_dup (fuel := 40) (pc' := 10) rfl]
    rw [clpe_step_iconst (fuel := 39) (pc' := 11) rfl]
    rw [clpe_step_ldcStr (fuel := 38) (pc' := 12) rfl]
    rw [clpe_step_aastore_obj (fuel := 37) (pc' := 13) (elems' := #[.str ("$this$" ++ fnName), .null, .null, .null])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 36) (pc' := 14) rfl]
    rw [clpe_step_iconst (fuel := 35) (pc' := 15) rfl]
    rw [clpe_step_aload (fuel := 34) (pc' := 16) (locs := locs) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_aastore_obj (fuel := 33) (pc' := 17) (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .null, .null])
      rfl (hPrefsCompat _) (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 32) (pc' := 18) rfl]
    rw [clpe_step_iconst (fuel := 31) (pc' := 19) rfl]
    rw [clpe_step_ldcStr (fuel := 30) (pc' := 20) rfl]
    rw [clpe_step_aastore_obj (fuel := 29) (pc' := 21) (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str argName, .null])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 28) (pc' := 22) rfl]
    rw [clpe_step_iconst (fuel := 27) (pc' := 23) rfl]
    rw [clpe_step_aload (fuel := 26) (pc' := 24) (locs := locs) (v := argVal) rfl rfl]
    rw [clpe_step_aastore_obj (fuel := 25) (pc' := 25) (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str argName, argVal])
      rfl (hArgCompat _ _) (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_aload (fuel := 24) (pc' := 26) (locs := locs) (v := contVal) rfl rfl]
    exact clpe_step_wrapContinuation (fuel := 23) (pc' := 27) rfl hCont
  obtain ⟨endSt, hTail, hPost⟩ := clpe_step_setter_tail
    (prog := clpeSetter1RefProg fnName argName line bsmArg indyDesc)
    (uPc := 27) (fuel := 23) (fnAddr := fnAddr)
    (recObj := clpeTransformRecord op [argVal]) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
    hUnitNeSusp hTxArr hStatUnit (fun hSusp => by
      obtain ⟨endLam, hLamRun, hLamHeap⟩ := hLam jhArr hTxArr hStatUnit
      change (if env.suspendUpdate = true then
        Sum.inl (some (JvmState.mk 28 [.heapRef env.suspAddr] locs jhArr ()))
        else match jhArr.get? fnAddr with
          | some (.instance "kotlin/jvm/functions/Function1" [("target", .str b), ("cap0", c0)]) =>
            if (b == bsmArg) = true then
              match runJvmRes (clpeBaseHooks env) 15 lamProg
                  (initPrefJvmState [(0, c0), (1, .heapRef env.transformAddr)] jhArr) with
              | some (rv, es) => Sum.inl (some (JvmState.mk 28 [rv] locs es.jvmHeap ()))
              | none => Sum.inr none
            else Sum.inr none
          | some (.instance "kotlin/jvm/functions/Function1" [("target", .str b), ("cap0", c0), ("cap1", c1)]) =>
            if (b == bsmArg) = true then
              match runJvmRes (clpeBaseHooks env) 15 lamProg
                  (initPrefJvmState [(0, c0), (1, c1), (2, .heapRef env.transformAddr)] jhArr) with
              | some (rv, es) => Sum.inl (some (JvmState.mk 28 [rv] locs es.jvmHeap ()))
              | none => Sum.inr none
            else Sum.inr none
          | _ => Sum.inr none) = _
      rw [hSusp]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hGetFn]; dsimp only [fnObj]
      change (if (bsmArg == bsmArg) = true then
        match runJvmRes (clpeBaseHooks env) 15 lamProg
            (initPrefJvmState [(0, argVal), (1, .heapRef env.transformAddr)] jhArr) with
        | some (rv, es) => Sum.inl (some (JvmState.mk 28 [rv] locs es.jvmHeap ()))
        | none => Sum.inr none
        else Sum.inr none) = _
      rw [beq_self_eq_true]; simp only [↓reduceIte]
      rw [hLamRun]; dsimp only; rw [hLamHeap])
  exact ⟨endSt, hPrefix.trans hTail, hPost⟩

private theorem clpe_step_setter1_bool
    {prog lamProg : List JvmInstr} {fnName argName bsmArg indyDesc op : String} {line : UInt32}
    {b : Bool} {contVal : PVal} {prefsAddr : Nat} {txFields : List (String × PVal)}
    {env : ClpeEnv} {jh : JvmHeap PrefExt}
    (hprog : prog = clpeSetter1BoolProg fnName argName line bsmArg indyDesc)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hLam : ∀ (jh1 : JvmHeap PrefExt),
      jh1.get? env.transformAddr = some (.instance clpeClsTransform txFields) →
      jh1.getStatic? "kotlin/Unit" "INSTANCE" = none →
      ∃ endLam,
        runJvmRes (clpeBaseHooks env) 15 lamProg
          (initPrefJvmState [(0, .bool b), (1, .heapRef env.transformAddr)] jh1) =
          some (.heapRef env.unitAddr, endLam) ∧
        endLam.jvmHeap = jh1.set env.transformAddr (clpeTransformRecord op [.bool b])) :
    ∃ endSt,
      runJvmRes (clpeSetterHooks env bsmArg indyDesc 1 lamProg) 50 prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord op [.bool b])) := by
  subst hprog
  rcases hPrefs with ⟨prefsObj, hPrefsGet⟩
  let hooks := clpeSetterHooks env bsmArg indyDesc 1 lamProg
  let locs := (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh).locals
  let fnAddr := jh.objects.size
  let fnObj : HeapObj PrefExt := .instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", .bool b)]
  let jh1 := (jh.alloc fnObj).2
  let jhA3 := (jh1.alloc (.objArray "java/lang/Object" #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str argName, .null])).2
  let arrObj : HeapObj PrefExt := .objArray "java/lang/Object" #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str argName, .boxedBool b]
  let jhArr := (jh1.alloc arrObj).2
  have hGetFn1 : jh1.get? fnAddr = some fnObj := jvmHeap_get?_alloc_self jh fnObj
  have hGetFn : jhArr.get? fnAddr = some fnObj := clpe_jvmHeap_get?_alloc_of_some hGetFn1
  have hTxArr : jhArr.get? env.transformAddr = some (.instance clpeClsTransform txFields) :=
    clpe_jvmHeap_get?_alloc_of_some (clpe_jvmHeap_get?_alloc_of_some hTx)
  have hPrefs1 : jh1.get? prefsAddr = some prefsObj := clpe_jvmHeap_get?_alloc_of_some hPrefsGet
  have hPrefsCompat : ∀ o, isArrayElemCompat hooks (jh1.alloc o).2 "java/lang/Object" (.heapRef prefsAddr) = true := by
    intro o; unfold isArrayElemCompat; dsimp only; rw [clpe_jvmHeap_get?_alloc_of_some hPrefs1]; rfl
  have hStepIndy : stepInstr hooks (.invokedynamic "LambdaMetafactory" bsmArg indyDesc)
      ⟨2, [.bool b, .heapRef prefsAddr], locs, jh, ()⟩ =
      .inl (some ⟨3, [.heapRef fnAddr, .heapRef prefsAddr], locs, jh1, ()⟩) := by
    change (if (indyDesc == indyDesc) = true then
      let (a, h') := jh.alloc (.instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", .bool b)])
      Sum.inl (some (JvmState.mk 3 [.heapRef a, .heapRef prefsAddr] locs h' ()))
      else Sum.inr none) = _
    rw [beq_self_eq_true]; simp only [↓reduceIte]; rfl
  have hBox24 : ∀ stk,
      stepInstr hooks (.invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;")
        ⟨24, .bool b :: stk, locs, jhA3, ()⟩ =
        .inl (some ⟨25, .boxedBool b :: stk, locs, jhA3, ()⟩) := by
    intro stk
    change Sum.inl (some (JvmState.mk 25 (.boxedBool ((if b then (1 : UInt32) else 0) != 0) :: stk) locs jhA3 ())) = _
    rw [clpe_bool_asI32_bne_zero]
  have hPrefix :
      runJvmRes hooks 50 (clpeSetter1BoolProg fnName argName line bsmArg indyDesc)
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
      runJvmRes hooks 22 (clpeSetter1BoolProg fnName argName line bsmArg indyDesc)
        ⟨28, [contVal, .heapRef fnAddr, .heapRef prefsAddr], locs, jhArr, ()⟩ := by
    change runJvmRes hooks 50 (clpeSetter1BoolProg fnName argName line bsmArg indyDesc) ⟨0, [], locs, jh, ()⟩ = _
    rw [clpe_step_aload (fuel := 49) (pc' := 1) (locs := locs) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_iload (fuel := 48) (pc' := 2) (locs := locs) (v := .bool b) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 47)
      (instr := .invokedynamic "LambdaMetafactory" bsmArg indyDesc) rfl rfl hStepIndy]
    rw [clpe_step_ldcStr (fuel := 46) (pc' := 4) rfl]
    rw [clpe_step_ldcStr (fuel := 45) (pc' := 5) rfl]
    rw [clpe_step_ldcStr (fuel := 44) (pc' := 6) rfl]
    rw [clpe_step_iconst (fuel := 43) (pc' := 7) rfl]
    rw [clpe_step_iconst (fuel := 42) (pc' := 8) rfl]
    rw [clpe_step_anewarray (fuel := 41) (pc' := 9) (arr := #[.null, .null, .null, .null]) rfl]
    rw [clpe_step_dup (fuel := 40) (pc' := 10) rfl]
    rw [clpe_step_iconst (fuel := 39) (pc' := 11) rfl]
    rw [clpe_step_ldcStr (fuel := 38) (pc' := 12) rfl]
    rw [clpe_step_aastore_obj (fuel := 37) (pc' := 13) (elems' := #[.str ("$this$" ++ fnName), .null, .null, .null])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 36) (pc' := 14) rfl]
    rw [clpe_step_iconst (fuel := 35) (pc' := 15) rfl]
    rw [clpe_step_aload (fuel := 34) (pc' := 16) (locs := locs) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_aastore_obj (fuel := 33) (pc' := 17) (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .null, .null])
      rfl (hPrefsCompat _) (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 32) (pc' := 18) rfl]
    rw [clpe_step_iconst (fuel := 31) (pc' := 19) rfl]
    rw [clpe_step_ldcStr (fuel := 30) (pc' := 20) rfl]
    rw [clpe_step_aastore_obj (fuel := 29) (pc' := 21) (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str argName, .null])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 28) (pc' := 22) rfl]
    rw [clpe_step_iconst (fuel := 27) (pc' := 23) rfl]
    rw [clpe_step_iload (fuel := 26) (pc' := 24) (locs := locs) (v := .bool b) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 25)
      (instr := .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;") rfl rfl (hBox24 _)]
    rw [clpe_step_aastore_obj (fuel := 24) (pc' := 26) (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str argName, .boxedBool b])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_aload (fuel := 23) (pc' := 27) (locs := locs) (v := contVal) rfl rfl]
    exact clpe_step_wrapContinuation (fuel := 22) (pc' := 28) rfl hCont
  obtain ⟨endSt, hTail, hPost⟩ := clpe_step_setter_tail
    (prog := clpeSetter1BoolProg fnName argName line bsmArg indyDesc)
    (uPc := 28) (fuel := 22) (fnAddr := fnAddr)
    (recObj := clpeTransformRecord op [.bool b]) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
    hUnitNeSusp hTxArr hStatUnit (fun hSusp => by
      obtain ⟨endLam, hLamRun, hLamHeap⟩ := hLam jhArr hTxArr hStatUnit
      change (if env.suspendUpdate = true then
        Sum.inl (some (JvmState.mk 29 [.heapRef env.suspAddr] locs jhArr ()))
        else match jhArr.get? fnAddr with
          | some (.instance "kotlin/jvm/functions/Function1" [("target", .str b'), ("cap0", c0)]) =>
            if (b' == bsmArg) = true then
              match runJvmRes (clpeBaseHooks env) 15 lamProg
                  (initPrefJvmState [(0, c0), (1, .heapRef env.transformAddr)] jhArr) with
              | some (rv, es) => Sum.inl (some (JvmState.mk 29 [rv] locs es.jvmHeap ()))
              | none => Sum.inr none
            else Sum.inr none
          | some (.instance "kotlin/jvm/functions/Function1" [("target", .str b'), ("cap0", c0), ("cap1", c1)]) =>
            if (b' == bsmArg) = true then
              match runJvmRes (clpeBaseHooks env) 15 lamProg
                  (initPrefJvmState [(0, c0), (1, c1), (2, .heapRef env.transformAddr)] jhArr) with
              | some (rv, es) => Sum.inl (some (JvmState.mk 29 [rv] locs es.jvmHeap ()))
              | none => Sum.inr none
            else Sum.inr none
          | _ => Sum.inr none) = _
      rw [hSusp]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hGetFn]; dsimp only [fnObj]
      change (if (bsmArg == bsmArg) = true then
        match runJvmRes (clpeBaseHooks env) 15 lamProg
            (initPrefJvmState [(0, .bool b), (1, .heapRef env.transformAddr)] jhArr) with
        | some (rv, es) => Sum.inl (some (JvmState.mk 29 [rv] locs es.jvmHeap ()))
        | none => Sum.inr none
        else Sum.inr none) = _
      rw [beq_self_eq_true]; simp only [↓reduceIte]
      rw [hLamRun]; dsimp only; rw [hLamHeap])
  exact ⟨endSt, hPrefix.trans hTail, hPost⟩

private theorem clpe_step_setter2
    {prog lamProg : List JvmInstr} {fnName bsmArg indyDesc op : String} {line : UInt32}
    {arg0 arg1 contVal : PVal} {prefsAddr : Nat} {txFields : List (String × PVal)}
    {env : ClpeEnv} {jh : JvmHeap PrefExt}
    (hprog : prog = clpeSetter2Prog fnName line bsmArg indyDesc)
    (hArg0Compat : ∀ (h : JvmHooks PrefExt Unit) (jx : JvmHeap PrefExt),
      isArrayElemCompat h jx "java/lang/Object" arg0 = true)
    (hArg1Compat : ∀ (h : JvmHooks PrefExt Unit) (jx : JvmHeap PrefExt),
      isArrayElemCompat h jx "java/lang/Object" arg1 = true)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hLam : ∀ (jh1 : JvmHeap PrefExt),
      jh1.get? env.transformAddr = some (.instance clpeClsTransform txFields) →
      jh1.getStatic? "kotlin/Unit" "INSTANCE" = none →
      ∃ endLam,
        runJvmRes (clpeBaseHooks env) 15 lamProg
          (initPrefJvmState [(0, arg0), (1, arg1), (2, .heapRef env.transformAddr)] jh1) =
          some (.heapRef env.unitAddr, endLam) ∧
        endLam.jvmHeap = jh1.set env.transformAddr (clpeTransformRecord op [arg0, arg1])) :
    ∃ endSt,
      runJvmRes (clpeSetterHooks env bsmArg indyDesc 2 lamProg) 60 prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, arg0), (2, arg1), (3, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord op [arg0, arg1])) := by
  subst hprog
  rcases hPrefs with ⟨prefsObj, hPrefsGet⟩
  let hooks := clpeSetterHooks env bsmArg indyDesc 2 lamProg
  let locs := (initPrefJvmState [(0, .heapRef prefsAddr), (1, arg0), (2, arg1), (3, contVal)] jh).locals
  let fnAddr := jh.objects.size
  let fnObj : HeapObj PrefExt :=
    .instance "kotlin/jvm/functions/Function1" [("target", .str bsmArg), ("cap0", arg0), ("cap1", arg1)]
  let jh1 := (jh.alloc fnObj).2
  let arrObj : HeapObj PrefExt :=
    .objArray "java/lang/Object" #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str "expected", arg0, .str "newValue", arg1]
  let jhArr := (jh1.alloc arrObj).2
  have hGetFn1 : jh1.get? fnAddr = some fnObj := jvmHeap_get?_alloc_self jh fnObj
  have hGetFn : jhArr.get? fnAddr = some fnObj := clpe_jvmHeap_get?_alloc_of_some hGetFn1
  have hTxArr : jhArr.get? env.transformAddr = some (.instance clpeClsTransform txFields) :=
    clpe_jvmHeap_get?_alloc_of_some (clpe_jvmHeap_get?_alloc_of_some hTx)
  have hPrefs1 : jh1.get? prefsAddr = some prefsObj := clpe_jvmHeap_get?_alloc_of_some hPrefsGet
  have hPrefsCompat : ∀ o, isArrayElemCompat hooks (jh1.alloc o).2 "java/lang/Object" (.heapRef prefsAddr) = true := by
    intro o; unfold isArrayElemCompat; dsimp only; rw [clpe_jvmHeap_get?_alloc_of_some hPrefs1]; rfl
  have hStepIndy : stepInstr hooks (.invokedynamic "LambdaMetafactory" bsmArg indyDesc)
      ⟨3, [arg1, arg0, .heapRef prefsAddr], locs, jh, ()⟩ =
      .inl (some ⟨4, [.heapRef fnAddr, .heapRef prefsAddr], locs, jh1, ()⟩) := by
    change (if (indyDesc == indyDesc) = true then
      let (a, h') := jh.alloc (.instance "kotlin/jvm/functions/Function1"
        [("target", .str bsmArg), ("cap0", arg0), ("cap1", arg1)])
      Sum.inl (some (JvmState.mk 4 [.heapRef a, .heapRef prefsAddr] locs h' ()))
      else Sum.inr none) = _
    rw [beq_self_eq_true]; simp only [↓reduceIte]; rfl
  have hPrefix :
      runJvmRes hooks 60 (clpeSetter2Prog fnName line bsmArg indyDesc)
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, arg0), (2, arg1), (3, contVal)] jh) =
      runJvmRes hooks 24 (clpeSetter2Prog fnName line bsmArg indyDesc)
        ⟨36, [contVal, .heapRef fnAddr, .heapRef prefsAddr], locs, jhArr, ()⟩ := by
    change runJvmRes hooks 60 (clpeSetter2Prog fnName line bsmArg indyDesc) ⟨0, [], locs, jh, ()⟩ = _
    rw [clpe_step_aload (fuel := 59) (pc' := 1) (locs := locs) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_aload (fuel := 58) (pc' := 2) (locs := locs) (v := arg0) rfl rfl]
    rw [clpe_step_aload (fuel := 57) (pc' := 3) (locs := locs) (v := arg1) rfl rfl]
    rw [clpe_runJvmRes_step_inl (fuel := 56)
      (instr := .invokedynamic "LambdaMetafactory" bsmArg indyDesc) rfl rfl hStepIndy]
    rw [clpe_step_ldcStr (fuel := 55) (pc' := 5) rfl]
    rw [clpe_step_ldcStr (fuel := 54) (pc' := 6) rfl]
    rw [clpe_step_ldcStr (fuel := 53) (pc' := 7) rfl]
    rw [clpe_step_iconst (fuel := 52) (pc' := 8) rfl]
    rw [clpe_step_iconst (fuel := 51) (pc' := 9) rfl]
    rw [clpe_step_anewarray (fuel := 50) (pc' := 10) (arr := #[.null, .null, .null, .null, .null, .null]) rfl]
    rw [clpe_step_dup (fuel := 49) (pc' := 11) rfl]
    rw [clpe_step_iconst (fuel := 48) (pc' := 12) rfl]
    rw [clpe_step_ldcStr (fuel := 47) (pc' := 13) rfl]
    rw [clpe_step_aastore_obj (fuel := 46) (pc' := 14)
      (elems' := #[.str ("$this$" ++ fnName), .null, .null, .null, .null, .null])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 45) (pc' := 15) rfl]
    rw [clpe_step_iconst (fuel := 44) (pc' := 16) rfl]
    rw [clpe_step_aload (fuel := 43) (pc' := 17) (locs := locs) (v := .heapRef prefsAddr) rfl rfl]
    rw [clpe_step_aastore_obj (fuel := 42) (pc' := 18)
      (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .null, .null, .null, .null])
      rfl (hPrefsCompat _) (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 41) (pc' := 19) rfl]
    rw [clpe_step_iconst (fuel := 40) (pc' := 20) rfl]
    rw [clpe_step_ldcStr (fuel := 39) (pc' := 21) rfl]
    rw [clpe_step_aastore_obj (fuel := 38) (pc' := 22)
      (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str "expected", .null, .null, .null])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 37) (pc' := 23) rfl]
    rw [clpe_step_iconst (fuel := 36) (pc' := 24) rfl]
    rw [clpe_step_aload (fuel := 35) (pc' := 25) (locs := locs) (v := arg0) rfl rfl]
    rw [clpe_step_aastore_obj (fuel := 34) (pc' := 26)
      (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str "expected", arg0, .null, .null])
      rfl (hArg0Compat _ _) (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 33) (pc' := 27) rfl]
    rw [clpe_step_iconst (fuel := 32) (pc' := 28) rfl]
    rw [clpe_step_ldcStr (fuel := 31) (pc' := 29) rfl]
    rw [clpe_step_aastore_obj (fuel := 30) (pc' := 30)
      (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str "expected", arg0, .str "newValue", .null])
      rfl rfl (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_dup (fuel := 29) (pc' := 31) rfl]
    rw [clpe_step_iconst (fuel := 28) (pc' := 32) rfl]
    rw [clpe_step_aload (fuel := 27) (pc' := 33) (locs := locs) (v := arg1) rfl rfl]
    rw [clpe_step_aastore_obj (fuel := 26) (pc' := 34)
      (elems' := #[.str ("$this$" ++ fnName), .heapRef prefsAddr, .str "expected", arg0, .str "newValue", arg1])
      rfl (hArg1Compat _ _) (jvmHeap_get?_alloc_self jh1 _), clpe_jvmHeap_set_alloc_self]
    rw [clpe_step_aload (fuel := 25) (pc' := 35) (locs := locs) (v := contVal) rfl rfl]
    exact clpe_step_wrapContinuation (fuel := 24) (pc' := 36) rfl hCont
  obtain ⟨endSt, hTail, hPost⟩ := clpe_step_setter_tail
    (prog := clpeSetter2Prog fnName line bsmArg indyDesc)
    (uPc := 36) (fuel := 24) (fnAddr := fnAddr)
    (recObj := clpeTransformRecord op [arg0, arg1]) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
    hUnitNeSusp hTxArr hStatUnit (fun hSusp => by
      obtain ⟨endLam, hLamRun, hLamHeap⟩ := hLam jhArr hTxArr hStatUnit
      change (if env.suspendUpdate = true then
        Sum.inl (some (JvmState.mk 37 [.heapRef env.suspAddr] locs jhArr ()))
        else match jhArr.get? fnAddr with
          | some (.instance "kotlin/jvm/functions/Function1" [("target", .str b), ("cap0", c0)]) =>
            if (b == bsmArg) = true then
              match runJvmRes (clpeBaseHooks env) 15 lamProg
                  (initPrefJvmState [(0, c0), (1, .heapRef env.transformAddr)] jhArr) with
              | some (rv, es) => Sum.inl (some (JvmState.mk 37 [rv] locs es.jvmHeap ()))
              | none => Sum.inr none
            else Sum.inr none
          | some (.instance "kotlin/jvm/functions/Function1" [("target", .str b), ("cap0", c0), ("cap1", c1)]) =>
            if (b == bsmArg) = true then
              match runJvmRes (clpeBaseHooks env) 15 lamProg
                  (initPrefJvmState [(0, c0), (1, c1), (2, .heapRef env.transformAddr)] jhArr) with
              | some (rv, es) => Sum.inl (some (JvmState.mk 37 [rv] locs es.jvmHeap ()))
              | none => Sum.inr none
            else Sum.inr none
          | _ => Sum.inr none) = _
      rw [hSusp]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hGetFn]; dsimp only [fnObj]
      change (if (bsmArg == bsmArg) = true then
        match runJvmRes (clpeBaseHooks env) 15 lamProg
            (initPrefJvmState [(0, arg0), (1, arg1), (2, .heapRef env.transformAddr)] jhArr) with
        | some (rv, es) => Sum.inl (some (JvmState.mk 37 [rv] locs es.jvmHeap ()))
        | none => Sum.inr none
        else Sum.inr none) = _
      rw [beq_self_eq_true]; simp only [↓reduceIte]
      rw [hLamRun]; dsimp only; rw [hLamHeap])
  exact ⟨endSt, hPrefix.trans hTail, hPost⟩

theorem composeLifePreferencesKt_setAlgorithmChoice_equiv
    (prefsAddr : Nat) (a : AlgorithmTypeModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setAlgorithmChoice$lambda$0:(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setAlgorithmChoice_lambda_0_prog)
        50 ComposeLifePreferencesKt_setAlgorithmChoice_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.alg a)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setAlgorithmChoice" [.ext (.alg a)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setAlgorithmChoice_lambda_0_equiv a env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setCurrentShapeType_equiv
    (prefsAddr : Nat) (c : CurrentShapeTypeModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setCurrentShapeType$lambda$0:(Lcom/alexvanyo/composelife/preferences/CurrentShapeType;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/CurrentShapeType;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setCurrentShapeType_lambda_0_prog)
        50 ComposeLifePreferencesKt_setCurrentShapeType_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.shapeType c)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setCurrentShapeType" [.ext (.shapeType c)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setCurrentShapeType_lambda_0_equiv c env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setDarkThemeConfig_equiv
    (prefsAddr : Nat) (d : DarkThemeConfigModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setDarkThemeConfig$lambda$0:(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setDarkThemeConfig_lambda_0_prog)
        50 ComposeLifePreferencesKt_setDarkThemeConfig_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.dark d)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setDarkThemeConfig" [.ext (.dark d)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setDarkThemeConfig_lambda_0_equiv d env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setRoundRectangleConfig_equiv
    (prefsAddr : Nat) (expected : Option (PrefSessionValue RoundRectangleModel))
    (newVal : PrefSessionValue RoundRectangleModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setRoundRectangleConfig$lambda$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/jvm/functions/Function1;"
          2 ComposeLifePreferencesKt_setRoundRectangleConfig_lambda_0_prog)
        60 ComposeLifePreferencesKt_setRoundRectangleConfig_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, optSvRRToVal expected), (2, .ext (.svRR newVal)), (3, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr =
          some (clpeTransformRecord "setRoundRectangleConfig" [optSvRRToVal expected, .ext (.svRR newVal)])) :=
  clpe_step_setter2 rfl (fun _ _ => by cases expected <;> rfl) (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setRoundRectangleConfig_lambda_0_equiv
        expected newVal env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_addQuickAccessSetting_equiv
    (prefsAddr : Nat) (q : QuickAccessSettingModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.addQuickAccessSetting$lambda$0:(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_addQuickAccessSetting_lambda_0_prog)
        50 ComposeLifePreferencesKt_addQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.qa q)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "addQuickAccessSetting" [.ext (.qa q)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_addQuickAccessSetting_lambda_0_equiv q env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_removeQuickAccessSetting_equiv
    (prefsAddr : Nat) (q : QuickAccessSettingModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.removeQuickAccessSetting$lambda$0:(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_removeQuickAccessSetting_lambda_0_prog)
        50 ComposeLifePreferencesKt_removeQuickAccessSetting_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.qa q)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "removeQuickAccessSetting" [.ext (.qa q)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_removeQuickAccessSetting_lambda_0_equiv q env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setDisabledAGSL_equiv
    (prefsAddr : Nat) (b : Bool) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setDisabledAGSL$lambda$0:(ZLcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Z)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setDisabledAGSL_lambda_0_prog)
        50 ComposeLifePreferencesKt_setDisabledAGSL_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setDisabledAGSL" [.bool b])) :=
  clpe_step_setter1_bool rfl hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setDisabledAGSL_lambda_0_equiv b env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setDisableOpenGL_equiv
    (prefsAddr : Nat) (b : Bool) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setDisableOpenGL$lambda$0:(ZLcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Z)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setDisableOpenGL_lambda_0_prog)
        50 ComposeLifePreferencesKt_setDisableOpenGL_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setDisableOpenGL" [.bool b])) :=
  clpe_step_setter1_bool rfl hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setDisableOpenGL_lambda_0_equiv b env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setDoNotKeepProcess_equiv
    (prefsAddr : Nat) (b : Bool) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setDoNotKeepProcess$lambda$0:(ZLcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Z)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setDoNotKeepProcess_lambda_0_prog)
        50 ComposeLifePreferencesKt_setDoNotKeepProcess_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setDoNotKeepProcess" [.bool b])) :=
  clpe_step_setter1_bool rfl hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setDoNotKeepProcess_lambda_0_equiv b env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setTouchToolConfig_equiv
    (prefsAddr : Nat) (t : ToolConfigModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setTouchToolConfig$lambda$0:(Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setTouchToolConfig_lambda_0_prog)
        50 ComposeLifePreferencesKt_setTouchToolConfig_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.tool t)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setTouchToolConfig" [.ext (.tool t)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setTouchToolConfig_lambda_0_equiv t env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setStylusToolConfig_equiv
    (prefsAddr : Nat) (t : ToolConfigModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setStylusToolConfig$lambda$0:(Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setStylusToolConfig_lambda_0_prog)
        50 ComposeLifePreferencesKt_setStylusToolConfig_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.tool t)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setStylusToolConfig" [.ext (.tool t)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setStylusToolConfig_lambda_0_equiv t env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setMouseToolConfig_equiv
    (prefsAddr : Nat) (t : ToolConfigModel) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setMouseToolConfig$lambda$0:(Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/preferences/ToolConfig;)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setMouseToolConfig_lambda_0_prog)
        50 ComposeLifePreferencesKt_setMouseToolConfig_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .ext (.tool t)), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setMouseToolConfig" [.ext (.tool t)])) :=
  clpe_step_setter1_ref rfl (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setMouseToolConfig_lambda_0_equiv t env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setCompletedClipboardWatchingOnboarding_equiv
    (prefsAddr : Nat) (b : Bool) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setCompletedClipboardWatchingOnboarding$lambda$0:(ZLcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Z)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setCompletedClipboardWatchingOnboarding_lambda_0_prog)
        50 ComposeLifePreferencesKt_setCompletedClipboardWatchingOnboarding_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr =
          some (clpeTransformRecord "setCompletedClipboardWatchingOnboarding" [.bool b])) :=
  clpe_step_setter1_bool rfl hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setCompletedClipboardWatchingOnboarding_lambda_0_equiv
        b env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setEnableClipboardWatching_equiv
    (prefsAddr : Nat) (b : Bool) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setEnableClipboardWatching$lambda$0:(ZLcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Z)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setEnableClipboardWatching_lambda_0_prog)
        50 ComposeLifePreferencesKt_setEnableClipboardWatching_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setEnableClipboardWatching" [.bool b])) :=
  clpe_step_setter1_bool rfl hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setEnableClipboardWatching_lambda_0_equiv b env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setSynchronizePatternCollectionsOnMeteredNetwork_equiv
    (prefsAddr : Nat) (b : Bool) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setSynchronizePatternCollectionsOnMeteredNetwork$lambda$0:(ZLcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Z)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setSynchronizePatternCollectionsOnMeteredNetwork_lambda_0_prog)
        50 ComposeLifePreferencesKt_setSynchronizePatternCollectionsOnMeteredNetwork_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr =
          some (clpeTransformRecord "setSynchronizePatternCollectionsOnMeteredNetwork" [.bool b])) :=
  clpe_step_setter1_bool rfl hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setSynchronizePatternCollectionsOnMeteredNetwork_lambda_0_equiv
        b env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setPatternCollectionsSynchronizationPeriod_equiv
    (prefsAddr : Nat) (expected : Option (PrefSessionValue String))
    (newVal : PrefSessionValue String) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setPatternCollectionsSynchronizationPeriod$lambda$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/jvm/functions/Function1;"
          2 ComposeLifePreferencesKt_setPatternCollectionsSynchronizationPeriod_lambda_0_prog)
        60 ComposeLifePreferencesKt_setPatternCollectionsSynchronizationPeriod_prog
        (initPrefJvmState
          [(0, .heapRef prefsAddr), (1, optSvPeriodToVal expected), (2, .ext (.svPeriod newVal)), (3, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr =
          some (clpeTransformRecord "setPatternCollectionsSynchronizationPeriod"
            [optSvPeriodToVal expected, .ext (.svPeriod newVal)])) :=
  clpe_step_setter2 rfl (fun _ _ => by cases expected <;> rfl) (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setPatternCollectionsSynchronizationPeriod_lambda_0_equiv
        expected newVal env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setEnableWindowShapeClipping_equiv
    (prefsAddr : Nat) (b : Bool) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setEnableWindowShapeClipping$lambda$0:(ZLcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Z)Lkotlin/jvm/functions/Function1;"
          1 ComposeLifePreferencesKt_setEnableWindowShapeClipping_lambda_0_prog)
        50 ComposeLifePreferencesKt_setEnableWindowShapeClipping_prog
        (initPrefJvmState [(0, .heapRef prefsAddr), (1, .bool b), (2, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr = some (clpeTransformRecord "setEnableWindowShapeClipping" [.bool b])) :=
  clpe_step_setter1_bool rfl hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setEnableWindowShapeClipping_lambda_0_equiv
        b env.transformAddr txFields env jh1 hTx1 hSU1)

theorem composeLifePreferencesKt_setCellStatePruningPeriod_equiv
    (prefsAddr : Nat) (expected : Option (PrefSessionValue String))
    (newVal : PrefSessionValue String) (contVal : PVal)
    (txFields : List (String × PVal)) (env : ClpeEnv) (jh : JvmHeap PrefExt)
    (hPrefs : ∃ o, jh.get? prefsAddr = some o)
    (hCont : contVal.isNull = false)
    (hUnitNeSusp : env.unitAddr ≠ env.suspAddr)
    (hTx : jh.get? env.transformAddr = some (.instance clpeClsTransform txFields))
    (hStatUnit : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      runJvmRes
        (clpeSetterHooks env
          "REF_invokeStatic com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt.setCellStatePruningPeriod$lambda$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform;)Lkotlin/Unit;"
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/jvm/functions/Function1;"
          2 ComposeLifePreferencesKt_setCellStatePruningPeriod_lambda_0_prog)
        60 ComposeLifePreferencesKt_setCellStatePruningPeriod_prog
        (initPrefJvmState
          [(0, .heapRef prefsAddr), (1, optSvPeriodToVal expected), (2, .ext (.svPeriod newVal)), (3, contVal)] jh) =
        some (if env.suspendUpdate then .heapRef env.suspAddr else .heapRef env.unitAddr, endSt) ∧
      (env.suspendUpdate = false →
        endSt.jvmHeap.get? env.transformAddr =
          some (clpeTransformRecord "setCellStatePruningPeriod"
            [optSvPeriodToVal expected, .ext (.svPeriod newVal)])) :=
  clpe_step_setter2 rfl (fun _ _ => by cases expected <;> rfl) (fun _ _ => rfl) hPrefs hCont hUnitNeSusp hTx hStatUnit
    (fun jh1 hTx1 hSU1 =>
      composeLifePreferencesKt_setCellStatePruningPeriod_lambda_0_equiv
        expected newVal env.transformAddr txFields env jh1 hTx1 hSU1)

end Preferences.KotlinJvmVerification
