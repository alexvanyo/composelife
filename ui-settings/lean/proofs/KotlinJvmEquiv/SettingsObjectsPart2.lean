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
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

/-! ### Specification model for the second batch of `Setting` singleton objects -/

/-- Pure specification of the 7 `Setting` singleton data objects verified in Part 2. -/
inductive SettingObjPart2Kind where
  | disableOpenGL
  | doNotKeepProcess
  | enableClipboardWatching
  | enableWindowShapeClipping
  | patternCollectionSources
  | patternCollectionsSynchronizationPeriod
  | synchronizePatternCollectionsOnMeteredNetwork
  deriving DecidableEq, Repr, Inhabited

def SettingObjPart2Kind.className : SettingObjPart2Kind → String
  | .disableOpenGL =>
      "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL"
  | .doNotKeepProcess =>
      "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess"
  | .enableClipboardWatching =>
      "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching"
  | .enableWindowShapeClipping =>
      "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping"
  | .patternCollectionSources =>
      "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources"
  | .patternCollectionsSynchronizationPeriod =>
      "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod"
  | .synchronizePatternCollectionsOnMeteredNetwork =>
      "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork"

def SettingObjPart2Kind.toString : SettingObjPart2Kind → String
  | .disableOpenGL => "DisableOpenGL"
  | .doNotKeepProcess => "DoNotKeepProcess"
  | .enableClipboardWatching => "EnableClipboardWatching"
  | .enableWindowShapeClipping => "EnableWindowShapeClipping"
  | .patternCollectionSources => "PatternCollectionSources"
  | .patternCollectionsSynchronizationPeriod => "PatternCollectionsSynchronizationPeriod"
  | .synchronizePatternCollectionsOnMeteredNetwork => "SynchronizePatternCollectionsOnMeteredNetwork"

def SettingObjPart2Kind.hashCode : SettingObjPart2Kind → UInt32
  | .disableOpenGL => 172958472
  | .doNotKeepProcess => 4187137233
  | .enableClipboardWatching => 1646630199
  | .enableWindowShapeClipping => 3821574849
  | .patternCollectionSources => 3637801881
  | .patternCollectionsSynchronizationPeriod => 3849965421
  | .synchronizePatternCollectionsOnMeteredNetwork => 1662907307

def SettingObjPart2Kind.categoryClassName : SettingObjPart2Kind → String
  | .disableOpenGL =>
      "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"
  | .doNotKeepProcess =>
      "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"
  | .enableClipboardWatching =>
      "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"
  | .enableWindowShapeClipping =>
      "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"
  | .patternCollectionSources =>
      "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections"
  | .patternCollectionsSynchronizationPeriod =>
      "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections"
  | .synchronizePatternCollectionsOnMeteredNetwork =>
      "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections"

def SettingObjPart2Kind.quickAccessClassName? : SettingObjPart2Kind → Option String
  | .disableOpenGL =>
      some "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL"
  | .doNotKeepProcess =>
      some "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess"
  | .enableClipboardWatching =>
      some "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching"
  | .enableWindowShapeClipping =>
      some "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping"
  | .patternCollectionSources =>
      none
  | .patternCollectionsSynchronizationPeriod =>
      some "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod"
  | .synchronizePatternCollectionsOnMeteredNetwork =>
      some "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork"

/-- Canonical heap address for each `Setting` singleton in `settingObjPart2InitHeap`. -/
def SettingObjPart2Kind.heapAddr : SettingObjPart2Kind → Nat
  | .disableOpenGL => 0
  | .doNotKeepProcess => 1
  | .enableClipboardWatching => 2
  | .enableWindowShapeClipping => 3
  | .patternCollectionSources => 4
  | .patternCollectionsSynchronizationPeriod => 5
  | .synchronizePatternCollectionsOnMeteredNetwork => 6

/-- Canonical heap address for each `Setting`'s `SettingsCategory` singleton in `settingObjPart2InitHeap`. -/
def SettingObjPart2Kind.categoryHeapAddr : SettingObjPart2Kind → Nat
  | .disableOpenGL => 7
  | .doNotKeepProcess => 7
  | .enableClipboardWatching => 7
  | .enableWindowShapeClipping => 7
  | .patternCollectionSources => 8
  | .patternCollectionsSynchronizationPeriod => 8
  | .synchronizePatternCollectionsOnMeteredNetwork => 8

/-- Canonical heap address for each `Setting`'s `QuickAccessSetting` singleton in `settingObjPart2InitHeap`. -/
def SettingObjPart2Kind.quickAccessHeapAddr? : SettingObjPart2Kind → Option Nat
  | .disableOpenGL => some 9
  | .doNotKeepProcess => some 10
  | .enableClipboardWatching => some 11
  | .enableWindowShapeClipping => some 12
  | .patternCollectionSources => none
  | .patternCollectionsSynchronizationPeriod => some 13
  | .synchronizePatternCollectionsOnMeteredNetwork => some 14

/-- Canonical duplicate instance heap address for testing the `equals` instanceof-different-ref path. -/
def SettingObjPart2Kind.dupHeapAddr : SettingObjPart2Kind → Nat
  | .disableOpenGL => 15
  | .doNotKeepProcess => 16
  | .enableClipboardWatching => 17
  | .enableWindowShapeClipping => 18
  | .patternCollectionSources => 19
  | .patternCollectionsSynchronizationPeriod => 20
  | .synchronizePatternCollectionsOnMeteredNetwork => 21

def SettingObjPart2Kind.serialName (k : SettingObjPart2Kind) : String :=
  "com.alexvanyo.composelife.ui.settings.Setting." ++ k.toString

def SettingObjPart2Kind.serializerLam (k : SettingObjPart2Kind) : String :=
  "REF_invokeStatic " ++ k.className ++ "._init_$_anonymous_:()Lkotlinx/serialization/KSerializer;"

/-! ### Domain extension, heap, and hooks for Part 2 `Setting` objects -/

inductive SettingObjPart2Ext where
  | lazyThreadSafetyMode (mode : String)
  | fn0 (target : String)
  | lazy (target : String)
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

structure SettingObjPart2Heap where
  deriving DecidableEq, Repr, Inhabited

abbrev SettingObjPart2Val := Jvm.JvmVal SettingObjPart2Ext

private def sop2SettingCls : String :=
  "com/alexvanyo/composelife/ui/settings/Setting"
private def sop2SettingsCatCls : String :=
  "com/alexvanyo/composelife/ui/settings/SettingsCategory"
private def sop2CatFeatureFlagsCls : String :=
  "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"
private def sop2CatPatternCollectionsCls : String :=
  "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections"
private def sop2QuickAccessCls : String :=
  "com/alexvanyo/composelife/preferences/QuickAccessSetting"
private def sop2QaDisableOpenGLCls : String :=
  "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL"
private def sop2QaDoNotKeepProcessCls : String :=
  "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess"
private def sop2QaEnableClipboardWatchingCls : String :=
  "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching"
private def sop2QaEnableWindowShapeClippingCls : String :=
  "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping"
private def sop2QaPatternCollectionsSyncPeriodCls : String :=
  "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod"
private def sop2QaSyncPatternCollectionsOnMeteredCls : String :=
  "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork"

private def sop2IsSubtypeOf (a b : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf a b ||
  ((a == SettingObjPart2Kind.disableOpenGL.className ||
    a == SettingObjPart2Kind.doNotKeepProcess.className ||
    a == SettingObjPart2Kind.enableClipboardWatching.className ||
    a == SettingObjPart2Kind.enableWindowShapeClipping.className ||
    a == SettingObjPart2Kind.patternCollectionSources.className ||
    a == SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className ||
    a == SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className) &&
    b == sop2SettingCls) ||
  ((a == sop2CatFeatureFlagsCls || a == sop2CatPatternCollectionsCls) &&
    b == sop2SettingsCatCls) ||
  ((a == sop2QaDisableOpenGLCls ||
    a == sop2QaDoNotKeepProcessCls ||
    a == sop2QaEnableClipboardWatchingCls ||
    a == sop2QaEnableWindowShapeClippingCls ||
    a == sop2QaPatternCollectionsSyncPeriodCls ||
    a == sop2QaSyncPatternCollectionsOnMeteredCls) &&
    b == sop2QuickAccessCls) ||
  (a == "kotlinx/serialization/internal/ObjectSerializer" && b == "kotlinx/serialization/KSerializer")

private def settingObjPart2BaseHooks : Jvm.JvmHooks SettingObjPart2Ext SettingObjPart2Heap where
  isSubtypeOf := sop2IsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  stepNewClass := fun st cls =>
    let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh1 })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.ext (.lazyThreadSafetyMode "PUBLICATION"))
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlinx/serialization/internal/ObjectSerializer", "<init>",
        "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
        .heapRef annAddr :: objVal :: .str serialName :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, st.jvmHeap.get? annAddr with
      | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _),
        some (.objArray "java/lang/annotation/Annotation" annElems) =>
        let jh' := st.jvmHeap.set addr
          (.instance "kotlinx/serialization/internal/ObjectSerializer"
            [("serialName", .str serialName), ("objectInstance", objVal),
             ("annotationCount", .i32 annElems.size.toUInt32)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: .ext (.lazyThreadSafetyMode _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazy target) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg desc =>
    if bsmKind == "LambdaMetafactory" && desc == "()Lkotlin/jvm/functions/Function0;" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: st.stack })
    else .inr none

private def runSop2Call (hooks : Jvm.JvmHooks SettingObjPart2Ext SettingObjPart2Heap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × SettingObjPart2Val))
    (st : Jvm.JvmState SettingObjPart2Ext SettingObjPart2Heap) (rest : List SettingObjPart2Val) :
    Option (Jvm.JvmState SettingObjPart2Ext SettingObjPart2Heap) ⊕ Option SettingObjPart2Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (Jvm.initJvmState slots .null st.heap st.jvmHeap) with
  | some (v, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
  | none => .inr none

private def runSop2BaseInit (prog : List Jvm.JvmInstr) (addr : Nat)
    (st : Jvm.JvmState SettingObjPart2Ext SettingObjPart2Heap) (rest : List SettingObjPart2Val) :
    Option (Jvm.JvmState SettingObjPart2Ext SettingObjPart2Heap) ⊕ Option SettingObjPart2Val :=
  match Jvm.runJvmResFast settingObjPart2BaseHooks 10 prog 0 prog
      (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

private def runSop2BaseCall (prog : List Jvm.JvmInstr) (self : SettingObjPart2Val)
    (st : Jvm.JvmState SettingObjPart2Ext SettingObjPart2Heap) (rest : List SettingObjPart2Val) :
    Option (Jvm.JvmState SettingObjPart2Ext SettingObjPart2Heap) ⊕ Option SettingObjPart2Val :=
  runSop2Call settingObjPart2BaseHooks 10 prog [(0, self)] st rest

private def settingObjPart2MidHooks : Jvm.JvmHooks SettingObjPart2Ext SettingObjPart2Heap :=
  { settingObjPart2BaseHooks with
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .ext (.lazy target) :: rest =>
        if target == SettingObjPart2Kind.disableOpenGL.serializerLam then
          runSop2Call settingObjPart2BaseHooks 15 Setting_DisableOpenGL__init___anonymous__prog [] st rest
        else if target == SettingObjPart2Kind.doNotKeepProcess.serializerLam then
          runSop2Call settingObjPart2BaseHooks 15 Setting_DoNotKeepProcess__init___anonymous__prog [] st rest
        else if target == SettingObjPart2Kind.enableClipboardWatching.serializerLam then
          runSop2Call settingObjPart2BaseHooks 15 Setting_EnableClipboardWatching__init___anonymous__prog [] st rest
        else if target == SettingObjPart2Kind.enableWindowShapeClipping.serializerLam then
          runSop2Call settingObjPart2BaseHooks 15 Setting_EnableWindowShapeClipping__init___anonymous__prog [] st rest
        else if target == SettingObjPart2Kind.patternCollectionSources.serializerLam then
          runSop2Call settingObjPart2BaseHooks 15 Setting_PatternCollectionSources__init___anonymous__prog [] st rest
        else if target == SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.serializerLam then
          runSop2Call settingObjPart2BaseHooks 15 Setting_PatternCollectionsSynchronizationPeriod__init___anonymous__prog [] st rest
        else if target == SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.serializerLam then
          runSop2Call settingObjPart2BaseHooks 15 Setting_SynchronizePatternCollectionsOnMeteredNetwork__init___anonymous__prog [] st rest
        else .inr none
      | _, _, _, _ => settingObjPart2BaseHooks.stepInvokeInterface st cls method desc }

/-- Hooks for Part 2 `Setting` singleton objects, dispatching `<init>`, `getCategory`,
    `getQuickAccessSetting`, `get$cachedSerializer`, and `Lazy.getValue` to their real lifted bytecode programs. -/
def settingObjPart2Hooks : Jvm.JvmHooks SettingObjPart2Ext SettingObjPart2Heap :=
  { settingObjPart2MidHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL", "<init>", "()V", .heapRef addr :: rest =>
        runSop2BaseInit Setting_DisableOpenGL_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess", "<init>", "()V", .heapRef addr :: rest =>
        runSop2BaseInit Setting_DoNotKeepProcess_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching", "<init>", "()V", .heapRef addr :: rest =>
        runSop2BaseInit Setting_EnableClipboardWatching_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping", "<init>", "()V", .heapRef addr :: rest =>
        runSop2BaseInit Setting_EnableWindowShapeClipping_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources", "<init>", "()V", .heapRef addr :: rest =>
        runSop2BaseInit Setting_PatternCollectionSources_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod", "<init>", "()V", .heapRef addr :: rest =>
        runSop2BaseInit Setting_PatternCollectionsSynchronizationPeriod_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork", "<init>", "()V", .heapRef addr :: rest =>
        runSop2BaseInit Setting_SynchronizePatternCollectionsOnMeteredNetwork_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        runSop2Call settingObjPart2MidHooks 10 Setting_DisableOpenGL_get_cachedSerializer_prog [(0, self)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        runSop2Call settingObjPart2MidHooks 10 Setting_DoNotKeepProcess_get_cachedSerializer_prog [(0, self)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        runSop2Call settingObjPart2MidHooks 10 Setting_EnableClipboardWatching_get_cachedSerializer_prog [(0, self)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        runSop2Call settingObjPart2MidHooks 10 Setting_EnableWindowShapeClipping_get_cachedSerializer_prog [(0, self)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        runSop2Call settingObjPart2MidHooks 10 Setting_PatternCollectionSources_get_cachedSerializer_prog [(0, self)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        runSop2Call settingObjPart2MidHooks 10 Setting_PatternCollectionsSynchronizationPeriod_get_cachedSerializer_prog [(0, self)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        runSop2Call settingObjPart2MidHooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_get_cachedSerializer_prog [(0, self)] st rest
      | _, _, _, _ => settingObjPart2MidHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL", "getCategory",
          "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags;", self :: rest =>
        runSop2BaseCall Setting_DisableOpenGL_getCategory_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL", "getQuickAccessSetting",
          "()Lcom/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL;", self :: rest =>
        runSop2BaseCall Setting_DisableOpenGL_getQuickAccessSetting_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess", "getCategory",
          "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags;", self :: rest =>
        runSop2BaseCall Setting_DoNotKeepProcess_getCategory_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess", "getQuickAccessSetting",
          "()Lcom/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess;", self :: rest =>
        runSop2BaseCall Setting_DoNotKeepProcess_getQuickAccessSetting_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching", "getCategory",
          "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags;", self :: rest =>
        runSop2BaseCall Setting_EnableClipboardWatching_getCategory_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching", "getQuickAccessSetting",
          "()Lcom/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching;", self :: rest =>
        runSop2BaseCall Setting_EnableClipboardWatching_getQuickAccessSetting_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping", "getCategory",
          "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags;", self :: rest =>
        runSop2BaseCall Setting_EnableWindowShapeClipping_getCategory_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping", "getQuickAccessSetting",
          "()Lcom/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping;", self :: rest =>
        runSop2BaseCall Setting_EnableWindowShapeClipping_getQuickAccessSetting_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources", "getCategory",
          "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections;", self :: rest =>
        runSop2BaseCall Setting_PatternCollectionSources_getCategory_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources", "getQuickAccessSetting",
          "()Ljava/lang/Void;", self :: rest =>
        runSop2BaseCall Setting_PatternCollectionSources_getQuickAccessSetting_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod", "getCategory",
          "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections;", self :: rest =>
        runSop2BaseCall Setting_PatternCollectionsSynchronizationPeriod_getCategory_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod", "getQuickAccessSetting",
          "()Lcom/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod;", self :: rest =>
        runSop2BaseCall Setting_PatternCollectionsSynchronizationPeriod_getQuickAccessSetting_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork", "getCategory",
          "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections;", self :: rest =>
        runSop2BaseCall Setting_SynchronizePatternCollectionsOnMeteredNetwork_getCategory_prog self st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork", "getQuickAccessSetting",
          "()Lcom/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork;", self :: rest =>
        runSop2BaseCall Setting_SynchronizePatternCollectionsOnMeteredNetwork_getQuickAccessSetting_prog self st rest
      | _, _, _, _ => .inr none }

/-- Pre-`<clinit>` heap containing the referenced `SettingsCategory` and `QuickAccessSetting`
    singletons (addresses 0..7) so each `Setting_*_clinit_prog` allocates its singleton at address 8. -/
def settingObjPart2PreClinitHeap : Jvm.JvmHeap SettingObjPart2Ext :=
  { objects := #[
      .instance sop2CatFeatureFlagsCls [],
      .instance sop2CatPatternCollectionsCls [],
      .instance sop2QaDisableOpenGLCls [],
      .instance sop2QaDoNotKeepProcessCls [],
      .instance sop2QaEnableClipboardWatchingCls [],
      .instance sop2QaEnableWindowShapeClippingCls [],
      .instance sop2QaPatternCollectionsSyncPeriodCls [],
      .instance sop2QaSyncPatternCollectionsOnMeteredCls []
    ]
    statics := [
      (sop2CatFeatureFlagsCls, "INSTANCE", .heapRef 0),
      (sop2CatPatternCollectionsCls, "INSTANCE", .heapRef 1),
      (sop2QaDisableOpenGLCls, "INSTANCE", .heapRef 2),
      (sop2QaDoNotKeepProcessCls, "INSTANCE", .heapRef 3),
      (sop2QaEnableClipboardWatchingCls, "INSTANCE", .heapRef 4),
      (sop2QaEnableWindowShapeClippingCls, "INSTANCE", .heapRef 5),
      (sop2QaPatternCollectionsSyncPeriodCls, "INSTANCE", .heapRef 6),
      (sop2QaSyncPatternCollectionsOnMeteredCls, "INSTANCE", .heapRef 7)
    ] }

/-- Canonical post-`<clinit>` heap for all 7 Part 2 `Setting` singletons, their categories,
    their `QuickAccessSetting` singletons, and duplicate instances for `equals` branch coverage. -/
def settingObjPart2InitHeap : Jvm.JvmHeap SettingObjPart2Ext :=
  { objects := #[
      .instance SettingObjPart2Kind.disableOpenGL.className [],
      .instance SettingObjPart2Kind.doNotKeepProcess.className [],
      .instance SettingObjPart2Kind.enableClipboardWatching.className [],
      .instance SettingObjPart2Kind.enableWindowShapeClipping.className [],
      .instance SettingObjPart2Kind.patternCollectionSources.className [],
      .instance SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className [],
      .instance SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className [],
      .instance sop2CatFeatureFlagsCls [],
      .instance sop2CatPatternCollectionsCls [],
      .instance sop2QaDisableOpenGLCls [],
      .instance sop2QaDoNotKeepProcessCls [],
      .instance sop2QaEnableClipboardWatchingCls [],
      .instance sop2QaEnableWindowShapeClippingCls [],
      .instance sop2QaPatternCollectionsSyncPeriodCls [],
      .instance sop2QaSyncPatternCollectionsOnMeteredCls [],
      .instance SettingObjPart2Kind.disableOpenGL.className [],
      .instance SettingObjPart2Kind.doNotKeepProcess.className [],
      .instance SettingObjPart2Kind.enableClipboardWatching.className [],
      .instance SettingObjPart2Kind.enableWindowShapeClipping.className [],
      .instance SettingObjPart2Kind.patternCollectionSources.className [],
      .instance SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className [],
      .instance SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className []
    ]
    statics := [
      (SettingObjPart2Kind.disableOpenGL.className, "INSTANCE", .heapRef 0),
      (SettingObjPart2Kind.disableOpenGL.className, "category", .heapRef 7),
      (SettingObjPart2Kind.disableOpenGL.className, "quickAccessSetting", .heapRef 9),
      (SettingObjPart2Kind.disableOpenGL.className, "$cachedSerializer$delegate", .ext (.lazy SettingObjPart2Kind.disableOpenGL.serializerLam)),
      (SettingObjPart2Kind.doNotKeepProcess.className, "INSTANCE", .heapRef 1),
      (SettingObjPart2Kind.doNotKeepProcess.className, "category", .heapRef 7),
      (SettingObjPart2Kind.doNotKeepProcess.className, "quickAccessSetting", .heapRef 10),
      (SettingObjPart2Kind.doNotKeepProcess.className, "$cachedSerializer$delegate", .ext (.lazy SettingObjPart2Kind.doNotKeepProcess.serializerLam)),
      (SettingObjPart2Kind.enableClipboardWatching.className, "INSTANCE", .heapRef 2),
      (SettingObjPart2Kind.enableClipboardWatching.className, "category", .heapRef 7),
      (SettingObjPart2Kind.enableClipboardWatching.className, "quickAccessSetting", .heapRef 11),
      (SettingObjPart2Kind.enableClipboardWatching.className, "$cachedSerializer$delegate", .ext (.lazy SettingObjPart2Kind.enableClipboardWatching.serializerLam)),
      (SettingObjPart2Kind.enableWindowShapeClipping.className, "INSTANCE", .heapRef 3),
      (SettingObjPart2Kind.enableWindowShapeClipping.className, "category", .heapRef 7),
      (SettingObjPart2Kind.enableWindowShapeClipping.className, "quickAccessSetting", .heapRef 12),
      (SettingObjPart2Kind.enableWindowShapeClipping.className, "$cachedSerializer$delegate", .ext (.lazy SettingObjPart2Kind.enableWindowShapeClipping.serializerLam)),
      (SettingObjPart2Kind.patternCollectionSources.className, "INSTANCE", .heapRef 4),
      (SettingObjPart2Kind.patternCollectionSources.className, "category", .heapRef 8),
      (SettingObjPart2Kind.patternCollectionSources.className, "quickAccessSetting", .null),
      (SettingObjPart2Kind.patternCollectionSources.className, "$cachedSerializer$delegate", .ext (.lazy SettingObjPart2Kind.patternCollectionSources.serializerLam)),
      (SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className, "INSTANCE", .heapRef 5),
      (SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className, "category", .heapRef 8),
      (SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className, "quickAccessSetting", .heapRef 13),
      (SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className, "$cachedSerializer$delegate", .ext (.lazy SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.serializerLam)),
      (SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className, "INSTANCE", .heapRef 6),
      (SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className, "category", .heapRef 8),
      (SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className, "quickAccessSetting", .heapRef 14),
      (SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className, "$cachedSerializer$delegate", .ext (.lazy SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.serializerLam)),
      (sop2CatFeatureFlagsCls, "INSTANCE", .heapRef 7),
      (sop2CatPatternCollectionsCls, "INSTANCE", .heapRef 8),
      (sop2QaDisableOpenGLCls, "INSTANCE", .heapRef 9),
      (sop2QaDoNotKeepProcessCls, "INSTANCE", .heapRef 10),
      (sop2QaEnableClipboardWatchingCls, "INSTANCE", .heapRef 11),
      (sop2QaEnableWindowShapeClippingCls, "INSTANCE", .heapRef 12),
      (sop2QaPatternCollectionsSyncPeriodCls, "INSTANCE", .heapRef 13),
      (sop2QaSyncPatternCollectionsOnMeteredCls, "INSTANCE", .heapRef 14)
    ] }

/-! ### 1. Class initializers (`<clinit>`) and constructors (`<init>`) -/

theorem settingObjectsPart2_clinits_and_inits_equiv :
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 25 Setting_DisableOpenGL_clinit_prog
      (Jvm.initJvmState [] .null {} settingObjPart2PreClinitHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.disableOpenGL.className "INSTANCE" = some (.heapRef 8) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.disableOpenGL.className "category" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.disableOpenGL.className "quickAccessSetting" = some (.heapRef 2) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.disableOpenGL.className "$cachedSerializer$delegate" =
        some (.ext (.lazy SettingObjPart2Kind.disableOpenGL.serializerLam))) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 25 Setting_DoNotKeepProcess_clinit_prog
      (Jvm.initJvmState [] .null {} settingObjPart2PreClinitHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.doNotKeepProcess.className "INSTANCE" = some (.heapRef 8) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.doNotKeepProcess.className "category" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.doNotKeepProcess.className "quickAccessSetting" = some (.heapRef 3) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.doNotKeepProcess.className "$cachedSerializer$delegate" =
        some (.ext (.lazy SettingObjPart2Kind.doNotKeepProcess.serializerLam))) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 25 Setting_EnableClipboardWatching_clinit_prog
      (Jvm.initJvmState [] .null {} settingObjPart2PreClinitHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableClipboardWatching.className "INSTANCE" = some (.heapRef 8) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableClipboardWatching.className "category" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableClipboardWatching.className "quickAccessSetting" = some (.heapRef 4) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableClipboardWatching.className "$cachedSerializer$delegate" =
        some (.ext (.lazy SettingObjPart2Kind.enableClipboardWatching.serializerLam))) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 25 Setting_EnableWindowShapeClipping_clinit_prog
      (Jvm.initJvmState [] .null {} settingObjPart2PreClinitHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableWindowShapeClipping.className "INSTANCE" = some (.heapRef 8) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableWindowShapeClipping.className "category" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableWindowShapeClipping.className "quickAccessSetting" = some (.heapRef 5) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.enableWindowShapeClipping.className "$cachedSerializer$delegate" =
        some (.ext (.lazy SettingObjPart2Kind.enableWindowShapeClipping.serializerLam))) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 25 Setting_PatternCollectionSources_clinit_prog
      (Jvm.initJvmState [] .null {} settingObjPart2PreClinitHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionSources.className "INSTANCE" = some (.heapRef 8) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionSources.className "category" = some (.heapRef 1) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionSources.className "quickAccessSetting" = none ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionSources.className "$cachedSerializer$delegate" =
        some (.ext (.lazy SettingObjPart2Kind.patternCollectionSources.serializerLam))) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 25 Setting_PatternCollectionsSynchronizationPeriod_clinit_prog
      (Jvm.initJvmState [] .null {} settingObjPart2PreClinitHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className "INSTANCE" = some (.heapRef 8) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className "category" = some (.heapRef 1) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className "quickAccessSetting" = some (.heapRef 6) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.className "$cachedSerializer$delegate" =
        some (.ext (.lazy SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.serializerLam))) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 25 Setting_SynchronizePatternCollectionsOnMeteredNetwork_clinit_prog
      (Jvm.initJvmState [] .null {} settingObjPart2PreClinitHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className "INSTANCE" = some (.heapRef 8) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className "category" = some (.heapRef 1) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className "quickAccessSetting" = some (.heapRef 7) ∧
      st.jvmHeap.getStatic? SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.className "$cachedSerializer$delegate" =
        some (.ext (.lazy SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.serializerLam))) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DisableOpenGL_init_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DoNotKeepProcess_init_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableClipboardWatching_init_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableWindowShapeClipping_init_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionSources_init_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionsSynchronizationPeriod_init_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_init_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) = some (.unit, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl, rfl⟩
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 2. `getCategory` and covariant bridge `getCategory_1` -/

theorem settingObjectsPart2_getCategory_equiv :
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DisableOpenGL_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.disableOpenGL.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_DisableOpenGL_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.disableOpenGL.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DoNotKeepProcess_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.doNotKeepProcess.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_DoNotKeepProcess_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.doNotKeepProcess.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableClipboardWatching_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.enableClipboardWatching.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_EnableClipboardWatching_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.enableClipboardWatching.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableWindowShapeClipping_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.enableWindowShapeClipping.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_EnableWindowShapeClipping_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.enableWindowShapeClipping.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionSources_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.patternCollectionSources.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_PatternCollectionSources_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.patternCollectionSources.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionsSynchronizationPeriod_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_PatternCollectionsSynchronizationPeriod_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.categoryHeapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_SynchronizePatternCollectionsOnMeteredNetwork_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) =
      some (.heapRef SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.categoryHeapAddr, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

/-! ### 3. `getQuickAccessSetting` and covariant bridge `getQuickAccessSetting_1` -/

theorem settingObjectsPart2_getQuickAccessSetting_equiv :
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DisableOpenGL_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 9, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_DisableOpenGL_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 9, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DoNotKeepProcess_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 10, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_DoNotKeepProcess_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 10, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableClipboardWatching_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 11, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_EnableClipboardWatching_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 11, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableWindowShapeClipping_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 12, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_EnableWindowShapeClipping_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 12, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionSources_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) =
      some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_PatternCollectionSources_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) =
      some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionsSynchronizationPeriod_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 13, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_PatternCollectionsSynchronizationPeriod_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 13, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 14, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_SynchronizePatternCollectionsOnMeteredNetwork_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) =
      some (.heapRef 14, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

/-! ### 4. `toString` and `hashCode` -/

theorem settingObjectsPart2_object_methods_equiv :
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DisableOpenGL_toString_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) =
      some (.str SettingObjPart2Kind.disableOpenGL.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DoNotKeepProcess_toString_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) =
      some (.str SettingObjPart2Kind.doNotKeepProcess.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableClipboardWatching_toString_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) =
      some (.str SettingObjPart2Kind.enableClipboardWatching.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableWindowShapeClipping_toString_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) =
      some (.str SettingObjPart2Kind.enableWindowShapeClipping.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionSources_toString_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) =
      some (.str SettingObjPart2Kind.patternCollectionSources.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionsSynchronizationPeriod_toString_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) =
      some (.str SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_toString_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) =
      some (.str SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DisableOpenGL_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) =
      some (.i32 SettingObjPart2Kind.disableOpenGL.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DoNotKeepProcess_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) =
      some (.i32 SettingObjPart2Kind.doNotKeepProcess.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableClipboardWatching_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) =
      some (.i32 SettingObjPart2Kind.enableClipboardWatching.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableWindowShapeClipping_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) =
      some (.i32 SettingObjPart2Kind.enableWindowShapeClipping.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionSources_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) =
      some (.i32 SettingObjPart2Kind.patternCollectionSources.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionsSynchronizationPeriod_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) =
      some (.i32 SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) =
      some (.i32 SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.hashCode, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

/-! ### 5. `equals` across all 7 singletons (same ref, distinct singleton, duplicate instance, `null`, other object) -/

theorem settingObjectsPart2_equals_equiv (k : SettingObjPart2Kind) (otherTag : Nat) :
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DisableOpenGL_equals_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef k.heapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 (if k == .disableOpenGL then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DisableOpenGL_equals_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .heapRef SettingObjPart2Kind.disableOpenGL.dupHeapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 1, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DisableOpenGL_equals_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .null)] .null {} settingObjPart2InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DisableOpenGL_equals_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.otherObj otherTag))] .null {} settingObjPart2InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DoNotKeepProcess_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef k.heapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 (if k == .doNotKeepProcess then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DoNotKeepProcess_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef SettingObjPart2Kind.doNotKeepProcess.dupHeapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 1, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DoNotKeepProcess_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .null)] .null {} settingObjPart2InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_DoNotKeepProcess_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .ext (.otherObj otherTag))] .null {} settingObjPart2InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableClipboardWatching_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef k.heapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 (if k == .enableClipboardWatching then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableClipboardWatching_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef SettingObjPart2Kind.enableClipboardWatching.dupHeapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 1, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableClipboardWatching_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .null)] .null {} settingObjPart2InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableClipboardWatching_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .ext (.otherObj otherTag))] .null {} settingObjPart2InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableWindowShapeClipping_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .heapRef k.heapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 (if k == .enableWindowShapeClipping then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableWindowShapeClipping_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .heapRef SettingObjPart2Kind.enableWindowShapeClipping.dupHeapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 1, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableWindowShapeClipping_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .null)] .null {} settingObjPart2InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_EnableWindowShapeClipping_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .ext (.otherObj otherTag))] .null {} settingObjPart2InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionSources_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef k.heapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 (if k == .patternCollectionSources then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionSources_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef SettingObjPart2Kind.patternCollectionSources.dupHeapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 1, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionSources_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .null)] .null {} settingObjPart2InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionSources_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .ext (.otherObj otherTag))] .null {} settingObjPart2InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionsSynchronizationPeriod_equals_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef k.heapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 (if k == .patternCollectionsSynchronizationPeriod then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionsSynchronizationPeriod_equals_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef SettingObjPart2Kind.patternCollectionsSynchronizationPeriod.dupHeapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 1, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionsSynchronizationPeriod_equals_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .null)] .null {} settingObjPart2InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_PatternCollectionsSynchronizationPeriod_equals_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .ext (.otherObj otherTag))] .null {} settingObjPart2InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_SynchronizePatternCollectionsOnMeteredNetwork_equals_prog
      (Jvm.initJvmState [(0, .heapRef 6), (1, .heapRef k.heapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 (if k == .synchronizePatternCollectionsOnMeteredNetwork then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_SynchronizePatternCollectionsOnMeteredNetwork_equals_prog
      (Jvm.initJvmState [(0, .heapRef 6), (1, .heapRef SettingObjPart2Kind.synchronizePatternCollectionsOnMeteredNetwork.dupHeapAddr)] .null {} settingObjPart2InitHeap) =
      some (.i32 1, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_SynchronizePatternCollectionsOnMeteredNetwork_equals_prog
      (Jvm.initJvmState [(0, .heapRef 6), (1, .null)] .null {} settingObjPart2InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 20 Setting_SynchronizePatternCollectionsOnMeteredNetwork_equals_prog
      (Jvm.initJvmState [(0, .heapRef 6), (1, .ext (.otherObj otherTag))] .null {} settingObjPart2InitHeap) =
      some (.i32 0, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases k <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 5. `@Serializable` `ObjectSerializer` (`_init_$_anonymous_`, `get$cachedSerializer`, `serializer`) -/

private def expectedSop2ObjSerializer (k : SettingObjPart2Kind) : Jvm.HeapObj SettingObjPart2Ext :=
  .instance "kotlinx/serialization/internal/ObjectSerializer"
    [("serialName", .str k.serialName),
     ("objectInstance", .heapRef k.heapAddr),
     ("annotationCount", .i32 0)]

/-- Verifies all 3 generated `kotlinx.serialization` methods (`_init_$_anonymous_`,
    `get$cachedSerializer`, and `serializer`) for every Part 2 `Setting` data object,
    confirming the full `serializer -> get$cachedSerializer -> Lazy.getValue -> ObjectSerializer` chain
    produces an `ObjectSerializer` with the exact serial name, singleton `INSTANCE`, and empty annotations. -/
theorem settingObjectsPart2_serializers_equiv :
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_DisableOpenGL__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .disableOpenGL)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DisableOpenGL_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .disableOpenGL)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DisableOpenGL_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .disableOpenGL)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_DoNotKeepProcess__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .doNotKeepProcess)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DoNotKeepProcess_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .doNotKeepProcess)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_DoNotKeepProcess_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .doNotKeepProcess)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_EnableClipboardWatching__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .enableClipboardWatching)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableClipboardWatching_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .enableClipboardWatching)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableClipboardWatching_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .enableClipboardWatching)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_EnableWindowShapeClipping__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .enableWindowShapeClipping)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableWindowShapeClipping_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .enableWindowShapeClipping)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_EnableWindowShapeClipping_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .enableWindowShapeClipping)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_PatternCollectionSources__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .patternCollectionSources)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionSources_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .patternCollectionSources)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionSources_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .patternCollectionSources)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_PatternCollectionsSynchronizationPeriod__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .patternCollectionsSynchronizationPeriod)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionsSynchronizationPeriod_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .patternCollectionsSynchronizationPeriod)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_PatternCollectionsSynchronizationPeriod_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .patternCollectionsSynchronizationPeriod)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 15 Setting_SynchronizePatternCollectionsOnMeteredNetwork__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .synchronizePatternCollectionsOnMeteredNetwork)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .synchronizePatternCollectionsOnMeteredNetwork)) ∧
    (∃ st, Jvm.runJvmRes settingObjPart2Hooks 10 Setting_SynchronizePatternCollectionsOnMeteredNetwork_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 6)] .null {} settingObjPart2InitHeap) = some (.heapRef 22, st) ∧
      st.jvmHeap.get? 22 = some (expectedSop2ObjSerializer .synchronizePatternCollectionsOnMeteredNetwork)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (jvm_auto_step; rfl)

end UiSettings.KotlinJvmVerification
