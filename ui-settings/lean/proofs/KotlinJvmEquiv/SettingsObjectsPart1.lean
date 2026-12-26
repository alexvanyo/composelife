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

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Specification model for `Setting` (all 14 variants) and Part 1 singleton objects -/

/-- Pure specification of all 14 `Setting` sealed-enum variants in declaration order. -/
inductive SettingSealedEnumKind where
  | algorithmImplementation
  | cellStatePreview
  | darkThemeConfig
  | cellShapeConfig
  | synchronizePatternCollectionsOnMeteredNetwork
  | patternCollectionsSynchronizationPeriod
  | patternCollectionSources
  | disableAGSL
  | disableOpenGL
  | doNotKeepProcess
  | enableClipboardWatching
  | clipboardWatchingOnboardingCompleted
  | enableWindowShapeClipping
  | cellStatePruningPeriod
  deriving DecidableEq, Repr, Inhabited

def SettingSealedEnumKind.className : SettingSealedEnumKind → String
  | .algorithmImplementation =>
    "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation"
  | .cellStatePreview =>
    "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview"
  | .darkThemeConfig =>
    "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig"
  | .cellShapeConfig =>
    "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig"
  | .synchronizePatternCollectionsOnMeteredNetwork =>
    "com/alexvanyo/composelife/ui/settings/Setting$SynchronizePatternCollectionsOnMeteredNetwork"
  | .patternCollectionsSynchronizationPeriod =>
    "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionsSynchronizationPeriod"
  | .patternCollectionSources =>
    "com/alexvanyo/composelife/ui/settings/Setting$PatternCollectionSources"
  | .disableAGSL =>
    "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL"
  | .disableOpenGL =>
    "com/alexvanyo/composelife/ui/settings/Setting$DisableOpenGL"
  | .doNotKeepProcess =>
    "com/alexvanyo/composelife/ui/settings/Setting$DoNotKeepProcess"
  | .enableClipboardWatching =>
    "com/alexvanyo/composelife/ui/settings/Setting$EnableClipboardWatching"
  | .clipboardWatchingOnboardingCompleted =>
    "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted"
  | .enableWindowShapeClipping =>
    "com/alexvanyo/composelife/ui/settings/Setting$EnableWindowShapeClipping"
  | .cellStatePruningPeriod =>
    "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod"

def SettingSealedEnumKind.ordinal : SettingSealedEnumKind → UInt32
  | .algorithmImplementation => 0
  | .cellStatePreview => 1
  | .darkThemeConfig => 2
  | .cellShapeConfig => 3
  | .synchronizePatternCollectionsOnMeteredNetwork => 4
  | .patternCollectionsSynchronizationPeriod => 5
  | .patternCollectionSources => 6
  | .disableAGSL => 7
  | .disableOpenGL => 8
  | .doNotKeepProcess => 9
  | .enableClipboardWatching => 10
  | .clipboardWatchingOnboardingCompleted => 11
  | .enableWindowShapeClipping => 12
  | .cellStatePruningPeriod => 13

def SettingSealedEnumKind.sealedName : SettingSealedEnumKind → String
  | .algorithmImplementation => "Setting_AlgorithmImplementation"
  | .cellStatePreview => "Setting_CellStatePreview"
  | .darkThemeConfig => "Setting_DarkThemeConfig"
  | .cellShapeConfig => "Setting_CellShapeConfig"
  | .synchronizePatternCollectionsOnMeteredNetwork => "Setting_SynchronizePatternCollectionsOnMeteredNetwork"
  | .patternCollectionsSynchronizationPeriod => "Setting_PatternCollectionsSynchronizationPeriod"
  | .patternCollectionSources => "Setting_PatternCollectionSources"
  | .disableAGSL => "Setting_DisableAGSL"
  | .disableOpenGL => "Setting_DisableOpenGL"
  | .doNotKeepProcess => "Setting_DoNotKeepProcess"
  | .enableClipboardWatching => "Setting_EnableClipboardWatching"
  | .clipboardWatchingOnboardingCompleted => "Setting_ClipboardWatchingOnboardingCompleted"
  | .enableWindowShapeClipping => "Setting_EnableWindowShapeClipping"
  | .cellStatePruningPeriod => "Setting_CellStatePruningPeriod"

/-- Canonical heap address for each `Setting` singleton in `settingObj1InitHeap`. -/
def SettingSealedEnumKind.heapAddr : SettingSealedEnumKind → Nat
  | .algorithmImplementation => 1
  | .cellStatePreview => 2
  | .darkThemeConfig => 3
  | .cellShapeConfig => 4
  | .synchronizePatternCollectionsOnMeteredNetwork => 5
  | .patternCollectionsSynchronizationPeriod => 6
  | .patternCollectionSources => 7
  | .disableAGSL => 8
  | .disableOpenGL => 9
  | .doNotKeepProcess => 10
  | .enableClipboardWatching => 11
  | .clipboardWatchingOnboardingCompleted => 12
  | .enableWindowShapeClipping => 13
  | .cellStatePruningPeriod => 14

/-- Java `String.hashCode()` for ASCII/BMP strings (`h = h * 31 + c`). -/
private abbrev settingPart1StringHashCodeRaw (s : String) : UInt32 :=
  Jvm.javaStringHashCode s

/-- Fast-path equivalent of `settingPart1StringHashCodeRaw` for the 14 `Setting` sealed-enum names,
    avoiding repeated kernel `foldl` reduction during symbolic bytecode stepping. -/
private def settingPart1StringHashCode (s : String) : UInt32 :=
  if s == "Setting_ClipboardWatchingOnboardingCompleted" then (-1880394730 : Int32).toUInt32
  else if s == "Setting_CellStatePruningPeriod" then (-1716104824 : Int32).toUInt32
  else if s == "Setting_DisableOpenGL" then (-1390863928 : Int32).toUInt32
  else if s == "Setting_CellShapeConfig" then (-1047272622 : Int32).toUInt32
  else if s == "Setting_AlgorithmImplementation" then (-858115886 : Int32).toUInt32
  else if s == "Setting_DarkThemeConfig" then (-777285402 : Int32).toUInt32
  else if s == "Setting_DoNotKeepProcess" then (-430688751 : Int32).toUInt32
  else if s == "Setting_PatternCollectionsSynchronizationPeriod" then (300471853 : Int32).toUInt32
  else if s == "Setting_PatternCollectionSources" then (1217447129 : Int32).toUInt32
  else if s == "Setting_EnableClipboardWatching" then (1291459575 : Int32).toUInt32
  else if s == "Setting_SynchronizePatternCollectionsOnMeteredNetwork" then (1381821035 : Int32).toUInt32
  else if s == "Setting_EnableWindowShapeClipping" then (1805021569 : Int32).toUInt32
  else if s == "Setting_DisableAGSL" then (1826026552 : Int32).toUInt32
  else if s == "Setting_CellStatePreview" then (1896522440 : Int32).toUInt32
  else settingPart1StringHashCodeRaw s

private theorem ite_beq_eq {α : Type} {s target : String} {v rest : α} {f : String → α}
    (hHit : v = f target) (hMiss : rest = f s) :
    (if s == target then v else rest) = f s := by
  cases h : (s == target)
  · simp [hMiss]
  · rw [beq_iff_eq] at h; subst h; simp [hHit]

private theorem settingPart1StringHashCode_eq_raw (s : String) :
    settingPart1StringHashCode s = settingPart1StringHashCodeRaw s := by
  unfold settingPart1StringHashCode
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  apply ite_beq_eq (by decide)
  rfl

/-! ### Domain extension & hooks for `SettingSealedEnum*`, `Setting_SealedEnumKt*`, `Setting_desktopKt*`, and Part 1 `Setting_*` -/

inductive SettingObj1Ext where
  | lazyThreadSafetyMode (mode : String)
  | fn0 (target : String)
  | lazy (target : String)
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev SettingObj1Val := Jvm.JvmVal SettingObj1Ext

private def s1SettingCls : String := "com/alexvanyo/composelife/ui/settings/Setting"
private def s1SettingCompCls : String := s1SettingCls ++ "$Companion"
private def s1SettingSealedEnumCls : String := s1SettingCls ++ "SealedEnum"
private def s1SettingsCatCls : String := "com/alexvanyo/composelife/ui/settings/SettingsCategory"
private def s1QuickAccessCls : String := "com/alexvanyo/composelife/preferences/QuickAccessSetting"
private def s1CatAlgCls : String := s1SettingsCatCls ++ "$Algorithm"
private def s1CatVisCls : String := s1SettingsCatCls ++ "$Visual"
private def s1CatPatCls : String := s1SettingsCatCls ++ "$PatternCollections"
private def s1CatFlgCls : String := s1SettingsCatCls ++ "$FeatureFlags"
private def s1QaAlgCls : String := s1QuickAccessCls ++ "$AlgorithmImplementation"
private def s1QaShapeCls : String := s1QuickAccessCls ++ "$CellShapeConfig"
private def s1QaPruningCls : String := s1QuickAccessCls ++ "$CellStatePruningPeriod"
private def s1QaOnboardCls : String := s1QuickAccessCls ++ "$ClipboardWatchingOnboardingCompleted"
private def s1QaDarkCls : String := s1QuickAccessCls ++ "$DarkThemeConfig"
private def s1QaAgslCls : String := s1QuickAccessCls ++ "$DisableAGSL"
private def s1ValuesLam : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingSealedEnum.values_delegate$lambda$0:()Ljava/util/List;"

private def settingObj1IsSettingClass (a : String) : Bool :=
  a == SettingSealedEnumKind.algorithmImplementation.className ||
  a == SettingSealedEnumKind.cellStatePreview.className ||
  a == SettingSealedEnumKind.darkThemeConfig.className ||
  a == SettingSealedEnumKind.cellShapeConfig.className ||
  a == SettingSealedEnumKind.synchronizePatternCollectionsOnMeteredNetwork.className ||
  a == SettingSealedEnumKind.patternCollectionsSynchronizationPeriod.className ||
  a == SettingSealedEnumKind.patternCollectionSources.className ||
  a == SettingSealedEnumKind.disableAGSL.className ||
  a == SettingSealedEnumKind.disableOpenGL.className ||
  a == SettingSealedEnumKind.doNotKeepProcess.className ||
  a == SettingSealedEnumKind.enableClipboardWatching.className ||
  a == SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className ||
  a == SettingSealedEnumKind.enableWindowShapeClipping.className ||
  a == SettingSealedEnumKind.cellStatePruningPeriod.className

private def settingObj1IsCategoryClass (a : String) : Bool :=
  a == s1CatAlgCls || a == s1CatVisCls || a == s1CatPatCls || a == s1CatFlgCls

private def settingObj1IsQuickAccessClass (a : String) : Bool :=
  a == s1QaAlgCls || a == s1QaShapeCls || a == s1QaPruningCls ||
  a == s1QaOnboardCls || a == s1QaDarkCls || a == s1QaAgslCls

def SettingSealedEnumKind.serialName (k : SettingSealedEnumKind) : String :=
  match k with
  | .algorithmImplementation => "com.alexvanyo.composelife.ui.settings.Setting.AlgorithmImplementation"
  | .cellStatePreview => "com.alexvanyo.composelife.ui.settings.Setting.CellStatePreview"
  | .darkThemeConfig => "com.alexvanyo.composelife.ui.settings.Setting.DarkThemeConfig"
  | .cellShapeConfig => "com.alexvanyo.composelife.ui.settings.Setting.CellShapeConfig"
  | .synchronizePatternCollectionsOnMeteredNetwork => "com.alexvanyo.composelife.ui.settings.Setting.SynchronizePatternCollectionsOnMeteredNetwork"
  | .patternCollectionsSynchronizationPeriod => "com.alexvanyo.composelife.ui.settings.Setting.PatternCollectionsSynchronizationPeriod"
  | .patternCollectionSources => "com.alexvanyo.composelife.ui.settings.Setting.PatternCollectionSources"
  | .disableAGSL => "com.alexvanyo.composelife.ui.settings.Setting.DisableAGSL"
  | .disableOpenGL => "com.alexvanyo.composelife.ui.settings.Setting.DisableOpenGL"
  | .doNotKeepProcess => "com.alexvanyo.composelife.ui.settings.Setting.DoNotKeepProcess"
  | .enableClipboardWatching => "com.alexvanyo.composelife.ui.settings.Setting.EnableClipboardWatching"
  | .clipboardWatchingOnboardingCompleted => "com.alexvanyo.composelife.ui.settings.Setting.ClipboardWatchingOnboardingCompleted"
  | .enableWindowShapeClipping => "com.alexvanyo.composelife.ui.settings.Setting.EnableWindowShapeClipping"
  | .cellStatePruningPeriod => "com.alexvanyo.composelife.ui.settings.Setting.CellStatePruningPeriod"

def SettingSealedEnumKind.serializerLam (k : SettingSealedEnumKind) : String :=
  "REF_invokeStatic " ++ k.className ++ "._init_$_anonymous_:()Lkotlinx/serialization/KSerializer;"

private def settingObj1IsSubtypeOf (a b : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf a b ||
  (settingObj1IsSettingClass a && b == s1SettingCls) ||
  (a == s1SettingSealedEnumCls &&
    (b == "com/livefront/sealedenum/SealedEnum" || b == "java/util/Comparator")) ||
  (settingObj1IsCategoryClass a && b == s1SettingsCatCls) ||
  (settingObj1IsQuickAccessClass a && b == s1QuickAccessCls) ||
  (a == "kotlinx/serialization/internal/ObjectSerializer" && b == "kotlinx/serialization/KSerializer")

/-- Base hooks for leaf `Setting*` programs (no intra-family dispatch). -/
private def settingObj1BaseHooks : Jvm.JvmHooks SettingObj1Ext Unit where
  isSubtypeOf := settingObj1IsSubtypeOf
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
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        let jh' := st.jvmHeap.set addr (.instance objCls (("message", .str msg) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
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
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (settingPart1StringHashCode s) :: rest })
    | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", .str b :: .str a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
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

/-- Helper: run a lifted program with a given hook table and push its return value. -/
private def runS1Call (hooks : Jvm.JvmHooks SettingObj1Ext Unit) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × SettingObj1Val)) (st : Jvm.JvmState SettingObj1Ext Unit)
    (rest : List SettingObj1Val) :
    Option (Jvm.JvmState SettingObj1Ext Unit) ⊕ Option SettingObj1Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (Jvm.initJvmState slots .null () st.jvmHeap) with
  | some (v, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
  | none => .inr none

/-- Helper: run a lifted void `<init>` program with `settingObj1BaseHooks`. -/
private def runS1BaseInit (prog : List Jvm.JvmInstr) (addr : Nat)
    (st : Jvm.JvmState SettingObj1Ext Unit) (rest : List SettingObj1Val) :
    Option (Jvm.JvmState SettingObj1Ext Unit) ⊕ Option SettingObj1Val :=
  match Jvm.runJvmResFast settingObj1BaseHooks 10 prog 0 prog
      (Jvm.initJvmState [(0, .heapRef addr)] .null () st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Layer-1 hooks dispatching `<init>`, `SealedEnum.compare`, and `Lazy.getValue` to lifted bytecode. -/
private def settingObj1MidHooks : Jvm.JvmHooks SettingObj1Ext Unit :=
  { settingObj1BaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit Setting_AlgorithmImplementation_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit Setting_CellShapeConfig_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit Setting_CellStatePreview_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit Setting_CellStatePruningPeriod_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit Setting_ClipboardWatchingOnboardingCompleted_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit Setting_DarkThemeConfig_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit Setting_DisableAGSL_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/SettingSealedEnum", "<init>", "()V", .heapRef addr :: rest =>
        runS1BaseInit SettingSealedEnum_init_prog addr st rest
      | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
          o2 :: o1 :: self :: rest =>
        match Jvm.runJvmResFast settingObj1BaseHooks 80 SettingSealedEnum_ordinalOf_prog 0
            SettingSealedEnum_ordinalOf_prog
            (Jvm.initJvmState [(0, self), (1, o1)] .null () st.jvmHeap),
          Jvm.runJvmResFast settingObj1BaseHooks 80 SettingSealedEnum_ordinalOf_prog 0
            SettingSealedEnum_ordinalOf_prog
            (Jvm.initJvmState [(0, self), (1, o2)] .null () st.jvmHeap) with
        | some (.i32 n1, _), some (.i32 n2, _) =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (n1 - n2) :: rest })
        | _, _ => .inr none
      | _, _, _, _ => settingObj1BaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .ext (.lazy target) :: rest =>
        if target == s1ValuesLam then
          runS1Call settingObj1BaseHooks 80 SettingSealedEnum_values_delegate_lambda_0_prog [] st rest
        else if target == SettingSealedEnumKind.algorithmImplementation.serializerLam then
          runS1Call settingObj1BaseHooks 15 Setting_AlgorithmImplementation__init___anonymous__prog [] st rest
        else if target == SettingSealedEnumKind.cellShapeConfig.serializerLam then
          runS1Call settingObj1BaseHooks 15 Setting_CellShapeConfig__init___anonymous__prog [] st rest
        else if target == SettingSealedEnumKind.cellStatePreview.serializerLam then
          runS1Call settingObj1BaseHooks 15 Setting_CellStatePreview__init___anonymous__prog [] st rest
        else if target == SettingSealedEnumKind.cellStatePruningPeriod.serializerLam then
          runS1Call settingObj1BaseHooks 15 Setting_CellStatePruningPeriod__init___anonymous__prog [] st rest
        else if target == SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.serializerLam then
          runS1Call settingObj1BaseHooks 15 Setting_ClipboardWatchingOnboardingCompleted__init___anonymous__prog [] st rest
        else if target == SettingSealedEnumKind.darkThemeConfig.serializerLam then
          runS1Call settingObj1BaseHooks 15 Setting_DarkThemeConfig__init___anonymous__prog [] st rest
        else if target == SettingSealedEnumKind.disableAGSL.serializerLam then
          runS1Call settingObj1BaseHooks 15 Setting_DisableAGSL__init___anonymous__prog [] st rest
        else .inr none
      | _, _, _, _ => settingObj1BaseHooks.stepInvokeInterface st cls method desc }

/-- Flat layered hooks for `SettingSealedEnum*`, `Setting_SealedEnumKt*`, `Setting_desktopKt*`,
    and the first 7 `Setting_*` singleton objects, dispatching all intra-family calls to real lifted bytecode. -/
def settingObj1Hooks : Jvm.JvmHooks SettingObj1Ext Unit :=
  let virtualHooks : Jvm.JvmHooks SettingObj1Ext Unit :=
    { settingObj1MidHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation", "get$cachedSerializer",
            "()Lkotlinx/serialization/KSerializer;", self :: rest =>
          runS1Call settingObj1MidHooks 10 Setting_AlgorithmImplementation_get_cachedSerializer_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig", "get$cachedSerializer",
            "()Lkotlinx/serialization/KSerializer;", self :: rest =>
          runS1Call settingObj1MidHooks 10 Setting_CellShapeConfig_get_cachedSerializer_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview", "get$cachedSerializer",
            "()Lkotlinx/serialization/KSerializer;", self :: rest =>
          runS1Call settingObj1MidHooks 10 Setting_CellStatePreview_get_cachedSerializer_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod", "get$cachedSerializer",
            "()Lkotlinx/serialization/KSerializer;", self :: rest =>
          runS1Call settingObj1MidHooks 10 Setting_CellStatePruningPeriod_get_cachedSerializer_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted", "get$cachedSerializer",
            "()Lkotlinx/serialization/KSerializer;", self :: rest =>
          runS1Call settingObj1MidHooks 10 Setting_ClipboardWatchingOnboardingCompleted_get_cachedSerializer_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig", "get$cachedSerializer",
            "()Lkotlinx/serialization/KSerializer;", self :: rest =>
          runS1Call settingObj1MidHooks 10 Setting_DarkThemeConfig_get_cachedSerializer_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL", "get$cachedSerializer",
            "()Lkotlinx/serialization/KSerializer;", self :: rest =>
          runS1Call settingObj1MidHooks 10 Setting_DisableAGSL_get_cachedSerializer_prog [(0, self)] st rest
        | _, _, _, _ => settingObj1MidHooks.stepInvokeSpecial st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/SettingSealedEnum",
            "ordinalOf", "(Lcom/alexvanyo/composelife/ui/settings/Setting;)I",
            obj :: self :: rest =>
          runS1Call settingObj1BaseHooks 80 SettingSealedEnum_ordinalOf_prog [(0, self), (1, obj)] st rest
        | "com/alexvanyo/composelife/ui/settings/SettingSealedEnum",
            "nameOf", "(Lcom/alexvanyo/composelife/ui/settings/Setting;)Ljava/lang/String;",
            obj :: self :: rest =>
          runS1Call settingObj1BaseHooks 80 SettingSealedEnum_nameOf_prog [(0, self), (1, obj)] st rest
        | "com/alexvanyo/composelife/ui/settings/SettingSealedEnum",
            "valueOf", "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/Setting;",
            name :: self :: rest =>
          runS1Call settingObj1BaseHooks 50 SettingSealedEnum_valueOf_prog [(0, self), (1, name)] st rest
        | "com/alexvanyo/composelife/ui/settings/SettingSealedEnum",
            "getValues", "()Ljava/util/List;", self :: rest =>
          runS1Call settingObj1MidHooks 40 SettingSealedEnum_getValues_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/SettingSealedEnum",
            "compare", "(Lcom/alexvanyo/composelife/ui/settings/Setting;Lcom/alexvanyo/composelife/ui/settings/Setting;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmRes settingObj1MidHooks 40 SettingSealedEnum_compare_prog
              (Jvm.initJvmState [(0, self), (1, o1), (2, o2)] .null () st.jvmHeap) with
          | some (v, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation", "getCategory", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_AlgorithmImplementation_getCategory_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$AlgorithmImplementation", "getQuickAccessSetting", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_AlgorithmImplementation_getQuickAccessSetting_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig", "getCategory", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_CellShapeConfig_getCategory_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellShapeConfig", "getQuickAccessSetting", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_CellShapeConfig_getQuickAccessSetting_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview", "getCategory", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_CellStatePreview_getCategory_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePreview", "getQuickAccessSetting", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_CellStatePreview_getQuickAccessSetting_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod", "getCategory", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_CellStatePruningPeriod_getCategory_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$CellStatePruningPeriod", "getQuickAccessSetting", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_CellStatePruningPeriod_getQuickAccessSetting_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted", "getCategory", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_ClipboardWatchingOnboardingCompleted_getCategory_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$ClipboardWatchingOnboardingCompleted", "getQuickAccessSetting", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_ClipboardWatchingOnboardingCompleted_getQuickAccessSetting_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig", "getCategory", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_DarkThemeConfig_getCategory_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$DarkThemeConfig", "getQuickAccessSetting", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_DarkThemeConfig_getQuickAccessSetting_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL", "getCategory", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_DisableAGSL_getCategory_prog [(0, self)] st rest
        | "com/alexvanyo/composelife/ui/settings/Setting$DisableAGSL", "getQuickAccessSetting", _, self :: rest =>
          runS1Call settingObj1BaseHooks 10 Setting_DisableAGSL_getQuickAccessSetting_prog [(0, self)] st rest
        | _, _, _, _ => settingObj1BaseHooks.stepInvokeVirtual st cls method desc }
  { virtualHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/Setting_SealedEnumKt",
          "getSealedEnum",
          "(Lcom/alexvanyo/composelife/ui/settings/Setting$Companion;)Lcom/alexvanyo/composelife/ui/settings/SettingSealedEnum;",
          comp :: rest =>
        runS1Call settingObj1BaseHooks 20 Setting_SealedEnumKt_getSealedEnum_prog [(0, comp)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting_SealedEnumKt",
          "getValues", "(Lcom/alexvanyo/composelife/ui/settings/Setting$Companion;)Ljava/util/List;",
          comp :: rest =>
        runS1Call virtualHooks 40 Setting_SealedEnumKt_getValues_prog [(0, comp)] st rest
      | "com/alexvanyo/composelife/ui/settings/Setting_SealedEnumKt",
          "getName", "(Lcom/alexvanyo/composelife/ui/settings/Setting;)Ljava/lang/String;",
          settingObj :: rest =>
        runS1Call virtualHooks 40 Setting_SealedEnumKt_getName_prog [(0, settingObj)] st rest
      | _, _, _, _ => settingObj1BaseHooks.stepInvokeStatic st cls method desc }

/-- Pre-`<clinit>` heap with the prerequisite `SettingsCategory$*` and `QuickAccessSetting$*` singletons.
    Addresses: 0..3 = SettingsCategory singletons, 4..9 = Part 1 QuickAccessSetting singletons. -/
def settingObj1PrereqHeap : Jvm.JvmHeap SettingObj1Ext :=
  { objects := #[
      .instance s1CatAlgCls [],
      .instance s1CatVisCls [],
      .instance s1CatPatCls [],
      .instance s1CatFlgCls [],
      .instance s1QaAlgCls [],
      .instance s1QaShapeCls [],
      .instance s1QaPruningCls [],
      .instance s1QaOnboardCls [],
      .instance s1QaDarkCls [],
      .instance s1QaAgslCls []
    ]
    statics := [
      (s1CatAlgCls, "INSTANCE", .heapRef 0),
      (s1CatVisCls, "INSTANCE", .heapRef 1),
      (s1CatPatCls, "INSTANCE", .heapRef 2),
      (s1CatFlgCls, "INSTANCE", .heapRef 3),
      (s1QaAlgCls, "INSTANCE", .heapRef 4),
      (s1QaShapeCls, "INSTANCE", .heapRef 5),
      (s1QaPruningCls, "INSTANCE", .heapRef 6),
      (s1QaOnboardCls, "INSTANCE", .heapRef 7),
      (s1QaDarkCls, "INSTANCE", .heapRef 8),
      (s1QaAgslCls, "INSTANCE", .heapRef 9)
    ] }

/-- Canonical post-`<clinit>` heap for `SettingSealedEnum` and the 14 `Setting` singletons.
    Addresses:
      0 = Setting$Companion
      1..14 = the 14 Setting$* singletons in declaration order
      15 = SettingSealedEnum
      16..19 = SettingsCategory$Algorithm, $Visual, $PatternCollections, $FeatureFlags
      20..25 = Part 1 QuickAccessSetting$* singletons -/
def settingObj1InitHeap : Jvm.JvmHeap SettingObj1Ext :=
  { objects := #[
      .instance s1SettingCompCls [],
      .instance SettingSealedEnumKind.algorithmImplementation.className [],
      .instance SettingSealedEnumKind.cellStatePreview.className [],
      .instance SettingSealedEnumKind.darkThemeConfig.className [],
      .instance SettingSealedEnumKind.cellShapeConfig.className [],
      .instance SettingSealedEnumKind.synchronizePatternCollectionsOnMeteredNetwork.className [],
      .instance SettingSealedEnumKind.patternCollectionsSynchronizationPeriod.className [],
      .instance SettingSealedEnumKind.patternCollectionSources.className [],
      .instance SettingSealedEnumKind.disableAGSL.className [],
      .instance SettingSealedEnumKind.disableOpenGL.className [],
      .instance SettingSealedEnumKind.doNotKeepProcess.className [],
      .instance SettingSealedEnumKind.enableClipboardWatching.className [],
      .instance SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className [],
      .instance SettingSealedEnumKind.enableWindowShapeClipping.className [],
      .instance SettingSealedEnumKind.cellStatePruningPeriod.className [],
      .instance s1SettingSealedEnumCls [],
      .instance s1CatAlgCls [],
      .instance s1CatVisCls [],
      .instance s1CatPatCls [],
      .instance s1CatFlgCls [],
      .instance s1QaAlgCls [],
      .instance s1QaShapeCls [],
      .instance s1QaPruningCls [],
      .instance s1QaOnboardCls [],
      .instance s1QaDarkCls [],
      .instance s1QaAgslCls []
    ]
    statics := [
      (s1SettingCompCls, "$$INSTANCE", .heapRef 0),
      (s1SettingCls, "Companion", .heapRef 0),
      (SettingSealedEnumKind.algorithmImplementation.className, "INSTANCE", .heapRef 1),
      (SettingSealedEnumKind.cellStatePreview.className, "INSTANCE", .heapRef 2),
      (SettingSealedEnumKind.darkThemeConfig.className, "INSTANCE", .heapRef 3),
      (SettingSealedEnumKind.cellShapeConfig.className, "INSTANCE", .heapRef 4),
      (SettingSealedEnumKind.synchronizePatternCollectionsOnMeteredNetwork.className, "INSTANCE", .heapRef 5),
      (SettingSealedEnumKind.patternCollectionsSynchronizationPeriod.className, "INSTANCE", .heapRef 6),
      (SettingSealedEnumKind.patternCollectionSources.className, "INSTANCE", .heapRef 7),
      (SettingSealedEnumKind.disableAGSL.className, "INSTANCE", .heapRef 8),
      (SettingSealedEnumKind.disableOpenGL.className, "INSTANCE", .heapRef 9),
      (SettingSealedEnumKind.doNotKeepProcess.className, "INSTANCE", .heapRef 10),
      (SettingSealedEnumKind.enableClipboardWatching.className, "INSTANCE", .heapRef 11),
      (SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className, "INSTANCE", .heapRef 12),
      (SettingSealedEnumKind.enableWindowShapeClipping.className, "INSTANCE", .heapRef 13),
      (SettingSealedEnumKind.cellStatePruningPeriod.className, "INSTANCE", .heapRef 14),
      (s1SettingSealedEnumCls, "INSTANCE", .heapRef 15),
      (s1SettingSealedEnumCls, "values$delegate", .ext (.lazy s1ValuesLam)),
      (s1CatAlgCls, "INSTANCE", .heapRef 16),
      (s1CatVisCls, "INSTANCE", .heapRef 17),
      (s1CatPatCls, "INSTANCE", .heapRef 18),
      (s1CatFlgCls, "INSTANCE", .heapRef 19),
      (s1QaAlgCls, "INSTANCE", .heapRef 20),
      (s1QaShapeCls, "INSTANCE", .heapRef 21),
      (s1QaPruningCls, "INSTANCE", .heapRef 22),
      (s1QaOnboardCls, "INSTANCE", .heapRef 23),
      (s1QaDarkCls, "INSTANCE", .heapRef 24),
      (s1QaAgslCls, "INSTANCE", .heapRef 25),
      -- Static category, quickAccessSetting, and $cachedSerializer$delegate fields for the 7 Part 1 Setting objects
      (SettingSealedEnumKind.algorithmImplementation.className, "category", .heapRef 16),
      (SettingSealedEnumKind.algorithmImplementation.className, "quickAccessSetting", .heapRef 20),
      (SettingSealedEnumKind.algorithmImplementation.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingSealedEnumKind.algorithmImplementation.serializerLam)),
      (SettingSealedEnumKind.cellShapeConfig.className, "category", .heapRef 17),
      (SettingSealedEnumKind.cellShapeConfig.className, "quickAccessSetting", .heapRef 21),
      (SettingSealedEnumKind.cellShapeConfig.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingSealedEnumKind.cellShapeConfig.serializerLam)),
      (SettingSealedEnumKind.cellStatePreview.className, "category", .heapRef 17),
      (SettingSealedEnumKind.cellStatePreview.className, "quickAccessSetting", .null),
      (SettingSealedEnumKind.cellStatePreview.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingSealedEnumKind.cellStatePreview.serializerLam)),
      (SettingSealedEnumKind.cellStatePruningPeriod.className, "category", .heapRef 19),
      (SettingSealedEnumKind.cellStatePruningPeriod.className, "quickAccessSetting", .heapRef 22),
      (SettingSealedEnumKind.cellStatePruningPeriod.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingSealedEnumKind.cellStatePruningPeriod.serializerLam)),
      (SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className, "category", .heapRef 19),
      (SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className, "quickAccessSetting", .heapRef 23),
      (SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.serializerLam)),
      (SettingSealedEnumKind.darkThemeConfig.className, "category", .heapRef 17),
      (SettingSealedEnumKind.darkThemeConfig.className, "quickAccessSetting", .heapRef 24),
      (SettingSealedEnumKind.darkThemeConfig.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingSealedEnumKind.darkThemeConfig.serializerLam)),
      (SettingSealedEnumKind.disableAGSL.className, "category", .heapRef 19),
      (SettingSealedEnumKind.disableAGSL.className, "quickAccessSetting", .heapRef 25),
      (SettingSealedEnumKind.disableAGSL.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingSealedEnumKind.disableAGSL.serializerLam))
    ] }

/-! ### 1. Class initializers (`<clinit>`) and constructors (`<init>`) (16 programs) -/

theorem settingObjectsPart1_clinits_and_inits_equiv :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_AlgorithmImplementation_clinit_prog
      (Jvm.initJvmState [] .null () settingObj1PrereqHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.algorithmImplementation.className "INSTANCE" = some (.heapRef 10) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.algorithmImplementation.className "category" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.algorithmImplementation.className "quickAccessSetting" = some (.heapRef 4)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_CellShapeConfig_clinit_prog
      (Jvm.initJvmState [] .null () settingObj1PrereqHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellShapeConfig.className "INSTANCE" = some (.heapRef 10) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellShapeConfig.className "category" = some (.heapRef 1) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellShapeConfig.className "quickAccessSetting" = some (.heapRef 5)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_CellStatePreview_clinit_prog
      (Jvm.initJvmState [] .null () settingObj1PrereqHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellStatePreview.className "INSTANCE" = some (.heapRef 10) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellStatePreview.className "category" = some (.heapRef 1)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_CellStatePruningPeriod_clinit_prog
      (Jvm.initJvmState [] .null () settingObj1PrereqHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellStatePruningPeriod.className "INSTANCE" = some (.heapRef 10) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellStatePruningPeriod.className "category" = some (.heapRef 3) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.cellStatePruningPeriod.className "quickAccessSetting" = some (.heapRef 6)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_ClipboardWatchingOnboardingCompleted_clinit_prog
      (Jvm.initJvmState [] .null () settingObj1PrereqHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className "INSTANCE" = some (.heapRef 10) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className "category" = some (.heapRef 3) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.clipboardWatchingOnboardingCompleted.className "quickAccessSetting" = some (.heapRef 7)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_DarkThemeConfig_clinit_prog
      (Jvm.initJvmState [] .null () settingObj1PrereqHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.darkThemeConfig.className "INSTANCE" = some (.heapRef 10) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.darkThemeConfig.className "category" = some (.heapRef 1) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.darkThemeConfig.className "quickAccessSetting" = some (.heapRef 8)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_DisableAGSL_clinit_prog
      (Jvm.initJvmState [] .null () settingObj1PrereqHeap) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.disableAGSL.className "INSTANCE" = some (.heapRef 10) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.disableAGSL.className "category" = some (.heapRef 3) ∧
      st.jvmHeap.getStatic? SettingSealedEnumKind.disableAGSL.className "quickAccessSetting" = some (.heapRef 9)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 SettingSealedEnum_clinit_prog
      (Jvm.initJvmState [] .null ()) = some (.unit, st) ∧
      st.jvmHeap.getStatic? s1SettingSealedEnumCls "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? s1SettingSealedEnumCls "values$delegate" = some (.ext (.lazy s1ValuesLam))) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_init_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_init_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_init_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_init_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_init_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_init_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_init_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 SettingSealedEnum_init_prog
      (Jvm.initJvmState [(0, .heapRef 15)] .null () settingObj1InitHeap) = some (.unit, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 2. Part 1 `Setting_*` getters, bridge methods, `toString`, and `hashCode` (42 programs) -/

theorem settingObjectsPart1_category_and_quickAccess_equiv :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.heapRef 16, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.heapRef 16, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.heapRef 20, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.heapRef 20, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.heapRef 17, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.heapRef 17, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.heapRef 21, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.heapRef 21, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.heapRef 17, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.heapRef 17, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.null, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.heapRef 19, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.heapRef 19, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.heapRef 22, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.heapRef 22, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.heapRef 19, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.heapRef 19, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.heapRef 23, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.heapRef 23, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.heapRef 17, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.heapRef 17, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.heapRef 24, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.heapRef 24, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_getCategory_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.heapRef 19, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_getCategory_1_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.heapRef 19, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_getQuickAccessSetting_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.heapRef 25, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_getQuickAccessSetting_1_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.heapRef 25, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

theorem settingObjectsPart1_toString_and_hashCode_equiv :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_toString_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.str "AlgorithmImplementation", st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_toString_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.str "CellShapeConfig", st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_toString_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.str "CellStatePreview", st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_toString_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.str "CellStatePruningPeriod", st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_toString_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.str "ClipboardWatchingOnboardingCompleted", st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_toString_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.str "DarkThemeConfig", st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_toString_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.str "DisableAGSL", st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.i32 3792022034, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.i32 2842467474, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.i32 2219381128, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.i32 1620488264, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.i32 3294560982, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.i32 3112454694, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.i32 2524859768, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

/-! ### 3. Part 1 `Setting_*` `equals` (7 programs) -/

theorem settingObjectsPart1_equals_equiv (s : SettingSealedEnumKind) (otherTag : Nat) :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_AlgorithmImplementation_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 (if s == .algorithmImplementation then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_AlgorithmImplementation_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .null)] .null () settingObj1InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_AlgorithmImplementation_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .ext (.otherObj otherTag))] .null () settingObj1InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellShapeConfig_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 (if s == .cellShapeConfig then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellShapeConfig_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .null)] .null () settingObj1InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellShapeConfig_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .ext (.otherObj otherTag))] .null () settingObj1InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellStatePreview_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 (if s == .cellStatePreview then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellStatePreview_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .null)] .null () settingObj1InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellStatePreview_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .ext (.otherObj otherTag))] .null () settingObj1InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellStatePruningPeriod_equals_prog
      (Jvm.initJvmState [(0, .heapRef 14), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 (if s == .cellStatePruningPeriod then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellStatePruningPeriod_equals_prog
      (Jvm.initJvmState [(0, .heapRef 14), (1, .null)] .null () settingObj1InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_CellStatePruningPeriod_equals_prog
      (Jvm.initJvmState [(0, .heapRef 14), (1, .ext (.otherObj otherTag))] .null () settingObj1InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_ClipboardWatchingOnboardingCompleted_equals_prog
      (Jvm.initJvmState [(0, .heapRef 12), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 (if s == .clipboardWatchingOnboardingCompleted then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_ClipboardWatchingOnboardingCompleted_equals_prog
      (Jvm.initJvmState [(0, .heapRef 12), (1, .null)] .null () settingObj1InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_ClipboardWatchingOnboardingCompleted_equals_prog
      (Jvm.initJvmState [(0, .heapRef 12), (1, .ext (.otherObj otherTag))] .null () settingObj1InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_DarkThemeConfig_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 (if s == .darkThemeConfig then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_DarkThemeConfig_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .null)] .null () settingObj1InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_DarkThemeConfig_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .ext (.otherObj otherTag))] .null () settingObj1InitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_DisableAGSL_equals_prog
      (Jvm.initJvmState [(0, .heapRef 8), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 (if s == .disableAGSL then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_DisableAGSL_equals_prog
      (Jvm.initJvmState [(0, .heapRef 8), (1, .null)] .null () settingObj1InitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_DisableAGSL_equals_prog
      (Jvm.initJvmState [(0, .heapRef 8), (1, .ext (.otherObj otherTag))] .null () settingObj1InitHeap) =
      some (.i32 0, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases s <;> jvm_prove
  · jvm_auto_step
  · jvm_auto_step
  · cases s <;> jvm_prove
  · jvm_auto_step
  · jvm_auto_step
  · cases s <;> jvm_prove
  · jvm_auto_step
  · jvm_auto_step
  · cases s <;> jvm_prove
  · jvm_auto_step
  · jvm_auto_step
  · cases s <;> jvm_prove
  · jvm_auto_step
  · jvm_auto_step
  · cases s <;> jvm_prove
  · jvm_auto_step
  · jvm_auto_step
  · cases s <;> jvm_prove
  · jvm_auto_step
  · jvm_auto_step

/-! ### 4. `SettingSealedEnum`, `Setting_SealedEnumKt`, and `Setting_desktopKt` (18 programs) -/

private def settingObj1ExpectedValues : Array SettingObj1Val :=
  #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4, .heapRef 5, .heapRef 6, .heapRef 7,
    .heapRef 8, .heapRef 9, .heapRef 10, .heapRef 11, .heapRef 12, .heapRef 13, .heapRef 14]

theorem settingSealedEnum_values_and_accessors_equiv :
    (∃ st,
      Jvm.runJvmRes settingObj1Hooks 80 SettingSealedEnum_values_delegate_lambda_0_prog
        (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 27, st) ∧
      Jvm.extractListArray? st.jvmHeap 27 = some settingObj1ExpectedValues) ∧
    (∃ st,
      Jvm.runJvmRes settingObj1Hooks 40 SettingSealedEnum_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 15)] .null () settingObj1InitHeap) = some (.heapRef 27, st) ∧
      Jvm.extractListArray? st.jvmHeap 27 = some settingObj1ExpectedValues) ∧
    (∃ st,
      Jvm.runJvmRes settingObj1Hooks 40 Setting_SealedEnumKt_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () settingObj1InitHeap) = some (.heapRef 27, st) ∧
      Jvm.extractListArray? st.jvmHeap 27 = some settingObj1ExpectedValues) ∧
    (∃ st,
      Jvm.runJvmRes settingObj1Hooks 40 Setting_desktopKt_get_values_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () settingObj1InitHeap) = some (.heapRef 27, st) ∧
      Jvm.extractListArray? st.jvmHeap 27 = some settingObj1ExpectedValues) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 20 Setting_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () settingObj1InitHeap) = some (.heapRef 15, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 25 Setting_desktopKt_get_sealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () settingObj1InitHeap) = some (.heapRef 15, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step
  · jvm_auto_step

theorem settingSealedEnum_ordinal_and_name_equiv (s : SettingSealedEnumKind) :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 80 SettingSealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 s.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 80 SettingSealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 s.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 80 Setting_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 s.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 80 SettingSealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.str s.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 80 SettingSealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.str s.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 80 Setting_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.str s.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 80 Setting_desktopKt_get_name_prog
      (Jvm.initJvmState [(0, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.str s.sealedName, st)) := by
  cases s <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals jvm_prove

theorem settingSealedEnum_valueOf_equiv (s : SettingSealedEnumKind) :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 50 SettingSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .str s.sealedName)] .null () settingObj1InitHeap) =
      some (.heapRef s.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 50 SettingSealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .str s.sealedName)] .null () settingObj1InitHeap) =
      some (.heapRef s.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 50 Setting_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .str s.sealedName)] .null () settingObj1InitHeap) =
      some (.heapRef s.heapAddr, st)) := by
  cases s <;> refine ⟨?_, ?_, ?_⟩
  all_goals jvm_prove

private theorem settingSealedEnum_ordinalOf_baseFast (s : SettingSealedEnumKind) :
    ∃ endSt,
      Jvm.runJvmResFast settingObj1BaseHooks 80 SettingSealedEnum_ordinalOf_prog 0
        SettingSealedEnum_ordinalOf_prog
        (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s.heapAddr)] .null () settingObj1InitHeap) =
      some (.i32 s.ordinal, endSt) := by
  cases s <;> exact ⟨_, rfl⟩

private theorem settingSealedEnum_checkCast_setting (s : SettingSealedEnumKind) :
    Jvm.evalCheckCast settingObj1Hooks settingObj1InitHeap s1SettingCls (.heapRef s.heapAddr) =
      some (.heapRef s.heapAddr) := by
  cases s <;> rfl

private theorem s1Generic_stepInvokeSpecial_compare
    (hooks : Jvm.JvmHooks SettingObj1Ext Unit) (st : Jvm.JvmState SettingObj1Ext Unit) :
    Jvm.stepInvokeSpecialGeneric hooks st "com/livefront/sealedenum/SealedEnum" "compare"
      "(Ljava/lang/Object;Ljava/lang/Object;)I" =
    hooks.stepInvokeSpecial st "com/livefront/sealedenum/SealedEnum" "compare"
      "(Ljava/lang/Object;Ljava/lang/Object;)I" := rfl

private theorem s1Generic_stepInvokeVirtual_compare
    (hooks : Jvm.JvmHooks SettingObj1Ext Unit) (st : Jvm.JvmState SettingObj1Ext Unit) :
    Jvm.stepInvokeVirtualGeneric hooks st "com/alexvanyo/composelife/ui/settings/SettingSealedEnum"
      "compare"
      "(Lcom/alexvanyo/composelife/ui/settings/Setting;Lcom/alexvanyo/composelife/ui/settings/Setting;)I" =
    hooks.stepInvokeVirtual st "com/alexvanyo/composelife/ui/settings/SettingSealedEnum" "compare"
      "(Lcom/alexvanyo/composelife/ui/settings/Setting;Lcom/alexvanyo/composelife/ui/settings/Setting;)I" := rfl

private theorem s1Mid_stepInvokeSpecial_compare
    (st : Jvm.JvmState SettingObj1Ext Unit) (o2 o1 self : SettingObj1Val) (rest : List SettingObj1Val)
    (hStack : st.stack = o2 :: o1 :: self :: rest) :
    settingObj1MidHooks.stepInvokeSpecial st "com/livefront/sealedenum/SealedEnum" "compare"
      "(Ljava/lang/Object;Ljava/lang/Object;)I" =
    match Jvm.runJvmResFast settingObj1BaseHooks 80 SettingSealedEnum_ordinalOf_prog 0
        SettingSealedEnum_ordinalOf_prog
        (Jvm.initJvmState [(0, self), (1, o1)] .null () st.jvmHeap),
      Jvm.runJvmResFast settingObj1BaseHooks 80 SettingSealedEnum_ordinalOf_prog 0
        SettingSealedEnum_ordinalOf_prog
        (Jvm.initJvmState [(0, self), (1, o2)] .null () st.jvmHeap) with
    | some (.i32 n1, _), some (.i32 n2, _) =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (n1 - n2) :: rest })
    | _, _ => .inr none := by
  cases st; simp only at hStack; subst hStack; rfl

private theorem s1Hooks_stepInvokeVirtual_compare
    (st : Jvm.JvmState SettingObj1Ext Unit) (o2 o1 self : SettingObj1Val) (rest : List SettingObj1Val)
    (hStack : st.stack = o2 :: o1 :: self :: rest) :
    settingObj1Hooks.stepInvokeVirtual st "com/alexvanyo/composelife/ui/settings/SettingSealedEnum"
      "compare"
      "(Lcom/alexvanyo/composelife/ui/settings/Setting;Lcom/alexvanyo/composelife/ui/settings/Setting;)I" =
    match Jvm.runJvmRes settingObj1MidHooks 40 SettingSealedEnum_compare_prog
        (Jvm.initJvmState [(0, self), (1, o1), (2, o2)] .null () st.jvmHeap) with
    | some (v, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
    | none => .inr none := by
  cases st; simp only at hStack; subst hStack; rfl

private def s1CompareLocs (s1 s2 : SettingSealedEnumKind) : Nat → SettingObj1Val :=
  (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s1.heapAddr), (2, .heapRef s2.heapAddr)]
    .null () settingObj1InitHeap).locals

private theorem s1CompareLocs_0 (s1 s2 : SettingSealedEnumKind) : s1CompareLocs s1 s2 0 = .heapRef 15 := rfl
private theorem s1CompareLocs_1 (s1 s2 : SettingSealedEnumKind) : s1CompareLocs s1 s2 1 = .heapRef s1.heapAddr := rfl
private theorem s1CompareLocs_2 (s1 s2 : SettingSealedEnumKind) : s1CompareLocs s1 s2 2 = .heapRef s2.heapAddr := rfl

private theorem s1StepInstr_aload (hooks : Jvm.JvmHooks SettingObj1Ext Unit) (idx : Nat)
    (st : Jvm.JvmState SettingObj1Ext Unit) :
    Jvm.stepInstr hooks (.aload idx) st =
      .inl (some { st with pc := st.pc + 1, stack := st.locals idx :: st.stack }) := rfl

private theorem s1StepInstr_checkcast (hooks : Jvm.JvmHooks SettingObj1Ext Unit) (cls : String)
    (pc : Nat) (v v' : SettingObj1Val) (rest : List SettingObj1Val)
    (locs : Nat → SettingObj1Val) (jh : Jvm.JvmHeap SettingObj1Ext)
    (hc : Jvm.evalCheckCast hooks jh cls v = some v') :
    Jvm.stepInstr hooks (.checkcast cls) ⟨pc, v :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v' :: rest, locs, jh, ()⟩) := by
  dsimp only [Jvm.stepInstr]
  rw [hc]

private theorem s1StepInstr_invokespecial (hooks : Jvm.JvmHooks SettingObj1Ext Unit)
    (cls m d : String) (st : Jvm.JvmState SettingObj1Ext Unit) :
    Jvm.stepInstr hooks (.invokespecial cls m d) st = Jvm.stepInvokeSpecialGeneric hooks st cls m d := rfl

private theorem s1StepInstr_invokevirtual (hooks : Jvm.JvmHooks SettingObj1Ext Unit)
    (cls m d : String) (st : Jvm.JvmState SettingObj1Ext Unit) :
    Jvm.stepInstr hooks (.invokevirtual cls m d) st = Jvm.stepInvokeVirtualGeneric hooks st cls m d := rfl

private theorem s1StepInstr_ireturn (hooks : Jvm.JvmHooks SettingObj1Ext Unit)
    (pc : Nat) (v : SettingObj1Val) (rest : List SettingObj1Val)
    (locs : Nat → SettingObj1Val) (jh : Jvm.JvmHeap SettingObj1Ext) :
    Jvm.stepInstr hooks .ireturn ⟨pc, v :: rest, locs, jh, ()⟩ = .inr (some (hooks.ireturnVal v)) := rfl

private theorem settingSealedEnum_compare_with_hooks (hooks : Jvm.JvmHooks SettingObj1Ext Unit)
    (hSpec : ∀ st,
      hooks.stepInvokeSpecial st "com/livefront/sealedenum/SealedEnum" "compare"
        "(Ljava/lang/Object;Ljava/lang/Object;)I" =
      settingObj1MidHooks.stepInvokeSpecial st "com/livefront/sealedenum/SealedEnum" "compare"
        "(Ljava/lang/Object;Ljava/lang/Object;)I")
    (hRet : ∀ x, hooks.ireturnVal (.i32 x) = .i32 x)
    (s1 s2 : SettingSealedEnumKind) :
    ∃ st,
      Jvm.runJvmRes hooks 40 SettingSealedEnum_compare_prog
        (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s1.heapAddr), (2, .heapRef s2.heapAddr)]
          .null () settingObj1InitHeap) =
      some (.i32 (s1.ordinal - s2.ordinal), st) := by
  obtain ⟨st1, h1⟩ := settingSealedEnum_ordinalOf_baseFast s1
  obtain ⟨st2, h2⟩ := settingSealedEnum_ordinalOf_baseFast s2
  apply Exists.intro
  change Jvm.runJvmRes hooks 40 SettingSealedEnum_compare_prog
    ⟨0, [], s1CompareLocs s1 s2, settingObj1InitHeap, ()⟩ = _
  rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.aload 0) rfl rfl, s1StepInstr_aload]
  dsimp only
  rw [s1CompareLocs_0]
  rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.aload 1) rfl rfl, s1StepInstr_aload]
  dsimp only
  rw [s1CompareLocs_1]
  rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.aload 2) rfl rfl, s1StepInstr_aload]
  dsimp only
  rw [s1CompareLocs_2]
  rw [Jvm.runJvmRes_nonbranch _ _ _ _
    (.invokespecial "com/livefront/sealedenum/SealedEnum" "compare" "(Ljava/lang/Object;Ljava/lang/Object;)I") rfl rfl,
    s1StepInstr_invokespecial, s1Generic_stepInvokeSpecial_compare, hSpec,
    s1Mid_stepInvokeSpecial_compare _ _ _ _ _ rfl]
  dsimp only
  rw [h1, h2]
  dsimp only
  rw [Jvm.runJvmRes_nonbranch _ _ _ _ .ireturn rfl rfl, s1StepInstr_ireturn, hRet]

theorem settingSealedEnum_compare_equiv (s1 s2 : SettingSealedEnumKind) :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 40 SettingSealedEnum_compare_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s1.heapAddr), (2, .heapRef s2.heapAddr)]
        .null () settingObj1InitHeap) =
      some (.i32 (s1.ordinal - s2.ordinal), st)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 40 SettingSealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .heapRef s1.heapAddr), (2, .heapRef s2.heapAddr)]
        .null () settingObj1InitHeap) =
      some (.i32 (s1.ordinal - s2.ordinal), st)) := by
  obtain ⟨stMid, hMid⟩ := settingSealedEnum_compare_with_hooks settingObj1MidHooks (fun _ => rfl) (fun _ => rfl) s1 s2
  have hc1 := settingSealedEnum_checkCast_setting s1
  have hc2 := settingSealedEnum_checkCast_setting s2
  constructor
  · exact settingSealedEnum_compare_with_hooks settingObj1Hooks (fun _ => rfl) (fun _ => rfl) s1 s2
  · apply Exists.intro
    change Jvm.runJvmRes settingObj1Hooks 40 SettingSealedEnum_compare_1_prog
      ⟨0, [], s1CompareLocs s1 s2, settingObj1InitHeap, ()⟩ = _
    rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.aload 0) rfl rfl, s1StepInstr_aload]
    dsimp only
    rw [s1CompareLocs_0]
    rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.aload 1) rfl rfl, s1StepInstr_aload]
    dsimp only
    rw [s1CompareLocs_1]
    rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.checkcast s1SettingCls) rfl rfl,
      s1StepInstr_checkcast _ _ _ _ _ _ _ _ hc1]
    dsimp only
    rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.aload 2) rfl rfl, s1StepInstr_aload]
    dsimp only
    rw [s1CompareLocs_2]
    rw [Jvm.runJvmRes_nonbranch _ _ _ _ (.checkcast s1SettingCls) rfl rfl,
      s1StepInstr_checkcast _ _ _ _ _ _ _ _ hc2]
    dsimp only
    rw [Jvm.runJvmRes_nonbranch _ _ _ _
      (.invokevirtual "com/alexvanyo/composelife/ui/settings/SettingSealedEnum" "compare"
        "(Lcom/alexvanyo/composelife/ui/settings/Setting;Lcom/alexvanyo/composelife/ui/settings/Setting;)I") rfl rfl,
      s1StepInstr_invokevirtual, s1Generic_stepInvokeVirtual_compare,
      s1Hooks_stepInvokeVirtual_compare _ _ _ _ _ rfl]
    dsimp only
    rw [hMid]
    dsimp only
    rw [Jvm.runJvmRes_nonbranch _ _ _ _ .ireturn rfl rfl, s1StepInstr_ireturn]
    rfl

private def settingValueOfLocs (name : String) : Nat → SettingObj1Val :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 15)) 1 (.str name)) 2 (.str name)

private theorem s1Lookupswitch_step_with_handlers {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap)
    (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc : Nat)
    (casesList : List (Int32 × Nat)) (dflt : Nat) (kv : UInt32)
    (s : List (Jvm.JvmVal Ext)) (locs : Nat → Jvm.JvmVal Ext)
    (jh : Jvm.JvmHeap Ext) (hp : Heap) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.lookupswitch casesList dflt :: rest)
      ⟨pc, .i32 kv :: s, locs, jh, hp⟩ =
    let tgt := Jvm.lookupswitchTarget kv casesList dflt
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog tgt
      (prog.drop tgt) ⟨tgt, s, locs, jh, hp⟩ := rfl

private theorem settingValueOf_step_0_to_7 (name : String) :
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) 50
      SettingSealedEnum_valueOf_prog 0 SettingSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 15), (1, .str name)] .null () settingObj1InitHeap) =
    let tgt := Jvm.lookupswitchTarget (settingPart1StringHashCode name)
      [((-1880394730), 68), ((-1716104824), 73), ((-1390863928), 53), ((-1047272622), 8),
       ((-858115886), 28), ((-777285402), 38), ((-430688751), 23), (300471853, 18),
       (1217447129, 33), (1291459575, 43), (1381821035, 58), (1805021569, 63),
       (1826026552, 48), (1896522440, 13)] 120
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) 42
      SettingSealedEnum_valueOf_prog tgt (SettingSealedEnum_valueOf_prog.drop tgt)
      ⟨tgt, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ := by
  jvm_step_n 7
  rw [s1Lookupswitch_step_with_handlers]
  have hsh : Jvm.javaStringHashCode name = settingPart1StringHashCode name :=
    (settingPart1StringHashCode_eq_raw name).symm
  dsimp only [Jvm.stepInvokeVirtualGeneric]
  rw [hsh]
  rfl

private theorem s1Step_aload2 (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc : Nat)
    (name : String) :
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) (fuel + 1) prog pc
      (.aload 2 :: rest) ⟨pc, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) fuel prog (pc + 1)
      rest ⟨pc + 1, [.str name], settingValueOfLocs name, settingObj1InitHeap, ()⟩ := by
  rw [Jvm.runJvmResWithHandlersFast]
  · change (if pc + 1 = pc + 1 then _ else _) = _
    simp only [↓reduceIte]
    rfl
  · intro h; cases h

private theorem s1Step_ldcStr (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc : Nat)
    (name expected : String) :
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) (fuel + 1) prog pc
      (.ldcStr expected :: rest) ⟨pc, [.str name], settingValueOfLocs name, settingObj1InitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) fuel prog (pc + 1)
      rest ⟨pc + 1, [.str expected, .str name], settingValueOfLocs name, settingObj1InitHeap, ()⟩ := by
  rw [Jvm.runJvmResWithHandlersFast]
  · change (if pc + 1 = pc + 1 then _ else _) = _
    simp only [↓reduceIte]
  · intro h; cases h

private theorem s1Step_strEquals_false (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc : Nat)
    (name expected : String) (hNeq : (name == expected) = false) :
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) (fuel + 1) prog pc
      (.invokevirtual "java/lang/String" "equals" "(Ljava/lang/Object;)Z" :: rest)
      ⟨pc, [.str expected, .str name], settingValueOfLocs name, settingObj1InitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) fuel prog (pc + 1)
      rest ⟨pc + 1, [.i32 0], settingValueOfLocs name, settingObj1InitHeap, ()⟩ := by
  rw [Jvm.runJvmResWithHandlersFast]
  · change (if pc + 1 = pc + 1 then
        Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) fuel prog (pc + 1)
          rest ⟨pc + 1, [.i32 (if (name == expected) = true then 1 else 0)],
            settingValueOfLocs name, settingObj1InitHeap, ()⟩
      else _) = _
    simp only [↓reduceIte, hNeq, Bool.false_eq_true]
  · intro h; cases h

private theorem s1Step_ifne_zero (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc validTgt : Nat)
    (name : String) :
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) (fuel + 1) prog pc
      (.ifne validTgt :: rest)
      ⟨pc, [.i32 0], settingValueOfLocs name, settingObj1InitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) fuel prog (pc + 1)
      rest ⟨pc + 1, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ := rfl

private theorem s1Step_goto (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc tgt : Nat)
    (name : String) :
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) (fuel + 1) prog pc
      (.goto tgt :: rest)
      ⟨pc, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) fuel prog tgt
      (prog.drop tgt) ⟨tgt, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ := rfl

private theorem settingValueOf_arm_to_120 (name expected : String) (armPc validTgt : Nat)
    (rest : List Jvm.JvmInstr)
    (hDrop : SettingSealedEnum_valueOf_prog.drop armPc =
      .aload 2 :: .ldcStr expected :: .invokevirtual "java/lang/String" "equals" "(Ljava/lang/Object;)Z" ::
      .ifne validTgt :: .goto 120 :: rest)
    (hNeq : (name == expected) = false) :
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) 42
      SettingSealedEnum_valueOf_prog armPc (SettingSealedEnum_valueOf_prog.drop armPc)
      ⟨armPc, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ =
    Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) 37
      SettingSealedEnum_valueOf_prog 120 (SettingSealedEnum_valueOf_prog.drop 120)
      ⟨120, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ := by
  rw [hDrop, s1Step_aload2, s1Step_ldcStr, s1Step_strEquals_false _ _ _ _ _ _ hNeq,
    s1Step_ifne_zero, s1Step_goto]

/-- Shared suffix of `SettingSealedEnum.valueOf` starting at PC 120 (`new IllegalArgumentException`,
    `makeConcatWithConstants`, `<init>`, `athrow`). -/
private theorem settingValueOf_throw_suffix (name : String) (fuel : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) (fuel + 8)
        SettingSealedEnum_valueOf_prog 120
        (SettingSealedEnum_valueOf_prog.drop 120)
        ⟨120, [], settingValueOfLocs name, settingObj1InitHeap, ()⟩ =
        some (.thrown (.heapRef 26), endSt) ∧
      endSt.jvmHeap.get? 26 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  dsimp only [SettingSealedEnum_valueOf_prog, List.drop]
  jvm_to_fast
  · jvm_auto_step
  · dsimp only [Jvm.JvmHeap.get?, Jvm.JvmHeap.set, Jvm.JvmHeap.alloc, settingObj1InitHeap]
    simp only [Array.size_push, String.append_empty, ← String.append_assoc]
    rfl

/-- For any string `name` not matching one of the 14 `Setting` sealed-enum names (including
    hash collisions with any of the 14 `lookupswitch` keys), `SettingSealedEnum.valueOf`
    throws `IllegalArgumentException("No sealed enum constant " ++ name)`. -/
theorem settingSealedEnum_valueOf_invalid_throws (name : String)
    (hInvalid : ∀ s : SettingSealedEnumKind, name ≠ s.sealedName) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers settingObj1Hooks [] (fun _ _ => none) 50
        SettingSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 15), (1, .str name)] .null () settingObj1InitHeap) =
        some (.thrown (.heapRef 26), endSt) ∧
      endSt.jvmHeap.get? 26 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  have hNeq : ∀ s : SettingSealedEnumKind, (name == s.sealedName) = false := fun s => by
    simp [hInvalid s]
  suffices hFast : ∃ endSt,
      Jvm.runJvmResWithHandlersFast settingObj1Hooks [] (fun _ _ => none) 50
        SettingSealedEnum_valueOf_prog 0 SettingSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 15), (1, .str name)] .null () settingObj1InitHeap) =
        some (.thrown (.heapRef 26), endSt) ∧
      endSt.jvmHeap.get? 26 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) by
    obtain ⟨endSt, hExec, hMsg⟩ := hFast
    exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExec, hMsg⟩
  obtain ⟨stA, hRunA, hMsgA⟩ := settingValueOf_throw_suffix name 29
  obtain ⟨stB, hRunB, hMsgB⟩ := settingValueOf_throw_suffix name 34
  rw [settingValueOf_step_0_to_7]
  dsimp only [Jvm.lookupswitchTarget]
  cases hFind : List.find? (fun (x : Int32 × Nat) => x.1.toUInt32 == settingPart1StringHashCode name)
      [((-1880394730), 68), ((-1716104824), 73), ((-1390863928), 53), ((-1047272622), 8),
       ((-858115886), 28), ((-777285402), 38), ((-430688751), 23), (300471853, 18),
       (1217447129, 33), (1291459575, 43), (1381821035, 58), (1805021569, 63),
       (1826026552, 48), (1896522440, 13)] with
  | none =>
    exact ⟨stB, hRunB, hMsgB⟩
  | some p =>
    have hMem := List.mem_of_find?_eq_some hFind
    rcases p with ⟨k, pc⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 68 111 _ rfl (hNeq .clipboardWatchingOnboardingCompleted)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 73 117 _ rfl (hNeq .cellStatePruningPeriod)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 53 102 _ rfl (hNeq .disableOpenGL)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 8 87 _ rfl (hNeq .cellShapeConfig)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 28 78 _ rfl (hNeq .algorithmImplementation)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 38 84 _ rfl (hNeq .darkThemeConfig)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 23 105 _ rfl (hNeq .doNotKeepProcess)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 18 93 _ rfl (hNeq .patternCollectionsSynchronizationPeriod)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 33 96 _ rfl (hNeq .patternCollectionSources)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 43 108 _ rfl (hNeq .enableClipboardWatching)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 58 90 _ rfl (hNeq .synchronizePatternCollectionsOnMeteredNetwork)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 63 114 _ rfl (hNeq .enableWindowShapeClipping)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 48 99 _ rfl (hNeq .disableAGSL)).trans hRunA, hMsgA⟩
    · exact ⟨stA, (settingValueOf_arm_to_120 name _ 13 81 _ rfl (hNeq .cellStatePreview)).trans hRunA, hMsgA⟩

/-! ### `@Serializable` `ObjectSerializer` (`_init_$_anonymous_`, `get$cachedSerializer`, `serializer`) -/

private def expectedS1ObjSerializer (k : SettingSealedEnumKind) : Jvm.HeapObj SettingObj1Ext :=
  .instance "kotlinx/serialization/internal/ObjectSerializer"
    [("serialName", .str k.serialName),
     ("objectInstance", .heapRef k.heapAddr),
     ("annotationCount", .i32 0)]

/-- Verifies all 3 generated `kotlinx.serialization` methods (`_init_$_anonymous_`,
    `get$cachedSerializer`, and `serializer`) for every Part 1 `Setting` data object,
    confirming the full `serializer -> get$cachedSerializer -> Lazy.getValue -> ObjectSerializer` chain
    produces an `ObjectSerializer` with the exact serial name, singleton `INSTANCE`, and empty annotations. -/
theorem settingObjectsPart1_serializers_equiv :
    (∃ st, Jvm.runJvmRes settingObj1Hooks 15 Setting_AlgorithmImplementation__init___anonymous__prog
      (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .algorithmImplementation)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .algorithmImplementation)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_AlgorithmImplementation_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .algorithmImplementation)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 15 Setting_CellShapeConfig__init___anonymous__prog
      (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellShapeConfig)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellShapeConfig)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellShapeConfig_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellShapeConfig)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 15 Setting_CellStatePreview__init___anonymous__prog
      (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellStatePreview)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellStatePreview)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePreview_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellStatePreview)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 15 Setting_CellStatePruningPeriod__init___anonymous__prog
      (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellStatePruningPeriod)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellStatePruningPeriod)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_CellStatePruningPeriod_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 14)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .cellStatePruningPeriod)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 15 Setting_ClipboardWatchingOnboardingCompleted__init___anonymous__prog
      (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .clipboardWatchingOnboardingCompleted)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .clipboardWatchingOnboardingCompleted)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_ClipboardWatchingOnboardingCompleted_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 12)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .clipboardWatchingOnboardingCompleted)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 15 Setting_DarkThemeConfig__init___anonymous__prog
      (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .darkThemeConfig)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .darkThemeConfig)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DarkThemeConfig_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .darkThemeConfig)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 15 Setting_DisableAGSL__init___anonymous__prog
      (Jvm.initJvmState [] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .disableAGSL)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .disableAGSL)) ∧
    (∃ st, Jvm.runJvmRes settingObj1Hooks 10 Setting_DisableAGSL_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 8)] .null () settingObj1InitHeap) = some (.heapRef 26, st) ∧
      st.jvmHeap.get? 26 = some (expectedS1ObjSerializer .disableAGSL)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (jvm_auto_step; rfl)

end UiSettings.KotlinJvmVerification
