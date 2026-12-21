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

namespace Preferences.KotlinJvmVerification
open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode
open Preferences.Model

/-- Canonical ordinal assigned by `QuickAccessSettingSealedEnum.ordinalOf`. -/
def qaSealedEnumOrdinal : QuickAccessSettingModel → UInt32
  | .algorithmImplementation => 0
  | .darkThemeConfig => 1
  | .cellShapeConfig => 2
  | .synchronizePatternCollectionsOnMeteredNetwork => 3
  | .patternCollectionsSynchronizationPeriod => 4
  | .disableAGSL => 5
  | .disableOpenGL => 6
  | .doNotKeepProcess => 7
  | .enableClipboardWatching => 8
  | .clipboardWatchingOnboardingCompleted => 9
  | .enableWindowShapeClipping => 10
  | .cellStatePruningPeriod => 11

/-- Canonical name assigned by `QuickAccessSettingSealedEnum.nameOf`. -/
def qaSealedEnumName : QuickAccessSettingModel → String
  | .algorithmImplementation => "QuickAccessSetting_AlgorithmImplementation"
  | .darkThemeConfig => "QuickAccessSetting_DarkThemeConfig"
  | .cellShapeConfig => "QuickAccessSetting_CellShapeConfig"
  | .synchronizePatternCollectionsOnMeteredNetwork =>
      "QuickAccessSetting_SynchronizePatternCollectionsOnMeteredNetwork"
  | .patternCollectionsSynchronizationPeriod =>
      "QuickAccessSetting_PatternCollectionsSynchronizationPeriod"
  | .disableAGSL => "QuickAccessSetting_DisableAGSL"
  | .disableOpenGL => "QuickAccessSetting_DisableOpenGL"
  | .doNotKeepProcess => "QuickAccessSetting_DoNotKeepProcess"
  | .enableClipboardWatching => "QuickAccessSetting_EnableClipboardWatching"
  | .clipboardWatchingOnboardingCompleted =>
      "QuickAccessSetting_ClipboardWatchingOnboardingCompleted"
  | .enableWindowShapeClipping => "QuickAccessSetting_EnableWindowShapeClipping"
  | .cellStatePruningPeriod => "QuickAccessSetting_CellStatePruningPeriod"

/-- Canonical ordered list of all 12 `QuickAccessSetting` entries. -/
def allQuickAccessSettings : List QuickAccessSettingModel :=
  [ .algorithmImplementation,
    .darkThemeConfig,
    .cellShapeConfig,
    .synchronizePatternCollectionsOnMeteredNetwork,
    .patternCollectionsSynchronizationPeriod,
    .disableAGSL,
    .disableOpenGL,
    .doNotKeepProcess,
    .enableClipboardWatching,
    .clipboardWatchingOnboardingCompleted,
    .enableWindowShapeClipping,
    .cellStatePruningPeriod ]

private def qaCheckInstanceOf (cls : String) (v : PVal) : Bool :=
  match cls, v with
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$AlgorithmImplementation",
      .ext (.qa .algorithmImplementation) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DarkThemeConfig",
      .ext (.qa .darkThemeConfig) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellShapeConfig",
      .ext (.qa .cellShapeConfig) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork",
      .ext (.qa .synchronizePatternCollectionsOnMeteredNetwork) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod",
      .ext (.qa .patternCollectionsSynchronizationPeriod) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableAGSL",
      .ext (.qa .disableAGSL) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL",
      .ext (.qa .disableOpenGL) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess",
      .ext (.qa .doNotKeepProcess) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching",
      .ext (.qa .enableClipboardWatching) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$ClipboardWatchingOnboardingCompleted",
      .ext (.qa .clipboardWatchingOnboardingCompleted) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping",
      .ext (.qa .enableWindowShapeClipping) => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellStatePruningPeriod",
      .ext (.qa .cellStatePruningPeriod) => true
  | _, _ => prefBaseHooks.checkInstanceOf cls v

private def qaIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "java/util/List", "java/util/List" => true
  | "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum",
      "com/livefront/sealedenum/SealedEnum" => true
  | _, _ => prefIsSubtypeOf subCls supCls

private def qaResolveStatic (st : PState) (cls field desc : String) : Option PVal :=
  match cls, field with
  | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
    some (.str "LazyThreadSafetyMode.PUBLICATION")
  | _, _ => prefBaseHooks.resolveStatic st cls field desc

private def qaStepInvokeSpecial (st : PState) (cls method desc : String) :
    Sum (Option PState) (Option PVal) :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$AlgorithmImplementation", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellShapeConfig", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellStatePruningPeriod", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$ClipboardWatchingOnboardingCompleted", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$Companion", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DarkThemeConfig", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableAGSL", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum", "<init>", "()V",
      .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
      .ext (.qa b) :: .ext (.qa a) :: _self :: rest =>
    let diff : UInt32 := qaSealedEnumOrdinal a - qaSealedEnumOrdinal b
    .inl (some { st with pc := st.pc + 1, stack := .i32 diff :: rest })
  | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
      .str _ :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "java/lang/IllegalArgumentException" _) =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | _, _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc

private def qaStepInvokeStatic (st : PState) (cls method desc : String) :
    Sum (Option PState) (Option PVal) :=
  match cls, method, desc, st.stack with
  | "kotlin/collections/CollectionsKt", "listOf", "([Ljava/lang/Object;)Ljava/util/List;",
      .heapRef arrAddr :: rest =>
    match st.jvmHeap.get? arrAddr with
    | some (.objArray _ _) =>
      let (listAddr, h') := st.jvmHeap.alloc (.instance "java/util/List" [("arr", .heapRef arrAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
    | _ => .inr none
  | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
      fnVal :: modeVal :: rest =>
    let (lazyAddr, h') := st.jvmHeap.alloc
      (.instance "kotlin/Lazy" [("mode", modeVal), ("fn", fnVal)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef lazyAddr :: rest, jvmHeap := h' })
  | "com/alexvanyo/composelife/preferences/QuickAccessSetting_SealedEnumKt", "getOrdinal",
      "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)I", .ext (.qa q) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (qaSealedEnumOrdinal q) :: rest })
  | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc

private def javaStringHashCode (s : String) : UInt32 :=
  s.toList.foldl (fun h c => h * 31 + UInt32.ofNat c.toNat) 0

private def qaStepInvokeVirtual (st : PState) (cls method desc : String) :
    Sum (Option PState) (Option PVal) :=
  match cls, method, desc, st.stack with
  | "java/lang/String", "hashCode", "()I", .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (javaStringHashCode s) :: rest })
  | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", other :: .str s :: rest =>
    let eq := match other with | .str t => s == t | _ => false
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum", "ordinalOf",
      "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)I", .ext (.qa q) :: _self :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (qaSealedEnumOrdinal q) :: rest })
  | "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum", "nameOf",
      "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)Ljava/lang/String;",
      .ext (.qa q) :: _self :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (qaSealedEnumName q) :: rest })
  | "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum", "valueOf",
      "(Ljava/lang/String;)Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;",
      .str s :: _self :: rest =>
    match allQuickAccessSettings.find? (fun q => qaSealedEnumName q == s) with
    | some q => .inl (some { st with pc := st.pc + 1, stack := .ext (.qa q) :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum", "compare",
      "(Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;Lcom/alexvanyo/composelife/preferences/QuickAccessSetting;)I",
      .ext (.qa b) :: .ext (.qa a) :: _self :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (qaSealedEnumOrdinal a - qaSealedEnumOrdinal b) :: rest })
  | "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum", "getValues",
      "()Ljava/util/List;", _self :: rest =>
    match st.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum"
        "values$delegate" with
    | some (.heapRef lazyAddr) =>
      match st.jvmHeap.get? lazyAddr with
      | some (.instance "kotlin/Lazy" fields) =>
        match fields.lookup "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _ => .inr none
  | _, _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc

private def qaStepInvokeInterface (st : PState) (cls method desc : String) :
    Sum (Option PState) (Option PVal) :=
  match cls, method, desc, st.stack with
  | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "kotlin/Lazy" fields) =>
      match fields.lookup "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _ => .inr none
  | _, _, _, _ => prefBaseHooks.stepInvokeInterface st cls method desc

private def qaStepInvokeDynamic (st : PState) (bsmKind bsmArg _desc : String) :
    Sum (Option PState) (Option PVal) :=
  if bsmKind == "LambdaMetafactory" then
    let (fnAddr, h') := st.jvmHeap.alloc
      (.instance "kotlin/jvm/functions/Function0" [("target", .str bsmArg)])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef fnAddr :: st.stack, jvmHeap := h' })
  else .inr none

private def qaEnumHooks : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    isSubtypeOf := qaIsSubtypeOf
    checkInstanceOf := qaCheckInstanceOf
    resolveStatic := qaResolveStatic
    stepInvokeSpecial := qaStepInvokeSpecial
    stepInvokeStatic := qaStepInvokeStatic
    stepInvokeVirtual := qaStepInvokeVirtual
    stepInvokeInterface := qaStepInvokeInterface
    stepInvokeDynamic := qaStepInvokeDynamic }

local instance : Jvm.HasDefaultIsZero qaEnumHooks := ⟨rfl⟩

/-! ### `QuickAccessSetting` interface & `Companion` (3 methods) -/

theorem quickAccessSetting_companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/QuickAccessSetting$Companion" [])).2
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_Companion_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem quickAccessSetting_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_Companion_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/QuickAccessSetting$Companion"
        "$$INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem quickAccessSetting_clinit_equiv (compVal : PVal) :
    let jh0 := ({} : Jvm.JvmHeap PrefExt).setStatic
      "com/alexvanyo/composelife/preferences/QuickAccessSetting$Companion" "$$INSTANCE" compVal
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_clinit_prog
        (initPrefJvmState [] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/QuickAccessSetting"
        "Companion" = some compVal := by
  dsimp only; jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### `QuickAccessSetting` 12 data objects (60 methods) -/

theorem qa_algorithmImplementation_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$AlgorithmImplementation"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_AlgorithmImplementation_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_AlgorithmImplementation_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "AlgorithmImplementation", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_AlgorithmImplementation_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 2634428296, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_AlgorithmImplementation_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_AlgorithmImplementation_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_AlgorithmImplementation_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_cellShapeConfig_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellShapeConfig"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_CellShapeConfig_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_CellShapeConfig_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "CellShapeConfig", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_CellShapeConfig_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 3110926344, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_CellShapeConfig_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_CellShapeConfig_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_CellShapeConfig_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_cellStatePruningPeriod_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellStatePruningPeriod"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_CellStatePruningPeriod_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_CellStatePruningPeriod_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "CellStatePruningPeriod", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_CellStatePruningPeriod_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 1028957202, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_CellStatePruningPeriod_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_CellStatePruningPeriod_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_CellStatePruningPeriod_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_clipboardWatchingOnboardingCompleted_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$ClipboardWatchingOnboardingCompleted"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_ClipboardWatchingOnboardingCompleted_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_ClipboardWatchingOnboardingCompleted_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "ClipboardWatchingOnboardingCompleted", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_ClipboardWatchingOnboardingCompleted_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 1062833440, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_ClipboardWatchingOnboardingCompleted_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_ClipboardWatchingOnboardingCompleted_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_ClipboardWatchingOnboardingCompleted_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_darkThemeConfig_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$DarkThemeConfig"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DarkThemeConfig_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DarkThemeConfig_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "DarkThemeConfig", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DarkThemeConfig_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 3380913564, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DarkThemeConfig_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DarkThemeConfig_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DarkThemeConfig_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_disableAGSL_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableAGSL"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DisableAGSL_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DisableAGSL_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "DisableAGSL", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DisableAGSL_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 4189246446, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DisableAGSL_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DisableAGSL_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DisableAGSL_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_disableOpenGL_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DisableOpenGL_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DisableOpenGL_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "DisableOpenGL", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DisableOpenGL_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 1920721918, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DisableOpenGL_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DisableOpenGL_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DisableOpenGL_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_doNotKeepProcess_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DoNotKeepProcess_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DoNotKeepProcess_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "DoNotKeepProcess", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_DoNotKeepProcess_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 3919427611, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DoNotKeepProcess_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_DoNotKeepProcess_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_DoNotKeepProcess_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_enableClipboardWatching_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_EnableClipboardWatching_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_EnableClipboardWatching_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "EnableClipboardWatching", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_EnableClipboardWatching_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 489036461, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_EnableClipboardWatching_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_EnableClipboardWatching_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_EnableClipboardWatching_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_enableWindowShapeClipping_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_EnableWindowShapeClipping_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_EnableWindowShapeClipping_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "EnableWindowShapeClipping", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_EnableWindowShapeClipping_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 3770522295, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_EnableWindowShapeClipping_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_EnableWindowShapeClipping_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_EnableWindowShapeClipping_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_patternCollectionsSynchronizationPeriod_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_PatternCollectionsSynchronizationPeriod_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_PatternCollectionsSynchronizationPeriod_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "PatternCollectionsSynchronizationPeriod", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_PatternCollectionsSynchronizationPeriod_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 253536483, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_PatternCollectionsSynchronizationPeriod_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_PatternCollectionsSynchronizationPeriod_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_PatternCollectionsSynchronizationPeriod_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem qa_synchronizePatternCollectionsOnMeteredNetwork_equiv :
    let cls := "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork"
    let jh1 := ((({} : Jvm.JvmHeap PrefExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_SynchronizePatternCollectionsOnMeteredNetwork_init_prog (initPrefJvmState [(0, .heapRef 0)] jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_SynchronizePatternCollectionsOnMeteredNetwork_toString_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.str "SynchronizePatternCollectionsOnMeteredNetwork", s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_SynchronizePatternCollectionsOnMeteredNetwork_hashCode_prog (initPrefJvmState [(0, .heapRef 0)]) = some (.i32 3583597729, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_SynchronizePatternCollectionsOnMeteredNetwork_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 20 QuickAccessSetting_SynchronizePatternCollectionsOnMeteredNetwork_equals_prog (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes qaEnumHooks 10 QuickAccessSetting_SynchronizePatternCollectionsOnMeteredNetwork_clinit_prog (initPrefJvmState []) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-! ### `QuickAccessSettingSealedEnum` (12 methods) -/

theorem qaSealedEnum_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum" [])).2
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 10 QuickAccessSettingSealedEnum_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnum_getValues_equiv (self : PVal) :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc (.instance "java/util/List" [])).2
    let jh1 := (jh0.alloc (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2
    let jh2 := jh1.setStatic "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum"
      "values$delegate" (.heapRef 1)
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSettingSealedEnum_getValues_prog
        (initPrefJvmState [(0, self)] jh2) = some (.heapRef 0, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnum_ordinalOf_equiv (self : PVal) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 100 QuickAccessSettingSealedEnum_ordinalOf_prog
        (initPrefJvmState [(0, self), (1, .ext (.qa q))]) =
        some (.i32 (qaSealedEnumOrdinal q), endSt) := by
  cases q <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, qaSealedEnumOrdinal]; jvm_auto_step)

theorem qaSealedEnum_nameOf_equiv (self : PVal) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 100 QuickAccessSettingSealedEnum_nameOf_prog
        (initPrefJvmState [(0, self), (1, .ext (.qa q))]) =
        some (.str (qaSealedEnumName q), endSt) := by
  cases q <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, qaSealedEnumName]; jvm_auto_step)

private def qaSealedEnumNameHash : QuickAccessSettingModel → UInt32
  | .algorithmImplementation => 407024929
  | .darkThemeConfig => 4293448757
  | .cellShapeConfig => 4023461537
  | .synchronizePatternCollectionsOnMeteredNetwork => 404273530
  | .patternCollectionsSynchronizationPeriod => 137682044
  | .disableAGSL => 3122673415
  | .disableOpenGL => 3441222871
  | .doNotKeepProcess => 2143247522
  | .enableClipboardWatching => 2556600390
  | .clipboardWatchingOnboardingCompleted => 485140519
  | .enableWindowShapeClipping => 2129600016
  | .cellStatePruningPeriod => 1511294809

private theorem step_qa_string_hashCode {pc : Nat} {s : String} {h : UInt32}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hh : javaStringHashCode s = h) :
    Jvm.stepInstr qaEnumHooks (.invokevirtual "java/lang/String" "hashCode" "()I")
      ⟨pc, .str s :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 h :: rest, locs, jh, ()⟩) := by
  change Sum.inl (some (⟨pc + 1, .i32 (javaStringHashCode s) :: rest, locs, jh, ()⟩ : PState)) = _
  rw [hh]

set_option maxRecDepth 2000 in
theorem qaSealedEnum_valueOf_equiv (self : PVal) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 60 QuickAccessSettingSealedEnum_valueOf_prog
        (initPrefJvmState [(0, self), (1, .str (qaSealedEnumName q))]) =
        some (.ext (.qa q), endSt) := by
  have hhc : javaStringHashCode (qaSealedEnumName q) = qaSealedEnumNameHash q := by
    cases q <;> decide
  cases q <;> (
    jvm_to_fast
    dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, qaSealedEnumName]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr qaEnumHooks rfl (by simp)
      (step_qa_string_hashCode hhc) rfl]
    jvm_auto_step)

theorem qaSealedEnum_compare_equiv (self : PVal) (a b : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSettingSealedEnum_compare_prog
        (initPrefJvmState [(0, self), (1, .ext (.qa a)), (2, .ext (.qa b))]) =
        some (.i32 (qaSealedEnumOrdinal a - qaSealedEnumOrdinal b), endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnum_values_delegate_lambda_0_equiv :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 80 QuickAccessSettingSealedEnum_values_delegate_lambda_0_prog
        (initPrefJvmState []) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.objArray "com/alexvanyo/composelife/preferences/QuickAccessSetting"
        (allQuickAccessSettings.map (fun q => .ext (.qa q))).toArray) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem qaSealedEnum_ordinalOf_1_equiv (self : PVal) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSettingSealedEnum_ordinalOf_1_prog
        (initPrefJvmState [(0, self), (1, .ext (.qa q))]) =
        some (.i32 (qaSealedEnumOrdinal q), endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnum_nameOf_1_equiv (self : PVal) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSettingSealedEnum_nameOf_1_prog
        (initPrefJvmState [(0, self), (1, .ext (.qa q))]) =
        some (.str (qaSealedEnumName q), endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnum_valueOf_1_equiv (self : PVal) (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSettingSealedEnum_valueOf_1_prog
        (initPrefJvmState [(0, self), (1, .str (qaSealedEnumName q))]) =
        some (.ext (.qa q), endSt) := by
  cases q <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, qaSealedEnumName]; jvm_auto_step)

theorem qaSealedEnum_compare_1_equiv (self : PVal) (a b : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSettingSealedEnum_compare_1_prog
        (initPrefJvmState [(0, self), (1, .ext (.qa a)), (2, .ext (.qa b))]) =
        some (.i32 (qaSealedEnumOrdinal a - qaSealedEnumOrdinal b), endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnum_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 20 QuickAccessSettingSealedEnum_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum"
        "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum"
        "values$delegate" = some (.heapRef 2) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-! ### `QuickAccessSetting_SealedEnumKt` (5 methods) & `QuickAccessSetting_desktopKt` (2 methods) -/

theorem qaSealedEnumKt_getOrdinal_equiv (q : QuickAccessSettingModel) :
    let jh0 := ({} : Jvm.JvmHeap PrefExt).setStatic
      "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum" "INSTANCE" (.heapRef 99)
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSetting_SealedEnumKt_getOrdinal_prog
        (initPrefJvmState [(0, .ext (.qa q))] jh0) = some (.i32 (qaSealedEnumOrdinal q), endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnumKt_getName_equiv (q : QuickAccessSettingModel) :
    let jh0 := ({} : Jvm.JvmHeap PrefExt).setStatic
      "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum" "INSTANCE" (.heapRef 99)
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSetting_SealedEnumKt_getName_prog
        (initPrefJvmState [(0, .ext (.qa q))] jh0) = some (.str (qaSealedEnumName q), endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnumKt_getValues_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc (.instance "java/util/List" [])).2
    let jh1 := (jh0.alloc (.instance "kotlin/Lazy" [("value", .heapRef 0)])).2
    let jh2 := (jh1.setStatic "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum"
      "INSTANCE" (.heapRef 99)).setStatic
      "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum" "values$delegate" (.heapRef 1)
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSetting_SealedEnumKt_getValues_prog
        (initPrefJvmState [(0, .heapRef 0)] jh2) = some (.heapRef 0, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnumKt_getSealedEnum_equiv (compAddr : Nat) :
    let jh0 := ({} : Jvm.JvmHeap PrefExt).setStatic
      "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum" "INSTANCE" (.heapRef 99)
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSetting_SealedEnumKt_getSealedEnum_prog
        (initPrefJvmState [(0, .heapRef compAddr)] jh0) = some (.heapRef 99, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaSealedEnumKt_valueOf_equiv (compAddr : Nat) (q : QuickAccessSettingModel) :
    let jh0 := ({} : Jvm.JvmHeap PrefExt).setStatic
      "com/alexvanyo/composelife/preferences/QuickAccessSettingSealedEnum" "INSTANCE" (.heapRef 99)
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSetting_SealedEnumKt_valueOf_prog
        (initPrefJvmState [(0, .heapRef compAddr), (1, .str (qaSealedEnumName q))] jh0) =
        some (.ext (.qa q), endSt) := by
  cases q <;> (dsimp only; jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl, qaSealedEnumName]; jvm_auto_step)

theorem qaDesktopKt_get_ordinal_equiv (q : QuickAccessSettingModel) :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 15 QuickAccessSetting_desktopKt_get_ordinal_prog
        (initPrefJvmState [(0, .ext (.qa q))]) = some (.i32 (qaSealedEnumOrdinal q), endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem qaDesktopKt_get_ordinal_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes qaEnumHooks 5 QuickAccessSetting_desktopKt_get_ordinal_annotations_prog
        (initPrefJvmState []) = some (.unit, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

/-- Bijection between `QuickAccessSettingModel` and `QuickAccessSettingSealedEnum` ordinals/names/values. -/
theorem qaSealedEnum_bijection (q : QuickAccessSettingModel) :
    allQuickAccessSettings[(qaSealedEnumOrdinal q).toNat]? = some q ∧
    allQuickAccessSettings.find? (fun x => qaSealedEnumName x == qaSealedEnumName q) = some q := by
  cases q <;> decide

end Preferences.KotlinJvmVerification
