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
import ComposeLife.Preferences.Contract
import models.PreferencesModel

namespace Preferences.KotlinJvmVerification

open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode
open Preferences.Model

set_option maxRecDepth 8000

/-! ### Pure Models & Canonical Heap Layout for `LoadedComposeLifePreferences` -/

def clsLoadedPrefs : String :=
  "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences"

def clsLoadedPrefsCompanion : String :=
  "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences$Companion"

def loadedPrefsCopyDesc : String :=
  "(Ljava/util/Set;Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lcom/alexvanyo/composelife/preferences/CurrentShapeType;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;ZZZLcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;ZZZLcom/alexvanyo/composelife/sessionvalue/SessionValue;ZLcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;"

def boolToI32 (b : Bool) : UInt32 :=
  if b then 1 else 0

def boolHashCode (b : Bool) : UInt32 :=
  if b then 1231 else 1237

/-- Order-insensitive finite-set equality matching `java.util.Set.equals` on `Set<QuickAccessSetting>`. -/
def qaModelSetEq (a b : List QuickAccessSettingModel) : Bool :=
  a.all (fun x => b.contains x) && b.all (fun x => a.contains x)

theorem qaModelSetEq_refl (a : List QuickAccessSettingModel) : qaModelSetEq a a = true := by
  simp [qaModelSetEq]

/-- Structural `Object.equals` extension for `LoadedComposeLifePreferences`, extending `prefBeqExt`
with order-insensitive `Set<QuickAccessSetting>` equality. -/
def loadedPrefsBeqExt : PrefExt → PrefExt → Bool
  | .qaModelSet a, .qaModelSet b => qaModelSetEq a b
  | a, b => prefBeqExt a b

/-- Exact Kotlin `data class LoadedComposeLifePreferences.equals` semantics. -/
def loadedPrefsJavaEq (a b : LoadedPrefsModel) : Bool :=
  qaModelSetEq a.quickAccessSettings b.quickAccessSettings &&
  (a.algorithmChoice == b.algorithmChoice) &&
  (a.currentShapeType == b.currentShapeType) &&
  svRRJavaEq a.roundRectangleSessionValue b.roundRectangleSessionValue &&
  (a.darkThemeConfig == b.darkThemeConfig) &&
  (a.disableAGSL == b.disableAGSL) &&
  (a.disableOpenGL == b.disableOpenGL) &&
  (a.doNotKeepProcess == b.doNotKeepProcess) &&
  (a.touchToolConfig == b.touchToolConfig) &&
  (a.stylusToolConfig == b.stylusToolConfig) &&
  (a.mouseToolConfig == b.mouseToolConfig) &&
  (a.completedClipboardWatchingOnboarding == b.completedClipboardWatchingOnboarding) &&
  (a.enableClipboardWatching == b.enableClipboardWatching) &&
  (a.synchronizePatternCollectionsOnMeteredNetwork == b.synchronizePatternCollectionsOnMeteredNetwork) &&
  (a.syncPeriodSessionValue == b.syncPeriodSessionValue) &&
  (a.enableWindowShapeClipping == b.enableWindowShapeClipping) &&
  (a.pruningPeriodSessionValue == b.pruningPeriodSessionValue)

/-- Exact Kotlin `data class LoadedComposeLifePreferences.hashCode` 31-polynomial fold. -/
def loadedPrefsHashCode (hashExt : PrefExt → UInt32) (lp : LoadedPrefsModel) : UInt32 :=
  let h1 := hashExt (.qaModelSet lp.quickAccessSettings)
  let h2 := h1 * 31 + hashExt (.alg lp.algorithmChoice)
  let h3 := h2 * 31 + hashExt (.shapeType lp.currentShapeType)
  let h4 := h3 * 31 + hashExt (.svRR lp.roundRectangleSessionValue)
  let h5 := h4 * 31 + hashExt (.dark lp.darkThemeConfig)
  let h6 := h5 * 31 + boolHashCode lp.disableAGSL
  let h7 := h6 * 31 + boolHashCode lp.disableOpenGL
  let h8 := h7 * 31 + boolHashCode lp.doNotKeepProcess
  let h9 := h8 * 31 + hashExt (.tool lp.touchToolConfig)
  let h10 := h9 * 31 + hashExt (.tool lp.stylusToolConfig)
  let h11 := h10 * 31 + hashExt (.tool lp.mouseToolConfig)
  let h12 := h11 * 31 + boolHashCode lp.completedClipboardWatchingOnboarding
  let h13 := h12 * 31 + boolHashCode lp.enableClipboardWatching
  let h14 := h13 * 31 + boolHashCode lp.synchronizePatternCollectionsOnMeteredNetwork
  let h15 := h14 * 31 + hashExt (.svPeriod lp.syncPeriodSessionValue)
  let h16 := h15 * 31 + boolHashCode lp.enableWindowShapeClipping
  h16 * 31 + hashExt (.svPeriod lp.pruningPeriodSessionValue)

/-- Exact Kotlin `data class LoadedComposeLifePreferences.toString` formatting. -/
def loadedPrefsToString (fmtExt : PrefExt → String) (lp : LoadedPrefsModel) : String :=
  "LoadedComposeLifePreferences(quickAccessSettings=" ++ fmtExt (.qaModelSet lp.quickAccessSettings) ++ (
  ", algorithmChoice=" ++ fmtExt (.alg lp.algorithmChoice) ++ (
  ", currentShapeType=" ++ fmtExt (.shapeType lp.currentShapeType) ++ (
  ", roundRectangleSessionValue=" ++ fmtExt (.svRR lp.roundRectangleSessionValue) ++ (
  ", darkThemeConfig=" ++ fmtExt (.dark lp.darkThemeConfig) ++ (
  ", disableAGSL=" ++ (if lp.disableAGSL then "true" else "false") ++ (
  ", disableOpenGL=" ++ (if lp.disableOpenGL then "true" else "false") ++ (
  ", doNotKeepProcess=" ++ (if lp.doNotKeepProcess then "true" else "false") ++ (
  ", touchToolConfig=" ++ fmtExt (.tool lp.touchToolConfig) ++ (
  ", stylusToolConfig=" ++ fmtExt (.tool lp.stylusToolConfig) ++ (
  ", mouseToolConfig=" ++ fmtExt (.tool lp.mouseToolConfig) ++ (
  ", completedClipboardWatchingOnboarding=" ++ (if lp.completedClipboardWatchingOnboarding then "true" else "false") ++ (
  ", enableClipboardWatching=" ++ (if lp.enableClipboardWatching then "true" else "false") ++ (
  ", synchronizePatternCollectionsOnMeteredNetwork=" ++
    (if lp.synchronizePatternCollectionsOnMeteredNetwork then "true" else "false") ++ (
  ", patternCollectionsSynchronizationPeriodSessionValue=" ++ fmtExt (.svPeriod lp.syncPeriodSessionValue) ++ (
  ", enableWindowShapeClipping=" ++ (if lp.enableWindowShapeClipping then "true" else "false") ++ (
  ", cellStatePruningPeriodSessionValue=" ++ fmtExt (.svPeriod lp.pruningPeriodSessionValue) ++ ")"))))))))))))))))

/-- Pure model of `LoadedComposeLifePreferences.Companion.Defaults` given the 6 generated default UUIDs. -/
def defaultLoadedPrefs (rrSid rrVid syncSid syncVid pruneSid pruneVid : String) : LoadedPrefsModel where
  quickAccessSettings := []
  algorithmChoice := .hashLife
  currentShapeType := .roundRectangle
  roundRectangleSessionValue := ⟨rrSid, rrVid, defaultRoundRectangle⟩
  darkThemeConfig := .followSystem
  disableAGSL := false
  disableOpenGL := false
  doNotKeepProcess := false
  touchToolConfig := .pan
  stylusToolConfig := .draw
  mouseToolConfig := .draw
  completedClipboardWatchingOnboarding := false
  enableClipboardWatching := false
  synchronizePatternCollectionsOnMeteredNetwork := false
  syncPeriodSessionValue := ⟨syncSid, syncVid, "PT24H"⟩
  enableWindowShapeClipping := false
  pruningPeriodSessionValue := ⟨pruneSid, pruneVid, "PT24H"⟩

/-- Pure model of `LoadedComposeLifePreferences.copy$default`: for each bit `i ∈ [0..16]`,
bit clear (`(mask &&& (1 <<< i)) == 0`) selects `ovr.field_i`, bit set selects `lp.field_i`. -/
def applyLoadedPrefsCopyDefault (lp ovr : LoadedPrefsModel) (mask : UInt32) : LoadedPrefsModel where
  quickAccessSettings := if (mask &&& 1) == 0 then ovr.quickAccessSettings else lp.quickAccessSettings
  algorithmChoice := if (mask &&& 2) == 0 then ovr.algorithmChoice else lp.algorithmChoice
  currentShapeType := if (mask &&& 4) == 0 then ovr.currentShapeType else lp.currentShapeType
  roundRectangleSessionValue :=
    if (mask &&& 8) == 0 then ovr.roundRectangleSessionValue else lp.roundRectangleSessionValue
  darkThemeConfig := if (mask &&& 16) == 0 then ovr.darkThemeConfig else lp.darkThemeConfig
  disableAGSL := if (mask &&& 32) == 0 then ovr.disableAGSL else lp.disableAGSL
  disableOpenGL := if (mask &&& 64) == 0 then ovr.disableOpenGL else lp.disableOpenGL
  doNotKeepProcess := if (mask &&& 128) == 0 then ovr.doNotKeepProcess else lp.doNotKeepProcess
  touchToolConfig := if (mask &&& 256) == 0 then ovr.touchToolConfig else lp.touchToolConfig
  stylusToolConfig := if (mask &&& 512) == 0 then ovr.stylusToolConfig else lp.stylusToolConfig
  mouseToolConfig := if (mask &&& 1024) == 0 then ovr.mouseToolConfig else lp.mouseToolConfig
  completedClipboardWatchingOnboarding :=
    if (mask &&& 2048) == 0 then ovr.completedClipboardWatchingOnboarding else lp.completedClipboardWatchingOnboarding
  enableClipboardWatching :=
    if (mask &&& 4096) == 0 then ovr.enableClipboardWatching else lp.enableClipboardWatching
  synchronizePatternCollectionsOnMeteredNetwork :=
    if (mask &&& 8192) == 0 then ovr.synchronizePatternCollectionsOnMeteredNetwork
    else lp.synchronizePatternCollectionsOnMeteredNetwork
  syncPeriodSessionValue :=
    if (mask &&& 16384) == 0 then ovr.syncPeriodSessionValue else lp.syncPeriodSessionValue
  enableWindowShapeClipping :=
    if (mask &&& 32768) == 0 then ovr.enableWindowShapeClipping else lp.enableWindowShapeClipping
  pruningPeriodSessionValue :=
    if (mask &&& 65536) == 0 then ovr.pruningPeriodSessionValue else lp.pruningPeriodSessionValue

/-- Canonical JVM instance field list produced by `LoadedComposeLifePreferences.<init>`. -/
def loadedPrefsFields (lp : LoadedPrefsModel) : List (String × PVal) :=
  [ ("cellStatePruningPeriodSessionValue", .ext (.svPeriod lp.pruningPeriodSessionValue))
  , ("enableWindowShapeClipping", .i32 (boolToI32 lp.enableWindowShapeClipping))
  , ("patternCollectionsSynchronizationPeriodSessionValue", .ext (.svPeriod lp.syncPeriodSessionValue))
  , ("synchronizePatternCollectionsOnMeteredNetwork", .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork))
  , ("enableClipboardWatching", .i32 (boolToI32 lp.enableClipboardWatching))
  , ("completedClipboardWatchingOnboarding", .i32 (boolToI32 lp.completedClipboardWatchingOnboarding))
  , ("mouseToolConfig", .ext (.tool lp.mouseToolConfig))
  , ("stylusToolConfig", .ext (.tool lp.stylusToolConfig))
  , ("touchToolConfig", .ext (.tool lp.touchToolConfig))
  , ("doNotKeepProcess", .i32 (boolToI32 lp.doNotKeepProcess))
  , ("disableOpenGL", .i32 (boolToI32 lp.disableOpenGL))
  , ("disableAGSL", .i32 (boolToI32 lp.disableAGSL))
  , ("darkThemeConfig", .ext (.dark lp.darkThemeConfig))
  , ("roundRectangleSessionValue", .ext (.svRR lp.roundRectangleSessionValue))
  , ("currentShapeType", .ext (.shapeType lp.currentShapeType))
  , ("algorithmChoice", .ext (.alg lp.algorithmChoice))
  , ("quickAccessSettings", .ext (.qaModelSet lp.quickAccessSettings))
  ]

/-! ### Hooks for `LoadedComposeLifePreferences` and `LoadedComposeLifePreferences$Companion` -/

/-- Parameterized JVM hooks for `LoadedComposeLifePreferences` and its `Companion`. -/
def mkLoadedPrefsHooks
    (fmtExt : PrefExt → String := fun _ => "")
    (hashExt : PrefExt → UInt32 := fun _ => 0)
    (uuidOracle : Nat → String := fun _ => "") : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    beqExt := loadedPrefsBeqExt
    formatConcatArgExt := fun _ _ v =>
      match v with
      | .ext e => some (fmtExt e)
      | _ => none
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences$Companion", "<init>", "()V",
          .heapRef addr :: rest =>
        match Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_Companion_init_prog
            (initPrefJvmState [(0, .heapRef addr)] st.jvmHeap) with
        | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences$Companion", "<init>",
          "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", .null :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences$Companion" _) =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | _, _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "java/lang/Boolean", "hashCode", "(Z)I", v :: rest =>
        match v.asI32? with
        | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 (if x != 0 then 1231 else 1237) :: rest })
        | none => .inr none
      | "kotlin/collections/SetsKt", "emptySet", "()Ljava/util/Set;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.qaModelSet []) :: rest })
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences",
          "access$getDefaultRoundRectangleSessionId$cp", "()Lkotlin/uuid/Uuid;", rest =>
        match Jvm.runJvmRes prefBaseHooks 10
            LoadedComposeLifePreferences_access_getDefaultRoundRectangleSessionId_cp_prog
            (initPrefJvmState [] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences",
          "access$getDefaultRoundRectangleValueId$cp", "()Lkotlin/uuid/Uuid;", rest =>
        match Jvm.runJvmRes prefBaseHooks 10
            LoadedComposeLifePreferences_access_getDefaultRoundRectangleValueId_cp_prog
            (initPrefJvmState [] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences",
          "access$getDefaultPatternCollectionsSynchronizationPeriodSessionId$cp", "()Lkotlin/uuid/Uuid;", rest =>
        match Jvm.runJvmRes prefBaseHooks 10
            LoadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodSessionId_cp_prog
            (initPrefJvmState [] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences",
          "access$getDefaultPatternCollectionsSynchronizationPeriodValueId$cp", "()Lkotlin/uuid/Uuid;", rest =>
        match Jvm.runJvmRes prefBaseHooks 10
            LoadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodValueId_cp_prog
            (initPrefJvmState [] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences",
          "access$getDefaultCellStatePruningPeriodSessionId$cp", "()Lkotlin/uuid/Uuid;", rest =>
        match Jvm.runJvmRes prefBaseHooks 10
            LoadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodSessionId_cp_prog
            (initPrefJvmState [] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences",
          "access$getDefaultCellStatePruningPeriodValueId$cp", "()Lkotlin/uuid/Uuid;", rest =>
        match Jvm.runJvmRes prefBaseHooks 10
            LoadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodValueId_cp_prog
            (initPrefJvmState [] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences",
          "access$getDefaults$cp", "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;", rest =>
        match Jvm.runJvmRes prefBaseHooks 10
            LoadedComposeLifePreferences_access_getDefaults_cp_prog
            (initPrefJvmState [] st.jvmHeap) with
        | some (retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/uuid/Uuid$Companion", "random", "()Lkotlin/uuid/Uuid;", .ext .uuidCompanion :: rest =>
        let (addr, h') := st.jvmHeap.alloc (.longArray #[0, 0])
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid (uuidOracle addr)) :: rest, jvmHeap := h' })
      | "java/lang/Object", "hashCode", "()I", .ext e :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (hashExt e) :: rest })
      | "com/alexvanyo/composelife/sessionvalue/SessionValue", "hashCode", "()I", .ext e :: rest =>
        match e with
        | .svRR _ | .svPeriod _ =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (hashExt e) :: rest })
        | _ => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "copy", desc,
          a17 :: a16 :: a15 :: a14 :: a13 :: a12 :: a11 :: a10 :: a9 :: a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 ::
          a1 :: selfVal :: rest =>
        if desc == loadedPrefsCopyDesc then
          let initSt := initPrefJvmState
            [(0, selfVal), (1, a1), (2, a2), (3, a3), (4, a4), (5, a5), (6, a6), (7, a7), (8, a8),
             (9, a9), (10, a10), (11, a11), (12, a12), (13, a13), (14, a14), (15, a15), (16, a16), (17, a17)]
            st.jvmHeap
          match Jvm.runJvmRes prefBaseHooks 80 LoadedComposeLifePreferences_copy_prog initSt with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else .inr none
      | _, _, _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc }

/-- Default concrete hooks for `LoadedComposeLifePreferences` methods that do not depend on `fmtExt`/`hashExt`/`uuidOracle`. -/
def loadedPrefsHooks : Jvm.JvmHooks PrefExt Unit := mkLoadedPrefsHooks

private theorem loadedPrefsHooks_isZero? (v : PVal) :
    loadedPrefsHooks.isZero? v = v.asI32?.map (· == 0) := rfl

/-! ### Reusable Fast Stepping Helpers -/

private theorem boolToI32_narrow (b : Bool) :
    Jvm.narrowForFieldDesc "Z" (.i32 (boolToI32 b) : PVal) = .i32 (boolToI32 b) := by
  cases b <;> rfl

private theorem boolToI32_bne_zero (b : Bool) :
    (boolToI32 b != 0) = b := by
  cases b <;> rfl

private theorem boolToI32_beq (a b : Bool) :
    (boolToI32 a == boolToI32 b) = (a == b) := by
  cases a <;> cases b <;> rfl

private theorem setLocal_self (locs : Nat → PVal) (k : Nat) :
    setLocal locs k (locs k) = locs := by
  funext i
  dsimp [setLocal]
  split <;> simp_all

private theorem setLocal_same (locs : Nat → PVal) (k : Nat) (v1 v2 : PVal) :
    setLocal (setLocal locs k v1) k v2 = setLocal locs k v2 := by
  funext i
  dsimp [setLocal]
  split <;> rfl

private theorem setLocal_eq (locs : Nat → PVal) (k : Nat) (v : PVal) :
    setLocal locs k v k = v := by
  dsimp [setLocal]; simp

private theorem setLocal_ne (locs : Nat → PVal) {k j : Nat} (v : PVal) (hne : j ≠ k) :
    setLocal locs k v j = locs j := by
  dsimp [setLocal]; simp [hne]

private theorem step_pref_object_init {hooks : Jvm.JvmHooks PrefExt Unit}
    (hspecial : ∀ st, hooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V" =
      prefBaseHooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V")
    {pc addr : Nat} {cls : String} {fields : List (String × PVal)}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
  dsimp only
  rw [hspecial]
  change (if (match jh.get? addr with | some (.instance _ _) => true | _ => false) = true then
      Sum.inl (some (⟨pc + 1, rest, locs, jh, ()⟩ : PState))
    else Sum.inr none) = _
  rw [hget]; rfl

private theorem step_pref_getfield (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc addr : Nat} {cls : String} (field desc : String) {fields : List (String × PVal)} {v : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls field desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfind]

private theorem step_pref_getstatic (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc : Nat} {cls field desc : String} {v : PVal}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hstat : jh.getStatic? cls field = some v) :
    Jvm.stepInstr hooks (.getstatic cls field desc)
      ⟨pc, rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr
  simp [hstat]

private theorem step_pref_instanceof_self (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc addr : Nat} {cls : String} {fields : List (String × PVal)}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.instanceof cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr Jvm.evalInstanceOf?
  dsimp only
  rw [hget]
  simp [Jvm.HeapObj.matchesType]

private theorem step_pref_checkcast_self (hooks : Jvm.JvmHooks PrefExt Unit)
    {pc addr : Nat} {cls : String} {fields : List (String × PVal)}
    {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.checkcast cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  simp [Jvm.HeapObj.matchesType]

private theorem runJvmRes_step_inl {hooks : Jvm.JvmHooks PrefExt Unit}
    {fuel : Nat} {prog : List JvmInstr} {st st' : PState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem runJvmRes_step_inr {hooks : Jvm.JvmHooks PrefExt Unit}
    {fuel : Nat} {prog : List JvmInstr} {st : PState} {instr : JvmInstr} {v : PVal}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inr (some v)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = some (v, st) := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem runJvmRes_step_if_acmpne_true {hooks : Jvm.JvmHooks PrefExt Unit}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PVal} {rest : List PVal}
    {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hfetch : prog[pc]? = some (.if_acmpne target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some true) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, ()⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [href]

private theorem runJvmRes_step_if_acmpne_false {hooks : Jvm.JvmHooks PrefExt Unit}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PVal} {rest : List PVal}
    {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hfetch : prog[pc]? = some (.if_acmpne target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, ()⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [href]

private theorem step_loadedPrefs_getter
    {prog : List JvmInstr} {field desc : String} {retInstr : JvmInstr}
    {selfAddr : Nat} {lp : LoadedPrefsModel} {jh : Jvm.JvmHeap PrefExt} {v : PVal}
    (hprog : prog = [.aload 0, .getfield clsLoadedPrefs field desc, retInstr])
    (hret : retInstr = .areturn ∨ retInstr = .ireturn)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)))
    (hfind : ((loadedPrefsFields lp).find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 prog (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (v, endSt) := by
  subst hprog
  let locs := (initPrefJvmState [(0, .heapRef selfAddr)] jh).locals
  have h0 : Jvm.stepInstr prefBaseHooks (.aload 0) ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.heapRef selfAddr], locs, jh, ()⟩) := rfl
  have h1 := step_pref_getfield prefBaseHooks field desc (pc := 1) (rest := []) (locs := locs) hget hfind
  rcases hret with rfl | rfl
  · refine ⟨⟨2, [v], locs, jh, ()⟩, ?_⟩
    change Jvm.runJvmRes prefBaseHooks 10 _ ⟨0, [], locs, jh, ()⟩ = _
    rw [runJvmRes_step_inl (fuel := 9) (instr := .aload 0) rfl rfl h0]
    rw [runJvmRes_step_inl (fuel := 8) (instr := .getfield clsLoadedPrefs field desc) rfl rfl h1]
    exact runJvmRes_step_inr (fuel := 7) (instr := .areturn) rfl rfl rfl
  · refine ⟨⟨2, [v], locs, jh, ()⟩, ?_⟩
    change Jvm.runJvmRes prefBaseHooks 10 _ ⟨0, [], locs, jh, ()⟩ = _
    rw [runJvmRes_step_inl (fuel := 9) (instr := .aload 0) rfl rfl h0]
    rw [runJvmRes_step_inl (fuel := 8) (instr := .getfield clsLoadedPrefs field desc) rfl rfl h1]
    exact runJvmRes_step_inr (fuel := 7) (instr := .ireturn) rfl rfl rfl

private theorem jvmHeap_set_alloc_self {Ext : Type} (h : Jvm.JvmHeap Ext) (o1 o2 : Jvm.HeapObj Ext) :
    (h.alloc o1).2.set h.objects.size o2 = (h.alloc o2).2 := by
  rcases h with ⟨objs, statics⟩
  simp only [Jvm.JvmHeap.alloc, Jvm.JvmHeap.set, Array.size_push, Nat.lt_succ_self, ↓reduceDIte]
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

private theorem list_filter_eq_self_of_all {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all p = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.filter, h.1, ih h.2]

private theorem step_prog_aload {hooks : Jvm.JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' slot : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf : prog[pc]? = some (.aload slot))
    (hl : locs slot = v)
    (hpc : pc + 1 = pc' := by rfl) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc', v :: stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : Jvm.stepInstr hooks (.aload slot) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl]
  exact runJvmRes_step_inl hf rfl hs

private theorem step_prog_iload {hooks : Jvm.JvmHooks PrefExt Unit} {prog : List JvmInstr}
    {fuel pc pc' slot : Nat} {v : PVal} {stk : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf : prog[pc]? = some (.iload slot))
    (hl : locs slot = v)
    (hpc : pc + 1 = pc' := by rfl) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc', v :: stk, locs, jh, ()⟩ := by
  subst hpc
  have hs : Jvm.stepInstr hooks (.iload slot) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl]
  exact runJvmRes_step_inl hf rfl hs

private theorem step_init_checkNotNull
    {fuel pc pc' slot : Nat} {msg : String} {v : PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf0 : LoadedComposeLifePreferences_init_prog[pc]? = some (.aload slot))
    (hf1 : LoadedComposeLifePreferences_init_prog[pc + 1]? = some (.ldcStr msg))
    (hf2 : LoadedComposeLifePreferences_init_prog[pc + 2]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V"))
    (hl : locs slot = v)
    (hnn : v.isNull = false)
    (hpc : pc + 3 = pc' := by rfl) :
    Jvm.runJvmRes prefBaseHooks (fuel + 3) LoadedComposeLifePreferences_init_prog
      ⟨pc, [], locs, jh, ()⟩ =
    Jvm.runJvmRes prefBaseHooks fuel LoadedComposeLifePreferences_init_prog
      ⟨pc', [], locs, jh, ()⟩ := by
  subst hpc
  have hs0 : Jvm.stepInstr prefBaseHooks (.aload slot) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [v], locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl]
  have hs1 : Jvm.stepInstr prefBaseHooks (.ldcStr msg) ⟨pc + 1, [v], locs, jh, ()⟩ =
      .inl (some ⟨pc + 2, [.str msg, v], locs, jh, ()⟩) := rfl
  have hs2 : Jvm.stepInstr prefBaseHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc + 2, [.str msg, v], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [], locs, jh, ()⟩) := by
    change (if v.isNull = true then Sum.inr none else Sum.inl (some _)) = _
    simp [hnn]
  rw [runJvmRes_step_inl (fuel := fuel + 2) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf1 rfl hs1]
  rw [runJvmRes_step_inl (fuel := fuel) hf2 rfl hs2]

private theorem step_init_putfield_ref
    {fuel pc pc' slot : Nat} {field desc : String}
    {fields : List (String × PVal)} {v : PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf0 : LoadedComposeLifePreferences_init_prog[pc]? = some (.aload 0))
    (hf1 : LoadedComposeLifePreferences_init_prog[pc + 1]? = some (.aload slot))
    (hf2 : LoadedComposeLifePreferences_init_prog[pc + 2]? = some (.putfield clsLoadedPrefs field desc))
    (hl0 : locs 0 = .heapRef jh.objects.size)
    (hlk : locs slot = v)
    (hfresh : fields.all (fun (f, _) => f != field) = true := by rfl)
    (hvn : Jvm.narrowForFieldDesc desc v = v := by rfl)
    (hpc : pc + 3 = pc' := by rfl) :
    Jvm.runJvmRes prefBaseHooks (fuel + 3) LoadedComposeLifePreferences_init_prog
      ⟨pc, [], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩ =
    Jvm.runJvmRes prefBaseHooks fuel LoadedComposeLifePreferences_init_prog
      ⟨pc', [], locs, (jh.alloc (.instance clsLoadedPrefs ((field, v) :: fields))).2, ()⟩ := by
  subst hpc
  have hget := Jvm.jvmHeap_get?_alloc_self jh (.instance clsLoadedPrefs fields)
  have hs0 : Jvm.stepInstr prefBaseHooks (.aload 0)
      ⟨pc, [], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩ =
      .inl (some ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩) := by
    unfold Jvm.stepInstr; simp [hl0]
  have hs1 : Jvm.stepInstr prefBaseHooks (.aload slot)
      ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩ =
      .inl (some ⟨pc + 2, [v, .heapRef jh.objects.size], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩) := by
    unfold Jvm.stepInstr; simp [hlk]
  have hs2 := Jvm.stepInstr_putfield_instance (hooks := prefBaseHooks)
    (pc := pc + 2) (cls := clsLoadedPrefs) (field := field) (desc := desc)
    (v := v) (rest := []) (locs := locs) (hp := ()) hget (by decide) hvn
  rw [list_filter_eq_self_of_all _ _ hfresh, jvmHeap_set_alloc_self] at hs2
  rw [runJvmRes_step_inl (fuel := fuel + 2) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf1 rfl hs1]
  rw [runJvmRes_step_inl (fuel := fuel) hf2 rfl hs2]

private theorem step_init_putfield_bool
    {fuel pc pc' slot : Nat} {field : String}
    {fields : List (String × PVal)} {b : Bool} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf0 : LoadedComposeLifePreferences_init_prog[pc]? = some (.aload 0))
    (hf1 : LoadedComposeLifePreferences_init_prog[pc + 1]? = some (.iload slot))
    (hf2 : LoadedComposeLifePreferences_init_prog[pc + 2]? = some (.putfield clsLoadedPrefs field "Z"))
    (hl0 : locs 0 = .heapRef jh.objects.size)
    (hlk : locs slot = .i32 (boolToI32 b))
    (hfresh : fields.all (fun (f, _) => f != field) = true := by rfl)
    (hpc : pc + 3 = pc' := by rfl) :
    Jvm.runJvmRes prefBaseHooks (fuel + 3) LoadedComposeLifePreferences_init_prog
      ⟨pc, [], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩ =
    Jvm.runJvmRes prefBaseHooks fuel LoadedComposeLifePreferences_init_prog
      ⟨pc', [], locs, (jh.alloc (.instance clsLoadedPrefs ((field, .i32 (boolToI32 b)) :: fields))).2, ()⟩ := by
  subst hpc
  have hget := Jvm.jvmHeap_get?_alloc_self jh (.instance clsLoadedPrefs fields)
  have hs0 : Jvm.stepInstr prefBaseHooks (.aload 0)
      ⟨pc, [], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩ =
      .inl (some ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩) := by
    unfold Jvm.stepInstr; simp [hl0]
  have hs1 : Jvm.stepInstr prefBaseHooks (.iload slot)
      ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩ =
      .inl (some ⟨pc + 2, [.i32 (boolToI32 b), .heapRef jh.objects.size], locs,
        (jh.alloc (.instance clsLoadedPrefs fields)).2, ()⟩) := by
    unfold Jvm.stepInstr; simp [hlk]
  have hs2 := Jvm.stepInstr_putfield_instance (hooks := prefBaseHooks)
    (pc := pc + 2) (cls := clsLoadedPrefs) (field := field) (desc := "Z")
    (v := .i32 (boolToI32 b)) (rest := []) (locs := locs) (hp := ()) hget (by decide) (boolToI32_narrow b)
  rw [list_filter_eq_self_of_all _ _ hfresh, jvmHeap_set_alloc_self] at hs2
  rw [runJvmRes_step_inl (fuel := fuel + 2) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf1 rfl hs1]
  rw [runJvmRes_step_inl (fuel := fuel) hf2 rfl hs2]

/-! ### `LoadedComposeLifePreferences.<init>` (1 method) -/

theorem loadedComposeLifePreferences_init_equiv
    (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsLoadedPrefs [])).2
    let slots : List (Nat × PVal) :=
      [(0, .heapRef selfAddr),
       (1, .ext (.qaModelSet lp.quickAccessSettings)),
       (2, .ext (.alg lp.algorithmChoice)),
       (3, .ext (.shapeType lp.currentShapeType)),
       (4, .ext (.svRR lp.roundRectangleSessionValue)),
       (5, .ext (.dark lp.darkThemeConfig)),
       (6, .i32 (boolToI32 lp.disableAGSL)),
       (7, .i32 (boolToI32 lp.disableOpenGL)),
       (8, .i32 (boolToI32 lp.doNotKeepProcess)),
       (9, .ext (.tool lp.touchToolConfig)),
       (10, .ext (.tool lp.stylusToolConfig)),
       (11, .ext (.tool lp.mouseToolConfig)),
       (12, .i32 (boolToI32 lp.completedClipboardWatchingOnboarding)),
       (13, .i32 (boolToI32 lp.enableClipboardWatching)),
       (14, .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork)),
       (15, .ext (.svPeriod lp.syncPeriodSessionValue)),
       (16, .i32 (boolToI32 lp.enableWindowShapeClipping)),
       (17, .ext (.svPeriod lp.pruningPeriodSessionValue))]
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 100 LoadedComposeLifePreferences_init_prog
        (initPrefJvmState slots jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsLoadedPrefs [])).2
  let slots : List (Nat × PVal) :=
    [(0, .heapRef selfAddr),
     (1, .ext (.qaModelSet lp.quickAccessSettings)),
     (2, .ext (.alg lp.algorithmChoice)),
     (3, .ext (.shapeType lp.currentShapeType)),
     (4, .ext (.svRR lp.roundRectangleSessionValue)),
     (5, .ext (.dark lp.darkThemeConfig)),
     (6, .i32 (boolToI32 lp.disableAGSL)),
     (7, .i32 (boolToI32 lp.disableOpenGL)),
     (8, .i32 (boolToI32 lp.doNotKeepProcess)),
     (9, .ext (.tool lp.touchToolConfig)),
     (10, .ext (.tool lp.stylusToolConfig)),
     (11, .ext (.tool lp.mouseToolConfig)),
     (12, .i32 (boolToI32 lp.completedClipboardWatchingOnboarding)),
     (13, .i32 (boolToI32 lp.enableClipboardWatching)),
     (14, .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork)),
     (15, .ext (.svPeriod lp.syncPeriodSessionValue)),
     (16, .i32 (boolToI32 lp.enableWindowShapeClipping)),
     (17, .ext (.svPeriod lp.pruningPeriodSessionValue))]
  let locs : Nat → PVal := slots.foldl (fun loc (idx, v) => setLocal loc idx v) (fun _ => (.i32 0 : PVal))
  have hget0 : jh0.get? selfAddr = some (.instance clsLoadedPrefs []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsLoadedPrefs [])
  have hobj := step_pref_object_init (hooks := prefBaseHooks) (fun _ => rfl) (pc := 31) (rest := []) (locs := locs) hget0
  refine ⟨⟨83, [], locs, (jh.alloc (.instance clsLoadedPrefs (loadedPrefsFields lp))).2, ()⟩, ?_,
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsLoadedPrefs (loadedPrefsFields lp))⟩
  change Jvm.runJvmRes prefBaseHooks 100 LoadedComposeLifePreferences_init_prog ⟨0, [], locs, jh0, ()⟩ = _
  rw [step_init_checkNotNull (fuel := 97) (pc' := 3) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 94) (pc' := 6) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 91) (pc' := 9) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 88) (pc' := 12) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 85) (pc' := 15) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 82) (pc' := 18) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 79) (pc' := 21) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 76) (pc' := 24) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 73) (pc' := 27) rfl rfl rfl rfl rfl]
  rw [step_init_checkNotNull (fuel := 70) (pc' := 30) rfl rfl rfl rfl rfl]
  rw [step_prog_aload (fuel := 69) (pc' := 31) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [runJvmRes_step_inl (fuel := 68) (instr := .invokespecial "java/lang/Object" "<init>" "()V") rfl rfl hobj]
  rw [step_init_putfield_ref (fuel := 65) (pc' := 35) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 62) (pc' := 38) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 59) (pc' := 41) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 56) (pc' := 44) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 53) (pc' := 47) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_bool (fuel := 50) (pc' := 50) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_bool (fuel := 47) (pc' := 53) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_bool (fuel := 44) (pc' := 56) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 41) (pc' := 59) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 38) (pc' := 62) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 35) (pc' := 65) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_bool (fuel := 32) (pc' := 68) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_bool (fuel := 29) (pc' := 71) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_bool (fuel := 26) (pc' := 74) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 23) (pc' := 77) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_bool (fuel := 20) (pc' := 80) rfl rfl rfl rfl rfl]
  rw [step_init_putfield_ref (fuel := 17) (pc' := 83) rfl rfl rfl rfl rfl]
  exact runJvmRes_step_inr (fuel := 16) (instr := .vreturn) rfl rfl rfl

/-! ### `LoadedComposeLifePreferences` Property Getters (17 methods) -/

theorem loadedComposeLifePreferences_getQuickAccessSettings_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getQuickAccessSettings_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.qaModelSet lp.quickAccessSettings), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getAlgorithmChoice_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getAlgorithmChoice_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.alg lp.algorithmChoice), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getCurrentShapeType_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getCurrentShapeType_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.shapeType lp.currentShapeType), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getRoundRectangleSessionValue_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getRoundRectangleSessionValue_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.svRR lp.roundRectangleSessionValue), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getDarkThemeConfig_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDarkThemeConfig_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.dark lp.darkThemeConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getDisableAGSL_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDisableAGSL_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.disableAGSL), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_getDisableOpenGL_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDisableOpenGL_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.disableOpenGL), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_getDoNotKeepProcess_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDoNotKeepProcess_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.doNotKeepProcess), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_getTouchToolConfig_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getTouchToolConfig_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.tool lp.touchToolConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getStylusToolConfig_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getStylusToolConfig_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.tool lp.stylusToolConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getMouseToolConfig_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getMouseToolConfig_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.tool lp.mouseToolConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getCompletedClipboardWatchingOnboarding_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getCompletedClipboardWatchingOnboarding_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.completedClipboardWatchingOnboarding), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_getEnableClipboardWatching_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getEnableClipboardWatching_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.enableClipboardWatching), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionValue_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_getPatternCollectionsSynchronizationPeriodSessionValue_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.svPeriod lp.syncPeriodSessionValue), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_getEnableWindowShapeClipping_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getEnableWindowShapeClipping_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.enableWindowShapeClipping), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_getCellStatePruningPeriodSessionValue_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_getCellStatePruningPeriodSessionValue_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.svPeriod lp.pruningPeriodSessionValue), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

/-! ### `LoadedComposeLifePreferences` Destructuring Components (17 methods) -/

theorem loadedComposeLifePreferences_component1_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component1_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.qaModelSet lp.quickAccessSettings), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component2_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component2_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.alg lp.algorithmChoice), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component3_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component3_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.shapeType lp.currentShapeType), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component4_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component4_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.svRR lp.roundRectangleSessionValue), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component5_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component5_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.dark lp.darkThemeConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component6_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component6_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.disableAGSL), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_component7_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component7_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.disableOpenGL), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_component8_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component8_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.doNotKeepProcess), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_component9_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component9_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.tool lp.touchToolConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component10_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component10_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.tool lp.stylusToolConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component11_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component11_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.tool lp.mouseToolConfig), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component12_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component12_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.completedClipboardWatchingOnboarding), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_component13_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component13_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.enableClipboardWatching), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_component14_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component14_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_component15_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component15_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.svPeriod lp.syncPeriodSessionValue), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

theorem loadedComposeLifePreferences_component16_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component16_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (boolToI32 lp.enableWindowShapeClipping), endSt) :=
  step_loadedPrefs_getter rfl (.inr rfl) hget rfl

theorem loadedComposeLifePreferences_component17_equiv
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_component17_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.ext (.svPeriod lp.pruningPeriodSessionValue), endSt) :=
  step_loadedPrefs_getter rfl (.inl rfl) hget rfl

/-! ### `LoadedComposeLifePreferences.copy` & `copy$default` (2 methods) -/

private theorem step_copy_checkNotNull
    {fuel pc pc' slot : Nat} {msg : String} {v : PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf0 : LoadedComposeLifePreferences_copy_prog[pc]? = some (.aload slot))
    (hf1 : LoadedComposeLifePreferences_copy_prog[pc + 1]? = some (.ldcStr msg))
    (hf2 : LoadedComposeLifePreferences_copy_prog[pc + 2]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V"))
    (hl : locs slot = v)
    (hnn : v.isNull = false)
    (hpc : pc + 3 = pc' := by rfl) :
    Jvm.runJvmRes prefBaseHooks (fuel + 3) LoadedComposeLifePreferences_copy_prog
      ⟨pc, [], locs, jh, ()⟩ =
    Jvm.runJvmRes prefBaseHooks fuel LoadedComposeLifePreferences_copy_prog
      ⟨pc', [], locs, jh, ()⟩ := by
  subst hpc
  have hs0 : Jvm.stepInstr prefBaseHooks (.aload slot) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [v], locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl]
  have hs1 : Jvm.stepInstr prefBaseHooks (.ldcStr msg) ⟨pc + 1, [v], locs, jh, ()⟩ =
      .inl (some ⟨pc + 2, [.str msg, v], locs, jh, ()⟩) := rfl
  have hs2 : Jvm.stepInstr prefBaseHooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc + 2, [.str msg, v], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [], locs, jh, ()⟩) := by
    change (if v.isNull = true then Sum.inr none else Sum.inl (some _)) = _
    simp [hnn]
  rw [runJvmRes_step_inl (fuel := fuel + 2) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf1 rfl hs1]
  rw [runJvmRes_step_inl (fuel := fuel) hf2 rfl hs2]

private theorem loadedComposeLifePreferences_copy_run
    (selfVal : PVal) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt) :
    let slots : List (Nat × PVal) :=
      [(0, selfVal),
       (1, .ext (.qaModelSet lp.quickAccessSettings)),
       (2, .ext (.alg lp.algorithmChoice)),
       (3, .ext (.shapeType lp.currentShapeType)),
       (4, .ext (.svRR lp.roundRectangleSessionValue)),
       (5, .ext (.dark lp.darkThemeConfig)),
       (6, .i32 (boolToI32 lp.disableAGSL)),
       (7, .i32 (boolToI32 lp.disableOpenGL)),
       (8, .i32 (boolToI32 lp.doNotKeepProcess)),
       (9, .ext (.tool lp.touchToolConfig)),
       (10, .ext (.tool lp.stylusToolConfig)),
       (11, .ext (.tool lp.mouseToolConfig)),
       (12, .i32 (boolToI32 lp.completedClipboardWatchingOnboarding)),
       (13, .i32 (boolToI32 lp.enableClipboardWatching)),
       (14, .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork)),
       (15, .ext (.svPeriod lp.syncPeriodSessionValue)),
       (16, .i32 (boolToI32 lp.enableWindowShapeClipping)),
       (17, .ext (.svPeriod lp.pruningPeriodSessionValue))]
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 80 LoadedComposeLifePreferences_copy_prog
        (initPrefJvmState slots jh) =
      some (.ext (.loadedPrefs lp), endSt) := by
  dsimp only
  let slots : List (Nat × PVal) :=
    [(0, selfVal),
     (1, .ext (.qaModelSet lp.quickAccessSettings)),
     (2, .ext (.alg lp.algorithmChoice)),
     (3, .ext (.shapeType lp.currentShapeType)),
     (4, .ext (.svRR lp.roundRectangleSessionValue)),
     (5, .ext (.dark lp.darkThemeConfig)),
     (6, .i32 (boolToI32 lp.disableAGSL)),
     (7, .i32 (boolToI32 lp.disableOpenGL)),
     (8, .i32 (boolToI32 lp.doNotKeepProcess)),
     (9, .ext (.tool lp.touchToolConfig)),
     (10, .ext (.tool lp.stylusToolConfig)),
     (11, .ext (.tool lp.mouseToolConfig)),
     (12, .i32 (boolToI32 lp.completedClipboardWatchingOnboarding)),
     (13, .i32 (boolToI32 lp.enableClipboardWatching)),
     (14, .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork)),
     (15, .ext (.svPeriod lp.syncPeriodSessionValue)),
     (16, .i32 (boolToI32 lp.enableWindowShapeClipping)),
     (17, .ext (.svPeriod lp.pruningPeriodSessionValue))]
  let locs : Nat → PVal := slots.foldl (fun loc (idx, v) => setLocal loc idx v) (fun _ => (.i32 0 : PVal))
  let jh1 := (jh.alloc (.instance clsLoadedPrefs [])).2
  let addr := jh.objects.size
  let stk49 : List PVal :=
    [.ext (.svPeriod lp.pruningPeriodSessionValue),
     .i32 (boolToI32 lp.enableWindowShapeClipping),
     .ext (.svPeriod lp.syncPeriodSessionValue),
     .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork),
     .i32 (boolToI32 lp.enableClipboardWatching),
     .i32 (boolToI32 lp.completedClipboardWatchingOnboarding),
     .ext (.tool lp.mouseToolConfig),
     .ext (.tool lp.stylusToolConfig),
     .ext (.tool lp.touchToolConfig),
     .i32 (boolToI32 lp.doNotKeepProcess),
     .i32 (boolToI32 lp.disableOpenGL),
     .i32 (boolToI32 lp.disableAGSL),
     .ext (.dark lp.darkThemeConfig),
     .ext (.svRR lp.roundRectangleSessionValue),
     .ext (.shapeType lp.currentShapeType),
     .ext (.alg lp.algorithmChoice),
     .ext (.qaModelSet lp.quickAccessSettings),
     .heapRef addr,
     .heapRef addr]
  have hget1 : jh1.get? addr = some (.instance clsLoadedPrefs []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsLoadedPrefs [])
  have hsz : (addr == addr) = true := beq_self_eq_true _
  have hinit : Jvm.stepInstr prefBaseHooks (.invokespecial clsLoadedPrefs "<init>" loadedPrefsInitDesc)
      ⟨49, stk49, locs, jh1, ()⟩ =
      .inl (some ⟨50, [.ext (.loadedPrefs lp)], locs, jh1, ()⟩) := by
    cases lp with
    | mk qa alg cst rr darkCfg b1 b2 b3 t1 t2 t3 b4 b5 b6 sp b7 pp =>
      have hgen : ∀ (d : String), d = loadedPrefsInitDesc →
          Jvm.stepInstr prefBaseHooks (.invokespecial clsLoadedPrefs "<init>" d)
            ⟨49, stk49, locs, jh1, ()⟩ =
          .inl (some ⟨50, [.ext (.loadedPrefs ⟨qa, alg, cst, rr, darkCfg, b1, b2, b3, t1, t2, t3, b4, b5, b6, sp, b7, pp⟩)],
            locs, jh1, ()⟩) := by
        intro d hd
        change (if ((d == loadedPrefsInitDesc) && match jh1.get? addr with
            | some (.instance c _) => c == clsLoadedPrefs
            | _ => false) = true then
          Sum.inl (some (⟨50,
            [if (addr == addr) = true then .ext (.loadedPrefs {
              quickAccessSettings := qa, algorithmChoice := alg, currentShapeType := cst,
              roundRectangleSessionValue := rr, darkThemeConfig := darkCfg,
              disableAGSL := boolToI32 b1 != 0, disableOpenGL := boolToI32 b2 != 0,
              doNotKeepProcess := boolToI32 b3 != 0,
              touchToolConfig := t1, stylusToolConfig := t2, mouseToolConfig := t3,
              completedClipboardWatchingOnboarding := boolToI32 b4 != 0,
              enableClipboardWatching := boolToI32 b5 != 0,
              synchronizePatternCollectionsOnMeteredNetwork := boolToI32 b6 != 0,
              syncPeriodSessionValue := sp, enableWindowShapeClipping := boolToI32 b7 != 0,
              pruningPeriodSessionValue := pp }) else .heapRef addr], locs, jh1, ()⟩ : PState))
          else Sum.inr none) = _
        rw [hd, beq_self_eq_true, hget1, hsz]
        simp only [boolToI32_bne_zero, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      exact hgen loadedPrefsInitDesc rfl
  refine ⟨⟨50, [.ext (.loadedPrefs lp)], locs, jh1, ()⟩, ?_⟩
  change Jvm.runJvmRes prefBaseHooks 80 LoadedComposeLifePreferences_copy_prog ⟨0, [], locs, jh, ()⟩ = _
  rw [step_copy_checkNotNull (fuel := 77) (pc' := 3) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 74) (pc' := 6) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 71) (pc' := 9) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 68) (pc' := 12) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 65) (pc' := 15) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 62) (pc' := 18) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 59) (pc' := 21) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 56) (pc' := 24) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 53) (pc' := 27) rfl rfl rfl rfl rfl]
  rw [step_copy_checkNotNull (fuel := 50) (pc' := 30) rfl rfl rfl rfl rfl]
  have hs30 : Jvm.stepInstr prefBaseHooks (.newClass clsLoadedPrefs) ⟨30, [], locs, jh, ()⟩ =
      .inl (some ⟨31, [.heapRef addr], locs, jh1, ()⟩) := rfl
  have hs31 : Jvm.stepInstr prefBaseHooks .dup ⟨31, [.heapRef addr], locs, jh1, ()⟩ =
      .inl (some ⟨32, [.heapRef addr, .heapRef addr], locs, jh1, ()⟩) := rfl
  rw [runJvmRes_step_inl (fuel := 49) (instr := .newClass clsLoadedPrefs) rfl rfl hs30]
  rw [runJvmRes_step_inl (fuel := 48) (instr := .dup) rfl rfl hs31]
  rw [step_prog_aload (fuel := 47) (pc' := 33) rfl rfl]
  rw [step_prog_aload (fuel := 46) (pc' := 34) rfl rfl]
  rw [step_prog_aload (fuel := 45) (pc' := 35) rfl rfl]
  rw [step_prog_aload (fuel := 44) (pc' := 36) rfl rfl]
  rw [step_prog_aload (fuel := 43) (pc' := 37) rfl rfl]
  rw [step_prog_iload (fuel := 42) (pc' := 38) rfl rfl]
  rw [step_prog_iload (fuel := 41) (pc' := 39) rfl rfl]
  rw [step_prog_iload (fuel := 40) (pc' := 40) rfl rfl]
  rw [step_prog_aload (fuel := 39) (pc' := 41) rfl rfl]
  rw [step_prog_aload (fuel := 38) (pc' := 42) rfl rfl]
  rw [step_prog_aload (fuel := 37) (pc' := 43) rfl rfl]
  rw [step_prog_iload (fuel := 36) (pc' := 44) rfl rfl]
  rw [step_prog_iload (fuel := 35) (pc' := 45) rfl rfl]
  rw [step_prog_iload (fuel := 34) (pc' := 46) rfl rfl]
  rw [step_prog_aload (fuel := 33) (pc' := 47) rfl rfl]
  rw [step_prog_iload (fuel := 32) (pc' := 48) rfl rfl]
  rw [step_prog_aload (fuel := 31) (pc' := 49) rfl rfl]
  have hstk49 :
      [locs 17, locs 16, locs 15, locs 14, locs 13, locs 12, locs 11, locs 10, locs 9, locs 8,
       locs 7, locs 6, locs 5, locs 4, locs 3, locs 2, locs 1, .heapRef addr, .heapRef addr] = stk49 := rfl
  rw [hstk49]
  rw [runJvmRes_step_inl (fuel := 30) (instr := .invokespecial clsLoadedPrefs "<init>" loadedPrefsInitDesc) rfl rfl hinit]
  exact runJvmRes_step_inr (fuel := 29) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_copy_equiv
    (selfVal : PVal) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt) :
    let slots : List (Nat × PVal) :=
      [(0, selfVal),
       (1, .ext (.qaModelSet lp.quickAccessSettings)),
       (2, .ext (.alg lp.algorithmChoice)),
       (3, .ext (.shapeType lp.currentShapeType)),
       (4, .ext (.svRR lp.roundRectangleSessionValue)),
       (5, .ext (.dark lp.darkThemeConfig)),
       (6, .i32 (boolToI32 lp.disableAGSL)),
       (7, .i32 (boolToI32 lp.disableOpenGL)),
       (8, .i32 (boolToI32 lp.doNotKeepProcess)),
       (9, .ext (.tool lp.touchToolConfig)),
       (10, .ext (.tool lp.stylusToolConfig)),
       (11, .ext (.tool lp.mouseToolConfig)),
       (12, .i32 (boolToI32 lp.completedClipboardWatchingOnboarding)),
       (13, .i32 (boolToI32 lp.enableClipboardWatching)),
       (14, .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork)),
       (15, .ext (.svPeriod lp.syncPeriodSessionValue)),
       (16, .i32 (boolToI32 lp.enableWindowShapeClipping)),
       (17, .ext (.svPeriod lp.pruningPeriodSessionValue))]
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 80 LoadedComposeLifePreferences_copy_prog
        (initPrefJvmState slots jh) =
      some (.ext (.loadedPrefs lp), endSt) :=
  loadedComposeLifePreferences_copy_run selfVal lp jh

/-- Linear single-field step lemma for `LoadedComposeLifePreferences.copy$default`:
handles both branches of `mask &&& bit` without exponential case splitting. -/
private theorem step_copy_default_field
    {fuel minFuel pc pc' slot selfAddr : Nat} {bit mask : UInt32}
    {field desc : String} {storeInstr : JvmInstr} {argVal fval resVal : PVal}
    {lp : LoadedPrefsModel} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    {res : PVal × PState}
    (hfuel : minFuel + 7 ≤ fuel)
    (h0 : LoadedComposeLifePreferences_copy_default_prog[pc]? = some (.iload 18))
    (h1 : LoadedComposeLifePreferences_copy_default_prog[pc + 1]? = some (.iconst bit))
    (h2 : LoadedComposeLifePreferences_copy_default_prog[pc + 2]? = some .iand)
    (h3 : LoadedComposeLifePreferences_copy_default_prog[pc + 3]? = some (.ifeq pc'))
    (h4 : LoadedComposeLifePreferences_copy_default_prog[pc + 4]? = some (.aload 0))
    (h5 : LoadedComposeLifePreferences_copy_default_prog[pc + 5]? = some (.getfield clsLoadedPrefs field desc))
    (h6 : LoadedComposeLifePreferences_copy_default_prog[pc + 6]? = some storeInstr)
    (hstore : storeInstr = .astore slot ∨ storeInstr = .istore slot)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl18 : locs 18 = .i32 mask)
    (hlslot : locs slot = argVal)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)))
    (hfind : ((loadedPrefsFields lp).find? (fun (f, _) => f == field)).map Prod.snd = some fval)
    (hres : (if (mask &&& bit) == 0 then argVal else fval) = resVal)
    (hpc : pc + 7 = pc' := by rfl)
    (hcont : ∀ f, minFuel ≤ f →
      Jvm.runJvmRes loadedPrefsHooks f LoadedComposeLifePreferences_copy_default_prog
        ⟨pc', [], setLocal locs slot resVal, jh, ()⟩ =
      some res) :
    Jvm.runJvmRes loadedPrefsHooks fuel LoadedComposeLifePreferences_copy_default_prog
      ⟨pc, [], locs, jh, ()⟩ = some res := by
  subst hpc
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hs0 : Jvm.stepInstr loadedPrefsHooks (.iload 18) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.i32 mask], locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; simp [hl18]
  have hs1 : Jvm.stepInstr loadedPrefsHooks (.iconst bit) ⟨pc + 1, [.i32 mask], locs, jh, ()⟩ =
      .inl (some ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, ()⟩) := rfl
  have hs2 : Jvm.stepInstr loadedPrefsHooks .iand ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, ()⟩) := rfl
  rw [show k + (minFuel + 7) = (k + minFuel + 6) + 1 by omega, runJvmRes_step_inl h0 rfl hs0]
  rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, runJvmRes_step_inl h1 rfl hs1]
  rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, runJvmRes_step_inl h2 rfl hs2]
  rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, Jvm.runJvmRes, h3]
  dsimp only
  rw [loadedPrefsHooks_isZero?]
  dsimp only [Option.map, Jvm.JvmVal.asI32?]
  by_cases hz : ((mask &&& bit) == 0) = true
  · rw [hz]; dsimp only
    have hrv : argVal = resVal := by simpa [hz] using hres
    have hlocs : setLocal locs slot resVal = locs := by rw [← hrv, ← hlslot, setLocal_self]
    have hc := hcont (k + minFuel + 3) (by omega)
    rw [hlocs] at hc
    exact hc
  · have hzf : ((mask &&& bit) == 0) = false := Bool.eq_false_iff.mpr hz
    rw [hzf]; dsimp only
    have hrv : fval = resVal := by simpa [hzf] using hres
    have hs4 : Jvm.stepInstr loadedPrefsHooks (.aload 0) ⟨pc + 4, [], locs, jh, ()⟩ =
        .inl (some ⟨pc + 5, [.heapRef selfAddr], locs, jh, ()⟩) := by
      unfold Jvm.stepInstr; simp [hl0]
    have hs5 := step_pref_getfield loadedPrefsHooks field desc (pc := pc + 5) (rest := []) (locs := locs) hget hfind
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, runJvmRes_step_inl h4 rfl hs4]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, runJvmRes_step_inl h5 rfl hs5]
    rcases hstore with rfl | rfl
    · have hs6 : Jvm.stepInstr loadedPrefsHooks (.astore slot) ⟨pc + 6, [fval], locs, jh, ()⟩ =
          .inl (some ⟨pc + 7, [], setLocal locs slot fval, jh, ()⟩) := rfl
      rw [runJvmRes_step_inl h6 rfl hs6, hrv]
      exact hcont (k + minFuel) (by omega)
    · have hs6 : Jvm.stepInstr loadedPrefsHooks (.istore slot) ⟨pc + 6, [fval], locs, jh, ()⟩ =
          .inl (some ⟨pc + 7, [], setLocal locs slot fval, jh, ()⟩) := rfl
      rw [runJvmRes_step_inl h6 rfl hs6, hrv]
      exact hcont (k + minFuel) (by omega)

private theorem loadedComposeLifePreferences_copy_default_aux
    (selfAddr : Nat) (lp ovr resLp : LoadedPrefsModel) (mask : UInt32)
    (jh : Jvm.JvmHeap PrefExt) (l0 : Nat → PVal)
    (hresLp : resLp = applyLoadedPrefsCopyDefault lp ovr mask)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)))
    (hl0 : l0 0 = .heapRef selfAddr)
    (hl1 : l0 1 = .ext (.qaModelSet ovr.quickAccessSettings))
    (hl2 : l0 2 = .ext (.alg ovr.algorithmChoice))
    (hl3 : l0 3 = .ext (.shapeType ovr.currentShapeType))
    (hl4 : l0 4 = .ext (.svRR ovr.roundRectangleSessionValue))
    (hl5 : l0 5 = .ext (.dark ovr.darkThemeConfig))
    (hl6 : l0 6 = .i32 (boolToI32 ovr.disableAGSL))
    (hl7 : l0 7 = .i32 (boolToI32 ovr.disableOpenGL))
    (hl8 : l0 8 = .i32 (boolToI32 ovr.doNotKeepProcess))
    (hl9 : l0 9 = .ext (.tool ovr.touchToolConfig))
    (hl10 : l0 10 = .ext (.tool ovr.stylusToolConfig))
    (hl11 : l0 11 = .ext (.tool ovr.mouseToolConfig))
    (hl12 : l0 12 = .i32 (boolToI32 ovr.completedClipboardWatchingOnboarding))
    (hl13 : l0 13 = .i32 (boolToI32 ovr.enableClipboardWatching))
    (hl14 : l0 14 = .i32 (boolToI32 ovr.synchronizePatternCollectionsOnMeteredNetwork))
    (hl15 : l0 15 = .ext (.svPeriod ovr.syncPeriodSessionValue))
    (hl16 : l0 16 = .i32 (boolToI32 ovr.enableWindowShapeClipping))
    (hl17 : l0 17 = .ext (.svPeriod ovr.pruningPeriodSessionValue))
    (hl18 : l0 18 = .i32 mask) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 200 LoadedComposeLifePreferences_copy_default_prog
        ⟨0, [], l0, jh, ()⟩ =
      some (.ext (.loadedPrefs resLp), endSt) := by
  obtain ⟨copyEndSt, hCopy⟩ := loadedComposeLifePreferences_copy_run (.heapRef selfAddr) resLp jh
  let r1 : PVal := .ext (.qaModelSet resLp.quickAccessSettings)
  let r2 : PVal := .ext (.alg resLp.algorithmChoice)
  let r3 : PVal := .ext (.shapeType resLp.currentShapeType)
  let r4 : PVal := .ext (.svRR resLp.roundRectangleSessionValue)
  let r5 : PVal := .ext (.dark resLp.darkThemeConfig)
  let r6 : PVal := .i32 (boolToI32 resLp.disableAGSL)
  let r7 : PVal := .i32 (boolToI32 resLp.disableOpenGL)
  let r8 : PVal := .i32 (boolToI32 resLp.doNotKeepProcess)
  let r9 : PVal := .ext (.tool resLp.touchToolConfig)
  let r10 : PVal := .ext (.tool resLp.stylusToolConfig)
  let r11 : PVal := .ext (.tool resLp.mouseToolConfig)
  let r12 : PVal := .i32 (boolToI32 resLp.completedClipboardWatchingOnboarding)
  let r13 : PVal := .i32 (boolToI32 resLp.enableClipboardWatching)
  let r14 : PVal := .i32 (boolToI32 resLp.synchronizePatternCollectionsOnMeteredNetwork)
  let r15 : PVal := .ext (.svPeriod resLp.syncPeriodSessionValue)
  let r16 : PVal := .i32 (boolToI32 resLp.enableWindowShapeClipping)
  let r17 : PVal := .ext (.svPeriod resLp.pruningPeriodSessionValue)
  let l1 := setLocal l0 1 r1
  let l2 := setLocal l1 2 r2
  let l3 := setLocal l2 3 r3
  let l4 := setLocal l3 4 r4
  let l5 := setLocal l4 5 r5
  let l6 := setLocal l5 6 r6
  let l7 := setLocal l6 7 r7
  let l8 := setLocal l7 8 r8
  let l9 := setLocal l8 9 r9
  let l10 := setLocal l9 10 r10
  let l11 := setLocal l10 11 r11
  let l12 := setLocal l11 12 r12
  let l13 := setLocal l12 13 r13
  let l14 := setLocal l13 14 r14
  let l15 := setLocal l14 15 r15
  let l16 := setLocal l15 16 r16
  let l17 := setLocal l16 17 r17
  refine ⟨⟨138, [.ext (.loadedPrefs resLp)], l17, copyEndSt.jvmHeap, ()⟩, ?_⟩
  have hl1_0 : l1 0 = .heapRef selfAddr := (setLocal_ne l0 r1 (by decide)).trans hl0
  have hl2_0 : l2 0 = .heapRef selfAddr := (setLocal_ne l1 r2 (by decide)).trans hl1_0
  have hl3_0 : l3 0 = .heapRef selfAddr := (setLocal_ne l2 r3 (by decide)).trans hl2_0
  have hl4_0 : l4 0 = .heapRef selfAddr := (setLocal_ne l3 r4 (by decide)).trans hl3_0
  have hl5_0 : l5 0 = .heapRef selfAddr := (setLocal_ne l4 r5 (by decide)).trans hl4_0
  have hl6_0 : l6 0 = .heapRef selfAddr := (setLocal_ne l5 r6 (by decide)).trans hl5_0
  have hl7_0 : l7 0 = .heapRef selfAddr := (setLocal_ne l6 r7 (by decide)).trans hl6_0
  have hl8_0 : l8 0 = .heapRef selfAddr := (setLocal_ne l7 r8 (by decide)).trans hl7_0
  have hl9_0 : l9 0 = .heapRef selfAddr := (setLocal_ne l8 r9 (by decide)).trans hl8_0
  have hl10_0 : l10 0 = .heapRef selfAddr := (setLocal_ne l9 r10 (by decide)).trans hl9_0
  have hl11_0 : l11 0 = .heapRef selfAddr := (setLocal_ne l10 r11 (by decide)).trans hl10_0
  have hl12_0 : l12 0 = .heapRef selfAddr := (setLocal_ne l11 r12 (by decide)).trans hl11_0
  have hl13_0 : l13 0 = .heapRef selfAddr := (setLocal_ne l12 r13 (by decide)).trans hl12_0
  have hl14_0 : l14 0 = .heapRef selfAddr := (setLocal_ne l13 r14 (by decide)).trans hl13_0
  have hl15_0 : l15 0 = .heapRef selfAddr := (setLocal_ne l14 r15 (by decide)).trans hl14_0
  have hl16_0 : l16 0 = .heapRef selfAddr := (setLocal_ne l15 r16 (by decide)).trans hl15_0
  have hl17_0 : l17 0 = .heapRef selfAddr := (setLocal_ne l16 r17 (by decide)).trans hl16_0
  have hl1_18 : l1 18 = .i32 mask := (setLocal_ne l0 r1 (by decide)).trans hl18
  have hl2_18 : l2 18 = .i32 mask := (setLocal_ne l1 r2 (by decide)).trans hl1_18
  have hl3_18 : l3 18 = .i32 mask := (setLocal_ne l2 r3 (by decide)).trans hl2_18
  have hl4_18 : l4 18 = .i32 mask := (setLocal_ne l3 r4 (by decide)).trans hl3_18
  have hl5_18 : l5 18 = .i32 mask := (setLocal_ne l4 r5 (by decide)).trans hl4_18
  have hl6_18 : l6 18 = .i32 mask := (setLocal_ne l5 r6 (by decide)).trans hl5_18
  have hl7_18 : l7 18 = .i32 mask := (setLocal_ne l6 r7 (by decide)).trans hl6_18
  have hl8_18 : l8 18 = .i32 mask := (setLocal_ne l7 r8 (by decide)).trans hl7_18
  have hl9_18 : l9 18 = .i32 mask := (setLocal_ne l8 r9 (by decide)).trans hl8_18
  have hl10_18 : l10 18 = .i32 mask := (setLocal_ne l9 r10 (by decide)).trans hl9_18
  have hl11_18 : l11 18 = .i32 mask := (setLocal_ne l10 r11 (by decide)).trans hl10_18
  have hl12_18 : l12 18 = .i32 mask := (setLocal_ne l11 r12 (by decide)).trans hl11_18
  have hl13_18 : l13 18 = .i32 mask := (setLocal_ne l12 r13 (by decide)).trans hl12_18
  have hl14_18 : l14 18 = .i32 mask := (setLocal_ne l13 r14 (by decide)).trans hl13_18
  have hl15_18 : l15 18 = .i32 mask := (setLocal_ne l14 r15 (by decide)).trans hl14_18
  have hl16_18 : l16 18 = .i32 mask := (setLocal_ne l15 r16 (by decide)).trans hl15_18
  have hl_gt : ∀ (j : Nat), j > 1 → l1 j = l0 j := fun j hj => setLocal_ne l0 r1 (by omega)
  have hl2_gt : ∀ (j : Nat), j > 2 → l2 j = l0 j := fun j hj => (setLocal_ne l1 r2 (by omega)).trans (hl_gt j (by omega))
  have hl3_gt : ∀ (j : Nat), j > 3 → l3 j = l0 j := fun j hj => (setLocal_ne l2 r3 (by omega)).trans (hl2_gt j (by omega))
  have hl4_gt : ∀ (j : Nat), j > 4 → l4 j = l0 j := fun j hj => (setLocal_ne l3 r4 (by omega)).trans (hl3_gt j (by omega))
  have hl5_gt : ∀ (j : Nat), j > 5 → l5 j = l0 j := fun j hj => (setLocal_ne l4 r5 (by omega)).trans (hl4_gt j (by omega))
  have hl6_gt : ∀ (j : Nat), j > 6 → l6 j = l0 j := fun j hj => (setLocal_ne l5 r6 (by omega)).trans (hl5_gt j (by omega))
  have hl7_gt : ∀ (j : Nat), j > 7 → l7 j = l0 j := fun j hj => (setLocal_ne l6 r7 (by omega)).trans (hl6_gt j (by omega))
  have hl8_gt : ∀ (j : Nat), j > 8 → l8 j = l0 j := fun j hj => (setLocal_ne l7 r8 (by omega)).trans (hl7_gt j (by omega))
  have hl9_gt : ∀ (j : Nat), j > 9 → l9 j = l0 j := fun j hj => (setLocal_ne l8 r9 (by omega)).trans (hl8_gt j (by omega))
  have hl10_gt : ∀ (j : Nat), j > 10 → l10 j = l0 j := fun j hj => (setLocal_ne l9 r10 (by omega)).trans (hl9_gt j (by omega))
  have hl11_gt : ∀ (j : Nat), j > 11 → l11 j = l0 j := fun j hj => (setLocal_ne l10 r11 (by omega)).trans (hl10_gt j (by omega))
  have hl12_gt : ∀ (j : Nat), j > 12 → l12 j = l0 j := fun j hj => (setLocal_ne l11 r12 (by omega)).trans (hl11_gt j (by omega))
  have hl13_gt : ∀ (j : Nat), j > 13 → l13 j = l0 j := fun j hj => (setLocal_ne l12 r13 (by omega)).trans (hl12_gt j (by omega))
  have hl14_gt : ∀ (j : Nat), j > 14 → l14 j = l0 j := fun j hj => (setLocal_ne l13 r14 (by omega)).trans (hl13_gt j (by omega))
  have hl15_gt : ∀ (j : Nat), j > 15 → l15 j = l0 j := fun j hj => (setLocal_ne l14 r15 (by omega)).trans (hl14_gt j (by omega))
  have hl16_gt : ∀ (j : Nat), j > 16 → l16 j = l0 j := fun j hj => (setLocal_ne l15 r16 (by omega)).trans (hl15_gt j (by omega))
  refine step_copy_default_field (minFuel := 193) (pc' := 7) (resVal := r1) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl) hl0 hl18 hl1 hget rfl
    (by subst hresLp; dsimp only [r1, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f1 hf1
  refine step_copy_default_field (minFuel := 186) (pc' := 14) (resVal := r2) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl1_0 hl1_18 ((hl_gt 2 (by decide)).trans hl2) hget rfl
    (by subst hresLp; dsimp only [r2, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f2 hf2
  refine step_copy_default_field (minFuel := 179) (pc' := 21) (resVal := r3) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl2_0 hl2_18 ((hl2_gt 3 (by decide)).trans hl3) hget rfl
    (by subst hresLp; dsimp only [r3, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f3 hf3
  refine step_copy_default_field (minFuel := 172) (pc' := 28) (resVal := r4) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl3_0 hl3_18 ((hl3_gt 4 (by decide)).trans hl4) hget rfl
    (by subst hresLp; dsimp only [r4, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f4 hf4
  refine step_copy_default_field (minFuel := 165) (pc' := 35) (resVal := r5) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl4_0 hl4_18 ((hl4_gt 5 (by decide)).trans hl5) hget rfl
    (by subst hresLp; dsimp only [r5, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f5 hf5
  refine step_copy_default_field (minFuel := 158) (pc' := 42) (resVal := r6) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inr rfl)
    hl5_0 hl5_18 ((hl5_gt 6 (by decide)).trans hl6) hget rfl
    (by subst hresLp; dsimp only [r6, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f6 hf6
  refine step_copy_default_field (minFuel := 151) (pc' := 49) (resVal := r7) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inr rfl)
    hl6_0 hl6_18 ((hl6_gt 7 (by decide)).trans hl7) hget rfl
    (by subst hresLp; dsimp only [r7, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f7 hf7
  refine step_copy_default_field (minFuel := 144) (pc' := 56) (resVal := r8) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inr rfl)
    hl7_0 hl7_18 ((hl7_gt 8 (by decide)).trans hl8) hget rfl
    (by subst hresLp; dsimp only [r8, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f8 hf8
  refine step_copy_default_field (minFuel := 137) (pc' := 63) (resVal := r9) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl8_0 hl8_18 ((hl8_gt 9 (by decide)).trans hl9) hget rfl
    (by subst hresLp; dsimp only [r9, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f9 hf9
  refine step_copy_default_field (minFuel := 130) (pc' := 70) (resVal := r10) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl9_0 hl9_18 ((hl9_gt 10 (by decide)).trans hl10) hget rfl
    (by subst hresLp; dsimp only [r10, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f10 hf10
  refine step_copy_default_field (minFuel := 123) (pc' := 77) (resVal := r11) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl10_0 hl10_18 ((hl10_gt 11 (by decide)).trans hl11) hget rfl
    (by subst hresLp; dsimp only [r11, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f11 hf11
  refine step_copy_default_field (minFuel := 116) (pc' := 84) (resVal := r12) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inr rfl)
    hl11_0 hl11_18 ((hl11_gt 12 (by decide)).trans hl12) hget rfl
    (by subst hresLp; dsimp only [r12, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f12 hf12
  refine step_copy_default_field (minFuel := 109) (pc' := 91) (resVal := r13) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inr rfl)
    hl12_0 hl12_18 ((hl12_gt 13 (by decide)).trans hl13) hget rfl
    (by subst hresLp; dsimp only [r13, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f13 hf13
  refine step_copy_default_field (minFuel := 102) (pc' := 98) (resVal := r14) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inr rfl)
    hl13_0 hl13_18 ((hl13_gt 14 (by decide)).trans hl14) hget rfl
    (by subst hresLp; dsimp only [r14, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f14 hf14
  refine step_copy_default_field (minFuel := 95) (pc' := 105) (resVal := r15) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl14_0 hl14_18 ((hl14_gt 15 (by decide)).trans hl15) hget rfl
    (by subst hresLp; dsimp only [r15, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f15 hf15
  refine step_copy_default_field (minFuel := 88) (pc' := 112) (resVal := r16) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inr rfl)
    hl15_0 hl15_18 ((hl15_gt 16 (by decide)).trans hl16) hget rfl
    (by subst hresLp; dsimp only [r16, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f16 hf16
  refine step_copy_default_field (minFuel := 81) (pc' := 119) (resVal := r17) (by omega)
    rfl rfl rfl rfl rfl rfl rfl (.inl rfl)
    hl16_0 hl16_18 ((hl16_gt 17 (by decide)).trans hl17) hget rfl
    (by subst hresLp; dsimp only [r17, applyLoadedPrefsCopyDefault]; split <;> rfl) rfl ?_; intro f17 hf17
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf17
  have h17_le16 : ∀ j, j ≤ 16 → l17 j = l16 j := fun j hj => setLocal_ne l16 r17 (by omega)
  have h17_le15 : ∀ j, j ≤ 15 → l17 j = l15 j := fun j hj => (h17_le16 j (by omega)).trans (setLocal_ne l15 r16 (by omega))
  have h17_le14 : ∀ j, j ≤ 14 → l17 j = l14 j := fun j hj => (h17_le15 j (by omega)).trans (setLocal_ne l14 r15 (by omega))
  have h17_le13 : ∀ j, j ≤ 13 → l17 j = l13 j := fun j hj => (h17_le14 j (by omega)).trans (setLocal_ne l13 r14 (by omega))
  have h17_le12 : ∀ j, j ≤ 12 → l17 j = l12 j := fun j hj => (h17_le13 j (by omega)).trans (setLocal_ne l12 r13 (by omega))
  have h17_le11 : ∀ j, j ≤ 11 → l17 j = l11 j := fun j hj => (h17_le12 j (by omega)).trans (setLocal_ne l11 r12 (by omega))
  have h17_le10 : ∀ j, j ≤ 10 → l17 j = l10 j := fun j hj => (h17_le11 j (by omega)).trans (setLocal_ne l10 r11 (by omega))
  have h17_le9 : ∀ j, j ≤ 9 → l17 j = l9 j := fun j hj => (h17_le10 j (by omega)).trans (setLocal_ne l9 r10 (by omega))
  have h17_le8 : ∀ j, j ≤ 8 → l17 j = l8 j := fun j hj => (h17_le9 j (by omega)).trans (setLocal_ne l8 r9 (by omega))
  have h17_le7 : ∀ j, j ≤ 7 → l17 j = l7 j := fun j hj => (h17_le8 j (by omega)).trans (setLocal_ne l7 r8 (by omega))
  have h17_le6 : ∀ j, j ≤ 6 → l17 j = l6 j := fun j hj => (h17_le7 j (by omega)).trans (setLocal_ne l6 r7 (by omega))
  have h17_le5 : ∀ j, j ≤ 5 → l17 j = l5 j := fun j hj => (h17_le6 j (by omega)).trans (setLocal_ne l5 r6 (by omega))
  have h17_le4 : ∀ j, j ≤ 4 → l17 j = l4 j := fun j hj => (h17_le5 j (by omega)).trans (setLocal_ne l4 r5 (by omega))
  have h17_le3 : ∀ j, j ≤ 3 → l17 j = l3 j := fun j hj => (h17_le4 j (by omega)).trans (setLocal_ne l3 r4 (by omega))
  have h17_le2 : ∀ j, j ≤ 2 → l17 j = l2 j := fun j hj => (h17_le3 j (by omega)).trans (setLocal_ne l2 r3 (by omega))
  have h17_le1 : ∀ j, j ≤ 1 → l17 j = l1 j := fun j hj => (h17_le2 j (by omega)).trans (setLocal_ne l1 r2 (by omega))
  let stk137 : List PVal :=
    [r17, r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, .heapRef selfAddr]
  have h119_to_137 : Jvm.runJvmRes loadedPrefsHooks (rem + 81) LoadedComposeLifePreferences_copy_default_prog
      ⟨119, [], l17, jh, ()⟩ =
      Jvm.runJvmRes loadedPrefsHooks (rem + 63) LoadedComposeLifePreferences_copy_default_prog
        ⟨137, stk137, l17, jh, ()⟩ := by
    rw [show rem + 81 = (rem + 80) + 1 by omega, step_prog_aload (pc' := 120) (locs := l17) rfl hl17_0]
    rw [show rem + 80 = (rem + 79) + 1 by omega, step_prog_aload (pc' := 121) (locs := l17) rfl ((h17_le1 1 (by decide)).trans (setLocal_eq l0 1 r1))]
    rw [show rem + 79 = (rem + 78) + 1 by omega, step_prog_aload (pc' := 122) (locs := l17) rfl ((h17_le2 2 (by decide)).trans (setLocal_eq l1 2 r2))]
    rw [show rem + 78 = (rem + 77) + 1 by omega, step_prog_aload (pc' := 123) (locs := l17) rfl ((h17_le3 3 (by decide)).trans (setLocal_eq l2 3 r3))]
    rw [show rem + 77 = (rem + 76) + 1 by omega, step_prog_aload (pc' := 124) (locs := l17) rfl ((h17_le4 4 (by decide)).trans (setLocal_eq l3 4 r4))]
    rw [show rem + 76 = (rem + 75) + 1 by omega, step_prog_aload (pc' := 125) (locs := l17) rfl ((h17_le5 5 (by decide)).trans (setLocal_eq l4 5 r5))]
    rw [show rem + 75 = (rem + 74) + 1 by omega, step_prog_iload (pc' := 126) (locs := l17) rfl ((h17_le6 6 (by decide)).trans (setLocal_eq l5 6 r6))]
    rw [show rem + 74 = (rem + 73) + 1 by omega, step_prog_iload (pc' := 127) (locs := l17) rfl ((h17_le7 7 (by decide)).trans (setLocal_eq l6 7 r7))]
    rw [show rem + 73 = (rem + 72) + 1 by omega, step_prog_iload (pc' := 128) (locs := l17) rfl ((h17_le8 8 (by decide)).trans (setLocal_eq l7 8 r8))]
    rw [show rem + 72 = (rem + 71) + 1 by omega, step_prog_aload (pc' := 129) (locs := l17) rfl ((h17_le9 9 (by decide)).trans (setLocal_eq l8 9 r9))]
    rw [show rem + 71 = (rem + 70) + 1 by omega, step_prog_aload (pc' := 130) (locs := l17) rfl ((h17_le10 10 (by decide)).trans (setLocal_eq l9 10 r10))]
    rw [show rem + 70 = (rem + 69) + 1 by omega, step_prog_aload (pc' := 131) (locs := l17) rfl ((h17_le11 11 (by decide)).trans (setLocal_eq l10 11 r11))]
    rw [show rem + 69 = (rem + 68) + 1 by omega, step_prog_iload (pc' := 132) (locs := l17) rfl ((h17_le12 12 (by decide)).trans (setLocal_eq l11 12 r12))]
    rw [show rem + 68 = (rem + 67) + 1 by omega, step_prog_iload (pc' := 133) (locs := l17) rfl ((h17_le13 13 (by decide)).trans (setLocal_eq l12 13 r13))]
    rw [show rem + 67 = (rem + 66) + 1 by omega, step_prog_iload (pc' := 134) (locs := l17) rfl ((h17_le14 14 (by decide)).trans (setLocal_eq l13 14 r14))]
    rw [show rem + 66 = (rem + 65) + 1 by omega, step_prog_aload (pc' := 135) (locs := l17) rfl ((h17_le15 15 (by decide)).trans (setLocal_eq l14 15 r15))]
    rw [show rem + 65 = (rem + 64) + 1 by omega, step_prog_iload (pc' := 136) (locs := l17) rfl ((h17_le16 16 (by decide)).trans (setLocal_eq l15 16 r16))]
    rw [show rem + 64 = (rem + 63) + 1 by omega, step_prog_aload (pc' := 137) (locs := l17) rfl (setLocal_eq l16 17 r17)]
  let resSlots : List (Nat × PVal) :=
    [(0, .heapRef selfAddr), (1, r1), (2, r2), (3, r3), (4, r4), (5, r5), (6, r6), (7, r7), (8, r8),
     (9, r9), (10, r10), (11, r11), (12, r12), (13, r13), (14, r14), (15, r15), (16, r16), (17, r17)]
  have hcall : Jvm.stepInstr loadedPrefsHooks (.invokevirtual clsLoadedPrefs "copy" loadedPrefsCopyDesc)
      ⟨137, stk137, l17, jh, ()⟩ =
      .inl (some ⟨138, [.ext (.loadedPrefs resLp)], l17, copyEndSt.jvmHeap, ()⟩) := by
    have hgen : ∀ (d : String), d = loadedPrefsCopyDesc →
        Jvm.stepInstr loadedPrefsHooks (.invokevirtual clsLoadedPrefs "copy" d)
          ⟨137, stk137, l17, jh, ()⟩ =
        .inl (some ⟨138, [.ext (.loadedPrefs resLp)], l17, copyEndSt.jvmHeap, ()⟩) := by
      intro d hd
      change (if (d == loadedPrefsCopyDesc) = true then
        match Jvm.runJvmRes prefBaseHooks 80 LoadedComposeLifePreferences_copy_prog
            (initPrefJvmState resSlots jh) with
          | some (retVal, endSt) =>
            Sum.inl (some (⟨138, [retVal], l17, endSt.jvmHeap, ()⟩ : PState))
          | none => Sum.inr none
        else Sum.inr none) = _
      rw [hd, beq_self_eq_true]
      simp only [↓reduceIte]
      dsimp only [resSlots, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17]
      rw [hCopy]
    exact hgen loadedPrefsCopyDesc rfl
  rw [h119_to_137]
  rw [show rem + 63 = (rem + 62) + 1 by omega,
    runJvmRes_step_inl (instr := .invokevirtual clsLoadedPrefs "copy" loadedPrefsCopyDesc) rfl rfl hcall]
  rw [show rem + 62 = (rem + 61) + 1 by omega]
  exact runJvmRes_step_inr (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_copy_default_equiv
    (selfAddr : Nat) (lp ovr : LoadedPrefsModel) (mask : UInt32) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    let slots : List (Nat × PVal) :=
      [(0, .heapRef selfAddr),
       (1, .ext (.qaModelSet ovr.quickAccessSettings)),
       (2, .ext (.alg ovr.algorithmChoice)),
       (3, .ext (.shapeType ovr.currentShapeType)),
       (4, .ext (.svRR ovr.roundRectangleSessionValue)),
       (5, .ext (.dark ovr.darkThemeConfig)),
       (6, .i32 (boolToI32 ovr.disableAGSL)),
       (7, .i32 (boolToI32 ovr.disableOpenGL)),
       (8, .i32 (boolToI32 ovr.doNotKeepProcess)),
       (9, .ext (.tool ovr.touchToolConfig)),
       (10, .ext (.tool ovr.stylusToolConfig)),
       (11, .ext (.tool ovr.mouseToolConfig)),
       (12, .i32 (boolToI32 ovr.completedClipboardWatchingOnboarding)),
       (13, .i32 (boolToI32 ovr.enableClipboardWatching)),
       (14, .i32 (boolToI32 ovr.synchronizePatternCollectionsOnMeteredNetwork)),
       (15, .ext (.svPeriod ovr.syncPeriodSessionValue)),
       (16, .i32 (boolToI32 ovr.enableWindowShapeClipping)),
       (17, .ext (.svPeriod ovr.pruningPeriodSessionValue)),
       (18, .i32 mask),
       (19, .null)]
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 200 LoadedComposeLifePreferences_copy_default_prog
        (initPrefJvmState slots jh) =
      some (.ext (.loadedPrefs (applyLoadedPrefsCopyDefault lp ovr mask)), endSt) :=
  loadedComposeLifePreferences_copy_default_aux selfAddr lp ovr (applyLoadedPrefsCopyDefault lp ovr mask) mask jh _
    rfl hget rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ### `LoadedComposeLifePreferences.toString` (1 method) -/

private theorem step_invokedynamic_concat
    {hooks : Jvm.JvmHooks PrefExt Unit} {pc : Nat} {recipe desc res : String}
    {stk rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hev : Jvm.evalMakeConcatWithConstants recipe desc stk (hooks.formatConcatArgExt jh ()) = some (res, rest)) :
    Jvm.stepInstr hooks (.invokedynamic "makeConcatWithConstants" recipe desc) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .str res :: rest, locs, jh, ()⟩) := by
  unfold Jvm.stepInstr
  simp only [beq_self_eq_true, ↓reduceIte, hev]

private theorem step_toString_getfield
    {hooks : Jvm.JvmHooks PrefExt Unit}
    {fuel pc pc' selfAddr : Nat} {field desc : String} {v : PVal}
    {lp : LoadedPrefsModel} {rest : List PVal} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf0 : LoadedComposeLifePreferences_toString_prog[pc]? = some (.aload 0))
    (hf1 : LoadedComposeLifePreferences_toString_prog[pc + 1]? = some (.getfield clsLoadedPrefs field desc))
    (hl0 : locs 0 = .heapRef selfAddr)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)))
    (hfind : ((loadedPrefsFields lp).find? (fun (f, _) => f == field)).map Prod.snd = some v)
    (hpc : pc + 2 = pc' := by rfl) :
    Jvm.runJvmRes hooks (fuel + 2) LoadedComposeLifePreferences_toString_prog
      ⟨pc, rest, locs, jh, ()⟩ =
    Jvm.runJvmRes hooks fuel LoadedComposeLifePreferences_toString_prog
      ⟨pc', v :: rest, locs, jh, ()⟩ := by
  subst hpc
  have hs0 : Jvm.stepInstr hooks (.aload 0) ⟨pc, rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef selfAddr :: rest, locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; simp [hl0]
  have hs1 := step_pref_getfield hooks field desc (pc := pc + 1) (rest := rest) (locs := locs) hget hfind
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel) hf1 rfl hs1]

private def loadedPrefsToStringRecipe : String :=
  "LoadedComposeLifePreferences(quickAccessSettings=\x01, algorithmChoice=\x01, currentShapeType=\x01, roundRectangleSessionValue=\x01, darkThemeConfig=\x01, disableAGSL=\x01, disableOpenGL=\x01, doNotKeepProcess=\x01, touchToolConfig=\x01, stylusToolConfig=\x01, mouseToolConfig=\x01, completedClipboardWatchingOnboarding=\x01, enableClipboardWatching=\x01, synchronizePatternCollectionsOnMeteredNetwork=\x01, patternCollectionsSynchronizationPeriodSessionValue=\x01, enableWindowShapeClipping=\x01, cellStatePruningPeriodSessionValue=\x01)"

private def loadedPrefsToStringDesc : String :=
  "(Ljava/util/Set;Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lcom/alexvanyo/composelife/preferences/CurrentShapeType;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;ZZZLcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;ZZZLcom/alexvanyo/composelife/sessionvalue/SessionValue;ZLcom/alexvanyo/composelife/sessionvalue/SessionValue;)Ljava/lang/String;"

private def descParamSet : List Char :=
  ['L', 'j', 'a', 'v', 'a', '/', 'u', 't', 'i', 'l', '/', 'S', 'e', 't', ';']

private def descParamAlg : List Char :=
  ['L', 'c', 'o', 'm', '/', 'a', 'l', 'e', 'x', 'v', 'a', 'n', 'y', 'o', '/', 'c', 'o', 'm', 'p', 'o', 's',
   'e', 'l', 'i', 'f', 'e', '/', 'p', 'r', 'e', 'f', 'e', 'r', 'e', 'n', 'c', 'e', 's', '/', 'A', 'l', 'g',
   'o', 'r', 'i', 't', 'h', 'm', 'T', 'y', 'p', 'e', ';']

private def descParamCst : List Char :=
  ['L', 'c', 'o', 'm', '/', 'a', 'l', 'e', 'x', 'v', 'a', 'n', 'y', 'o', '/', 'c', 'o', 'm', 'p', 'o', 's',
   'e', 'l', 'i', 'f', 'e', '/', 'p', 'r', 'e', 'f', 'e', 'r', 'e', 'n', 'c', 'e', 's', '/', 'C', 'u', 'r',
   'r', 'e', 'n', 't', 'S', 'h', 'a', 'p', 'e', 'T', 'y', 'p', 'e', ';']

private def descParamSv : List Char :=
  ['L', 'c', 'o', 'm', '/', 'a', 'l', 'e', 'x', 'v', 'a', 'n', 'y', 'o', '/', 'c', 'o', 'm', 'p', 'o', 's',
   'e', 'l', 'i', 'f', 'e', '/', 's', 'e', 's', 's', 'i', 'o', 'n', 'v', 'a', 'l', 'u', 'e', '/', 'S', 'e',
   's', 's', 'i', 'o', 'n', 'V', 'a', 'l', 'u', 'e', ';']

private def descParamDark : List Char :=
  ['L', 'c', 'o', 'm', '/', 'a', 'l', 'e', 'x', 'v', 'a', 'n', 'y', 'o', '/', 'c', 'o', 'm', 'p', 'o', 's',
   'e', 'l', 'i', 'f', 'e', '/', 'p', 'r', 'e', 'f', 'e', 'r', 'e', 'n', 'c', 'e', 's', '/', 'D', 'a', 'r',
   'k', 'T', 'h', 'e', 'm', 'e', 'C', 'o', 'n', 'f', 'i', 'g', ';']

private def descParamTool : List Char :=
  ['L', 'c', 'o', 'm', '/', 'a', 'l', 'e', 'x', 'v', 'a', 'n', 'y', 'o', '/', 'c', 'o', 'm', 'p', 'o', 's',
   'e', 'l', 'i', 'f', 'e', '/', 'p', 'r', 'e', 'f', 'e', 'r', 'e', 'n', 'c', 'e', 's', '/', 'T', 'o', 'o',
   'l', 'C', 'o', 'n', 'f', 'i', 'g', ';']

private def descParamEnd : List Char :=
  [')', 'L', 'j', 'a', 'v', 'a', '/', 'l', 'a', 'n', 'g', '/', 'S', 't', 'r', 'i', 'n', 'g', ';']

private theorem tags_cons_Set (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: (descParamSet ++ rest))) =
    'L' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_cons_Alg (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: (descParamAlg ++ rest))) =
    'L' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_cons_Cst (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: (descParamCst ++ rest))) =
    'L' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_cons_Sv (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: (descParamSv ++ rest))) =
    'L' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_cons_Dark (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: (descParamDark ++ rest))) =
    'L' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_cons_Tool (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: (descParamTool ++ rest))) =
    'L' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_cons_Z (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: 'Z' :: rest)) =
    'Z' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_end :
    Jvm.parseMethodParamTags (String.ofList ('(' :: descParamEnd)) = [] := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList]; rfl

private theorem loadedPrefsToStringDesc_ofList : loadedPrefsToStringDesc =
    String.ofList ('(' :: (descParamSet ++ (descParamAlg ++ (descParamCst ++ (descParamSv ++ (descParamDark ++
      ('Z' :: 'Z' :: 'Z' :: (descParamTool ++ (descParamTool ++ (descParamTool ++
      ('Z' :: 'Z' :: 'Z' :: (descParamSv ++ ('Z' :: (descParamSv ++ descParamEnd)))))))))))))) := rfl

private theorem loadedPrefsToStringDesc_tags :
    Jvm.parseMethodParamTags loadedPrefsToStringDesc =
    ['L', 'L', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] := by
  rw [loadedPrefsToStringDesc_ofList, tags_cons_Set, tags_cons_Alg, tags_cons_Cst, tags_cons_Sv, tags_cons_Dark,
      tags_cons_Z, tags_cons_Z, tags_cons_Z, tags_cons_Tool, tags_cons_Tool, tags_cons_Tool,
      tags_cons_Z, tags_cons_Z, tags_cons_Z, tags_cons_Sv, tags_cons_Z, tags_cons_Sv, tags_end]

private def recP0 : List Char := [
  'L', 'o', 'a', 'd', 'e', 'd', 'C', 'o', 'm', 'p', 'o', 's', 'e', 'L', 'i', 'f', 'e', 'P', 'r', 'e', 'f',
  'e', 'r', 'e', 'n', 'c', 'e', 's', '(', 'q', 'u', 'i', 'c', 'k', 'A', 'c', 'c', 'e', 's', 's', 'S', 'e',
  't', 't', 'i', 'n', 'g', 's', '=']
private def recP1 : List Char := [',', ' ', 'a', 'l', 'g', 'o', 'r', 'i', 't', 'h', 'm', 'C', 'h', 'o', 'i', 'c', 'e', '=']
private def recP2 : List Char := [',', ' ', 'c', 'u', 'r', 'r', 'e', 'n', 't', 'S', 'h', 'a', 'p', 'e', 'T', 'y', 'p', 'e', '=']
private def recP3 : List Char := [
  ',', ' ', 'r', 'o', 'u', 'n', 'd', 'R', 'e', 'c', 't', 'a', 'n', 'g', 'l', 'e', 'S', 'e', 's', 's', 'i',
  'o', 'n', 'V', 'a', 'l', 'u', 'e', '=']
private def recP4 : List Char := [',', ' ', 'd', 'a', 'r', 'k', 'T', 'h', 'e', 'm', 'e', 'C', 'o', 'n', 'f', 'i', 'g', '=']
private def recP5 : List Char := [',', ' ', 'd', 'i', 's', 'a', 'b', 'l', 'e', 'A', 'G', 'S', 'L', '=']
private def recP6 : List Char := [',', ' ', 'd', 'i', 's', 'a', 'b', 'l', 'e', 'O', 'p', 'e', 'n', 'G', 'L', '=']
private def recP7 : List Char := [',', ' ', 'd', 'o', 'N', 'o', 't', 'K', 'e', 'e', 'p', 'P', 'r', 'o', 'c', 'e', 's', 's', '=']
private def recP8 : List Char := [',', ' ', 't', 'o', 'u', 'c', 'h', 'T', 'o', 'o', 'l', 'C', 'o', 'n', 'f', 'i', 'g', '=']
private def recP9 : List Char := [',', ' ', 's', 't', 'y', 'l', 'u', 's', 'T', 'o', 'o', 'l', 'C', 'o', 'n', 'f', 'i', 'g', '=']
private def recP10 : List Char := [',', ' ', 'm', 'o', 'u', 's', 'e', 'T', 'o', 'o', 'l', 'C', 'o', 'n', 'f', 'i', 'g', '=']
private def recP11 : List Char := [
  ',', ' ', 'c', 'o', 'm', 'p', 'l', 'e', 't', 'e', 'd', 'C', 'l', 'i', 'p', 'b', 'o', 'a', 'r', 'd', 'W',
  'a', 't', 'c', 'h', 'i', 'n', 'g', 'O', 'n', 'b', 'o', 'a', 'r', 'd', 'i', 'n', 'g', '=']
private def recP12 : List Char := [
  ',', ' ', 'e', 'n', 'a', 'b', 'l', 'e', 'C', 'l', 'i', 'p', 'b', 'o', 'a', 'r', 'd', 'W', 'a', 't', 'c',
  'h', 'i', 'n', 'g', '=']
private def recP13 : List Char := [
  ',', ' ', 's', 'y', 'n', 'c', 'h', 'r', 'o', 'n', 'i', 'z', 'e', 'P', 'a', 't', 't', 'e', 'r', 'n', 'C',
  'o', 'l', 'l', 'e', 'c', 't', 'i', 'o', 'n', 's', 'O', 'n', 'M', 'e', 't', 'e', 'r', 'e', 'd', 'N', 'e',
  't', 'w', 'o', 'r', 'k', '=']
private def recP14 : List Char := [
  ',', ' ', 'p', 'a', 't', 't', 'e', 'r', 'n', 'C', 'o', 'l', 'l', 'e', 'c', 't', 'i', 'o', 'n', 's', 'S',
  'y', 'n', 'c', 'h', 'r', 'o', 'n', 'i', 'z', 'a', 't', 'i', 'o', 'n', 'P', 'e', 'r', 'i', 'o', 'd', 'S',
  'e', 's', 's', 'i', 'o', 'n', 'V', 'a', 'l', 'u', 'e', '=']
private def recP15 : List Char := [
  ',', ' ', 'e', 'n', 'a', 'b', 'l', 'e', 'W', 'i', 'n', 'd', 'o', 'w', 'S', 'h', 'a', 'p', 'e', 'C', 'l',
  'i', 'p', 'p', 'i', 'n', 'g', '=']
private def recP16 : List Char := [
  ',', ' ', 'c', 'e', 'l', 'l', 'S', 't', 'a', 't', 'e', 'P', 'r', 'u', 'n', 'i', 'n', 'g', 'P', 'e', 'r',
  'i', 'o', 'd', 'S', 'e', 's', 's', 'i', 'o', 'n', 'V', 'a', 'l', 'u', 'e', '=']
private def recP17 : List Char := [')']

private theorem loadedPrefsToStringRecipe_ofList : loadedPrefsToStringRecipe =
    String.ofList (recP0 ++ ('\x01' :: (recP1 ++ ('\x01' :: (recP2 ++ ('\x01' :: (recP3 ++ ('\x01' ::
      (recP4 ++ ('\x01' :: (recP5 ++ ('\x01' :: (recP6 ++ ('\x01' :: (recP7 ++ ('\x01' ::
      (recP8 ++ ('\x01' :: (recP9 ++ ('\x01' :: (recP10 ++ ('\x01' :: (recP11 ++ ('\x01' ::
      (recP12 ++ ('\x01' :: (recP13 ++ ('\x01' :: (recP14 ++ ('\x01' :: (recP15 ++ ('\x01' ::
      (recP16 ++ ('\x01' :: recP17)))))))))))))))))))))))))))))))))) := rfl

private theorem evalConcat_cons_char {Ext : Type} (c : Char) (cs : List Char) (desc : String)
    (stk : List (Jvm.JvmVal Ext)) (fmtFn : Jvm.JvmVal Ext → Option String)
    (hc1 : (c.toNat == 1) = false) (hc2 : (c.toNat == 2) = false) :
    Jvm.evalMakeConcatWithConstants (String.ofList (c :: cs)) desc stk fmtFn =
    (Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn).map
      (fun (s, r) => (String.singleton c ++ s, r)) := by
  unfold Jvm.evalMakeConcatWithConstants
  rw [String.toList_ofList, String.toList_ofList]
  dsimp only
  split
  · rfl
  · change (match (if (c.toNat == 2) = true then none
        else if (c.toNat == 1) = true then _
        else match _ with | some s2 => some (String.singleton c ++ s2) | none => none) with
      | some s => some (s, _)
      | none => none) = _
    rw [hc2, hc1]
    rw [eq_comm]
    split <;> rename_i heq <;> simp [heq]

private theorem evalConcat_append_chunk {Ext : Type} (p cs : List Char) (desc : String)
    (stk : List (Jvm.JvmVal Ext)) (fmtFn : Jvm.JvmVal Ext → Option String)
    (hp : p.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true) :
    Jvm.evalMakeConcatWithConstants (String.ofList (p ++ cs)) desc stk fmtFn =
    (Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn).map
      (fun (s, r) => (String.ofList p ++ s, r)) := by
  induction p with
  | nil =>
    simp only [List.nil_append]
    cases Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn with
    | none => rfl
    | some sr =>
      rcases sr with ⟨s, r⟩
      change some (s, r) = some ("" ++ s, r)
      rw [String.empty_append]
  | cons c tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    have hc1 : (c.toNat == 1) = false := beq_false_of_ne hp.1.1
    have hc2 : (c.toNat == 2) = false := beq_false_of_ne hp.1.2
    have htl : tl.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := by
      simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq] using hp.2
    rw [List.cons_append, evalConcat_cons_char c (tl ++ cs) desc stk fmtFn hc1 hc2, ih htl]
    cases Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn with
    | none => rfl
    | some sr =>
      rcases sr with ⟨s, r⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [← String.append_assoc]
      congr 1
      apply String.toList_inj.mp
      simp [String.toList_append]

private theorem evalConcat_cons_arg {Ext : Type} (cs : List Char)
    (tag : Char) (restTags : List Char) (desc desc' : String)
    (v : Jvm.JvmVal Ext) (stkRest : List (Jvm.JvmVal Ext)) (fmtFn : Jvm.JvmVal Ext → Option String)
    (s1 : String)
    (htags : Jvm.parseMethodParamTags desc = tag :: restTags)
    (htags' : Jvm.parseMethodParamTags desc' = restTags)
    (hlen : stkRest.length = restTags.length)
    (hfmt : Jvm.formatConcatArg fmtFn tag v = some s1) :
    Jvm.evalMakeConcatWithConstants (String.ofList ('\x01' :: cs)) desc (stkRest ++ [v]) fmtFn =
    (Jvm.evalMakeConcatWithConstants (String.ofList cs) desc' stkRest fmtFn).map
      (fun (s2, r) => (s1 ++ s2, r)) := by
  unfold Jvm.evalMakeConcatWithConstants
  rw [htags, htags', String.toList_ofList, String.toList_ofList]
  have hlen1 : (stkRest ++ [v]).length = restTags.length + 1 := by simp [hlen]
  have hlt1 : ¬((stkRest ++ [v]).length < (tag :: restTags).length) := by simp [hlen1]
  have hlt2 : ¬(stkRest.length < restTags.length) := by simp [hlen]
  have htake1 : ((stkRest ++ [v]).take (tag :: restTags).length).reverse = v :: stkRest.reverse := by
    have : (stkRest ++ [v]).take (restTags.length + 1) = stkRest ++ [v] := by
      rw [← hlen1, List.take_length]
    simp [this]
  have htake2 : (stkRest.take restTags.length).reverse = stkRest.reverse := by
    rw [← hlen, List.take_length]
  have hdrop1 : (stkRest ++ [v]).drop (tag :: restTags).length = [] := by
    simp [← hlen1]
  have hdrop2 : stkRest.drop restTags.length = [] := by
    simp [← hlen]
  simp only [hlt1, hlt2, ↓reduceIte, htake1, htake2, hdrop1, hdrop2, List.zip_cons_cons]
  change (match (match Jvm.formatConcatArg fmtFn tag v, _ with
      | some a, some b => some (a ++ b)
      | _, _ => none) with
    | some s => some (s, [])
    | none => none) = _
  rw [hfmt]
  rw [eq_comm]
  split <;> rename_i heq <;> simp [heq]

private def shortTagDesc (tags : List Char) : String :=
  String.ofList ('(' :: (tags.flatMap (fun c => if c == 'L' then ['L', ';'] else [c])) ++ [')'])

private theorem tags_short_L (rest : List Char) :
    Jvm.parseMethodParamTags (String.ofList ('(' :: 'L' :: ';' :: rest)) =
    'L' :: Jvm.parseMethodParamTags (String.ofList ('(' :: rest)) := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList, String.toList_ofList]; rfl

private theorem tags_short_nil :
    Jvm.parseMethodParamTags (String.ofList ['(', ')']) = [] := by
  unfold Jvm.parseMethodParamTags; rw [String.toList_ofList]; rfl

private theorem parseMethodParamTags_shortTagDesc (tags : List Char)
    (h : tags.all (fun c => c == 'L' || c == 'Z') = true) :
    Jvm.parseMethodParamTags (shortTagDesc tags) = tags := by
  induction tags with
  | nil => exact tags_short_nil
  | cons c tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    have htl : tl.all (fun c => c == 'L' || c == 'Z') = true := by
      simpa only [Bool.or_eq_true, beq_iff_eq] using h.2
    rcases h.1 with rfl | rfl
    · unfold shortTagDesc
      simp only [List.flatMap_cons, beq_self_eq_true, ↓reduceIte, List.cons_append]
      rw [tags_short_L]
      exact congrArg ('L' :: ·) (ih htl)
    · unfold shortTagDesc
      simp only [List.flatMap_cons, List.cons_append]
      have hne : ('Z' == 'L') = false := rfl
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append]
      rw [tags_cons_Z]
      exact congrArg ('Z' :: ·) (ih htl)

private theorem evalConcat_step_chunk_arg {Ext : Type}
    (p cs : List Char) (pStr : String)
    (tag : Char) (restTags : List Char) (desc desc' : String)
    (v : Jvm.JvmVal Ext) (stkRest stkFull : List (Jvm.JvmVal Ext)) (fmtFn : Jvm.JvmVal Ext → Option String)
    (s1 s2 : String)
    (hp : p.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true)
    (hpStr : String.ofList p = pStr)
    (htags : Jvm.parseMethodParamTags desc = tag :: restTags)
    (htags' : Jvm.parseMethodParamTags desc' = restTags)
    (hlen : stkRest.length = restTags.length)
    (hstk : stkFull = stkRest ++ [v])
    (hfmt : Jvm.formatConcatArg fmtFn tag v = some s1)
    (hnext : Jvm.evalMakeConcatWithConstants (String.ofList cs) desc' stkRest fmtFn = some (s2, [])) :
    Jvm.evalMakeConcatWithConstants (String.ofList (p ++ ('\x01' :: cs))) desc stkFull fmtFn =
      some (pStr ++ s1 ++ s2, []) := by
  subst hstk
  rw [evalConcat_append_chunk p ('\x01' :: cs) desc (stkRest ++ [v]) fmtFn hp, hpStr]
  rw [evalConcat_cons_arg cs tag restTags desc desc' v stkRest fmtFn s1 htags htags' hlen hfmt, hnext]
  simp only [Option.map_some, String.append_assoc]

private theorem evalConcat_nil {Ext : Type} (fmtFn : Jvm.JvmVal Ext → Option String) :
    Jvm.evalMakeConcatWithConstants (String.ofList []) (shortTagDesc []) [] fmtFn = some ("", []) := by
  unfold Jvm.evalMakeConcatWithConstants
  rw [parseMethodParamTags_shortTagDesc [] rfl, String.toList_ofList]
  rfl

private theorem evalConcat_close_paren {Ext : Type} (fmtFn : Jvm.JvmVal Ext → Option String) :
    Jvm.evalMakeConcatWithConstants (String.ofList recP17) (shortTagDesc []) [] fmtFn = some (")", []) := by
  have h := evalConcat_append_chunk recP17 [] (shortTagDesc []) [] fmtFn (by rfl)
  rw [List.append_nil, evalConcat_nil] at h
  exact h

private theorem recP0_clean : recP0.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP1_clean : recP1.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP2_clean : recP2.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP3_clean : recP3.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP4_clean : recP4.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP5_clean : recP5.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP6_clean : recP6.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP7_clean : recP7.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP8_clean : recP8.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP9_clean : recP9.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP10_clean : recP10.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP11_clean : recP11.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP12_clean : recP12.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP13_clean : recP13.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP14_clean : recP14.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP15_clean : recP15.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl
private theorem recP16_clean : recP16.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := rfl

private theorem recP0_str : String.ofList recP0 = "LoadedComposeLifePreferences(quickAccessSettings=" := rfl
private theorem recP1_str : String.ofList recP1 = ", algorithmChoice=" := rfl
private theorem recP2_str : String.ofList recP2 = ", currentShapeType=" := rfl
private theorem recP3_str : String.ofList recP3 = ", roundRectangleSessionValue=" := rfl
private theorem recP4_str : String.ofList recP4 = ", darkThemeConfig=" := rfl
private theorem recP5_str : String.ofList recP5 = ", disableAGSL=" := rfl
private theorem recP6_str : String.ofList recP6 = ", disableOpenGL=" := rfl
private theorem recP7_str : String.ofList recP7 = ", doNotKeepProcess=" := rfl
private theorem recP8_str : String.ofList recP8 = ", touchToolConfig=" := rfl
private theorem recP9_str : String.ofList recP9 = ", stylusToolConfig=" := rfl
private theorem recP10_str : String.ofList recP10 = ", mouseToolConfig=" := rfl
private theorem recP11_str : String.ofList recP11 = ", completedClipboardWatchingOnboarding=" := rfl
private theorem recP12_str : String.ofList recP12 = ", enableClipboardWatching=" := rfl
private theorem recP13_str : String.ofList recP13 = ", synchronizePatternCollectionsOnMeteredNetwork=" := rfl
private theorem recP14_str : String.ofList recP14 = ", patternCollectionsSynchronizationPeriodSessionValue=" := rfl
private theorem recP15_str : String.ofList recP15 = ", enableWindowShapeClipping=" := rfl
private theorem recP16_str : String.ofList recP16 = ", cellStatePruningPeriodSessionValue=" := rfl

private def loadedPrefsToStringStk (lp : LoadedPrefsModel) : List PVal :=
  [.ext (.svPeriod lp.pruningPeriodSessionValue),
   .i32 (boolToI32 lp.enableWindowShapeClipping),
   .ext (.svPeriod lp.syncPeriodSessionValue),
   .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork),
   .i32 (boolToI32 lp.enableClipboardWatching),
   .i32 (boolToI32 lp.completedClipboardWatchingOnboarding),
   .ext (.tool lp.mouseToolConfig),
   .ext (.tool lp.stylusToolConfig),
   .ext (.tool lp.touchToolConfig),
   .i32 (boolToI32 lp.doNotKeepProcess),
   .i32 (boolToI32 lp.disableOpenGL),
   .i32 (boolToI32 lp.disableAGSL),
   .ext (.dark lp.darkThemeConfig),
   .ext (.svRR lp.roundRectangleSessionValue),
   .ext (.shapeType lp.currentShapeType),
   .ext (.alg lp.algorithmChoice),
   .ext (.qaModelSet lp.quickAccessSettings)]

private def loadedPrefsFmtFn (fmtExt : PrefExt → String) : PVal → Option String :=
  fun v => match v with | .ext e => some (fmtExt e) | _ => none

private theorem evalMakeConcat_loadedPrefs
    (fmtExt : PrefExt → String) (lp : LoadedPrefsModel) :
    Jvm.evalMakeConcatWithConstants loadedPrefsToStringRecipe loadedPrefsToStringDesc
      (loadedPrefsToStringStk lp) (loadedPrefsFmtFn fmtExt) =
      some (loadedPrefsToString fmtExt lp, []) := by
  let v17 : PVal := .ext (.svPeriod lp.pruningPeriodSessionValue)
  let v16 : PVal := .i32 (boolToI32 lp.enableWindowShapeClipping)
  let v15 : PVal := .ext (.svPeriod lp.syncPeriodSessionValue)
  let v14 : PVal := .i32 (boolToI32 lp.synchronizePatternCollectionsOnMeteredNetwork)
  let v13 : PVal := .i32 (boolToI32 lp.enableClipboardWatching)
  let v12 : PVal := .i32 (boolToI32 lp.completedClipboardWatchingOnboarding)
  let v11 : PVal := .ext (.tool lp.mouseToolConfig)
  let v10 : PVal := .ext (.tool lp.stylusToolConfig)
  let v9 : PVal := .ext (.tool lp.touchToolConfig)
  let v8 : PVal := .i32 (boolToI32 lp.doNotKeepProcess)
  let v7 : PVal := .i32 (boolToI32 lp.disableOpenGL)
  let v6 : PVal := .i32 (boolToI32 lp.disableAGSL)
  let v5 : PVal := .ext (.dark lp.darkThemeConfig)
  let v4 : PVal := .ext (.svRR lp.roundRectangleSessionValue)
  let v3 : PVal := .ext (.shapeType lp.currentShapeType)
  let v2 : PVal := .ext (.alg lp.algorithmChoice)
  let v1 : PVal := .ext (.qaModelSet lp.quickAccessSettings)
  let st1 : List PVal := [v17]
  let st2 : List PVal := [v17, v16]
  let st3 : List PVal := [v17, v16, v15]
  let st4 : List PVal := [v17, v16, v15, v14]
  let st5 : List PVal := [v17, v16, v15, v14, v13]
  let st6 : List PVal := [v17, v16, v15, v14, v13, v12]
  let st7 : List PVal := [v17, v16, v15, v14, v13, v12, v11]
  let st8 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10]
  let st9 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9]
  let st10 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9, v8]
  let st11 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7]
  let st12 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6]
  let st13 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5]
  let st14 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4]
  let st15 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3]
  let st16 : List PVal := [v17, v16, v15, v14, v13, v12, v11, v10, v9, v8, v7, v6, v5, v4, v3, v2]
  have hfmtZ : ∀ b : Bool, Jvm.formatConcatArg (loadedPrefsFmtFn fmtExt) 'Z' (.i32 (boolToI32 b)) =
      some (if b then "true" else "false") := fun b => by cases b <;> rfl
  have hfmtL : ∀ e : PrefExt, Jvm.formatConcatArg (loadedPrefsFmtFn fmtExt) 'L' (.ext e) = some (fmtExt e) := fun _ => rfl
  have h17 := evalConcat_close_paren (loadedPrefsFmtFn fmtExt)
  have h16 := evalConcat_step_chunk_arg recP16 recP17 ", cellStatePruningPeriodSessionValue="
    'L' [] (shortTagDesc ['L']) (shortTagDesc []) v17 [] st1 (loadedPrefsFmtFn fmtExt) _ _
    recP16_clean recP16_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h17
  have h15 := evalConcat_step_chunk_arg recP15 _ ", enableWindowShapeClipping="
    'Z' ['L'] (shortTagDesc ['Z', 'L']) (shortTagDesc ['L']) v16 st1 st2 (loadedPrefsFmtFn fmtExt) _ _
    recP15_clean recP15_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtZ _) h16
  have h14 := evalConcat_step_chunk_arg recP14 _ ", patternCollectionsSynchronizationPeriodSessionValue="
    'L' ['Z', 'L'] (shortTagDesc ['L', 'Z', 'L']) (shortTagDesc ['Z', 'L']) v15 st2 st3 (loadedPrefsFmtFn fmtExt) _ _
    recP14_clean recP14_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h15
  have h13 := evalConcat_step_chunk_arg recP13 _ ", synchronizePatternCollectionsOnMeteredNetwork="
    'Z' ['L', 'Z', 'L'] (shortTagDesc ['Z', 'L', 'Z', 'L']) (shortTagDesc ['L', 'Z', 'L']) v14 st3 st4 (loadedPrefsFmtFn fmtExt) _ _
    recP13_clean recP13_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtZ _) h14
  have h12 := evalConcat_step_chunk_arg recP12 _ ", enableClipboardWatching="
    'Z' ['Z', 'L', 'Z', 'L'] (shortTagDesc ['Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['Z', 'L', 'Z', 'L']) v13 st4 st5 (loadedPrefsFmtFn fmtExt) _ _
    recP12_clean recP12_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtZ _) h13
  have h11 := evalConcat_step_chunk_arg recP11 _ ", completedClipboardWatchingOnboarding="
    'Z' ['Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['Z', 'Z', 'L', 'Z', 'L']) v12 st5 st6 (loadedPrefsFmtFn fmtExt) _ _
    recP11_clean recP11_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtZ _) h12
  have h10 := evalConcat_step_chunk_arg recP10 _ ", mouseToolConfig="
    'L' ['Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['Z', 'Z', 'Z', 'L', 'Z', 'L']) v11 st6 st7 (loadedPrefsFmtFn fmtExt) _ _
    recP10_clean recP10_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h11
  have h9 := evalConcat_step_chunk_arg recP9 _ ", stylusToolConfig="
    'L' ['L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v10 st7 st8 (loadedPrefsFmtFn fmtExt) _ _
    recP9_clean recP9_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h10
  have h8 := evalConcat_step_chunk_arg recP8 _ ", touchToolConfig="
    'L' ['L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v9 st8 st9 (loadedPrefsFmtFn fmtExt) _ _
    recP8_clean recP8_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h9
  have h7 := evalConcat_step_chunk_arg recP7 _ ", doNotKeepProcess="
    'Z' ['L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v8 st9 st10 (loadedPrefsFmtFn fmtExt) _ _
    recP7_clean recP7_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtZ _) h8
  have h6 := evalConcat_step_chunk_arg recP6 _ ", disableOpenGL="
    'Z' ['Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v7 st10 st11 (loadedPrefsFmtFn fmtExt) _ _
    recP6_clean recP6_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtZ _) h7
  have h5 := evalConcat_step_chunk_arg recP5 _ ", disableAGSL="
    'Z' ['Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v6 st11 st12 (loadedPrefsFmtFn fmtExt) _ _
    recP5_clean recP5_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtZ _) h6
  have h4 := evalConcat_step_chunk_arg recP4 _ ", darkThemeConfig="
    'L' ['Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v5 st12 st13 (loadedPrefsFmtFn fmtExt) _ _
    recP4_clean recP4_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h5
  have h3 := evalConcat_step_chunk_arg recP3 _ ", roundRectangleSessionValue="
    'L' ['L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v4 st13 st14 (loadedPrefsFmtFn fmtExt) _ _
    recP3_clean recP3_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h4
  have h2 := evalConcat_step_chunk_arg recP2 _ ", currentShapeType="
    'L' ['L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v3 st14 st15 (loadedPrefsFmtFn fmtExt) _ _
    recP2_clean recP2_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h3
  have h1 := evalConcat_step_chunk_arg recP1 _ ", algorithmChoice="
    'L' ['L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'] (shortTagDesc ['L', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) (shortTagDesc ['L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']) v2 st15 st16 (loadedPrefsFmtFn fmtExt) _ _
    recP1_clean recP1_str (parseMethodParamTags_shortTagDesc _ rfl) (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h2
  have h0 := evalConcat_step_chunk_arg recP0 _ "LoadedComposeLifePreferences(quickAccessSettings="
    'L' ['L', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L']
    loadedPrefsToStringDesc (shortTagDesc ['L', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'L', 'L', 'Z', 'Z', 'Z', 'L', 'Z', 'L'])
    v1 st16 (loadedPrefsToStringStk lp) (loadedPrefsFmtFn fmtExt) _ _
    recP0_clean recP0_str loadedPrefsToStringDesc_tags (parseMethodParamTags_shortTagDesc _ rfl) rfl rfl (hfmtL _) h1
  rw [loadedPrefsToStringRecipe_ofList]
  exact h0

theorem loadedComposeLifePreferences_toString_equiv
    (fmtExt : PrefExt → String) (hashExt : PrefExt → UInt32) (uuidOracle : Nat → String)
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) 50
        LoadedComposeLifePreferences_toString_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.str (loadedPrefsToString fmtExt lp), endSt) := by
  let hooks := mkLoadedPrefsHooks fmtExt hashExt uuidOracle
  let locs := (initPrefJvmState [(0, .heapRef selfAddr)] jh).locals
  have hl0 : locs 0 = .heapRef selfAddr := rfl
  have hev : Jvm.evalMakeConcatWithConstants loadedPrefsToStringRecipe loadedPrefsToStringDesc
      (loadedPrefsToStringStk lp) (hooks.formatConcatArgExt jh ()) =
      some (loadedPrefsToString fmtExt lp, []) := by
    have hfmt : hooks.formatConcatArgExt jh () = loadedPrefsFmtFn fmtExt := rfl
    rw [hfmt]
    exact evalMakeConcat_loadedPrefs fmtExt lp
  have hcat := step_invokedynamic_concat (pc := 34) (locs := locs) hev
  refine ⟨⟨35, [.str (loadedPrefsToString fmtExt lp)], locs, jh, ()⟩, ?_⟩
  change Jvm.runJvmRes hooks 50 LoadedComposeLifePreferences_toString_prog ⟨0, [], locs, jh, ()⟩ = _
  rw [step_toString_getfield (fuel := 48) (pc' := 2) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 46) (pc' := 4) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 44) (pc' := 6) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 42) (pc' := 8) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 40) (pc' := 10) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 38) (pc' := 12) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 36) (pc' := 14) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 34) (pc' := 16) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 32) (pc' := 18) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 30) (pc' := 20) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 28) (pc' := 22) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 26) (pc' := 24) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 24) (pc' := 26) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 22) (pc' := 28) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 20) (pc' := 30) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 18) (pc' := 32) (locs := locs) rfl rfl hl0 hget rfl]
  rw [step_toString_getfield (fuel := 16) (pc' := 34) (locs := locs) rfl rfl hl0 hget rfl]
  change Jvm.runJvmRes hooks 16 LoadedComposeLifePreferences_toString_prog
    ⟨34, loadedPrefsToStringStk lp, locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 15)
    (instr := .invokedynamic "makeConcatWithConstants" loadedPrefsToStringRecipe loadedPrefsToStringDesc) rfl rfl hcat]
  exact runJvmRes_step_inr (fuel := 14) (instr := .areturn) rfl rfl rfl

/-! ### `LoadedComposeLifePreferences.hashCode` (1 method) -/

private theorem step_hash_obj_fold
    {fmtExt : PrefExt → String} {hashExt : PrefExt → UInt32} {uuidOracle : Nat → String}
    {fuel pc pc' selfAddr : Nat} {field desc : String} {e : PrefExt} {acc : UInt32}
    {lp : LoadedPrefsModel} {l0 : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf0 : LoadedComposeLifePreferences_hashCode_prog[pc]? = some (.iload 1))
    (hf1 : LoadedComposeLifePreferences_hashCode_prog[pc + 1]? = some (.iconst 31))
    (hf2 : LoadedComposeLifePreferences_hashCode_prog[pc + 2]? = some .imul)
    (hf3 : LoadedComposeLifePreferences_hashCode_prog[pc + 3]? = some (.aload 0))
    (hf4 : LoadedComposeLifePreferences_hashCode_prog[pc + 4]? = some (.getfield clsLoadedPrefs field desc))
    (hf5 : LoadedComposeLifePreferences_hashCode_prog[pc + 5]? = some (.invokevirtual "java/lang/Object" "hashCode" "()I"))
    (hf6 : LoadedComposeLifePreferences_hashCode_prog[pc + 6]? = some .iadd)
    (hf7 : LoadedComposeLifePreferences_hashCode_prog[pc + 7]? = some (.istore 1))
    (hl0 : l0 0 = .heapRef selfAddr)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)))
    (hfind : ((loadedPrefsFields lp).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext e))
    (hpc : pc + 8 = pc' := by rfl) :
    Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) (fuel + 8)
      LoadedComposeLifePreferences_hashCode_prog ⟨pc, [], setLocal l0 1 (.i32 acc), jh, ()⟩ =
    Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) fuel
      LoadedComposeLifePreferences_hashCode_prog
        ⟨pc', [], setLocal l0 1 (.i32 (acc * 31 + hashExt e)), jh, ()⟩ := by
  subst hpc
  let hooks := mkLoadedPrefsHooks fmtExt hashExt uuidOracle
  let locs := setLocal l0 1 (.i32 acc)
  have hs0 : Jvm.stepInstr hooks (.iload 1) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.i32 acc], locs, jh, ()⟩) := rfl
  have hs1 : Jvm.stepInstr hooks (.iconst 31) ⟨pc + 1, [.i32 acc], locs, jh, ()⟩ =
      .inl (some ⟨pc + 2, [.i32 31, .i32 acc], locs, jh, ()⟩) := rfl
  have hs2 : Jvm.stepInstr hooks .imul ⟨pc + 2, [.i32 31, .i32 acc], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [.i32 (acc * 31)], locs, jh, ()⟩) := rfl
  have hs3 : Jvm.stepInstr hooks (.aload 0) ⟨pc + 3, [.i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 31)], locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; simp [locs, setLocal, hl0]
  have hs4 := step_pref_getfield hooks field desc (pc := pc + 4) (rest := [.i32 (acc * 31)]) (locs := locs) hget hfind
  have hs5 : Jvm.stepInstr hooks (.invokevirtual "java/lang/Object" "hashCode" "()I")
      ⟨pc + 5, [.ext e, .i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 6, [.i32 (hashExt e), .i32 (acc * 31)], locs, jh, ()⟩) := rfl
  have hs6 : Jvm.stepInstr hooks .iadd ⟨pc + 6, [.i32 (hashExt e), .i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 7, [.i32 (acc * 31 + hashExt e)], locs, jh, ()⟩) := rfl
  have hs7 : Jvm.stepInstr hooks (.istore 1) ⟨pc + 7, [.i32 (acc * 31 + hashExt e)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 8, [], setLocal l0 1 (.i32 (acc * 31 + hashExt e)), jh, ()⟩) := by
    change Sum.inl (some (⟨pc + 8, [], setLocal (setLocal l0 1 (.i32 acc)) 1 (.i32 (acc * 31 + hashExt e)), jh, ()⟩ : PState)) = _
    rw [setLocal_same]
  rw [runJvmRes_step_inl (fuel := fuel + 7) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel + 6) hf1 rfl hs1]
  rw [runJvmRes_step_inl (fuel := fuel + 5) hf2 rfl hs2]
  rw [runJvmRes_step_inl (fuel := fuel + 4) hf3 rfl hs3]
  rw [runJvmRes_step_inl (fuel := fuel + 3) hf4 rfl hs4]
  rw [runJvmRes_step_inl (fuel := fuel + 2) hf5 rfl hs5]
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf6 rfl hs6]
  rw [runJvmRes_step_inl (fuel := fuel) hf7 rfl hs7]

private theorem step_hash_sv_fold
    {fmtExt : PrefExt → String} {hashExt : PrefExt → UInt32} {uuidOracle : Nat → String}
    {fuel pc pc' selfAddr : Nat} {field : String} {e : PrefExt} {acc : UInt32}
    {lp : LoadedPrefsModel} {l0 : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hsv : (∃ sv, e = .svRR sv) ∨ (∃ sv, e = .svPeriod sv))
    (hf0 : LoadedComposeLifePreferences_hashCode_prog[pc]? = some (.iload 1))
    (hf1 : LoadedComposeLifePreferences_hashCode_prog[pc + 1]? = some (.iconst 31))
    (hf2 : LoadedComposeLifePreferences_hashCode_prog[pc + 2]? = some .imul)
    (hf3 : LoadedComposeLifePreferences_hashCode_prog[pc + 3]? = some (.aload 0))
    (hf4 : LoadedComposeLifePreferences_hashCode_prog[pc + 4]? =
      some (.getfield clsLoadedPrefs field "Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"))
    (hf5 : LoadedComposeLifePreferences_hashCode_prog[pc + 5]? =
      some (.invokevirtual "com/alexvanyo/composelife/sessionvalue/SessionValue" "hashCode" "()I"))
    (hf6 : LoadedComposeLifePreferences_hashCode_prog[pc + 6]? = some .iadd)
    (hf7 : LoadedComposeLifePreferences_hashCode_prog[pc + 7]? = some (.istore 1))
    (hl0 : l0 0 = .heapRef selfAddr)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)))
    (hfind : ((loadedPrefsFields lp).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext e))
    (hpc : pc + 8 = pc' := by rfl) :
    Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) (fuel + 8)
      LoadedComposeLifePreferences_hashCode_prog ⟨pc, [], setLocal l0 1 (.i32 acc), jh, ()⟩ =
    Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) fuel
      LoadedComposeLifePreferences_hashCode_prog
        ⟨pc', [], setLocal l0 1 (.i32 (acc * 31 + hashExt e)), jh, ()⟩ := by
  subst hpc
  let hooks := mkLoadedPrefsHooks fmtExt hashExt uuidOracle
  let locs := setLocal l0 1 (.i32 acc)
  have hs0 : Jvm.stepInstr hooks (.iload 1) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.i32 acc], locs, jh, ()⟩) := rfl
  have hs1 : Jvm.stepInstr hooks (.iconst 31) ⟨pc + 1, [.i32 acc], locs, jh, ()⟩ =
      .inl (some ⟨pc + 2, [.i32 31, .i32 acc], locs, jh, ()⟩) := rfl
  have hs2 : Jvm.stepInstr hooks .imul ⟨pc + 2, [.i32 31, .i32 acc], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [.i32 (acc * 31)], locs, jh, ()⟩) := rfl
  have hs3 : Jvm.stepInstr hooks (.aload 0) ⟨pc + 3, [.i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 31)], locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; simp [locs, setLocal, hl0]
  have hs4 := step_pref_getfield hooks field "Lcom/alexvanyo/composelife/sessionvalue/SessionValue;"
    (pc := pc + 4) (rest := [.i32 (acc * 31)]) (locs := locs) hget hfind
  have hs5 : Jvm.stepInstr hooks
      (.invokevirtual "com/alexvanyo/composelife/sessionvalue/SessionValue" "hashCode" "()I")
      ⟨pc + 5, [.ext e, .i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 6, [.i32 (hashExt e), .i32 (acc * 31)], locs, jh, ()⟩) := by
    rcases hsv with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have hs6 : Jvm.stepInstr hooks .iadd ⟨pc + 6, [.i32 (hashExt e), .i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 7, [.i32 (acc * 31 + hashExt e)], locs, jh, ()⟩) := rfl
  have hs7 : Jvm.stepInstr hooks (.istore 1) ⟨pc + 7, [.i32 (acc * 31 + hashExt e)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 8, [], setLocal l0 1 (.i32 (acc * 31 + hashExt e)), jh, ()⟩) := by
    change Sum.inl (some (⟨pc + 8, [], setLocal (setLocal l0 1 (.i32 acc)) 1 (.i32 (acc * 31 + hashExt e)), jh, ()⟩ : PState)) = _
    rw [setLocal_same]
  rw [runJvmRes_step_inl (fuel := fuel + 7) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel + 6) hf1 rfl hs1]
  rw [runJvmRes_step_inl (fuel := fuel + 5) hf2 rfl hs2]
  rw [runJvmRes_step_inl (fuel := fuel + 4) hf3 rfl hs3]
  rw [runJvmRes_step_inl (fuel := fuel + 3) hf4 rfl hs4]
  rw [runJvmRes_step_inl (fuel := fuel + 2) hf5 rfl hs5]
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf6 rfl hs6]
  rw [runJvmRes_step_inl (fuel := fuel) hf7 rfl hs7]

private theorem step_hash_bool_fold
    {fmtExt : PrefExt → String} {hashExt : PrefExt → UInt32} {uuidOracle : Nat → String}
    {fuel pc pc' selfAddr : Nat} {field : String} {b : Bool} {acc : UInt32}
    {lp : LoadedPrefsModel} {l0 : Nat → PVal} {jh : Jvm.JvmHeap PrefExt}
    (hf0 : LoadedComposeLifePreferences_hashCode_prog[pc]? = some (.iload 1))
    (hf1 : LoadedComposeLifePreferences_hashCode_prog[pc + 1]? = some (.iconst 31))
    (hf2 : LoadedComposeLifePreferences_hashCode_prog[pc + 2]? = some .imul)
    (hf3 : LoadedComposeLifePreferences_hashCode_prog[pc + 3]? = some (.aload 0))
    (hf4 : LoadedComposeLifePreferences_hashCode_prog[pc + 4]? = some (.getfield clsLoadedPrefs field "Z"))
    (hf5 : LoadedComposeLifePreferences_hashCode_prog[pc + 5]? = some (.invokestatic "java/lang/Boolean" "hashCode" "(Z)I"))
    (hf6 : LoadedComposeLifePreferences_hashCode_prog[pc + 6]? = some .iadd)
    (hf7 : LoadedComposeLifePreferences_hashCode_prog[pc + 7]? = some (.istore 1))
    (hl0 : l0 0 = .heapRef selfAddr)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp)))
    (hfind : ((loadedPrefsFields lp).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (boolToI32 b)))
    (hpc : pc + 8 = pc' := by rfl) :
    Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) (fuel + 8)
      LoadedComposeLifePreferences_hashCode_prog ⟨pc, [], setLocal l0 1 (.i32 acc), jh, ()⟩ =
    Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) fuel
      LoadedComposeLifePreferences_hashCode_prog
        ⟨pc', [], setLocal l0 1 (.i32 (acc * 31 + boolHashCode b)), jh, ()⟩ := by
  subst hpc
  let hooks := mkLoadedPrefsHooks fmtExt hashExt uuidOracle
  let locs := setLocal l0 1 (.i32 acc)
  have hs0 : Jvm.stepInstr hooks (.iload 1) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.i32 acc], locs, jh, ()⟩) := rfl
  have hs1 : Jvm.stepInstr hooks (.iconst 31) ⟨pc + 1, [.i32 acc], locs, jh, ()⟩ =
      .inl (some ⟨pc + 2, [.i32 31, .i32 acc], locs, jh, ()⟩) := rfl
  have hs2 : Jvm.stepInstr hooks .imul ⟨pc + 2, [.i32 31, .i32 acc], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [.i32 (acc * 31)], locs, jh, ()⟩) := rfl
  have hs3 : Jvm.stepInstr hooks (.aload 0) ⟨pc + 3, [.i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 31)], locs, jh, ()⟩) := by
    unfold Jvm.stepInstr; simp [locs, setLocal, hl0]
  have hs4 := step_pref_getfield hooks field "Z" (pc := pc + 4) (rest := [.i32 (acc * 31)]) (locs := locs) hget hfind
  have hs5 : Jvm.stepInstr hooks (.invokestatic "java/lang/Boolean" "hashCode" "(Z)I")
      ⟨pc + 5, [.i32 (boolToI32 b), .i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 6, [.i32 (boolHashCode b), .i32 (acc * 31)], locs, jh, ()⟩) := by
    cases b <;> rfl
  have hs6 : Jvm.stepInstr hooks .iadd ⟨pc + 6, [.i32 (boolHashCode b), .i32 (acc * 31)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 7, [.i32 (acc * 31 + boolHashCode b)], locs, jh, ()⟩) := rfl
  have hs7 : Jvm.stepInstr hooks (.istore 1) ⟨pc + 7, [.i32 (acc * 31 + boolHashCode b)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 8, [], setLocal l0 1 (.i32 (acc * 31 + boolHashCode b)), jh, ()⟩) := by
    change Sum.inl (some (⟨pc + 8, [], setLocal (setLocal l0 1 (.i32 acc)) 1 (.i32 (acc * 31 + boolHashCode b)), jh, ()⟩ : PState)) = _
    rw [setLocal_same]
  rw [runJvmRes_step_inl (fuel := fuel + 7) hf0 rfl hs0]
  rw [runJvmRes_step_inl (fuel := fuel + 6) hf1 rfl hs1]
  rw [runJvmRes_step_inl (fuel := fuel + 5) hf2 rfl hs2]
  rw [runJvmRes_step_inl (fuel := fuel + 4) hf3 rfl hs3]
  rw [runJvmRes_step_inl (fuel := fuel + 3) hf4 rfl hs4]
  rw [runJvmRes_step_inl (fuel := fuel + 2) hf5 rfl hs5]
  rw [runJvmRes_step_inl (fuel := fuel + 1) hf6 rfl hs6]
  rw [runJvmRes_step_inl (fuel := fuel) hf7 rfl hs7]

theorem loadedComposeLifePreferences_hashCode_equiv
    (fmtExt : PrefExt → String) (hashExt : PrefExt → UInt32) (uuidOracle : Nat → String)
    (selfAddr : Nat) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp))) :
    ∃ endSt,
      Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) 150
        LoadedComposeLifePreferences_hashCode_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) =
      some (.i32 (loadedPrefsHashCode hashExt lp), endSt) := by
  let hooks := mkLoadedPrefsHooks fmtExt hashExt uuidOracle
  let l0 : Nat → PVal := setLocal (fun _ => (.i32 0 : PVal)) 0 (.heapRef selfAddr)
  have hl0 : l0 0 = .heapRef selfAddr := rfl
  have hs0 : Jvm.stepInstr hooks (.aload 0) ⟨0, [], l0, jh, ()⟩ =
      .inl (some ⟨1, [.heapRef selfAddr], l0, jh, ()⟩) := rfl
  have hs1 := step_pref_getfield hooks "quickAccessSettings" "Ljava/util/Set;"
    (pc := 1) (rest := []) (locs := l0) hget (v := .ext (.qaModelSet lp.quickAccessSettings)) rfl
  have hs2 : Jvm.stepInstr hooks (.invokevirtual "java/lang/Object" "hashCode" "()I")
      ⟨2, [.ext (.qaModelSet lp.quickAccessSettings)], l0, jh, ()⟩ =
      .inl (some ⟨3, [.i32 (hashExt (.qaModelSet lp.quickAccessSettings))], l0, jh, ()⟩) := rfl
  have hs3 : Jvm.stepInstr hooks (.istore 1)
      ⟨3, [.i32 (hashExt (.qaModelSet lp.quickAccessSettings))], l0, jh, ()⟩ =
      .inl (some ⟨4, [], setLocal l0 1 (.i32 (hashExt (.qaModelSet lp.quickAccessSettings))), jh, ()⟩) := rfl
  refine ⟨⟨133, [.i32 (loadedPrefsHashCode hashExt lp)], setLocal l0 1 (.i32 (loadedPrefsHashCode hashExt lp)), jh, ()⟩, ?_⟩
  change Jvm.runJvmRes hooks 150 LoadedComposeLifePreferences_hashCode_prog ⟨0, [], l0, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 149) (instr := .aload 0) rfl rfl hs0]
  rw [runJvmRes_step_inl (fuel := 148) (instr := .getfield clsLoadedPrefs "quickAccessSettings" "Ljava/util/Set;") rfl rfl hs1]
  rw [runJvmRes_step_inl (fuel := 147) (instr := .invokevirtual "java/lang/Object" "hashCode" "()I") rfl rfl hs2]
  rw [runJvmRes_step_inl (fuel := 146) (instr := .istore 1) rfl rfl hs3]
  rw [step_hash_obj_fold (fuel := 138) (pc' := 12) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_obj_fold (fuel := 130) (pc' := 20) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_sv_fold (fuel := 122) (pc' := 28) (l0 := l0) (.inl ⟨_, rfl⟩) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_obj_fold (fuel := 114) (pc' := 36) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_bool_fold (fuel := 106) (pc' := 44) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_bool_fold (fuel := 98) (pc' := 52) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_bool_fold (fuel := 90) (pc' := 60) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_obj_fold (fuel := 82) (pc' := 68) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_obj_fold (fuel := 74) (pc' := 76) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_obj_fold (fuel := 66) (pc' := 84) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_bool_fold (fuel := 58) (pc' := 92) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_bool_fold (fuel := 50) (pc' := 100) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_bool_fold (fuel := 42) (pc' := 108) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_sv_fold (fuel := 34) (pc' := 116) (l0 := l0) (.inr ⟨_, rfl⟩) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_bool_fold (fuel := 26) (pc' := 124) (l0 := l0) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  rw [step_hash_sv_fold (fuel := 18) (pc' := 132) (l0 := l0) (.inr ⟨_, rfl⟩) rfl rfl rfl rfl rfl rfl rfl rfl hl0 hget rfl]
  change Jvm.runJvmRes hooks 18 LoadedComposeLifePreferences_hashCode_prog
      ⟨132, [], setLocal l0 1 (.i32 (loadedPrefsHashCode hashExt lp)), jh, ()⟩ = _
  rw [step_prog_iload (fuel := 17) (pc' := 133) (locs := setLocal l0 1 (.i32 (loadedPrefsHashCode hashExt lp)))
    (v := .i32 (loadedPrefsHashCode hashExt lp)) rfl rfl]
  exact runJvmRes_step_inr (fuel := 16) (instr := .ireturn) rfl rfl rfl

/-! ### `LoadedComposeLifePreferences.equals` (1 method) -/

private theorem step_equals_ref_field
    {fuel pc pc' selfAddr otherAddr : Nat} {field desc : String} {e1 e2 : PrefExt}
    {lp1 lp2 : LoadedPrefsModel} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {restEq : Bool}
    (hf0 : LoadedComposeLifePreferences_equals_prog[pc]? = some (.aload 0))
    (hf1 : LoadedComposeLifePreferences_equals_prog[pc + 1]? = some (.getfield clsLoadedPrefs field desc))
    (hf2 : LoadedComposeLifePreferences_equals_prog[pc + 2]? = some (.aload 2))
    (hf3 : LoadedComposeLifePreferences_equals_prog[pc + 3]? = some (.getfield clsLoadedPrefs field desc))
    (hf4 : LoadedComposeLifePreferences_equals_prog[pc + 4]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hf5 : LoadedComposeLifePreferences_equals_prog[pc + 5]? = some (.ifne pc'))
    (hf6 : LoadedComposeLifePreferences_equals_prog[pc + 6]? = some (.iconst 0))
    (hf7 : LoadedComposeLifePreferences_equals_prog[pc + 7]? = some .ireturn)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl2 : locs 2 = .heapRef otherAddr)
    (hget1 : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp1)))
    (hget2 : jh.get? otherAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp2)))
    (hfind1 : ((loadedPrefsFields lp1).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext e1))
    (hfind2 : ((loadedPrefsFields lp2).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext e2))
    (hm1 : loadedPrefsBeqExt e1 e1 = true)
    (hm2 : loadedPrefsBeqExt e2 e2 = true)
    (hpc : pc + 8 = pc' := by rfl)
    (hcont : loadedPrefsBeqExt e1 e2 = true →
      ∃ endSt,
        Jvm.runJvmRes loadedPrefsHooks (fuel + 2) LoadedComposeLifePreferences_equals_prog
          ⟨pc', [], locs, jh, ()⟩ =
        some (.i32 (if restEq then 1 else 0), endSt)) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks (fuel + 8) LoadedComposeLifePreferences_equals_prog
        ⟨pc, [], locs, jh, ()⟩ =
      some (.i32 (if (loadedPrefsBeqExt e1 e2 && restEq) then 1 else 0), endSt) := by
  subst hpc
  have hs0 : Jvm.stepInstr loadedPrefsHooks (.aload 0) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.heapRef selfAddr], locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl0]
  have hs1 := step_pref_getfield loadedPrefsHooks field desc (pc := pc + 1) (rest := []) (locs := locs) hget1 hfind1
  have hs2 : Jvm.stepInstr loadedPrefsHooks (.aload 2) ⟨pc + 2, [.ext e1], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [.heapRef otherAddr, .ext e1], locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl2]
  have hs3 := step_pref_getfield loadedPrefsHooks field desc (pc := pc + 3) (rest := [.ext e1]) (locs := locs) hget2 hfind2
  have hs4 := Jvm.stepInstr_areEqual loadedPrefsHooks (pc := pc + 4) (a := .ext e1) (b := .ext e2)
    (stkRest := []) (locs := locs) (jh := jh) (hp := ()) hm1 hm2
  have hprefix :
      Jvm.runJvmRes loadedPrefsHooks (fuel + 8) LoadedComposeLifePreferences_equals_prog ⟨pc, [], locs, jh, ()⟩ =
      Jvm.runJvmRes loadedPrefsHooks (fuel + 3) LoadedComposeLifePreferences_equals_prog
        ⟨pc + 5, [.bool (loadedPrefsBeqExt e1 e2)], locs, jh, ()⟩ := by
    rw [runJvmRes_step_inl (fuel := fuel + 7) hf0 rfl hs0]
    rw [runJvmRes_step_inl (fuel := fuel + 6) hf1 rfl hs1]
    rw [runJvmRes_step_inl (fuel := fuel + 5) hf2 rfl hs2]
    rw [runJvmRes_step_inl (fuel := fuel + 4) hf3 rfl hs3]
    rw [runJvmRes_step_inl (fuel := fuel + 3) hf4 rfl hs4]
    rfl
  cases heq : loadedPrefsBeqExt e1 e2
  · refine ⟨⟨pc + 7, [.i32 0], locs, jh, ()⟩, ?_⟩
    rw [hprefix, heq]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [Jvm.runJvmRes, hf5]
    dsimp only
    rw [loadedPrefsHooks_isZero?]
    dsimp only [Option.map, Jvm.JvmVal.asI32?]
    rw [runJvmRes_step_inl (fuel := fuel + 1) hf6 rfl rfl]
    exact runJvmRes_step_inr (fuel := fuel) hf7 rfl rfl
  · obtain ⟨endSt, hEnd⟩ := hcont heq
    refine ⟨endSt, ?_⟩
    rw [hprefix, heq]
    simp only [Bool.true_and]
    rw [Jvm.runJvmRes, hf5]
    dsimp only
    rw [loadedPrefsHooks_isZero?]
    dsimp only [Option.map, Jvm.JvmVal.asI32?]
    exact hEnd

private theorem step_equals_bool_field
    {fuel pc pc' selfAddr otherAddr : Nat} {field : String} {b1 b2 : Bool}
    {lp1 lp2 : LoadedPrefsModel} {locs : Nat → PVal} {jh : Jvm.JvmHeap PrefExt} {restEq : Bool}
    (hf0 : LoadedComposeLifePreferences_equals_prog[pc]? = some (.aload 0))
    (hf1 : LoadedComposeLifePreferences_equals_prog[pc + 1]? = some (.getfield clsLoadedPrefs field "Z"))
    (hf2 : LoadedComposeLifePreferences_equals_prog[pc + 2]? = some (.aload 2))
    (hf3 : LoadedComposeLifePreferences_equals_prog[pc + 3]? = some (.getfield clsLoadedPrefs field "Z"))
    (hf4 : LoadedComposeLifePreferences_equals_prog[pc + 4]? = some (.if_icmpeq pc'))
    (hf5 : LoadedComposeLifePreferences_equals_prog[pc + 5]? = some (.iconst 0))
    (hf6 : LoadedComposeLifePreferences_equals_prog[pc + 6]? = some .ireturn)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl2 : locs 2 = .heapRef otherAddr)
    (hget1 : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp1)))
    (hget2 : jh.get? otherAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp2)))
    (hfind1 : ((loadedPrefsFields lp1).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (boolToI32 b1)))
    (hfind2 : ((loadedPrefsFields lp2).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (boolToI32 b2)))
    (hpc : pc + 7 = pc' := by rfl)
    (hcont : (b1 == b2) = true →
      ∃ endSt,
        Jvm.runJvmRes loadedPrefsHooks (fuel + 2) LoadedComposeLifePreferences_equals_prog
          ⟨pc', [], locs, jh, ()⟩ =
        some (.i32 (if restEq then 1 else 0), endSt)) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks (fuel + 7) LoadedComposeLifePreferences_equals_prog
        ⟨pc, [], locs, jh, ()⟩ =
      some (.i32 (if ((b1 == b2) && restEq) then 1 else 0), endSt) := by
  subst hpc
  have hs0 : Jvm.stepInstr loadedPrefsHooks (.aload 0) ⟨pc, [], locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.heapRef selfAddr], locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl0]
  have hs1 := step_pref_getfield loadedPrefsHooks field "Z" (pc := pc + 1) (rest := []) (locs := locs) hget1 hfind1
  have hs2 : Jvm.stepInstr loadedPrefsHooks (.aload 2) ⟨pc + 2, [.i32 (boolToI32 b1)], locs, jh, ()⟩ =
      .inl (some ⟨pc + 3, [.heapRef otherAddr, .i32 (boolToI32 b1)], locs, jh, ()⟩) := by unfold Jvm.stepInstr; simp [hl2]
  have hs3 := step_pref_getfield loadedPrefsHooks field "Z" (pc := pc + 3) (rest := [.i32 (boolToI32 b1)]) (locs := locs) hget2 hfind2
  have hprefix :
      Jvm.runJvmRes loadedPrefsHooks (fuel + 7) LoadedComposeLifePreferences_equals_prog ⟨pc, [], locs, jh, ()⟩ =
      Jvm.runJvmRes loadedPrefsHooks (fuel + 3) LoadedComposeLifePreferences_equals_prog
        ⟨pc + 4, [.i32 (boolToI32 b2), .i32 (boolToI32 b1)], locs, jh, ()⟩ := by
    rw [runJvmRes_step_inl (fuel := fuel + 6) hf0 rfl hs0]
    rw [runJvmRes_step_inl (fuel := fuel + 5) hf1 rfl hs1]
    rw [runJvmRes_step_inl (fuel := fuel + 4) hf2 rfl hs2]
    rw [runJvmRes_step_inl (fuel := fuel + 3) hf3 rfl hs3]
  cases heq : (b1 == b2)
  · refine ⟨⟨pc + 6, [.i32 0], locs, jh, ()⟩, ?_⟩
    rw [hprefix]
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [Jvm.runJvmRes, hf4]
    dsimp only [Jvm.JvmVal.asI32?]
    rw [boolToI32_beq, heq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runJvmRes_step_inl (fuel := fuel + 1) hf5 rfl rfl]
    exact runJvmRes_step_inr (fuel := fuel) hf6 rfl rfl
  · obtain ⟨endSt, hEnd⟩ := hcont heq
    refine ⟨endSt, ?_⟩
    rw [hprefix]
    simp only [Bool.true_and]
    rw [Jvm.runJvmRes, hf4]
    dsimp only [Jvm.JvmVal.asI32?]
    rw [boolToI32_beq, heq]
    simp only [↓reduceIte]
    exact hEnd

theorem loadedComposeLifePreferences_equals_sameRef_equiv
    (selfAddr : Nat) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10 LoadedComposeLifePreferences_equals_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh) =
      some (.i32 1, endSt) := by
  let locs := (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh).locals
  have hl0 : locs 0 = .heapRef selfAddr := rfl
  have hl1 : locs 1 = .heapRef selfAddr := rfl
  have href : Jvm.JvmVal.refEq? loadedPrefsHooks.beqRefExt (.heapRef selfAddr) (.heapRef selfAddr)
      loadedPrefsHooks.extDisjointFromHeap = some true := by
    simp [Jvm.JvmVal.refEq?]
  refine ⟨⟨4, [.i32 1], locs, jh, ()⟩, ?_⟩
  change Jvm.runJvmRes loadedPrefsHooks 10 LoadedComposeLifePreferences_equals_prog ⟨0, [], locs, jh, ()⟩ = _
  rw [step_prog_aload (fuel := 9) (pc' := 1) (locs := locs) rfl hl0]
  rw [step_prog_aload (fuel := 8) (pc' := 2) (locs := locs) rfl hl1]
  rw [runJvmRes_step_if_acmpne_true (fuel := 7) (target := 5) rfl href]
  rw [runJvmRes_step_inl (fuel := 6) (instr := .iconst 1) rfl rfl rfl]
  exact runJvmRes_step_inr (fuel := 5) (instr := .ireturn) rfl rfl rfl

theorem loadedComposeLifePreferences_equals_null_equiv
    (selfAddr : Nat) (jh : Jvm.JvmHeap PrefExt) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 20 LoadedComposeLifePreferences_equals_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .null)] jh) =
      some (.i32 0, endSt) := by
  let locs := (initPrefJvmState [(0, .heapRef selfAddr), (1, .null)] jh).locals
  have hl0 : locs 0 = .heapRef selfAddr := rfl
  have hl1 : locs 1 = .null := rfl
  have href : Jvm.JvmVal.refEq? loadedPrefsHooks.beqRefExt (.heapRef selfAddr) .null
      loadedPrefsHooks.extDisjointFromHeap = some false := by
    simp [Jvm.JvmVal.refEq?, Jvm.JvmVal.isRef]
  have hinst : Jvm.stepInstr loadedPrefsHooks (.instanceof clsLoadedPrefs)
      ⟨6, [.null], locs, jh, ()⟩ =
      .inl (some ⟨7, [.i32 0], locs, jh, ()⟩) := rfl
  refine ⟨⟨9, [.i32 0], locs, jh, ()⟩, ?_⟩
  change Jvm.runJvmRes loadedPrefsHooks 20 LoadedComposeLifePreferences_equals_prog ⟨0, [], locs, jh, ()⟩ = _
  rw [step_prog_aload (fuel := 19) (pc' := 1) (locs := locs) rfl hl0]
  rw [step_prog_aload (fuel := 18) (pc' := 2) (locs := locs) rfl hl1]
  rw [runJvmRes_step_if_acmpne_false (fuel := 17) (target := 5) rfl href]
  rw [step_prog_aload (fuel := 16) (pc' := 6) (locs := locs) rfl hl1]
  rw [runJvmRes_step_inl (fuel := 15) (instr := .instanceof clsLoadedPrefs) rfl rfl hinst]
  rw [Jvm.runJvmRes]
  change (match some (Jvm.JvmInstr.ifne 10) with
    | some (Jvm.JvmInstr.ifne target) =>
      match loadedPrefsHooks.isZero? (.i32 0) with
      | some true => Jvm.runJvmRes loadedPrefsHooks 14 LoadedComposeLifePreferences_equals_prog ⟨8, [], locs, jh, ()⟩
      | some false => Jvm.runJvmRes loadedPrefsHooks 14 LoadedComposeLifePreferences_equals_prog ⟨target, [], locs, jh, ()⟩
      | none => none
    | _ => none) = _
  rw [loadedPrefsHooks_isZero?]
  dsimp only [Option.map, Jvm.JvmVal.asI32?]
  rw [runJvmRes_step_inl (fuel := 13) (instr := .iconst 0) rfl rfl rfl]
  exact runJvmRes_step_inr (fuel := 12) (instr := .ireturn) rfl rfl rfl

theorem loadedComposeLifePreferences_equals_equiv
    (selfAddr otherAddr : Nat) (lp1 lp2 : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hne : selfAddr ≠ otherAddr)
    (hget1 : jh.get? selfAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp1)))
    (hget2 : jh.get? otherAddr = some (.instance clsLoadedPrefs (loadedPrefsFields lp2))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 160 LoadedComposeLifePreferences_equals_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] jh) =
      some (.i32 (if loadedPrefsJavaEq lp1 lp2 then 1 else 0), endSt) := by
  let l0 := (initPrefJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] jh).locals
  let l2 := setLocal l0 2 (.heapRef otherAddr)
  have hl0 : l0 0 = .heapRef selfAddr := rfl
  have hl1 : l0 1 = .heapRef otherAddr := rfl
  have href : Jvm.JvmVal.refEq? loadedPrefsHooks.beqRefExt (.heapRef selfAddr) (.heapRef otherAddr)
      loadedPrefsHooks.extDisjointFromHeap = some false := by
    simp [Jvm.JvmVal.refEq?, hne]
  have hinst := step_pref_instanceof_self loadedPrefsHooks (pc := 6) (rest := []) (locs := l0) hget2
  have hcast := step_pref_checkcast_self loadedPrefsHooks (pc := 11) (rest := []) (locs := l0) hget2
  -- Advance past reference identity + instanceof + checkcast + astore 2 (pc 0 -> pc 13)
  have hprefix :
      Jvm.runJvmRes loadedPrefsHooks 160 LoadedComposeLifePreferences_equals_prog ⟨0, [], l0, jh, ()⟩ =
      Jvm.runJvmRes loadedPrefsHooks 151 LoadedComposeLifePreferences_equals_prog ⟨13, [], l2, jh, ()⟩ := by
    rw [step_prog_aload (fuel := 159) (pc' := 1) (locs := l0) rfl hl0]
    rw [step_prog_aload (fuel := 158) (pc' := 2) (locs := l0) rfl hl1]
    rw [runJvmRes_step_if_acmpne_false (fuel := 157) (target := 5) rfl href]
    rw [step_prog_aload (fuel := 156) (pc' := 6) (locs := l0) rfl hl1]
    rw [runJvmRes_step_inl (fuel := 155) (instr := .instanceof clsLoadedPrefs) rfl rfl hinst]
    rw [Jvm.runJvmRes]
    change (match some (Jvm.JvmInstr.ifne 10) with
      | some (Jvm.JvmInstr.ifne target) =>
        match loadedPrefsHooks.isZero? (.i32 1) with
        | some true => Jvm.runJvmRes loadedPrefsHooks 154 LoadedComposeLifePreferences_equals_prog ⟨8, [], l0, jh, ()⟩
        | some false => Jvm.runJvmRes loadedPrefsHooks 154 LoadedComposeLifePreferences_equals_prog ⟨target, [], l0, jh, ()⟩
        | none => none
      | _ => none) = _
    rw [loadedPrefsHooks_isZero?]
    dsimp only [Option.map, Jvm.JvmVal.asI32?]
    change Jvm.runJvmRes loadedPrefsHooks 154 LoadedComposeLifePreferences_equals_prog ⟨10, [], l0, jh, ()⟩ = _
    rw [step_prog_aload (fuel := 153) (pc' := 11) (locs := l0) rfl hl1]
    rw [runJvmRes_step_inl (fuel := 152) (instr := .checkcast clsLoadedPrefs) rfl rfl hcast]
    rw [runJvmRes_step_inl (fuel := 151) (instr := .astore 2) rfl rfl rfl]
  -- Reassociate `loadedPrefsJavaEq` to right-associated `&&` chain for linear 17-step proof
  have heqAssoc : loadedPrefsJavaEq lp1 lp2 =
      (loadedPrefsBeqExt (.qaModelSet lp1.quickAccessSettings) (.qaModelSet lp2.quickAccessSettings) &&
      (loadedPrefsBeqExt (.alg lp1.algorithmChoice) (.alg lp2.algorithmChoice) &&
      (loadedPrefsBeqExt (.shapeType lp1.currentShapeType) (.shapeType lp2.currentShapeType) &&
      (loadedPrefsBeqExt (.svRR lp1.roundRectangleSessionValue) (.svRR lp2.roundRectangleSessionValue) &&
      (loadedPrefsBeqExt (.dark lp1.darkThemeConfig) (.dark lp2.darkThemeConfig) &&
      ((lp1.disableAGSL == lp2.disableAGSL) &&
      ((lp1.disableOpenGL == lp2.disableOpenGL) &&
      ((lp1.doNotKeepProcess == lp2.doNotKeepProcess) &&
      (loadedPrefsBeqExt (.tool lp1.touchToolConfig) (.tool lp2.touchToolConfig) &&
      (loadedPrefsBeqExt (.tool lp1.stylusToolConfig) (.tool lp2.stylusToolConfig) &&
      (loadedPrefsBeqExt (.tool lp1.mouseToolConfig) (.tool lp2.mouseToolConfig) &&
      ((lp1.completedClipboardWatchingOnboarding == lp2.completedClipboardWatchingOnboarding) &&
      ((lp1.enableClipboardWatching == lp2.enableClipboardWatching) &&
      ((lp1.synchronizePatternCollectionsOnMeteredNetwork == lp2.synchronizePatternCollectionsOnMeteredNetwork) &&
      (loadedPrefsBeqExt (.svPeriod lp1.syncPeriodSessionValue) (.svPeriod lp2.syncPeriodSessionValue) &&
      ((lp1.enableWindowShapeClipping == lp2.enableWindowShapeClipping) &&
      (loadedPrefsBeqExt (.svPeriod lp1.pruningPeriodSessionValue) (.svPeriod lp2.pruningPeriodSessionValue) &&
        true))))))))))))))))) := by
    simp only [loadedPrefsJavaEq, loadedPrefsBeqExt, prefBeqExt, Bool.and_assoc, Bool.and_true]
  change ∃ endSt, Jvm.runJvmRes loadedPrefsHooks 160 LoadedComposeLifePreferences_equals_prog ⟨0, [], l0, jh, ()⟩ = _
  rw [heqAssoc]
  suffices htail : ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 151 LoadedComposeLifePreferences_equals_prog ⟨13, [], l2, jh, ()⟩ =
      some (.i32 (if
        (loadedPrefsBeqExt (.qaModelSet lp1.quickAccessSettings) (.qaModelSet lp2.quickAccessSettings) &&
        (loadedPrefsBeqExt (.alg lp1.algorithmChoice) (.alg lp2.algorithmChoice) &&
        (loadedPrefsBeqExt (.shapeType lp1.currentShapeType) (.shapeType lp2.currentShapeType) &&
        (loadedPrefsBeqExt (.svRR lp1.roundRectangleSessionValue) (.svRR lp2.roundRectangleSessionValue) &&
        (loadedPrefsBeqExt (.dark lp1.darkThemeConfig) (.dark lp2.darkThemeConfig) &&
        ((lp1.disableAGSL == lp2.disableAGSL) &&
        ((lp1.disableOpenGL == lp2.disableOpenGL) &&
        ((lp1.doNotKeepProcess == lp2.doNotKeepProcess) &&
        (loadedPrefsBeqExt (.tool lp1.touchToolConfig) (.tool lp2.touchToolConfig) &&
        (loadedPrefsBeqExt (.tool lp1.stylusToolConfig) (.tool lp2.stylusToolConfig) &&
        (loadedPrefsBeqExt (.tool lp1.mouseToolConfig) (.tool lp2.mouseToolConfig) &&
        ((lp1.completedClipboardWatchingOnboarding == lp2.completedClipboardWatchingOnboarding) &&
        ((lp1.enableClipboardWatching == lp2.enableClipboardWatching) &&
        ((lp1.synchronizePatternCollectionsOnMeteredNetwork == lp2.synchronizePatternCollectionsOnMeteredNetwork) &&
        (loadedPrefsBeqExt (.svPeriod lp1.syncPeriodSessionValue) (.svPeriod lp2.syncPeriodSessionValue) &&
        ((lp1.enableWindowShapeClipping == lp2.enableWindowShapeClipping) &&
        (loadedPrefsBeqExt (.svPeriod lp1.pruningPeriodSessionValue) (.svPeriod lp2.pruningPeriodSessionValue) &&
          true)))))))))))))))))
      then 1 else 0), endSt) by
    simpa only [hprefix] using htail
  refine step_equals_ref_field (fuel := 143) (pc' := 21) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (qaModelSetEq_refl _) (qaModelSetEq_refl _) rfl ?_; intro _
  refine step_equals_ref_field (fuel := 137) (pc' := 29) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_ref_field (fuel := 131) (pc' := 37) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_ref_field (fuel := 125) (pc' := 45) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_ref_field (fuel := 119) (pc' := 53) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_bool_field (fuel := 114) (pc' := 60) rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl rfl ?_; intro _
  refine step_equals_bool_field (fuel := 109) (pc' := 67) rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl rfl ?_; intro _
  refine step_equals_bool_field (fuel := 104) (pc' := 74) rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl rfl ?_; intro _
  refine step_equals_ref_field (fuel := 98) (pc' := 82) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_ref_field (fuel := 92) (pc' := 90) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_ref_field (fuel := 86) (pc' := 98) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_bool_field (fuel := 81) (pc' := 105) rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl rfl ?_; intro _
  refine step_equals_bool_field (fuel := 76) (pc' := 112) rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl rfl ?_; intro _
  refine step_equals_bool_field (fuel := 71) (pc' := 119) rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl rfl ?_; intro _
  refine step_equals_ref_field (fuel := 65) (pc' := 127) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine step_equals_bool_field (fuel := 60) (pc' := 134) rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl rfl ?_; intro _
  refine step_equals_ref_field (fuel := 54) (pc' := 142) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hget1 hget2 rfl rfl
    (by simp [loadedPrefsBeqExt, prefBeqExt]) (by simp [loadedPrefsBeqExt, prefBeqExt]) rfl ?_; intro _
  refine ⟨⟨143, [.i32 1], l2, jh, ()⟩, ?_⟩
  rw [runJvmRes_step_inl (fuel := 55) (instr := .iconst 1) rfl rfl rfl]
  exact runJvmRes_step_inr (fuel := 54) (instr := .ireturn) rfl rfl rfl

/-! ### `LoadedComposeLifePreferences` Synthetic Companion Static Accessors (7 methods) -/

private theorem step_static_accessor
    {prog : List JvmInstr} {field desc : String} {v : PVal} {jh : Jvm.JvmHeap PrefExt}
    (hprog : prog = [.getstatic clsLoadedPrefs field desc, .areturn])
    (hstat : jh.getStatic? clsLoadedPrefs field = some v) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 prog (initPrefJvmState [] jh) = some (v, endSt) ∧
      endSt.jvmHeap = jh := by
  subst hprog
  let locs := (initPrefJvmState [] jh).locals
  have hs0 := step_pref_getstatic prefBaseHooks (pc := 0) (desc := desc) (rest := []) (locs := locs) hstat
  refine ⟨⟨1, [v], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes prefBaseHooks 10 _ ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9) (instr := .getstatic clsLoadedPrefs field desc) rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_access_getDefaultRoundRectangleSessionId_equiv
    (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs "defaultRoundRectangleSessionId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultRoundRectangleSessionId_cp_prog
        (initPrefJvmState [] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh :=
  step_static_accessor rfl hstat

theorem loadedComposeLifePreferences_access_getDefaultRoundRectangleValueId_equiv
    (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs "defaultRoundRectangleValueId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultRoundRectangleValueId_cp_prog
        (initPrefJvmState [] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh :=
  step_static_accessor rfl hstat

theorem loadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodSessionId_equiv
    (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultPatternCollectionsSynchronizationPeriodSessionId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodSessionId_cp_prog
        (initPrefJvmState [] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh :=
  step_static_accessor rfl hstat

theorem loadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodValueId_equiv
    (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultPatternCollectionsSynchronizationPeriodValueId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodValueId_cp_prog
        (initPrefJvmState [] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh :=
  step_static_accessor rfl hstat

theorem loadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodSessionId_equiv
    (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultCellStatePruningPeriodSessionId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodSessionId_cp_prog
        (initPrefJvmState [] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh :=
  step_static_accessor rfl hstat

theorem loadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodValueId_equiv
    (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultCellStatePruningPeriodValueId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodValueId_cp_prog
        (initPrefJvmState [] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh :=
  step_static_accessor rfl hstat

theorem loadedComposeLifePreferences_access_getDefaults_equiv
    (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs "Defaults" = some (.ext (.loadedPrefs lp))) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaults_cp_prog
        (initPrefJvmState [] jh) = some (.ext (.loadedPrefs lp), endSt) ∧
      endSt.jvmHeap = jh :=
  step_static_accessor rfl hstat

/-! ### `LoadedComposeLifePreferences.<clinit>` (1 method) -/

private theorem step_clinit_loadedPrefs_init
    (fmtExt : PrefExt → String) (hashExt : PrefExt → UInt32) (uuidOracle : Nat → String)
    (pc addr : Nat) (locs : Nat → PVal) (jh : Jvm.JvmHeap PrefExt)
    (u1 u2 u3 u4 u5 u6 : String)
    (hget : jh.get? addr = some (.instance clsLoadedPrefs [])) :
    let hooks := mkLoadedPrefsHooks fmtExt hashExt uuidOracle
    let lp := defaultLoadedPrefs u1 u2 u3 u4 u5 u6
    let stk : List PVal :=
      [.ext (.svPeriod lp.pruningPeriodSessionValue),
       .i32 0,
       .ext (.svPeriod lp.syncPeriodSessionValue),
       .i32 0, .i32 0, .i32 0,
       .ext (.tool .draw), .ext (.tool .draw), .ext (.tool .pan),
       .i32 0, .i32 0, .i32 0,
       .ext (.dark .followSystem),
       .ext (.svRR lp.roundRectangleSessionValue),
       .ext (.shapeType .roundRectangle),
       .ext (.alg .hashLife),
       .ext (.qaModelSet []),
       .heapRef addr,
       .heapRef addr]
    Jvm.stepInstr hooks (.invokespecial clsLoadedPrefs "<init>" loadedPrefsInitDesc)
        ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.ext (.loadedPrefs lp)], locs, jh, ()⟩) := by
  intro hooks lp stk
  have hgen : ∀ (d : String), d = loadedPrefsInitDesc →
      Jvm.stepInstr hooks (.invokespecial clsLoadedPrefs "<init>" d) ⟨pc, stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, [.ext (.loadedPrefs lp)], locs, jh, ()⟩) := by
    intro d hd
    change (if ((d == loadedPrefsInitDesc) && match jh.get? addr with
        | some (.instance c _) => c == clsLoadedPrefs
        | _ => false) = true then
      Sum.inl (some (⟨pc + 1,
        [if (addr == addr) = true then .ext (.loadedPrefs lp) else .heapRef addr], locs, jh, ()⟩ : PState))
      else Sum.inr none) = _
    rw [hd, beq_self_eq_true, hget]
    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact hgen loadedPrefsInitDesc rfl

theorem loadedComposeLifePreferences_clinit_equiv
    (fmtExt : PrefExt → String) (hashExt : PrefExt → UInt32) (uuidOracle : Nat → String) :
    ∃ endSt,
      Jvm.runJvmRes (mkLoadedPrefsHooks fmtExt hashExt uuidOracle) 120
        LoadedComposeLifePreferences_clinit_prog
        (initPrefJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "defaultRoundRectangleSessionId" =
        some (.ext (.uuid (uuidOracle 1))) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "defaultRoundRectangleValueId" =
        some (.ext (.uuid (uuidOracle 2))) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "defaultPatternCollectionsSynchronizationPeriodSessionId" =
        some (.ext (.uuid (uuidOracle 3))) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "defaultPatternCollectionsSynchronizationPeriodValueId" =
        some (.ext (.uuid (uuidOracle 4))) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "defaultCellStatePruningPeriodSessionId" =
        some (.ext (.uuid (uuidOracle 5))) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "defaultCellStatePruningPeriodValueId" =
        some (.ext (.uuid (uuidOracle 6))) ∧
      endSt.jvmHeap.getStatic? clsLoadedPrefs "Defaults" =
        some (.ext (.loadedPrefs
          (defaultLoadedPrefs
            (uuidOracle 1) (uuidOracle 2)
            (uuidOracle 3) (uuidOracle 4)
            (uuidOracle 5) (uuidOracle 6)))) := by
  let hooks := mkLoadedPrefsHooks fmtExt hashExt uuidOracle
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step 25; dsimp only
    jvm_auto_step 25; dsimp only
    jvm_auto_step 25; dsimp only
    jvm_auto_step 10; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp)
      (step_clinit_loadedPrefs_init fmtExt hashExt uuidOracle 85 7 _ _
        (uuidOracle 1) (uuidOracle 2) (uuidOracle 3) (uuidOracle 4) (uuidOracle 5) (uuidOracle 6) rfl) rfl]
    jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `LoadedComposeLifePreferences$Companion` (9 methods) -/

theorem loadedComposeLifePreferences_companion_init_equiv
    (selfAddr : Nat) (fields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefsCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_Companion_init_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, .heapRef selfAddr)] jh).locals
  have hl0 : locs 0 = .heapRef selfAddr := rfl
  have hobj := step_pref_object_init (hooks := prefBaseHooks) (fun _ => rfl)
    (pc := 1) (rest := []) (locs := locs) hget
  refine ⟨⟨2, [], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_Companion_init_prog ⟨0, [], locs, jh, ()⟩ = _
  rw [step_prog_aload (fuel := 9) (pc' := 1) (locs := locs) rfl hl0]
  rw [runJvmRes_step_inl (fuel := 8) (instr := .invokespecial "java/lang/Object" "<init>" "()V") rfl rfl hobj]
  exact runJvmRes_step_inr (fuel := 7) (instr := .vreturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_init_1_equiv
    (selfAddr : Nat) (fields : List (String × PVal)) (jh : Jvm.JvmHeap PrefExt)
    (hget : jh.get? selfAddr = some (.instance clsLoadedPrefsCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10 LoadedComposeLifePreferences_Companion_init_1_prog
        (initPrefJvmState [(0, .heapRef selfAddr), (1, .null)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, .heapRef selfAddr), (1, .null)] jh).locals
  have hl0 : locs 0 = .heapRef selfAddr := rfl
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ := loadedComposeLifePreferences_companion_init_equiv selfAddr fields jh hget
  have hspec : Jvm.stepInstr loadedPrefsHooks
      (.invokespecial clsLoadedPrefsCompanion "<init>" "()V")
      ⟨1, [.heapRef selfAddr], locs, jh, ()⟩ =
      .inl (some ⟨2, [], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_Companion_init_prog
        (initPrefJvmState [(0, .heapRef selfAddr)] jh) with
      | some (_, endSt) =>
        Sum.inl (some (⟨2, [], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨2, [], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10 LoadedComposeLifePreferences_Companion_init_1_prog ⟨0, [], locs, jh, ()⟩ = _
  rw [step_prog_aload (fuel := 9) (pc' := 1) (locs := locs) rfl hl0]
  rw [runJvmRes_step_inl (fuel := 8) (instr := .invokespecial clsLoadedPrefsCompanion "<init>" "()V") rfl rfl hspec]
  exact runJvmRes_step_inr (fuel := 7) (instr := .vreturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_getDefaultRoundRectangleSessionId_equiv
    (selfVal : PVal) (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs "defaultRoundRectangleSessionId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10
        LoadedComposeLifePreferences_Companion_getDefaultRoundRectangleSessionId_ComposeLife_preferences_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, selfVal)] jh).locals
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ :=
    loadedComposeLifePreferences_access_getDefaultRoundRectangleSessionId_equiv u jh hstat
  have hs0 : Jvm.stepInstr loadedPrefsHooks
      (.invokestatic clsLoadedPrefs "access$getDefaultRoundRectangleSessionId$cp" "()Lkotlin/uuid/Uuid;")
      ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.ext (.uuid u)], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultRoundRectangleSessionId_cp_prog
        (initPrefJvmState [] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨1, [retVal], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨1, [.ext (.uuid u)], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10
    LoadedComposeLifePreferences_Companion_getDefaultRoundRectangleSessionId_ComposeLife_preferences_prog
    ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9)
    (instr := .invokestatic clsLoadedPrefs "access$getDefaultRoundRectangleSessionId$cp" "()Lkotlin/uuid/Uuid;")
    rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_getDefaultRoundRectangleValueId_equiv
    (selfVal : PVal) (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs "defaultRoundRectangleValueId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10
        LoadedComposeLifePreferences_Companion_getDefaultRoundRectangleValueId_ComposeLife_preferences_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, selfVal)] jh).locals
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ :=
    loadedComposeLifePreferences_access_getDefaultRoundRectangleValueId_equiv u jh hstat
  have hs0 : Jvm.stepInstr loadedPrefsHooks
      (.invokestatic clsLoadedPrefs "access$getDefaultRoundRectangleValueId$cp" "()Lkotlin/uuid/Uuid;")
      ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.ext (.uuid u)], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultRoundRectangleValueId_cp_prog
        (initPrefJvmState [] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨1, [retVal], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨1, [.ext (.uuid u)], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10
    LoadedComposeLifePreferences_Companion_getDefaultRoundRectangleValueId_ComposeLife_preferences_prog
    ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9)
    (instr := .invokestatic clsLoadedPrefs "access$getDefaultRoundRectangleValueId$cp" "()Lkotlin/uuid/Uuid;")
    rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_getDefaultPatternCollectionsSynchronizationPeriodSessionId_equiv
    (selfVal : PVal) (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultPatternCollectionsSynchronizationPeriodSessionId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10
        LoadedComposeLifePreferences_Companion_getDefaultPatternCollectionsSynchronizationPeriodSessionId_ComposeLife_preferences_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, selfVal)] jh).locals
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ :=
    loadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodSessionId_equiv u jh hstat
  have hs0 : Jvm.stepInstr loadedPrefsHooks
      (.invokestatic clsLoadedPrefs "access$getDefaultPatternCollectionsSynchronizationPeriodSessionId$cp"
        "()Lkotlin/uuid/Uuid;")
      ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.ext (.uuid u)], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodSessionId_cp_prog
        (initPrefJvmState [] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨1, [retVal], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨1, [.ext (.uuid u)], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10
    LoadedComposeLifePreferences_Companion_getDefaultPatternCollectionsSynchronizationPeriodSessionId_ComposeLife_preferences_prog
    ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9)
    (instr := .invokestatic clsLoadedPrefs
      "access$getDefaultPatternCollectionsSynchronizationPeriodSessionId$cp" "()Lkotlin/uuid/Uuid;")
    rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_getDefaultPatternCollectionsSynchronizationPeriodValueId_equiv
    (selfVal : PVal) (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultPatternCollectionsSynchronizationPeriodValueId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10
        LoadedComposeLifePreferences_Companion_getDefaultPatternCollectionsSynchronizationPeriodValueId_ComposeLife_preferences_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, selfVal)] jh).locals
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ :=
    loadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodValueId_equiv u jh hstat
  have hs0 : Jvm.stepInstr loadedPrefsHooks
      (.invokestatic clsLoadedPrefs "access$getDefaultPatternCollectionsSynchronizationPeriodValueId$cp"
        "()Lkotlin/uuid/Uuid;")
      ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.ext (.uuid u)], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultPatternCollectionsSynchronizationPeriodValueId_cp_prog
        (initPrefJvmState [] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨1, [retVal], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨1, [.ext (.uuid u)], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10
    LoadedComposeLifePreferences_Companion_getDefaultPatternCollectionsSynchronizationPeriodValueId_ComposeLife_preferences_prog
    ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9)
    (instr := .invokestatic clsLoadedPrefs
      "access$getDefaultPatternCollectionsSynchronizationPeriodValueId$cp" "()Lkotlin/uuid/Uuid;")
    rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_getDefaultCellStatePruningPeriodSessionId_equiv
    (selfVal : PVal) (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultCellStatePruningPeriodSessionId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10
        LoadedComposeLifePreferences_Companion_getDefaultCellStatePruningPeriodSessionId_ComposeLife_preferences_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, selfVal)] jh).locals
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ :=
    loadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodSessionId_equiv u jh hstat
  have hs0 : Jvm.stepInstr loadedPrefsHooks
      (.invokestatic clsLoadedPrefs "access$getDefaultCellStatePruningPeriodSessionId$cp"
        "()Lkotlin/uuid/Uuid;")
      ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.ext (.uuid u)], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodSessionId_cp_prog
        (initPrefJvmState [] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨1, [retVal], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨1, [.ext (.uuid u)], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10
    LoadedComposeLifePreferences_Companion_getDefaultCellStatePruningPeriodSessionId_ComposeLife_preferences_prog
    ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9)
    (instr := .invokestatic clsLoadedPrefs
      "access$getDefaultCellStatePruningPeriodSessionId$cp" "()Lkotlin/uuid/Uuid;")
    rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_getDefaultCellStatePruningPeriodValueId_equiv
    (selfVal : PVal) (u : String) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs
      "defaultCellStatePruningPeriodValueId" = some (.ext (.uuid u))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10
        LoadedComposeLifePreferences_Companion_getDefaultCellStatePruningPeriodValueId_ComposeLife_preferences_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.ext (.uuid u), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, selfVal)] jh).locals
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ :=
    loadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodValueId_equiv u jh hstat
  have hs0 : Jvm.stepInstr loadedPrefsHooks
      (.invokestatic clsLoadedPrefs "access$getDefaultCellStatePruningPeriodValueId$cp"
        "()Lkotlin/uuid/Uuid;")
      ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.ext (.uuid u)], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaultCellStatePruningPeriodValueId_cp_prog
        (initPrefJvmState [] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨1, [retVal], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨1, [.ext (.uuid u)], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10
    LoadedComposeLifePreferences_Companion_getDefaultCellStatePruningPeriodValueId_ComposeLife_preferences_prog
    ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9)
    (instr := .invokestatic clsLoadedPrefs
      "access$getDefaultCellStatePruningPeriodValueId$cp" "()Lkotlin/uuid/Uuid;")
    rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem loadedComposeLifePreferences_companion_getDefaults_equiv
    (selfVal : PVal) (lp : LoadedPrefsModel) (jh : Jvm.JvmHeap PrefExt)
    (hstat : jh.getStatic? clsLoadedPrefs "Defaults" = some (.ext (.loadedPrefs lp))) :
    ∃ endSt,
      Jvm.runJvmRes loadedPrefsHooks 10
        LoadedComposeLifePreferences_Companion_getDefaults_prog
        (initPrefJvmState [(0, selfVal)] jh) = some (.ext (.loadedPrefs lp), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (initPrefJvmState [(0, selfVal)] jh).locals
  obtain ⟨innerEnd, hInner, hInnerHeap⟩ :=
    loadedComposeLifePreferences_access_getDefaults_equiv lp jh hstat
  have hs0 : Jvm.stepInstr loadedPrefsHooks
      (.invokestatic clsLoadedPrefs "access$getDefaults$cp"
        "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;")
      ⟨0, [], locs, jh, ()⟩ =
      .inl (some ⟨1, [.ext (.loadedPrefs lp)], locs, jh, ()⟩) := by
    change (match Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_access_getDefaults_cp_prog
        (initPrefJvmState [] jh) with
      | some (retVal, endSt) =>
        Sum.inl (some (⟨1, [retVal], locs, endSt.jvmHeap, ()⟩ : PState))
      | none => Sum.inr none) = _
    rw [hInner]; dsimp only; rw [hInnerHeap]
  refine ⟨⟨1, [.ext (.loadedPrefs lp)], locs, jh, ()⟩, ?_, rfl⟩
  change Jvm.runJvmRes loadedPrefsHooks 10
    LoadedComposeLifePreferences_Companion_getDefaults_prog
    ⟨0, [], locs, jh, ()⟩ = _
  rw [runJvmRes_step_inl (fuel := 9)
    (instr := .invokestatic clsLoadedPrefs "access$getDefaults$cp"
      "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;")
    rfl rfl hs0]
  exact runJvmRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

/-- Project `LoadedPrefsModel` (which also carries session-value metadata) to the exported
    `Preferences.Model.LoadedPreferencesModel`. -/
def toLoadedPreferencesModel (lp : LoadedPrefsModel) : LoadedPreferencesModel where
  algorithmChoice := lp.algorithmChoice
  darkThemeConfig := lp.darkThemeConfig
  disableAGSL := lp.disableAGSL
  disableOpenGL := lp.disableOpenGL
  doNotKeepProcess := lp.doNotKeepProcess
  enableClipboardWatching := lp.enableClipboardWatching
  completedClipboardWatchingOnboarding := lp.completedClipboardWatchingOnboarding
  enableWindowShapeClipping := lp.enableWindowShapeClipping
  synchronizePatternCollectionsOnMeteredNetwork := lp.synchronizePatternCollectionsOnMeteredNetwork
  touchToolConfig := lp.touchToolConfig
  stylusToolConfig := lp.stylusToolConfig
  mouseToolConfig := lp.mouseToolConfig
  currentShapeType := lp.currentShapeType
  roundRectangleConfig := lp.roundRectangleSessionValue.value
  quickAccessSettings := lp.quickAccessSettings

/-- Heap predicate: `addr` holds a `LoadedComposeLifePreferences` instance projecting to `lp`. -/
def IsLoadedPreferencesAt (jh : Jvm.JvmHeap PrefExt) (addr : Nat) (lp : LoadedPreferencesModel) : Prop :=
  ∃ full : LoadedPrefsModel,
    toLoadedPreferencesModel full = lp ∧
    jh.get? addr = some (.instance clsLoadedPrefs (loadedPrefsFields full))

/-- Cross-module contract discharge for `LoadedComposeLifePreferences` getters. -/
theorem loadedPreferences_satisfies_contract :
    ComposeLife.Preferences.Contract.LoadedPreferencesCalleeContract
      IsLoadedPreferencesAt
      (fun v => match v with | .ext (.alg a) => some a | _ => none)
      (fun v => match v with | .ext (.dark d) => some d | _ => none)
      (fun v => match v with | .ext (.tool t) => some t | _ => none)
      (fun v => match v with | .ext (.shapeType c) => some c | _ => none)
      (fun v => match v with | .ext (.qaModelSet xs) => some xs | _ => none)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getAlgorithmChoice_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDarkThemeConfig_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDisableAGSL_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDisableOpenGL_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getDoNotKeepProcess_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getTouchToolConfig_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getStylusToolConfig_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getMouseToolConfig_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getEnableClipboardWatching_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_getCompletedClipboardWatchingOnboarding_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10
        LoadedComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getEnableWindowShapeClipping_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getCurrentShapeType_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst)
      (fun addr jh => (Jvm.runJvmRes prefBaseHooks 10 LoadedComposeLifePreferences_getQuickAccessSettings_prog
        (initPrefJvmState [(0, .heapRef addr)] jh)).map Prod.fst) where
  getAlgorithmChoice := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getAlgorithmChoice_equiv addr full jh hget with ⟨_, hrun⟩
    exact ⟨.ext (.alg full.algorithmChoice), by simp [hrun], rfl⟩
  getDarkThemeConfig := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getDarkThemeConfig_equiv addr full jh hget with ⟨_, hrun⟩
    exact ⟨.ext (.dark full.darkThemeConfig), by simp [hrun], rfl⟩
  getDisableAGSL := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getDisableAGSL_equiv addr full jh hget with ⟨_, hrun⟩
    cases h : full.disableAGSL <;> simp [hrun, boolToI32, toLoadedPreferencesModel, h]
  getDisableOpenGL := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getDisableOpenGL_equiv addr full jh hget with ⟨_, hrun⟩
    cases h : full.disableOpenGL <;> simp [hrun, boolToI32, toLoadedPreferencesModel, h]
  getDoNotKeepProcess := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getDoNotKeepProcess_equiv addr full jh hget with ⟨_, hrun⟩
    cases h : full.doNotKeepProcess <;> simp [hrun, boolToI32, toLoadedPreferencesModel, h]
  getTouchToolConfig := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getTouchToolConfig_equiv addr full jh hget with ⟨_, hrun⟩
    exact ⟨.ext (.tool full.touchToolConfig), by simp [hrun], rfl⟩
  getStylusToolConfig := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getStylusToolConfig_equiv addr full jh hget with ⟨_, hrun⟩
    exact ⟨.ext (.tool full.stylusToolConfig), by simp [hrun], rfl⟩
  getMouseToolConfig := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getMouseToolConfig_equiv addr full jh hget with ⟨_, hrun⟩
    exact ⟨.ext (.tool full.mouseToolConfig), by simp [hrun], rfl⟩
  getEnableClipboardWatching := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getEnableClipboardWatching_equiv addr full jh hget with ⟨_, hrun⟩
    cases h : full.enableClipboardWatching <;> simp [hrun, boolToI32, toLoadedPreferencesModel, h]
  getCompletedOnboarding := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getCompletedClipboardWatchingOnboarding_equiv addr full jh hget with ⟨_, hrun⟩
    cases h : full.completedClipboardWatchingOnboarding <;> simp [hrun, boolToI32, toLoadedPreferencesModel, h]
  getSyncMetered := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getSynchronizePatternCollectionsOnMeteredNetwork_equiv addr full jh hget with
      ⟨_, hrun⟩
    cases h : full.synchronizePatternCollectionsOnMeteredNetwork <;> simp [hrun, boolToI32, toLoadedPreferencesModel, h]
  getEnableWindowShapeClipping := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getEnableWindowShapeClipping_equiv addr full jh hget with ⟨_, hrun⟩
    cases h : full.enableWindowShapeClipping <;> simp [hrun, boolToI32, toLoadedPreferencesModel, h]
  getCurrentShapeType := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getCurrentShapeType_equiv addr full jh hget with ⟨_, hrun⟩
    exact ⟨.ext (.shapeType full.currentShapeType), by simp [hrun], rfl⟩
  getQuickAccessSettings := by
    intro addr lp jh ⟨full, hproj, hget⟩
    subst hproj
    rcases loadedComposeLifePreferences_getQuickAccessSettings_equiv addr full jh hget with ⟨_, hrun⟩
    exact ⟨.ext (.qaModelSet full.quickAccessSettings), by simp [hrun], rfl⟩

end Preferences.KotlinJvmVerification
