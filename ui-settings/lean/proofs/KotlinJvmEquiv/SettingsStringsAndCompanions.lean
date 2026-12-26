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

/-! ### Domain extension, heap, and hooks for `Strings_nonAndroidKt` and `Setting`/`SettingsCategory` Companions -/

/-- Argument wrapped inside `ParameterizedStringArgument` by `ParameterizedString_jbKt`. -/
inductive SscParamArg where
  | intArg (v : UInt32)
  | floatArg (v : Float32)
  | doubleArg (v : Float)
  deriving Inhabited

/-- Extension values for `Strings_nonAndroidKt` and `Setting`/`SettingsCategory` Companion proofs. -/
inductive SscExt where
  | stringsSingleton
  | paramArg (arg : SscParamArg)
  | paramStr (fmt : String) (args : List SscParamArg)
  | kClass (cls : String)
  | singletonObj (cls : String)
  deriving Inhabited

/-- Recorded constructor arguments for `kotlinx.serialization.internal.ObjectSerializer`. -/
structure SscObjectSerializerSpec where
  serialName : String
  singletonClass : String
  annotationCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Recorded constructor arguments for `kotlinx.serialization.SealedClassSerializer`. -/
structure SscSealedSerializerSpec where
  serialName : String
  baseClass : String
  subclasses : List String
  subSerializers : List SscObjectSerializerSpec
  annotationCount : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap recording constructed `SealedClassSerializer` and `ObjectSerializer` metadata keyed by heap address. -/
structure SscHeap where
  serializers : List (Nat × SscSealedSerializerSpec) := []
  objectSerializers : List (Nat × SscObjectSerializerSpec) := []
  deriving DecidableEq, Repr, Inhabited

abbrev SscVal := Jvm.JvmVal SscExt

private def sscParamArgCls : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument"

private def sscSettingCompCls : String :=
  "com/alexvanyo/composelife/ui/settings/Setting$Companion"

private def sscSettingsCatCompCls : String :=
  "com/alexvanyo/composelife/ui/settings/SettingsCategory$Companion"

private def sscExtractParamArgs : List SscVal → Option (List SscParamArg)
  | [] => some []
  | .ext (.paramArg a) :: rest => (sscExtractParamArgs rest).map (a :: ·)
  | _ :: _ => none

private def sscExtractKClasses : List SscVal → Option (List String)
  | [] => some []
  | .ext (.kClass c) :: rest => (sscExtractKClasses rest).map (c :: ·)
  | _ :: _ => none

private def sscExtractObjSerializers (objSers : List (Nat × SscObjectSerializerSpec)) :
    List SscVal → Option (List SscObjectSerializerSpec)
  | [] => some []
  | .heapRef addr :: rest =>
    match objSers.find? (fun p => p.1 == addr), sscExtractObjSerializers objSers rest with
    | some (_, spec), some specs => some (spec :: specs)
    | _, _ => none
  | _ :: _ => none

private def sscIsSubtypeOf (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  ((sub == "kotlinx/serialization/SealedClassSerializer" ||
    sub == "kotlinx/serialization/internal/ObjectSerializer") &&
    sup == "kotlinx/serialization/KSerializer")

private def sscBaseHooks : Jvm.JvmHooks SscExt SscHeap where
  isSubtypeOf := sscIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument", .paramArg _ => true
    | "kotlin/reflect/KClass", .kClass _ => true
    | _, _ => false
  resolveStatic := fun _ cls field _ =>
    if field == "INSTANCE" &&
        (cls.startsWith "com/alexvanyo/composelife/ui/settings/Setting$" ||
         cls.startsWith "com/alexvanyo/composelife/ui/settings/SettingsCategory$") then
      some (.ext (.singletonObj cls))
    else none
  stepNewClass := fun st cls =>
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlinx/serialization/internal/ObjectSerializer", "<init>",
        "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
        .heapRef annAddr :: .ext (.singletonObj objCls) :: .str serialName :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, st.jvmHeap.get? annAddr with
      | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _),
        some (.objArray "java/lang/annotation/Annotation" annElems) =>
        let spec : SscObjectSerializerSpec := {
          serialName := serialName
          singletonClass := objCls
          annotationCount := annElems.size
        }
        let hp' := { st.heap with objectSerializers := (addr, spec) :: st.heap.objectSerializers }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlinx/serialization/SealedClassSerializer", "<init>",
        "(Ljava/lang/String;Lkotlin/reflect/KClass;[Lkotlin/reflect/KClass;[Lkotlinx/serialization/KSerializer;[Ljava/lang/annotation/Annotation;)V",
        .heapRef annAddr :: .heapRef serAddr :: .heapRef subAddr :: .ext (.kClass baseCls) ::
        .str serialName :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, st.jvmHeap.get? subAddr, st.jvmHeap.get? serAddr, st.jvmHeap.get? annAddr with
      | some (.instance "kotlinx/serialization/SealedClassSerializer" _),
        some (.objArray "kotlin/reflect/KClass" subElems),
        some (.objArray "kotlinx/serialization/KSerializer" serElems),
        some (.objArray "java/lang/annotation/Annotation" annElems) =>
        match sscExtractKClasses subElems.toList,
              sscExtractObjSerializers st.heap.objectSerializers serElems.toList with
        | some subClsList, some serSpecs =>
          let spec : SscSealedSerializerSpec := {
            serialName := serialName
            baseClass := baseCls
            subclasses := subClsList
            subSerializers := serSpecs
            annotationCount := annElems.size
          }
          let hp' := { st.heap with serializers := (addr, spec) :: st.heap.serializers }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Reflection", "getOrCreateKotlinClass",
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;", .classRef clsName :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass clsName) :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
        "ParameterizedStringArgument",
        "(F)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
        .f32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.floatArg v)) :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
        "ParameterizedStringArgument",
        "(D)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
        .f64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.doubleArg v)) :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
        "ParameterizedStringArgument",
        "(I)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
        .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.intArg v)) :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt",
        "ParameterizedString",
        "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .heapRef arrAddr :: .str fmt :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.objArray "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument" elems) =>
        match sscExtractParamArgs elems.toList with
        | some args =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr fmt args) :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none

private def runSscBaseInit (prog : List Jvm.JvmInstr) (addr : Nat)
    (st : Jvm.JvmState SscExt SscHeap) (rest : List SscVal) :
    Option (Jvm.JvmState SscExt SscHeap) ⊕ Option SscVal :=
  match Jvm.runJvmResFast sscBaseHooks 10 prog 0 prog
      (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Hooks for `Strings_nonAndroidKt` and `Setting`/`SettingsCategory` Companion methods,
    dispatching companion `<init>` calls inside `<clinit>` directly to lifted bytecode. -/
def sscHooks : Jvm.JvmHooks SscExt SscHeap :=
  { sscBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/Setting$Companion", "<init>", "()V",
          .heapRef addr :: rest =>
        runSscBaseInit Setting_Companion_init_prog addr st rest
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Companion", "<init>", "()V",
          .heapRef addr :: rest =>
        runSscBaseInit SettingsCategory_Companion_init_prog addr st rest
      | _, _, _, _ => sscBaseHooks.stepInvokeSpecial st cls method desc }

/-! ### Generic template lemmas for `Strings_nonAndroidKt` -/

private def sscStr0Prog (s : String) : List Jvm.JvmInstr :=
  [.aload 0, .ldcStr "<this>",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
     "(Ljava/lang/Object;Ljava/lang/String;)V",
   .ldcStr s, .iconst 0, .anewarray sscParamArgCls,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt"
     "ParameterizedString"
     "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
   .areturn]

private def sscStrFloatProg (fmt : String) : List Jvm.JvmInstr :=
  [.aload 0, .ldcStr "<this>",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
     "(Ljava/lang/Object;Ljava/lang/String;)V",
   .ldcStr fmt, .iconst 1, .anewarray sscParamArgCls,
   .astore 2, .aload 2, .iconst 0, .fload 1,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt"
     "ParameterizedStringArgument"
     "(F)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
   .aastore, .aload 2,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt"
     "ParameterizedString"
     "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
   .areturn]

private def sscStrDoubleProg (fmt : String) : List Jvm.JvmInstr :=
  [.aload 0, .ldcStr "<this>",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
     "(Ljava/lang/Object;Ljava/lang/String;)V",
   .ldcStr fmt, .iconst 1, .anewarray sscParamArgCls,
   .astore 3, .aload 3, .iconst 0, .dload 1,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt"
     "ParameterizedStringArgument"
     "(D)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
   .aastore, .aload 3,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt"
     "ParameterizedString"
     "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
   .areturn]

private def sscStrPluralProg (singular plural : String) : List Jvm.JvmInstr :=
  [.aload 0, .ldcStr "<this>",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
     "(Ljava/lang/Object;Ljava/lang/String;)V",
   .iload 1, .iconst 1, .if_icmpne 11,
   .ldcStr singular, .iconst 0, .anewarray sscParamArgCls,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt"
     "ParameterizedString"
     "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
   .goto 22,
   .ldcStr plural, .iconst 1, .anewarray sscParamArgCls,
   .astore 2, .aload 2, .iconst 0, .iload 1,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt"
     "ParameterizedStringArgument"
     "(I)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
   .aastore, .aload 2,
   .invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt"
     "ParameterizedString"
     "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
   .areturn]

private theorem ssc_run_str0 (s : String) :
    ∃ st, Jvm.runJvmRes sscHooks 12 (sscStr0Prog s)
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr s []), st) := by
  jvm_prove

private theorem ssc_run_strFloat (fmt : String) (v : Float32) :
    ∃ st, Jvm.runJvmRes sscHooks 20 (sscStrFloatProg fmt)
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f32 v)] .null {}) =
      some (.ext (.paramStr fmt [.floatArg v]), st) := by
  jvm_prove

private theorem ssc_run_strDouble (fmt : String) (v : Float) :
    ∃ st, Jvm.runJvmRes sscHooks 20 (sscStrDoubleProg fmt)
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f64 v)] .null {}) =
      some (.ext (.paramStr fmt [.doubleArg v]), st) := by
  jvm_prove

private theorem ssc_run_strPlural (singular plural : String) (n : UInt32) :
    ∃ st, Jvm.runJvmRes sscHooks 30 (sscStrPluralProg singular plural)
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .i32 n)] .null {}) =
      some (.ext (if n == 1 then .paramStr singular [] else .paramStr plural [.intArg n]), st) := by
  by_cases hn : n = 1
  · subst hn
    jvm_prove
  · have hbeq : (n == (1 : UInt32)) = false := beq_false_of_ne hn
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply Jvm.runJvmRes_exists_of_fast sscHooks 30 (sscStrPluralProg singular plural) _ _ rfl
    let initLocs : Nat → SscVal :=
      Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.ext .stringsSingleton)) 1 (.i32 n)
    have hpre := Jvm.runJvmResFast_of_stepFastUntil sscHooks 5 30
      (sscStrPluralProg singular plural) 0 (sscStrPluralProg singular plural)
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .i32 n)] .null {})
      25 ((sscStrPluralProg singular plural).drop 5)
      { pc := 5, stack := [.i32 1, .i32 n], locals := initLocs, jvmHeap := {}, heap := {} }
      (by jvm_rfl)
    rw [hpre]
    dsimp only [sscStrPluralProg, List.drop]
    rw [Jvm.runJvmResFast_if_icmpne_branch sscHooks hn]
    dsimp only [List.drop]
    jvm_rfl

/-! ### 1. `Setting.Companion` and `SettingsCategory.Companion` (6 programs) -/

theorem setting_companion_init_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 10 Setting_Companion_init_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {}
        { objects := #[.instance sscSettingCompCls []] }) =
      some (.unit, st) := by
  jvm_prove

theorem setting_companion_clinit_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 15 Setting_Companion_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? sscSettingCompCls "$$INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.get? 0 = some (.instance sscSettingCompCls []) := by
  jvm_prove

private def sscSettingSubNames : List String :=
  ["AlgorithmImplementation", "CellShapeConfig", "CellStatePreview", "CellStatePruningPeriod",
   "ClipboardWatchingOnboardingCompleted", "DarkThemeConfig", "DisableAGSL", "DisableOpenGL",
   "DoNotKeepProcess", "EnableClipboardWatching", "EnableWindowShapeClipping",
   "PatternCollectionSources", "PatternCollectionsSynchronizationPeriod",
   "SynchronizePatternCollectionsOnMeteredNetwork"]

private def sscSettingsCatSubNames : List String :=
  ["Algorithm", "FeatureFlags", "PatternCollections", "Visual"]

theorem setting_companion_serializer_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 300 Setting_Companion_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {}
        { objects := #[.instance sscSettingCompCls []] }) =
      some (.heapRef 1, st) ∧
      st.jvmHeap.get? 1 = some (.instance "kotlinx/serialization/SealedClassSerializer" []) ∧
      st.heap.serializers = [(1, {
        serialName := "com.alexvanyo.composelife.ui.settings.Setting"
        baseClass := "com/alexvanyo/composelife/ui/settings/Setting"
        subclasses := sscSettingSubNames.map (fun n => "com/alexvanyo/composelife/ui/settings/Setting$" ++ n)
        subSerializers := sscSettingSubNames.map fun n => {
          serialName := "com.alexvanyo.composelife.ui.settings.Setting." ++ n
          singletonClass := "com/alexvanyo/composelife/ui/settings/Setting$" ++ n
          annotationCount := 0
        }
        annotationCount := 0
      })] := by
  jvm_prove

theorem settingsCategory_companion_init_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 10 SettingsCategory_Companion_init_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {}
        { objects := #[.instance sscSettingsCatCompCls []] }) =
      some (.unit, st) := by
  jvm_prove

theorem settingsCategory_companion_clinit_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 15 SettingsCategory_Companion_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? sscSettingsCatCompCls "$$INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.get? 0 = some (.instance sscSettingsCatCompCls []) := by
  jvm_prove

theorem settingsCategory_companion_serializer_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 120 SettingsCategory_Companion_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {}
        { objects := #[.instance sscSettingsCatCompCls []] }) =
      some (.heapRef 1, st) ∧
      st.jvmHeap.get? 1 = some (.instance "kotlinx/serialization/SealedClassSerializer" []) ∧
      st.heap.serializers = [(1, {
        serialName := "com.alexvanyo.composelife.ui.settings.SettingsCategory"
        baseClass := "com/alexvanyo/composelife/ui/settings/SettingsCategory"
        subclasses := sscSettingsCatSubNames.map (fun n => "com/alexvanyo/composelife/ui/settings/SettingsCategory$" ++ n)
        subSerializers := sscSettingsCatSubNames.map fun n => {
          serialName := "com.alexvanyo.composelife.ui.settings.SettingsCategory." ++ n
          singletonClass := "com/alexvanyo/composelife/ui/settings/SettingsCategory$" ++ n
          annotationCount := 0
        }
        annotationCount := 0
      })] := by
  jvm_prove

/-! ### 2. `Strings_nonAndroidKt` zero-argument string properties (42 programs) -/

theorem strings_nonAndroidKt_getSettings_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getSettings_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Settings" []), st) :=
  ssc_run_str0 "Settings"

theorem strings_nonAndroidKt_getOpenInSettings_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getOpenInSettings_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Open in settings" []), st) :=
  ssc_run_str0 "Open in settings"

theorem strings_nonAndroidKt_getRemoveSettingFromQuickAccess_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getRemoveSettingFromQuickAccess_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Remove setting from quick access" []), st) :=
  ssc_run_str0 "Remove setting from quick access"

theorem strings_nonAndroidKt_getAddSettingToQuickAccess_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getAddSettingToQuickAccess_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Add setting to quick access" []), st) :=
  ssc_run_str0 "Add setting to quick access"

theorem strings_nonAndroidKt_getAlgorithmImplementation_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getAlgorithmImplementation_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Implementation" []), st) :=
  ssc_run_str0 "Implementation"

theorem strings_nonAndroidKt_getNaiveAlgorithm_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getNaiveAlgorithm_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Naïve" []), st) :=
  ssc_run_str0 "Naïve"

theorem strings_nonAndroidKt_getHashLifeAlgorithm_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getHashLifeAlgorithm_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Hashlife" []), st) :=
  ssc_run_str0 "Hashlife"

theorem strings_nonAndroidKt_getLeanHashLifeAlgorithm_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getLeanHashLifeAlgorithm_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Lean HashLife" []), st) :=
  ssc_run_str0 "Lean HashLife"

theorem strings_nonAndroidKt_getFlatLeanHashLifeAlgorithm_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getFlatLeanHashLifeAlgorithm_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Flat Lean HashLife" []), st) :=
  ssc_run_str0 "Flat Lean HashLife"

theorem strings_nonAndroidKt_getDoNotKeepProcess_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getDoNotKeepProcess_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Do not keep process" []), st) :=
  ssc_run_str0 "Do not keep process"

theorem strings_nonAndroidKt_getDisableOpenGL_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getDisableOpenGL_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Disable OpenGL" []), st) :=
  ssc_run_str0 "Disable OpenGL"

theorem strings_nonAndroidKt_getDisableAGSL_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getDisableAGSL_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Disable AGSL" []), st) :=
  ssc_run_str0 "Disable AGSL"

theorem strings_nonAndroidKt_getShape_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getShape_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Shape" []), st) :=
  ssc_run_str0 "Shape"

theorem strings_nonAndroidKt_getSizeFractionLabel_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getSizeFractionLabel_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Size fraction" []), st) :=
  ssc_run_str0 "Size fraction"

theorem strings_nonAndroidKt_getCornerFractionLabel_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getCornerFractionLabel_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Corner fraction" []), st) :=
  ssc_run_str0 "Corner fraction"

theorem strings_nonAndroidKt_getRoundRectangle_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getRoundRectangle_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Round Rectangle" []), st) :=
  ssc_run_str0 "Round Rectangle"

theorem strings_nonAndroidKt_getDarkThemeConfig_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getDarkThemeConfig_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Theme" []), st) :=
  ssc_run_str0 "Theme"

theorem strings_nonAndroidKt_getFollowSystem_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getFollowSystem_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Follow system" []), st) :=
  ssc_run_str0 "Follow system"

theorem strings_nonAndroidKt_getDarkTheme_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getDarkTheme_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Dark" []), st) :=
  ssc_run_str0 "Dark"

theorem strings_nonAndroidKt_getLightTheme_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getLightTheme_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Light" []), st) :=
  ssc_run_str0 "Light"

theorem strings_nonAndroidKt_getQuickSettingsInfo_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getQuickSettingsInfo_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Settings saved for quick access will appear here" []), st) :=
  ssc_run_str0 "Settings saved for quick access will appear here"

theorem strings_nonAndroidKt_getSeeAll_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getSeeAll_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "See all…" []), st) :=
  ssc_run_str0 "See all…"

theorem strings_nonAndroidKt_getBack_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getBack_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Back" []), st) :=
  ssc_run_str0 "Back"

theorem strings_nonAndroidKt_getAlgorithm_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getAlgorithm_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Algorithm" []), st) :=
  ssc_run_str0 "Algorithm"

theorem strings_nonAndroidKt_getFeatureFlags_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getFeatureFlags_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Feature Flags" []), st) :=
  ssc_run_str0 "Feature Flags"

theorem strings_nonAndroidKt_getPatternCollections_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getPatternCollections_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Pattern Collections" []), st) :=
  ssc_run_str0 "Pattern Collections"

theorem strings_nonAndroidKt_getVisual_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getVisual_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Visual" []), st) :=
  ssc_run_str0 "Visual"

theorem strings_nonAndroidKt_getClipboardWatchingOnboardingCompleted_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getClipboardWatchingOnboardingCompleted_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Watch clipboard onboarding completed" []), st) :=
  ssc_run_str0 "Watch clipboard onboarding completed"

theorem strings_nonAndroidKt_getEnableClipboardWatching_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getEnableClipboardWatching_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Enable clipboard watching" []), st) :=
  ssc_run_str0 "Enable clipboard watching"

theorem strings_nonAndroidKt_getDelete_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getDelete_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Delete" []), st) :=
  ssc_run_str0 "Delete"

theorem strings_nonAndroidKt_getSynchronizePatternCollectionsOnMeteredNetwork_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12
      Strings_nonAndroidKt_getSynchronizePatternCollectionsOnMeteredNetwork_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Synchronize pattern collections on metered network" []), st) :=
  ssc_run_str0 "Synchronize pattern collections on metered network"

theorem strings_nonAndroidKt_getPatternCollectionsSynchronizationPeriod_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12
      Strings_nonAndroidKt_getPatternCollectionsSynchronizationPeriod_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Pattern collect synchronization period" []), st) :=
  ssc_run_str0 "Pattern collect synchronization period"

theorem strings_nonAndroidKt_getPatternCollectionsSynchronizationPeriodSuffix_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12
      Strings_nonAndroidKt_getPatternCollectionsSynchronizationPeriodSuffix_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "minutes" []), st) :=
  ssc_run_str0 "minutes"

theorem strings_nonAndroidKt_getAddPatternCollection_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getAddPatternCollection_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Add pattern collection source" []), st) :=
  ssc_run_str0 "Add pattern collection source"

theorem strings_nonAndroidKt_getLastSuccessfulSync_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getLastSuccessfulSync_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Last successful sync:" []), st) :=
  ssc_run_str0 "Last successful sync:"

theorem strings_nonAndroidKt_getLastUnsuccessfulSync_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getLastUnsuccessfulSync_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Last unsuccessful sync:" []), st) :=
  ssc_run_str0 "Last unsuccessful sync:"

theorem strings_nonAndroidKt_getNever_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getNever_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Never" []), st) :=
  ssc_run_str0 "Never"

theorem strings_nonAndroidKt_getSources_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getSources_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Sources" []), st) :=
  ssc_run_str0 "Sources"

theorem strings_nonAndroidKt_getSourceUrlLabel_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getSourceUrlLabel_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Source URL" []), st) :=
  ssc_run_str0 "Source URL"

theorem strings_nonAndroidKt_getEnableWindowShapeClipping_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getEnableWindowShapeClipping_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Enable window shape clipping" []), st) :=
  ssc_run_str0 "Enable window shape clipping"

theorem strings_nonAndroidKt_getCellStatePruningPeriod_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getCellStatePruningPeriod_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "Cell state pruning period" []), st) :=
  ssc_run_str0 "Cell state pruning period"

theorem strings_nonAndroidKt_getCellStatePruningPeriodSuffix_equiv :
    ∃ st, Jvm.runJvmRes sscHooks 12 Strings_nonAndroidKt_getCellStatePruningPeriodSuffix_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton)] .null {}) =
      some (.ext (.paramStr "minutes" []), st) :=
  ssc_run_str0 "minutes"

/-! ### 3. `Strings_nonAndroidKt` float-formatted strings (4 programs) -/

theorem strings_nonAndroidKt_SizeFractionLabelAndValue_equiv (v : Float32) :
    ∃ st, Jvm.runJvmRes sscHooks 20 Strings_nonAndroidKt_SizeFractionLabelAndValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f32 v)] .null {}) =
      some (.ext (.paramStr "Size fraction: %.2f" [.floatArg v]), st) :=
  ssc_run_strFloat "Size fraction: %.2f" v

theorem strings_nonAndroidKt_SizeFractionValue_equiv (v : Float32) :
    ∃ st, Jvm.runJvmRes sscHooks 20 Strings_nonAndroidKt_SizeFractionValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f32 v)] .null {}) =
      some (.ext (.paramStr "%.2f" [.floatArg v]), st) :=
  ssc_run_strFloat "%.2f" v

theorem strings_nonAndroidKt_CornerFractionLabelAndValue_equiv (v : Float32) :
    ∃ st, Jvm.runJvmRes sscHooks 20 Strings_nonAndroidKt_CornerFractionLabelAndValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f32 v)] .null {}) =
      some (.ext (.paramStr "Corner fraction: %.2f" [.floatArg v]), st) :=
  ssc_run_strFloat "Corner fraction: %.2f" v

theorem strings_nonAndroidKt_CornerFractionValue_equiv (v : Float32) :
    ∃ st, Jvm.runJvmRes sscHooks 20 Strings_nonAndroidKt_CornerFractionValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f32 v)] .null {}) =
      some (.ext (.paramStr "%.2f" [.floatArg v]), st) :=
  ssc_run_strFloat "%.2f" v

/-! ### 4. `Strings_nonAndroidKt` double-formatted strings (4 programs) -/

theorem strings_nonAndroidKt_PatternCollectionsSynchronizationPeriodLabelAndValue_equiv (v : Float) :
    ∃ st, Jvm.runJvmRes sscHooks 20
      Strings_nonAndroidKt_PatternCollectionsSynchronizationPeriodLabelAndValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f64 v)] .null {}) =
      some (.ext (.paramStr "Period in minutes: %.1f" [.doubleArg v]), st) :=
  ssc_run_strDouble "Period in minutes: %.1f" v

theorem strings_nonAndroidKt_PatternCollectionsSynchronizationPeriodValue_equiv (v : Float) :
    ∃ st, Jvm.runJvmRes sscHooks 20
      Strings_nonAndroidKt_PatternCollectionsSynchronizationPeriodValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f64 v)] .null {}) =
      some (.ext (.paramStr "%.1f" [.doubleArg v]), st) :=
  ssc_run_strDouble "%.1f" v

theorem strings_nonAndroidKt_CellStatePruningPeriodLabelAndValue_equiv (v : Float) :
    ∃ st, Jvm.runJvmRes sscHooks 20
      Strings_nonAndroidKt_CellStatePruningPeriodLabelAndValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f64 v)] .null {}) =
      some (.ext (.paramStr "Cell state pruning period: %.2f" [.doubleArg v]), st) :=
  ssc_run_strDouble "Cell state pruning period: %.2f" v

theorem strings_nonAndroidKt_CellStatePruningPeriodValue_equiv (v : Float) :
    ∃ st, Jvm.runJvmRes sscHooks 20 Strings_nonAndroidKt_CellStatePruningPeriodValue_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .f64 v)] .null {}) =
      some (.ext (.paramStr "%.2f" [.doubleArg v]), st) :=
  ssc_run_strDouble "%.2f" v

/-! ### 5. `Strings_nonAndroidKt` singular/plural time-ago strings (4 programs) -/

theorem strings_nonAndroidKt_DaysAgo_equiv (n : UInt32) :
    ∃ st, Jvm.runJvmRes sscHooks 30 Strings_nonAndroidKt_DaysAgo_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .i32 n)] .null {}) =
      some (.ext (if n == 1 then .paramStr "1 day ago" [] else .paramStr "%d days ago" [.intArg n]), st) :=
  ssc_run_strPlural "1 day ago" "%d days ago" n

theorem strings_nonAndroidKt_HoursAgo_equiv (n : UInt32) :
    ∃ st, Jvm.runJvmRes sscHooks 30 Strings_nonAndroidKt_HoursAgo_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .i32 n)] .null {}) =
      some (.ext (if n == 1 then .paramStr "1 hour ago" [] else .paramStr "%d hours ago" [.intArg n]), st) :=
  ssc_run_strPlural "1 hour ago" "%d hours ago" n

theorem strings_nonAndroidKt_MinutesAgo_equiv (n : UInt32) :
    ∃ st, Jvm.runJvmRes sscHooks 30 Strings_nonAndroidKt_MinutesAgo_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .i32 n)] .null {}) =
      some (.ext (if n == 1 then .paramStr "1 minute ago" [] else .paramStr "%d minutes ago" [.intArg n]), st) :=
  ssc_run_strPlural "1 minute ago" "%d minutes ago" n

theorem strings_nonAndroidKt_SecondsAgo_equiv (n : UInt32) :
    ∃ st, Jvm.runJvmRes sscHooks 30 Strings_nonAndroidKt_SecondsAgo_prog
      (Jvm.initJvmState [(0, .ext .stringsSingleton), (1, .i32 n)] .null {}) =
      some (.ext (if n == 1 then .paramStr "1 second ago" [] else .paramStr "%d seconds ago" [.intArg n]), st) :=
  ssc_run_strPlural "1 second ago" "%d seconds ago" n

end UiSettings.KotlinJvmVerification
