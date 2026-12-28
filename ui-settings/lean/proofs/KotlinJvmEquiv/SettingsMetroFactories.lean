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
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Shared Model & Layered 2-Level Hooks for `:ui-settings` Metro Factories -/

/-- Domain extension values for `:ui-settings` Metro factories and `CellShapeConfigUiCtx`. -/
inductive SmfExt where
  | provider (id : Nat)
  | prefsHolder (id : Nat)
  | composeLifePrefs (id : Nat)
  deriving Repr, Inhabited

abbrev SmfVal := Jvm.JvmVal SmfExt
abbrev SmfState := Jvm.JvmState SmfExt Unit

private def smfBeqRefExt : SmfExt → SmfExt → Option Bool
  | .provider a, .provider b => some (a == b)
  | .prefsHolder a, .prefsHolder b => some (a == b)
  | .composeLifePrefs a, .composeLifePrefs b => some (a == b)
  | _, _ => some false

private def smfInitState (slots : List (Nat × SmfVal))
    (jh : Jvm.JvmHeap SmfExt := {}) : SmfState :=
  Jvm.initJvmState slots .null () jh

private def smfPopArgs : Nat → List SmfVal → List SmfVal → Option (List SmfVal × List SmfVal)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => smfPopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def smfBuildSlots : Nat → List SmfVal → List (Nat × SmfVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: smfBuildSlots (idx + 1) vs

private def smfCallVoid (hooks : Jvm.JvmHooks SmfExt Unit) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (arity : Nat)
    (st : SmfState) : Sum (Option SmfState) (Option SmfVal) :=
  match smfPopArgs arity [] st.stack with
  | some (args, rest) =>
    match Jvm.runJvmResFast hooks fuel prog 0 prog (smfInitState (smfBuildSlots 0 args) st.jvmHeap) with
    | some (_, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
    | none => .inr none
  | none => .inr none

private def smfCallRet (hooks : Jvm.JvmHooks SmfExt Unit) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (arity : Nat)
    (st : SmfState) : Sum (Option SmfState) (Option SmfVal) :=
  match smfPopArgs arity [] st.stack with
  | some (args, rest) =>
    match Jvm.runJvmResFast hooks fuel prog 0 prog (smfInitState (smfBuildSlots 0 args) st.jvmHeap) with
    | some (ret, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
    | none => .inr none
  | none => .inr none

/-- Level 0 (leaf) hooks: `Object.<init>`, `Intrinsics.checkNotNullParameter`,
    `Provider.invoke`, and checkcast for `LoadedComposeLifePreferencesHolder` /
    `ComposeLifePreferences`. -/
def smfHooks0 : Jvm.JvmHooks SmfExt Unit where
  beqRefExt := smfBeqRefExt
  extDisjointFromHeap := fun _ => true
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", .prefsHolder _ =>
      some (.ext e)
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .composeLifePrefs _ =>
      some (.ext e)
    | _, _ => none
  stepInvokeStatic := fun st cls method desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match cls with
      | _ => let _ := desc; .inr none
  stepInvokeSpecial := fun st cls method desc =>
    if method == "<init>" && cls == "java/lang/Object" then
      match desc, st.stack with
      | "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    else .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls with
    | "dev/zacsweers/metro/Provider" =>
      match method, desc, st.stack with
      | "invoke", "()Ljava/lang/Object;", .ext (.provider id) :: rest =>
        let ret : SmfVal :=
          if id == 0 then .ext (.prefsHolder 10)
          else .ext (.composeLifePrefs 20)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _, _ => .inr none
    | _ => .inr none

/-- Level 1 hooks: dispatch primary `<init>` constructors for all 18 factories, companions,
    and target classes directly to lifted bytecode. -/
def smfHooks1 : Jvm.JvmHooks SmfExt Unit :=
  { smfHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" && cls == "java/lang/Object" then
        smfHooks0.stepInvokeSpecial st cls method desc
      else
        match cls with
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 AlgorithmImplementationUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 AlgorithmImplementationUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 AlgorithmImplementationUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 CellShapeConfigUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 CellShapeConfigUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 CellShapeConfigUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 CellStatePreviewUi_init_prog 2 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 CellStatePreviewUi_MetroFactory_init_prog 2 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 CellStatePreviewUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 CellStatePruningPeriodUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 CellStatePruningPeriodUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 CellStatePruningPeriodUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 ClipboardWatchingOnboardingCompletedUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 ClipboardWatchingOnboardingCompletedUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DarkThemeConfigUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DarkThemeConfigUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 DarkThemeConfigUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DisableAGSLUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DisableAGSLUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 DisableAGSLUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DisableOpenGLUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DisableOpenGLUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 DisableOpenGLUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DoNotKeepProcessUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 DoNotKeepProcessUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 DoNotKeepProcessUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 EnableClipboardWatchingUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 EnableClipboardWatchingUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 EnableClipboardWatchingUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 EnableWindowShapeClippingUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 EnableWindowShapeClippingUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 EnableWindowShapeClippingUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 FullscreenSettingsDetailPane_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 FullscreenSettingsDetailPane_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 FullscreenSettingsDetailPane_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 InlineSettingsPane_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 InlineSettingsPane_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 InlineSettingsPane_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 PatternCollectionsSynchronizationPeriodUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 PatternCollectionsSynchronizationPeriodUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 PatternCollectionsUi_init_prog 4 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 PatternCollectionsUi_MetroFactory_init_prog 4 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 PatternCollectionsUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 120 SettingUi_init_prog 17 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 120 SettingUi_MetroFactory_init_prog 17 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 SettingUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 SynchronizePatternCollectionsOnMeteredNetworkUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx" =>
          match method, desc with
          | "<init>", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;)V" => smfCallVoid smfHooks0 40 CellShapeConfigUiCtx_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 CellShapeConfigUiCtx_Companion_init_prog 1 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" => smfCallVoid smfHooks0 40 CellShapeConfigUiCtx_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "()V" => smfCallVoid smfHooks0 20 CellShapeConfigUiCtx_MetroFactory_Companion_init_prog 1 st
          | _, _ => .inr none
        | _ => .inr none }

/-- Level 2 hooks: dispatch synthetic `DefaultConstructorMarker` `<init>` bridges
    directly to lifted bytecode. -/
def smfHooks2 : Jvm.JvmHooks SmfExt Unit :=
  { smfHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" && cls == "java/lang/Object" then
        smfHooks0.stepInvokeSpecial st cls method desc
      else
        match cls with
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 AlgorithmImplementationUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 AlgorithmImplementationUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 AlgorithmImplementationUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 CellShapeConfigUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 CellShapeConfigUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 CellShapeConfigUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 CellStatePreviewUi_init_1_prog 3 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 CellStatePreviewUi_MetroFactory_init_1_prog 3 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 CellStatePreviewUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 CellStatePruningPeriodUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 CellStatePruningPeriodUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 CellStatePruningPeriodUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 ClipboardWatchingOnboardingCompletedUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 ClipboardWatchingOnboardingCompletedUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DarkThemeConfigUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DarkThemeConfigUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 DarkThemeConfigUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DisableAGSLUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DisableAGSLUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 DisableAGSLUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DisableOpenGLUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DisableOpenGLUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 DisableOpenGLUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DoNotKeepProcessUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 DoNotKeepProcessUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 DoNotKeepProcessUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 EnableClipboardWatchingUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 EnableClipboardWatchingUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 EnableClipboardWatchingUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 EnableWindowShapeClippingUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 EnableWindowShapeClippingUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 EnableWindowShapeClippingUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 FullscreenSettingsDetailPane_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 FullscreenSettingsDetailPane_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 FullscreenSettingsDetailPane_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 InlineSettingsPane_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 InlineSettingsPane_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 InlineSettingsPane_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 PatternCollectionsSynchronizationPeriodUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 PatternCollectionsSynchronizationPeriodUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 PatternCollectionsUi_init_1_prog 5 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 PatternCollectionsUi_MetroFactory_init_1_prog 5 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 PatternCollectionsUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/SettingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 120 SettingUi_init_1_prog 18 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 120 SettingUi_MetroFactory_init_1_prog 18 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 SettingUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 SynchronizePatternCollectionsOnMeteredNetworkUi_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" => smfCallVoid smfHooks1 40 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 CellShapeConfigUiCtx_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 40 CellShapeConfigUiCtx_MetroFactory_init_1_prog 4 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" =>
          match method, desc with
          | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            smfCallVoid smfHooks1 20 CellShapeConfigUiCtx_MetroFactory_Companion_init_1_prog 2 st
          | _, _ => smfHooks1.stepInvokeSpecial st cls method desc
        | _ => smfHooks1.stepInvokeSpecial st cls method desc }

/-- Level 3 hooks: dispatch `$MetroFactory$Companion.create` and `.newInstance`
    directly to lifted bytecode. -/
def smfHooks3 : Jvm.JvmHooks SmfExt Unit :=
  { smfHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 AlgorithmImplementationUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;" =>
          smfCallRet smfHooks2 60 AlgorithmImplementationUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 CellShapeConfigUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;" =>
          smfCallRet smfHooks2 60 CellShapeConfigUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 CellStatePreviewUi_MetroFactory_Companion_create_prog 2 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;" =>
          smfCallRet smfHooks2 60 CellStatePreviewUi_MetroFactory_Companion_newInstance_prog 2 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 CellStatePruningPeriodUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;" =>
          smfCallRet smfHooks2 60 CellStatePruningPeriodUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;" =>
          smfCallRet smfHooks2 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 DarkThemeConfigUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;" =>
          smfCallRet smfHooks2 60 DarkThemeConfigUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 DisableAGSLUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;" =>
          smfCallRet smfHooks2 60 DisableAGSLUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 DisableOpenGLUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;" =>
          smfCallRet smfHooks2 60 DisableOpenGLUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 DoNotKeepProcessUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;" =>
          smfCallRet smfHooks2 60 DoNotKeepProcessUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 EnableClipboardWatchingUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;" =>
          smfCallRet smfHooks2 60 EnableClipboardWatchingUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 EnableWindowShapeClippingUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;" =>
          smfCallRet smfHooks2 60 EnableWindowShapeClippingUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory;" =>
          smfCallRet smfHooks2 60 FullscreenSettingsDetailPane_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;" =>
          smfCallRet smfHooks2 60 FullscreenSettingsDetailPane_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory;" =>
          smfCallRet smfHooks2 60 InlineSettingsPane_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/InlineSettingsPane;" =>
          smfCallRet smfHooks2 60 InlineSettingsPane_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;" =>
          smfCallRet smfHooks2 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 PatternCollectionsUi_MetroFactory_Companion_create_prog 4 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;" =>
          smfCallRet smfHooks2 60 PatternCollectionsUi_MetroFactory_Companion_newInstance_prog 4 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory;" =>
          smfCallRet smfHooks2 180 SettingUi_MetroFactory_Companion_create_prog 17 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/SettingUi;" =>
          smfCallRet smfHooks2 180 SettingUi_MetroFactory_Companion_newInstance_prog 17 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory;" =>
          smfCallRet smfHooks2 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;" =>
          smfCallRet smfHooks2 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" =>
        match method, desc with
        | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory;" =>
          smfCallRet smfHooks2 60 CellShapeConfigUiCtx_MetroFactory_Companion_create_prog 3 st
        | "newInstance", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;)Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx;" =>
          smfCallRet smfHooks2 60 CellShapeConfigUiCtx_MetroFactory_Companion_newInstance_prog 3 st
        | _, _ => .inr none
      | _ => .inr none }

/-- Level 4 hooks: dispatch `$MetroFactory.invoke` (for `Provider.invoke` bridge methods)
    directly to lifted bytecode. -/
def smfHooks4 : Jvm.JvmHooks SmfExt Unit :=
  { smfHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;" =>
          smfCallRet smfHooks3 60 AlgorithmImplementationUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;" =>
          smfCallRet smfHooks3 60 CellShapeConfigUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;" =>
          smfCallRet smfHooks3 60 CellStatePreviewUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;" =>
          smfCallRet smfHooks3 60 CellStatePruningPeriodUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;" =>
          smfCallRet smfHooks3 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;" =>
          smfCallRet smfHooks3 60 DarkThemeConfigUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;" =>
          smfCallRet smfHooks3 60 DisableAGSLUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;" =>
          smfCallRet smfHooks3 60 DisableOpenGLUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;" =>
          smfCallRet smfHooks3 60 DoNotKeepProcessUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;" =>
          smfCallRet smfHooks3 60 EnableClipboardWatchingUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;" =>
          smfCallRet smfHooks3 60 EnableWindowShapeClippingUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane;" =>
          smfCallRet smfHooks3 60 FullscreenSettingsDetailPane_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/InlineSettingsPane;" =>
          smfCallRet smfHooks3 60 InlineSettingsPane_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;" =>
          smfCallRet smfHooks3 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;" =>
          smfCallRet smfHooks3 60 PatternCollectionsUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/SettingUi;" =>
          smfCallRet smfHooks3 180 SettingUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;" =>
          smfCallRet smfHooks3 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory" =>
        match method, desc with
        | "invoke", "()Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx;" =>
          smfCallRet smfHooks3 60 CellShapeConfigUiCtx_MetroFactory_invoke_prog 1 st
        | _, _ => .inr none
      | _ => smfHooks3.stepInvokeVirtual st cls method desc }

/-! ### Equivalence Theorems for All 18 `$MetroFactory` + `$Companion` Pairs & `CellShapeConfigUiCtx` -/

private def smfProviders (n : Nat) : List SmfVal :=
  (List.range n).map (fun i => .ext (.provider i))

private def smfExpectedFields (names : List String) : List (String × SmfVal) :=
  names.zipIdx.map (fun (f, i) => (f, .ext (.provider i)))

private def smfHasFields (jh : Jvm.JvmHeap SmfExt) (addr : Nat) (expected : List (String × SmfVal)) : Bool :=
  expected.all fun (f, v) =>
    match jh.readField? (.heapRef addr) f with
    | some (.ext (.provider a)) =>
      match v with
      | .ext (.provider b) => a == b
      | _ => false
    | _ => false

/-- Full verification of `AlgorithmImplementationUi$MetroFactory` (7 methods) and
    `AlgorithmImplementationUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem algorithmImplementationUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 AlgorithmImplementationUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 AlgorithmImplementationUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 AlgorithmImplementationUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 AlgorithmImplementationUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 AlgorithmImplementationUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 AlgorithmImplementationUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 AlgorithmImplementationUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 AlgorithmImplementationUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 AlgorithmImplementationUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 AlgorithmImplementationUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 AlgorithmImplementationUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `CellShapeConfigUi$MetroFactory` (7 methods) and
    `CellShapeConfigUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem cellShapeConfigUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 CellShapeConfigUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 CellShapeConfigUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 CellShapeConfigUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 CellShapeConfigUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 CellShapeConfigUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellShapeConfigUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellShapeConfigUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellShapeConfigUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellShapeConfigUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellShapeConfigUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 CellShapeConfigUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `CellStatePreviewUi$MetroFactory` (7 methods) and
    `CellStatePreviewUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem cellStatePreviewUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 CellStatePreviewUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 CellStatePreviewUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 CellStatePreviewUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 CellStatePreviewUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 CellStatePreviewUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellStatePreviewUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellStatePreviewUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellStatePreviewUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellStatePreviewUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellStatePreviewUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" [("$context_ThumbnailImmutableCellWindow", .ext (.provider 0))]], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 CellStatePreviewUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" [("$context_ThumbnailImmutableCellWindow", .ext (.provider 0))]], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["$context_ThumbnailImmutableCellWindow"]) = true) := by
  jvm_prove

/-- Full verification of `CellStatePruningPeriodUi$MetroFactory` (7 methods) and
    `CellStatePruningPeriodUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem cellStatePruningPeriodUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 CellStatePruningPeriodUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 CellStatePruningPeriodUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 CellStatePruningPeriodUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 CellStatePruningPeriodUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 CellStatePruningPeriodUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellStatePruningPeriodUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellStatePruningPeriodUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellStatePruningPeriodUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellStatePruningPeriodUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellStatePruningPeriodUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 CellStatePruningPeriodUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `ClipboardWatchingOnboardingCompletedUi$MetroFactory` (7 methods) and
    `ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem clipboardWatchingOnboardingCompletedUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 ClipboardWatchingOnboardingCompletedUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 ClipboardWatchingOnboardingCompletedUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 ClipboardWatchingOnboardingCompletedUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `DarkThemeConfigUi$MetroFactory` (7 methods) and
    `DarkThemeConfigUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem darkThemeConfigUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 DarkThemeConfigUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 DarkThemeConfigUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 DarkThemeConfigUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 DarkThemeConfigUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 DarkThemeConfigUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DarkThemeConfigUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DarkThemeConfigUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DarkThemeConfigUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DarkThemeConfigUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DarkThemeConfigUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 DarkThemeConfigUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `DisableAGSLUi$MetroFactory` (7 methods) and
    `DisableAGSLUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem disableAGSLUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 DisableAGSLUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 DisableAGSLUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 DisableAGSLUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 DisableAGSLUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 DisableAGSLUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DisableAGSLUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DisableAGSLUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DisableAGSLUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DisableAGSLUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DisableAGSLUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 DisableAGSLUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `DisableOpenGLUi$MetroFactory` (7 methods) and
    `DisableOpenGLUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem disableOpenGLUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 DisableOpenGLUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 DisableOpenGLUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 DisableOpenGLUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 DisableOpenGLUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 DisableOpenGLUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DisableOpenGLUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DisableOpenGLUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DisableOpenGLUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DisableOpenGLUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DisableOpenGLUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 DisableOpenGLUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `DoNotKeepProcessUi$MetroFactory` (7 methods) and
    `DoNotKeepProcessUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem doNotKeepProcessUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 DoNotKeepProcessUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 DoNotKeepProcessUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 DoNotKeepProcessUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 DoNotKeepProcessUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 DoNotKeepProcessUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DoNotKeepProcessUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DoNotKeepProcessUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 DoNotKeepProcessUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DoNotKeepProcessUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 DoNotKeepProcessUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 DoNotKeepProcessUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `EnableClipboardWatchingUi$MetroFactory` (7 methods) and
    `EnableClipboardWatchingUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem enableClipboardWatchingUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 EnableClipboardWatchingUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 EnableClipboardWatchingUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 EnableClipboardWatchingUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 EnableClipboardWatchingUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 EnableClipboardWatchingUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 EnableClipboardWatchingUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 EnableClipboardWatchingUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 EnableClipboardWatchingUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 EnableClipboardWatchingUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 EnableClipboardWatchingUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 EnableClipboardWatchingUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `EnableWindowShapeClippingUi$MetroFactory` (7 methods) and
    `EnableWindowShapeClippingUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem enableWindowShapeClippingUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 EnableWindowShapeClippingUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 EnableWindowShapeClippingUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 EnableWindowShapeClippingUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 EnableWindowShapeClippingUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 EnableWindowShapeClippingUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 EnableWindowShapeClippingUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 EnableWindowShapeClippingUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 EnableWindowShapeClippingUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 EnableWindowShapeClippingUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 EnableWindowShapeClippingUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 EnableWindowShapeClippingUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `FullscreenSettingsDetailPane$MetroFactory` (7 methods) and
    `FullscreenSettingsDetailPane$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem fullscreenSettingsDetailPane_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 FullscreenSettingsDetailPane_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 FullscreenSettingsDetailPane_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 FullscreenSettingsDetailPane_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 FullscreenSettingsDetailPane_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 FullscreenSettingsDetailPane_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 FullscreenSettingsDetailPane_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 FullscreenSettingsDetailPane_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 FullscreenSettingsDetailPane_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 FullscreenSettingsDetailPane_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 FullscreenSettingsDetailPane_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" [("$context_SettingUi", .ext (.provider 0)), ("$context_PatternCollectionRepository", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 FullscreenSettingsDetailPane_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" [("$context_SettingUi", .ext (.provider 0)), ("$context_PatternCollectionRepository", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["$context_SettingUi", "$context_PatternCollectionRepository"]) = true) := by
  jvm_prove

/-- Full verification of `InlineSettingsPane$MetroFactory` (7 methods) and
    `InlineSettingsPane$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem inlineSettingsPane_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 InlineSettingsPane_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 InlineSettingsPane_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 InlineSettingsPane_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 InlineSettingsPane_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 InlineSettingsPane_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 InlineSettingsPane_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 InlineSettingsPane_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 InlineSettingsPane_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 InlineSettingsPane_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 InlineSettingsPane_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("$context_SettingUi", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 InlineSettingsPane_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("$context_SettingUi", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "$context_SettingUi"]) = true) := by
  jvm_prove

/-- Full verification of `PatternCollectionsSynchronizationPeriodUi$MetroFactory` (7 methods) and
    `PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem patternCollectionsSynchronizationPeriodUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 PatternCollectionsSynchronizationPeriodUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 PatternCollectionsSynchronizationPeriodUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 PatternCollectionsSynchronizationPeriodUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 PatternCollectionsSynchronizationPeriodUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `PatternCollectionsUi$MetroFactory` (7 methods) and
    `PatternCollectionsUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem patternCollectionsUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 PatternCollectionsUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 PatternCollectionsUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 PatternCollectionsUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 PatternCollectionsUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 PatternCollectionsUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2)), (4, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 PatternCollectionsUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 PatternCollectionsUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1)), (2, .ext (.provider 2))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 PatternCollectionsUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 PatternCollectionsUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1)), (2, .ext (.provider 2))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 PatternCollectionsUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" [("patternCollectionRepository", .ext (.provider 0)), ("$context_Clock", .ext (.provider 1)), ("$context_TimeZoneHolder", .ext (.provider 2))]], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 PatternCollectionsUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" [("patternCollectionRepository", .ext (.provider 0)), ("$context_Clock", .ext (.provider 1)), ("$context_TimeZoneHolder", .ext (.provider 2))]], statics := [("com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["patternCollectionRepository", "$context_Clock", "$context_TimeZoneHolder"]) = true) := by
  jvm_prove

/-- Full verification of `SettingUi$MetroFactory` (7 methods) and
    `SettingUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem settingUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 SettingUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 SettingUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 SettingUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 120 SettingUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2)), (4, .ext (.provider 3)), (5, .ext (.provider 4)), (6, .ext (.provider 5)), (7, .ext (.provider 6)), (8, .ext (.provider 7)), (9, .ext (.provider 8)), (10, .ext (.provider 9)), (11, .ext (.provider 10)), (12, .ext (.provider 11)), (13, .ext (.provider 12)), (14, .ext (.provider 13)), (15, .ext (.provider 14)), (16, .ext (.provider 15))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 120 SettingUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2)), (4, .ext (.provider 3)), (5, .ext (.provider 4)), (6, .ext (.provider 5)), (7, .ext (.provider 6)), (8, .ext (.provider 7)), (9, .ext (.provider 8)), (10, .ext (.provider 9)), (11, .ext (.provider 10)), (12, .ext (.provider 11)), (13, .ext (.provider 12)), (14, .ext (.provider 13)), (15, .ext (.provider 14)), (16, .ext (.provider 15)), (17, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 180 SettingUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2)), (4, .ext (.provider 3)), (5, .ext (.provider 4)), (6, .ext (.provider 5)), (7, .ext (.provider 6)), (8, .ext (.provider 7)), (9, .ext (.provider 8)), (10, .ext (.provider 9)), (11, .ext (.provider 10)), (12, .ext (.provider 11)), (13, .ext (.provider 12)), (14, .ext (.provider 13)), (15, .ext (.provider 14)), (16, .ext (.provider 15))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 180 SettingUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1)), (2, .ext (.provider 2)), (3, .ext (.provider 3)), (4, .ext (.provider 4)), (5, .ext (.provider 5)), (6, .ext (.provider 6)), (7, .ext (.provider 7)), (8, .ext (.provider 8)), (9, .ext (.provider 9)), (10, .ext (.provider 10)), (11, .ext (.provider 11)), (12, .ext (.provider 12)), (13, .ext (.provider 13)), (14, .ext (.provider 14)), (15, .ext (.provider 15))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 180 SettingUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .ext (.provider 2)), (4, .ext (.provider 3)), (5, .ext (.provider 4)), (6, .ext (.provider 5)), (7, .ext (.provider 6)), (8, .ext (.provider 7)), (9, .ext (.provider 8)), (10, .ext (.provider 9)), (11, .ext (.provider 10)), (12, .ext (.provider 11)), (13, .ext (.provider 12)), (14, .ext (.provider 13)), (15, .ext (.provider 14)), (16, .ext (.provider 15))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 180 SettingUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1)), (2, .ext (.provider 2)), (3, .ext (.provider 3)), (4, .ext (.provider 4)), (5, .ext (.provider 5)), (6, .ext (.provider 6)), (7, .ext (.provider 7)), (8, .ext (.provider 8)), (9, .ext (.provider 9)), (10, .ext (.provider 10)), (11, .ext (.provider 11)), (12, .ext (.provider 12)), (13, .ext (.provider 13)), (14, .ext (.provider 14)), (15, .ext (.provider 15))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 180 SettingUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1)), ("$context_AlgorithmImplementationUi", .ext (.provider 2)), ("$context_CellStatePreviewUi", .ext (.provider 3)), ("$context_DarkThemeConfigUi", .ext (.provider 4)), ("$context_CellShapeConfigUi", .ext (.provider 5)), ("$context_SynchronizePatternCollectionsOnMeteredNetworkUi", .ext (.provider 6)), ("$context_PatternCollectionsSynchronizationPeriodUi", .ext (.provider 7)), ("$context_PatternCollectionsUi", .ext (.provider 8)), ("$context_DisableAGSLUi", .ext (.provider 9)), ("$context_DisableOpenGLUi", .ext (.provider 10)), ("$context_DoNotKeepProcessUi", .ext (.provider 11)), ("$context_EnableClipboardWatchingUi", .ext (.provider 12)), ("$context_ClipboardWatchingOnboardingCompletedUi", .ext (.provider 13)), ("$context_EnableWindowShapeClippingUi", .ext (.provider 14)), ("$context_CellStatePruningPeriodUi", .ext (.provider 15))]], statics := [("com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 180 SettingUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1)), ("$context_AlgorithmImplementationUi", .ext (.provider 2)), ("$context_CellStatePreviewUi", .ext (.provider 3)), ("$context_DarkThemeConfigUi", .ext (.provider 4)), ("$context_CellShapeConfigUi", .ext (.provider 5)), ("$context_SynchronizePatternCollectionsOnMeteredNetworkUi", .ext (.provider 6)), ("$context_PatternCollectionsSynchronizationPeriodUi", .ext (.provider 7)), ("$context_PatternCollectionsUi", .ext (.provider 8)), ("$context_DisableAGSLUi", .ext (.provider 9)), ("$context_DisableOpenGLUi", .ext (.provider 10)), ("$context_DoNotKeepProcessUi", .ext (.provider 11)), ("$context_EnableClipboardWatchingUi", .ext (.provider 12)), ("$context_ClipboardWatchingOnboardingCompletedUi", .ext (.provider 13)), ("$context_EnableWindowShapeClippingUi", .ext (.provider 14)), ("$context_CellStatePruningPeriodUi", .ext (.provider 15))]], statics := [("com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences", "$context_AlgorithmImplementationUi", "$context_CellStatePreviewUi", "$context_DarkThemeConfigUi", "$context_CellShapeConfigUi", "$context_SynchronizePatternCollectionsOnMeteredNetworkUi", "$context_PatternCollectionsSynchronizationPeriodUi", "$context_PatternCollectionsUi", "$context_DisableAGSLUi", "$context_DisableOpenGLUi", "$context_DoNotKeepProcessUi", "$context_EnableClipboardWatchingUi", "$context_ClipboardWatchingOnboardingCompletedUi", "$context_EnableWindowShapeClippingUi", "$context_CellStatePruningPeriodUi"]) = true) := by
  jvm_prove

/-- Full verification of `SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory` (7 methods) and
    `SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem synchronizePatternCollectionsOnMeteredNetworkUi_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" []], statics := [("com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 SynchronizePatternCollectionsOnMeteredNetworkUi_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory$Companion" [], .instance "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]], statics := [("com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        smfHasFields st.jvmHeap 2 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) := by
  jvm_prove

/-- Full verification of `CellShapeConfigUiCtx` (4 methods), `CellShapeConfigUiCtx$Companion`
    (2 methods), `CellShapeConfigUiCtx$MetroFactory` (7 methods), and
    `CellShapeConfigUiCtx$MetroFactory$Companion` (4 methods) over real lifted bytecode. -/
theorem cellShapeConfigUiCtx_and_metroFactory_equiv :
    (∃ st, Jvm.runJvmRes smfHooks2 30 CellShapeConfigUiCtx_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 CellShapeConfigUiCtx_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 CellShapeConfigUiCtx_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 CellShapeConfigUiCtx_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.prefsHolder 10)), (2, .ext (.composeLifePrefs 20))]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx" []] })) = some (.unit, st) ∧
        st.jvmHeap.readField? (.heapRef 0) "preferencesHolder" = some (.ext (.prefsHolder 10)) ∧
        st.jvmHeap.readField? (.heapRef 0) "composeLifePreferences" = some (.ext (.composeLifePrefs 20))) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 CellShapeConfigUiCtx_getPreferencesHolder_ComposeLife_ui_settings_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx"
          [("preferencesHolder", .ext (.prefsHolder 10)), ("composeLifePreferences", .ext (.composeLifePrefs 20))]] })) =
        some (.ext (.prefsHolder 10), st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 CellShapeConfigUiCtx_getComposeLifePreferences_ComposeLife_ui_settings_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx"
          [("preferencesHolder", .ext (.prefsHolder 10)), ("composeLifePreferences", .ext (.composeLifePrefs 20))]] })) =
        some (.ext (.composeLifePrefs 20), st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 30 CellShapeConfigUiCtx_MetroFactory_clinit_prog
        (smfInitState []) = some (.unit, st) ∧
        st.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory" "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 20 CellShapeConfigUiCtx_MetroFactory_Companion_init_prog
        (smfInitState [(0, .heapRef 0)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 20 CellShapeConfigUiCtx_MetroFactory_Companion_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .null)] ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" []] })) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes smfHooks0 40 CellShapeConfigUiCtx_MetroFactory_init_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks1 40 CellShapeConfigUiCtx_MetroFactory_init_1_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1)), (3, .null)]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory" []] })) = some (.unit, st) ∧
        smfHasFields st.jvmHeap 0 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellShapeConfigUiCtx_MetroFactory_Companion_create_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.provider 0)), (2, .ext (.provider 1))]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellShapeConfigUiCtx_MetroFactory_create_prog
        (smfInitState [(0, .ext (.provider 0)), (1, .ext (.provider 1))]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" []],
              statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        smfHasFields st.jvmHeap 1 (smfExpectedFields ["preferencesHolder", "composeLifePreferences"]) = true) ∧
    (∃ st, Jvm.runJvmRes smfHooks2 60 CellShapeConfigUiCtx_MetroFactory_Companion_newInstance_prog
        (smfInitState [(0, .heapRef 0), (1, .ext (.prefsHolder 10)), (2, .ext (.composeLifePrefs 20))]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" []] })) = some (.heapRef 1, st) ∧
        st.jvmHeap.readField? (.heapRef 1) "preferencesHolder" = some (.ext (.prefsHolder 10)) ∧
        st.jvmHeap.readField? (.heapRef 1) "composeLifePreferences" = some (.ext (.composeLifePrefs 20))) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellShapeConfigUiCtx_MetroFactory_newInstance_prog
        (smfInitState [(0, .ext (.prefsHolder 10)), (1, .ext (.composeLifePrefs 20))]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" []],
              statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 1, st) ∧
        st.jvmHeap.readField? (.heapRef 1) "preferencesHolder" = some (.ext (.prefsHolder 10)) ∧
        st.jvmHeap.readField? (.heapRef 1) "composeLifePreferences" = some (.ext (.composeLifePrefs 20))) ∧
    (∃ st, Jvm.runJvmRes smfHooks3 60 CellShapeConfigUiCtx_MetroFactory_invoke_prog
        (smfInitState [(0, .heapRef 1)]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" [],
                .instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory"
                  [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]],
              statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        st.jvmHeap.readField? (.heapRef 2) "preferencesHolder" = some (.ext (.prefsHolder 10)) ∧
        st.jvmHeap.readField? (.heapRef 2) "composeLifePreferences" = some (.ext (.composeLifePrefs 20))) ∧
    (∃ st, Jvm.runJvmRes smfHooks4 60 CellShapeConfigUiCtx_MetroFactory_invoke_1_prog
        (smfInitState [(0, .heapRef 1)]
          ({ objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory$Companion" [],
                .instance "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory"
                  [("preferencesHolder", .ext (.provider 0)), ("composeLifePreferences", .ext (.provider 1))]],
              statics := [("com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx$MetroFactory", "Companion", .heapRef 0)] })) = some (.heapRef 2, st) ∧
        st.jvmHeap.readField? (.heapRef 2) "preferencesHolder" = some (.ext (.prefsHolder 10)) ∧
        st.jvmHeap.readField? (.heapRef 2) "composeLifePreferences" = some (.ext (.composeLifePrefs 20))) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
