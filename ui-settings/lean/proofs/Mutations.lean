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

import models.QuickAccessSettingHeaderUiModel
import models.SettingsControlsUiModel
import ComposeJvmSemantics

namespace UiSettings.Mutations
open UiSettings.QuickAccessSettingHeaderUiModel
open UiSettings.SettingsControlsUiModel
open ComposeJvm

/-- Dropping the content description from the favorite icon violates `allInteractiveNodesAccessible`. -/
theorem mutation_missing_content_description_fails_accessibility :
    UiNode.allInteractiveNodesAccessible
      [.iconToggleButton true "setIsFavorite" [] [.icon "Icons.Filled.Bookmark" none []]] = false := rfl

/-- Omitting the open-in-settings button when callback is present violates `openInSettings_iff`. -/
theorem mutation_omitted_openInSettings_detectable :
    UiNode.hasIconWithDesc "Icons.Filled.OpenInFull" "OpenInSettings"
      (quickAccessHeaderUi false "setIsFavorite" none) ≠ (some "onOpen").isSome := by
  decide

/-- Mutant (`BooleanSettings`): reading `getDisableOpenGL` instead of `getDisableAGSL` when the two
    preferences differ produces the wrong boolean result. -/
theorem mutation_booleanSettings_swappedPref_detectable :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit (Bool × Bool)) :=
      mkComposeHooks
        (userInvokeVirtual := fun st cls method _ _ =>
          match cls, method with
          | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableAGSL" =>
            some (some (.i32 (if st.heap.user.1 then 1 else 0)), st.jvmHeap, st.heap)
          | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getDisableOpenGL" =>
            some (some (.i32 (if st.heap.user.2 then 1 else 0)), st.jvmHeap, st.heap)
          | _, _ => none)
    let goodProg : List Jvm.JvmInstr :=
      [.aload 0,
       .invokevirtual "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" "getDisableAGSL" "()Z",
       .ireturn]
    let swappedProg : List Jvm.JvmInstr :=
      [.aload 0,
       .invokevirtual "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" "getDisableOpenGL" "()Z",
       .ireturn]
    let st := initComposeState [(0, .ext .unitObj)] { user := (true, false) }
    Jvm.runJvm hooks 10 goodProg st = some (.i32 1) ∧
    Jvm.runJvm hooks 10 swappedProg st = some (.i32 0) :=
  ⟨rfl, rfl⟩

/-- Mutant (`SettingsControls`): swapping `AlgorithmChoice.hashLife` with `AlgorithmChoice.naive`
    changes the emitted `TextFieldDropdown` node. -/
theorem mutation_settingsControls_swappedChoice_detectable :
    algorithmImplementationUiTree .hashLife ≠ algorithmImplementationUiTree .naive ∧
    darkThemeConfigUiTree .dark ≠ darkThemeConfigUiTree .light ∧
    enableClipboardWatchingUiTree true ≠ enableClipboardWatchingUiTree false := by
  refine ⟨?_, ?_, ?_⟩ <;> (intro h; simp [algorithmImplementationUiTree, darkThemeConfigUiTree,
    enableClipboardWatchingUiTree, AlgorithmChoice.optionName, DarkThemeChoice.optionName] at h)

/-- Mutant (`FullscreenSettingsPane`): failing child slot fails closed (`none`) in bytecode execution. -/
theorem mutation_fullscreenPane_failingSlot_failsClosed :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks (invokeComposableLambda := fun _ _ _ _ _ => none)
    let prog : List Jvm.JvmInstr :=
      [.aload 0, .aload 1, .iconst 0,
       .invokeinterface "kotlin/jvm/functions/Function2" "invoke" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
       .areturn]
    Jvm.runJvmRes hooks 10 prog (initComposeState [(0, .ext (.lambda "slot" 0 2)), (1, .ext .composer)]) = none := rfl

end UiSettings.Mutations
