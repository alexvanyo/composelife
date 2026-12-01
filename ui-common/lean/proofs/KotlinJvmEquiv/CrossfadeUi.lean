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
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification
open UiCommon.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000

/-- Domain extension for `CrossfadeKt` Compose UI bytecode verification. -/
inductive CrossfadeUserExt where
  | targetState (label : String)
  | payload (id : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev CrossfadeExt := ComposeExt CrossfadeUserExt
abbrev CrossfadeHeap := ComposeHeap CrossfadeUserExt Unit
abbrev CrossfadeVal := Jvm.JvmVal CrossfadeExt

private def crossfadeLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/CrossfadeKt.Crossfade$lambda$0$0:(Ljava/lang/Object;)Ljava/lang/Object;"

/-- Compose JVM hooks for `CrossfadeKt`: records `AnimatedContent` delegation and `animateInternalContentSizeChanges`,
    failing closed on invalid argument shapes and capturing full `recordRecompose` arguments. -/
def crossfadeHooks : Jvm.JvmHooks CrossfadeExt CrossfadeHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetState lbl)), modVal, _, _, _, _, animSizeVal, contentKeyVal, _, contentVal, _, _, _] =>
        match extractMods? modVal, extractBool? animSizeVal, extractStr? contentKeyVal, extractStr? contentVal with
        | some ms, some animSize, some keyStr, some contentStr =>
          let props :=
            [ ("target", lbl),
              ("animateInternalContentSizeChanges", if animSize then "true" else "false"),
              ("contentKey", keyStr),
              ("content", contentStr) ]
          some (none, st.jvmHeap, emitNode st.heap (.custom "AnimatedContent" props ms []))
        | _, _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/CrossfadeKt", "Crossfade", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- UI Theorem 1: `Crossfade` delegates to `AnimatedContent` with `animateInternalContentSizeChanges = false`
    and uses the default identity `contentKey` when omitted (`defaultMask = 4`), quantified over symbolic `label`. -/
theorem crossfade_delegates_to_animatedContent_equiv (label : String) (useDefaultKey : Bool) :
    let keyArg : CrossfadeVal := if useDefaultKey then .null else .ext (.lambda "customKey" 0)
    let defMask : UInt32 := if useDefaultKey then 4 else 0
    let expectedKey : String := if useDefaultKey then crossfadeLam00Sig else "customKey"
    ∃ endSt,
      Jvm.runJvmRes crossfadeHooks 250 CrossfadeKt_Crossfade_prog
        (initComposeState
          [(0, .ext (.user (.targetState label))), (1, .ext (.modifier [])),
           (2, keyArg), (3, .ext (.lambda "content" 0)),
           (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "AnimatedContent"
          [("target", label), ("animateInternalContentSizeChanges", "false"),
           ("contentKey", expectedKey), ("content", "content")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases useDefaultKey <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- UI Theorem 2: `Crossfade`'s default `contentKey` lambda (`lambda$0$0`) is the exact identity function,
    and `updateScope` (`lambda$1`) re-invokes `Crossfade` forwarding exact parameters,
    `updateChangedFlags(changed ||| 1)`, and `$default`. -/
theorem crossfade_defaultKey_and_recompose_equiv (v : CrossfadeVal) (label : String) (changed defMask : UInt32) :
    Jvm.runJvm crossfadeHooks 10 CrossfadeKt_Crossfade_lambda_0_0_prog (initComposeState [(0, v)]) = some v ∧
    (∃ endSt,
      Jvm.runJvmRes crossfadeHooks 30 CrossfadeKt_Crossfade_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.targetState label))), (1, .ext (.modifier [])),
           (2, .ext (.lambda "customKey" 0)), (3, .ext (.lambda "content" 0)),
           (4, .i32 changed), (5, .i32 defMask), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.user (.targetState label)), .ext (.modifier []),
          .ext (.lambda "customKey" 0), .ext (.lambda "content" 0), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) :=
  ⟨rfl, ⟨_, rfl, rfl, rfl⟩⟩

end UiCommon.KotlinJvmVerification
