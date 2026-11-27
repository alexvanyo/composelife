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

/-- Domain heap for `CrossfadeKt`. -/
structure CrossfadeUserHeap where
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev CrossfadeExt := ComposeExt CrossfadeUserExt
abbrev CrossfadeHeap := ComposeHeap CrossfadeUserExt CrossfadeUserHeap
abbrev CrossfadeVal := Jvm.JvmVal CrossfadeExt

private def crossfadeLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/CrossfadeKt.Crossfade$lambda$0$0:(Ljava/lang/Object;)Ljava/lang/Object;"

private def crossfadeLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/CrossfadeKt.Crossfade$lambda$1:(Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function3;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def crossfadeUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent" => some 13
  | "com/alexvanyo/composelife/ui/util/CrossfadeKt", "Crossfade" => some 7
  | "LambdaMetafactory", m =>
    if m == crossfadeLam00Sig then some 0
    else if m == crossfadeLam1Sig then some 6
    else none
  | _, _ => none

/-- Compose JVM hooks for `CrossfadeKt`: records `AnimatedContent` delegation and `animateInternalContentSizeChanges`. -/
def crossfadeHooks : Jvm.JvmHooks CrossfadeExt CrossfadeHeap :=
  mkComposeHooks
    (userArity := crossfadeUserArity)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetState lbl)), modVal, _, _, _, _, animSizeVal, contentKeyVal, _, contentVal, _, _, _] =>
        let props :=
          [ ("target", lbl),
            ("animateInternalContentSizeChanges", if extractBool animSizeVal then "true" else "false"),
            ("contentKey", (extractStr? contentKeyVal).getD ""),
            ("content", (extractStr? contentVal).getD "") ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "AnimatedContent" props (extractMods modVal) []))
      | "com/alexvanyo/composelife/ui/util/CrossfadeKt", "Crossfade", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

/-- UI Theorem 1: `Crossfade` delegates to `AnimatedContent` with `animateInternalContentSizeChanges = false`
    and uses the default identity `contentKey` when omitted (`defaultMask = 4`). -/
theorem crossfade_delegates_to_animatedContent_equiv (useDefaultKey : Bool) :
    let keyArg : CrossfadeVal := if useDefaultKey then .null else .ext (.lambda "customKey" 0)
    let defMask : UInt32 := if useDefaultKey then 4 else 0
    let expectedKey : String := if useDefaultKey then crossfadeLam00Sig else "customKey"
    ∃ endSt,
      Jvm.runJvmRes crossfadeHooks 250 CrossfadeKt_Crossfade_prog
        (initComposeState
          [(0, .ext (.user (.targetState "S"))), (1, .ext (.modifier [])),
           (2, keyArg), (3, .ext (.lambda "content" 0)),
           (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "AnimatedContent"
          [("target", "S"), ("animateInternalContentSizeChanges", "false"),
           ("contentKey", expectedKey), ("content", "content")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases useDefaultKey <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- UI Theorem 2: `Crossfade`'s default `contentKey` lambda (`lambda$0$0`) is the exact identity function,
    and `updateScope` (`lambda$1`) re-invokes `Crossfade`. -/
theorem crossfade_defaultKey_and_recompose_equiv (v : CrossfadeVal) :
    Jvm.runJvm crossfadeHooks 10 CrossfadeKt_Crossfade_lambda_0_0_prog (initComposeState [(0, v)]) = some v ∧
    (∃ endSt,
      Jvm.runJvmRes crossfadeHooks 30 CrossfadeKt_Crossfade_lambda_1_prog
        (initComposeState
          [(0, .ext (.user (.targetState "S"))), (1, .ext (.modifier [])),
           (2, .ext (.lambda "customKey" 0)), (3, .ext (.lambda "content" 0)),
           (4, .i32 0), (5, .i32 0), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) :=
  ⟨rfl, ⟨_, rfl, rfl⟩⟩

end UiCommon.KotlinJvmVerification
