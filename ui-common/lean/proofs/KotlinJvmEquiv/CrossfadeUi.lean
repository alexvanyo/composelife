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

/-- Domain extension for `CrossfadeKt` Compose UI bytecode verification.
    `.targetState label` models `TargetState.Single<String>(current = label)` (a `data class` over `String`);
    `.payload id` models an arbitrary opaque `java/lang/Object` whose `Object.equals` is unmodeled. -/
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
    (userEqualsModeled := fun
      | .targetState _ => true
      | .payload _ => false)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetState lbl)), modVal, _, _, _, _, animSizeVal, contentKeyVal, _, contentVal,
            .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 641) != 0 then none
        else
          let animSize? : Option Bool :=
            if (dfltMask &&& 64) != 0 then some true else extractBool? animSizeVal
          match extractDefaultedMods? dfltMask 2 modVal, animSize?,
              extractStr? contentKeyVal, extractStr? contentVal with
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

private def crossfadeInitState (label : String) (useDefaultKey : Bool)
    (hp : CrossfadeHeap := { user := () }) (jh : Jvm.JvmHeap CrossfadeExt := {}) :
    Jvm.JvmState CrossfadeExt CrossfadeHeap :=
  let keyArg : CrossfadeVal := if useDefaultKey then .null else .ext (.lambda "customKey" 0)
  let defMask : UInt32 := if useDefaultKey then 4 else 0
  initComposeState
    [(0, .ext (.user (.targetState label))), (1, .ext (.modifier [])),
     (2, keyArg), (3, .ext (.lambda "content" 0)),
     (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]
    hp jh

private def runCrossfadeSkip (useDefaultKey : Bool) :
    Option (CrossfadeVal × CrossfadeVal × Bool × List UiNode) :=
  match Jvm.runJvmResFast crossfadeHooks 250 CrossfadeKt_Crossfade_prog 0
      CrossfadeKt_Crossfade_prog (crossfadeInitState "stateA" useDefaultKey) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast crossfadeHooks 250 CrossfadeKt_Crossfade_prog 0
        CrossfadeKt_Crossfade_prog
        (crossfadeInitState "stateA" useDefaultKey (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

/-- UI Theorem 2: Slot-table recomposition skipping soundness for `Crossfade`. -/
theorem crossfade_skipping_soundness (useDefaultKey : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes crossfadeHooks 250 CrossfadeKt_Crossfade_prog
        (crossfadeInitState "stateA" useDefaultKey) = some (.unit, st1) ∧
      Jvm.runJvmRes crossfadeHooks 250 CrossfadeKt_Crossfade_prog
        (crossfadeInitState "stateA" useDefaultKey (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  have heval : runCrossfadeSkip useDefaultKey = some (.unit, .unit, true, []) := by
    cases useDefaultKey <;> rfl
  unfold runCrossfadeSkip at heval
  cases h1 : Jvm.runJvmResFast crossfadeHooks 250 CrossfadeKt_Crossfade_prog 0
      CrossfadeKt_Crossfade_prog (crossfadeInitState "stateA" useDefaultKey) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast crossfadeHooks 250 CrossfadeKt_Crossfade_prog 0
          CrossfadeKt_Crossfade_prog
          (crossfadeInitState "stateA" useDefaultKey (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk, hn⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk, hn⟩

/-- UI Theorem 3: `Crossfade`'s default `contentKey` lambda (`lambda$0$0`) is the exact identity function,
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
