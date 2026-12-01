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

/-- Domain extension for `EdgeToEdgeDialog_nonAndroidKt`. -/
inductive DialogUserExt where
  | dialogProps (tag : String)
  deriving DecidableEq, Repr, Inhabited

abbrev DialogExt := ComposeExt DialogUserExt
abbrev DialogHeap := ComposeHeap DialogUserExt Unit
abbrev DialogVal := Jvm.JvmVal DialogExt

/-- Compose JVM hooks for `EdgeToEdgeDialog_nonAndroidKt`, failing closed on malformed arguments
    and capturing full `recordRecompose` arguments. -/
def dialogHooks : Jvm.JvmHooks DialogExt DialogHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "androidx/compose/ui/window/DialogProperties", "<init>" =>
        some (some (.ext (.user (.dialogProps "default"))), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/window/Dialog_skikoKt", "Dialog",
          [onDismissVal, .ext (.user (.dialogProps propsTag)), contentVal, _, _, _] =>
        match extractStr? onDismissVal, extractStr? contentVal with
        | some dismissStr, some contentStr =>
          let props :=
            [ ("onDismissRequest", dismissStr),
              ("properties", propsTag),
              ("content", contentStr) ]
          some (none, st.jvmHeap, emitNode st.heap (.custom "Dialog" props [] []))
        | _, _ => none
      | "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt", "PlatformEdgeToEdgeDialog", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- UI Theorem 1: `PlatformEdgeToEdgeDialog` delegates to `Dialog(onDismissRequest, properties, content)`
    with default `DialogProperties` when `defaultMask = 2` and explicit properties when `defaultMask = 0`. -/
theorem edgeToEdgeDialog_delegation_equiv (useDefaultProps : Bool) :
    let propsArg : DialogVal := if useDefaultProps then .null else .ext (.user (.dialogProps "custom"))
    let defMask : UInt32 := if useDefaultProps then 2 else 0
    let expectedProps : String := if useDefaultProps then "default" else "custom"
    ∃ endSt,
      Jvm.runJvmRes dialogHooks 180 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog
        (initComposeState
          [(0, .ext (.lambda "onDismiss" 0)), (1, propsArg),
           (2, .ext (.lambda "dialogContent" 0)),
           (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "Dialog"
          [("onDismissRequest", "onDismiss"), ("properties", expectedProps), ("content", "dialogContent")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases useDefaultProps <;> exact runComposeUi_ui_and_updateScope (sk := false) rfl rfl

/-- UI Theorem 2: `updateScope` lambda (`lambda$0`) re-invokes `PlatformEdgeToEdgeDialog` forwarding exact
    parameters, `updateChangedFlags(changed ||| 1)`, and `$default`. -/
theorem edgeToEdgeDialog_recompose_equiv (propsTag : String) (changed defMask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes dialogHooks 30 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_lambda_0_prog
        (initComposeState
          [(0, .ext (.lambda "onDismiss" 0)), (1, .ext (.user (.dialogProps propsTag))),
           (2, .ext (.lambda "dialogContent" 0)), (3, .i32 changed), (4, .i32 defMask), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.lambda "onDismiss" 0), .ext (.user (.dialogProps propsTag)),
          .ext (.lambda "dialogContent" 0), .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]] :=
  ⟨_, rfl, rfl, rfl⟩

end UiCommon.KotlinJvmVerification
