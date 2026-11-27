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

/-- Domain heap for `EdgeToEdgeDialog_nonAndroidKt`. -/
structure DialogUserHeap where
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev DialogExt := ComposeExt DialogUserExt
abbrev DialogHeap := ComposeHeap DialogUserExt DialogUserHeap
abbrev DialogVal := Jvm.JvmVal DialogExt

private def dialogLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt.PlatformEdgeToEdgeDialog$lambda$0:(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/window/DialogProperties;Lkotlin/jvm/functions/Function2;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def dialogUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "androidx/compose/ui/window/DialogProperties", "<init>" => some 5
  | "androidx/compose/ui/window/Dialog_skikoKt", "Dialog" => some 6
  | "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt", "PlatformEdgeToEdgeDialog" => some 6
  | "LambdaMetafactory", m => if m == dialogLam0Sig then some 5 else none
  | _, _ => none

/-- Compose JVM hooks for `EdgeToEdgeDialog_nonAndroidKt`. -/
def dialogHooks : Jvm.JvmHooks DialogExt DialogHeap :=
  mkComposeHooks
    (userArity := dialogUserArity)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "androidx/compose/ui/window/DialogProperties", "<init>" =>
        some (some (.ext (.user (.dialogProps "default"))), st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/window/Dialog_skikoKt", "Dialog",
          [onDismissVal, propsVal, contentVal, _, _, _] =>
        let propsTag := match propsVal with | .ext (.user (.dialogProps t)) => t | _ => ""
        let props :=
          [ ("onDismissRequest", (extractStr? onDismissVal).getD ""),
            ("properties", propsTag),
            ("content", (extractStr? contentVal).getD "") ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "Dialog" props [] []))
      | "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt", "PlatformEdgeToEdgeDialog", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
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

/-- UI Theorem 2: `updateScope` lambda (`lambda$0`) re-invokes `PlatformEdgeToEdgeDialog`. -/
theorem edgeToEdgeDialog_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes dialogHooks 30 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_lambda_0_prog
        (initComposeState
          [(0, .ext (.lambda "onDismiss" 0)), (1, .ext (.user (.dialogProps "custom"))),
           (2, .ext (.lambda "dialogContent" 0)), (3, .i32 0), (4, .i32 0), (5, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

end UiCommon.KotlinJvmVerification
