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

/-- Compose JVM hooks for `EdgeToEdgeDialog_nonAndroidKt`, recording `DialogProperties.<init>` flags,
    failing closed on malformed arguments, and capturing full `recordRecompose` arguments. -/
def dialogHooks : Jvm.JvmHooks DialogExt DialogHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userEqualsModeled := fun _ => true)
    (userInvokeSpecial := fun st cls method desc args =>
      match cls, method, desc, args with
      | "androidx/compose/ui/window/DialogProperties", "<init>",
          "(ZZZILkotlin/jvm/internal/DefaultConstructorMarker;)V",
          [recv, backVal, outsideVal, platWidthVal, .i32 mask, marker] =>
        if recv.isNull || !marker.isNull then none
        else
          match extractBool? backVal, extractBool? outsideVal, extractBool? platWidthVal with
          | some b1, some b2, some b3 =>
            let back := if (mask &&& 1) != 0 then true else b1
            let outside := if (mask &&& 2) != 0 then true else b2
            let platWidth := if (mask &&& 4) != 0 then true else b3
            let bStr (b : Bool) : String := if b then "true" else "false"
            let tag := s!"default(back={bStr back},outside={bStr outside},platformWidth={bStr platWidth})"
            some (some (.ext (.user (.dialogProps tag))), st.jvmHeap, st.heap)
          | _, _, _ => none
      | "androidx/compose/ui/window/DialogProperties", "<init>", "(ZZZ)V",
          [recv, backVal, outsideVal, platWidthVal] =>
        if recv.isNull then none
        else
          match extractBool? backVal, extractBool? outsideVal, extractBool? platWidthVal with
          | some back, some outside, some platWidth =>
            let bStr (b : Bool) : String := if b then "true" else "false"
            let tag := s!"explicit(back={bStr back},outside={bStr outside},platformWidth={bStr platWidth})"
            some (some (.ext (.user (.dialogProps tag))), st.jvmHeap, st.heap)
          | _, _, _ => none
      | _, _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/window/Dialog_skikoKt", "Dialog",
          [onDismissVal, propsVal, contentVal, .ext .composer, .i32 _, .i32 dfltMask] =>
        if (dfltMask &&& 5) != 0 then none
        else
          let propsTag? : Option String :=
            if (dfltMask &&& 2) != 0 then some "default(back=true,outside=true,platformWidth=true)"
            else match propsVal with
              | .ext (.user (.dialogProps p)) => some p
              | _ => none
          match extractStr? onDismissVal, propsTag?, extractStr? contentVal with
          | some dismissStr, some propsTag, some contentStr =>
            let props :=
              [ ("onDismissRequest", dismissStr),
                ("properties", propsTag),
                ("content", contentStr) ]
            some (none, st.jvmHeap, emitNode st.heap (.custom "Dialog" props [] []))
          | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt", "PlatformEdgeToEdgeDialog", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

/-- Default `DialogProperties` tag encoding all three resolved boolean flags. -/
def defaultDialogPropsTag : String :=
  "default(back=true,outside=true,platformWidth=true)"

/-- UI Theorem 1: `PlatformEdgeToEdgeDialog` delegates to `Dialog(onDismissRequest, properties, content)`
    with default `DialogProperties(true, true, true)` when `defaultMask = 2` and explicit properties when
    `defaultMask = 0`. -/
theorem edgeToEdgeDialog_delegation_equiv (useDefaultProps : Bool) :
    let propsArg : DialogVal := if useDefaultProps then .null else .ext (.user (.dialogProps "custom"))
    let defMask : UInt32 := if useDefaultProps then 2 else 0
    let expectedProps : String := if useDefaultProps then defaultDialogPropsTag else "custom"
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

private def dialogInitState (useDefaultProps : Bool) (hp : DialogHeap := { user := () })
    (jh : Jvm.JvmHeap DialogExt := {}) : Jvm.JvmState DialogExt DialogHeap :=
  let propsArg : DialogVal := if useDefaultProps then .null else .ext (.user (.dialogProps "custom"))
  let defMask : UInt32 := if useDefaultProps then 2 else 0
  initComposeState
    [(0, .ext (.lambda "onDismiss" 0)), (1, propsArg),
     (2, .ext (.lambda "dialogContent" 0)),
     (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]
    hp jh

private def runDialogSkip (useDefaultProps : Bool) :
    Option (DialogVal × DialogVal × Bool × List UiNode) :=
  match Jvm.runJvmResFast dialogHooks 180 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog 0
      EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog (dialogInitState useDefaultProps) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast dialogHooks 180 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog 0
        EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog
        (dialogInitState useDefaultProps (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) => some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

/-- UI Theorem 2: Slot-table recomposition skipping soundness for `PlatformEdgeToEdgeDialog`. -/
theorem edgeToEdgeDialog_skipping_soundness (useDefaultProps : Bool) :
    ∃ st1 st2,
      Jvm.runJvmRes dialogHooks 180 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog
        (dialogInitState useDefaultProps) = some (.unit, st1) ∧
      Jvm.runJvmRes dialogHooks 180 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog
        (dialogInitState useDefaultProps (beginRecomposeHeap st1.heap) st1.jvmHeap) = some (.unit, st2) ∧
      st2.heap.skipped = true ∧ st2.heap.rootNodes = [] := by
  have heval : runDialogSkip useDefaultProps = some (.unit, .unit, true, []) := by
    cases useDefaultProps <;> rfl
  unfold runDialogSkip at heval
  cases h1 : Jvm.runJvmResFast dialogHooks 180 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog 0
      EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog (dialogInitState useDefaultProps) with
  | none => simp [h1] at heval
  | some p1 =>
    cases p1 with
    | mk r1 st1 =>
      simp only [h1] at heval
      cases h2 : Jvm.runJvmResFast dialogHooks 180 EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog 0
          EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog
          (dialogInitState useDefaultProps (beginRecomposeHeap st1.heap) st1.jvmHeap) with
      | none => simp [h2] at heval
      | some p2 =>
        cases p2 with
        | mk r2 st2 =>
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
          rcases heval with ⟨rfl, rfl, hsk, hn⟩
          exact ⟨st1, st2,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h1,
            Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h2, hsk, hn⟩

/-- UI Theorem 3: `updateScope` lambda (`lambda$0`) re-invokes `PlatformEdgeToEdgeDialog` forwarding exact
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
