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

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `SelectionHandleKt`. -/
inductive SelHandleUserExt where
  | dpState (dp : Float32)
  | circleShape
  | singletonsObj
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `SelectionHandleKt`. -/
structure SelHandleUserHeap where
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev SelHandleExt := ComposeExt SelHandleUserExt
abbrev SelHandleHeap := ComposeHeap SelHandleUserExt SelHandleUserHeap

private def selHandleLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionHandleKt.SelectionHandle_FNF3uiM$lambda$1:(ZLandroidx/compose/ui/Modifier;JIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def selHandleUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "androidx/compose/animation/core/AnimateAsStateKt", "animateDpAsState-AjpBEmI" => some 7
  | "androidx/compose/foundation/shape/RoundedCornerShapeKt", "getCircleShape" => some 0
  | "androidx/compose/material3/SurfaceKt", "Surface-T9BRK9s" => some 11
  | "androidx/compose/ui/unit/Dp", "unbox-impl" => some 0
  | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle_FNF3uiM$lambda$0$0" => some 1
  | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle_FNF3uiM$lambda$0$1" => some 1
  | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle-FNF3uiM" => some 6
  | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt",
      "getLambda$-1272467086$ComposeLife_ui_cells" => some 0
  | "LambdaMetafactory", m => if m == selHandleLam1Sig then some 5 else none
  | _, _ => none

/-- Compose JVM hooks for `SelectionHandleKt`. -/
def selHandleHooks : Jvm.JvmHooks SelHandleExt SelHandleHeap :=
  mkComposeHooks
    (userArity := selHandleUserArity)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt", "INSTANCE" =>
        some (.ext (.user .singletonsObj))
      | _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/State", "getValue", [.ext (.user (.dpState d))] =>
        some (some (.ext (.user (.dpState d))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/unit/Dp", "unbox-impl", [.ext (.user (.dpState d))] =>
        some (some (.f32 d), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt",
          "getLambda$-1272467086$ComposeLife_ui_cells", _ =>
        some (some (.ext (.lambda "emptySurface" 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/animation/core/AnimateAsStateKt", "animateDpAsState-AjpBEmI", .f32 d :: _ =>
        some (some (.ext (.user (.dpState d))), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/shape/RoundedCornerShapeKt", "getCircleShape", _ =>
        some (some (.ext (.user .circleShape)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle_FNF3uiM$lambda$0$0",
          [.ext (.user (.dpState d))]
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle_FNF3uiM$lambda$0$1",
          [.ext (.user (.dpState d))] =>
        some (some (.f32 d), st.jvmHeap, st.heap)
      | "androidx/compose/material3/SurfaceKt", "Surface-T9BRK9s",
          [modVal, shapeVal, .i64 color, _, _, .f32 elev, _, _, _, _, _] =>
        let shapeNm := match shapeVal with | .ext (.user .circleShape) => "CircleShape" | _ => ""
        let props :=
          [ ("shape", shapeNm),
            ("isSecondaryColor", if color == 0xFF625B71 then "true" else "false") ]
        let mods := extractMods modVal ++ [.custom "shadowElevation" [toString elev.toBits]]
        some (none, st.jvmHeap, emitNode st.heap (.custom "Surface" props mods []))
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle-FNF3uiM", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

private theorem selHandle_case_false :
    runComposeUi selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
      (initComposeState
        [(0, .i32 0), (1, .ext (.modifier [])), (2, .i64 0),
         (4, .ext .composer), (5, .i32 0), (6, .i32 4)]) =
      some (.unit,
        [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
          [.custom "Surface" [("shape", "CircleShape"), ("isSecondaryColor", "true")]
            [.sizeDp (Jvm.i32ToFloat32 16).toBits,
             .custom "shadowElevation" [toString (Jvm.i32ToFloat32 0).toBits]] []]],
        false, true) :=
  rfl

private theorem selHandle_case_true :
    runComposeUi selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
      (initComposeState
        [(0, .i32 1), (1, .ext (.modifier [])), (2, .i64 0),
         (4, .ext .composer), (5, .i32 0), (6, .i32 4)]) =
      some (.unit,
        [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
          [.custom "Surface" [("shape", "CircleShape"), ("isSecondaryColor", "true")]
            [.sizeDp (Jvm.i32ToFloat32 24).toBits,
             .custom "shadowElevation" [toString (Jvm.i32ToFloat32 4).toBits]] []]],
        false, true) :=
  rfl

/-- UI Theorem 1: `SelectionHandle` always wraps a `CircleShape` `Surface` inside a `48.dp` touch-target `Box`,
    expanding from `16.dp / 0.dp` (inactive) to `24.dp / 4.dp` (active) with default `secondary` color. -/
theorem selectionHandle_ui_tree_equiv (isActive : Bool) :
    ∃ endSt,
      Jvm.runJvmRes selHandleHooks 460 SelectionHandleKt_SelectionHandle_prog
        (initComposeState
          [(0, .i32 (if isActive then 1 else 0)), (1, .ext (.modifier [])), (2, .i64 0),
           (4, .ext .composer), (5, .i32 0), (6, .i32 4)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
          [.custom "Surface" [("shape", "CircleShape"), ("isSecondaryColor", "true")]
            [.sizeDp (Jvm.i32ToFloat32 (if isActive then 24 else 16)).toBits,
             .custom "shadowElevation" [toString (Jvm.i32ToFloat32 (if isActive then 4 else 0)).toBits]] []]] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  cases isActive
  · exact runComposeUi_ui_and_updateScope (sk := false) rfl selHandle_case_false
  · exact runComposeUi_ui_and_updateScope (sk := false) rfl selHandle_case_true

/-- UI Theorem 2: Both `Dp` `State` delegate lambdas (`lambda$0$0`, `lambda$0$1`) unbox the animated `Dp`,
    and `updateScope` (`lambda$1`) re-invokes `SelectionHandle`. -/
theorem selectionHandle_helpers_equiv (d : Float32) :
    Jvm.runJvm selHandleHooks 20 SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_0_prog
      (initComposeState [(0, .ext (.user (.dpState d)))]) = some (.f32 d) ∧
    Jvm.runJvm selHandleHooks 20 SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_0_1_prog
      (initComposeState [(0, .ext (.user (.dpState d)))]) = some (.f32 d) ∧
    (∃ endSt,
      Jvm.runJvmRes selHandleHooks 30 SelectionHandleKt_SelectionHandle_FNF3uiM_lambda_1_prog
        (initComposeState
          [(0, .i32 1), (1, .ext (.modifier [])), (2, .i64 0), (4, .i32 0), (5, .i32 0), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) :=
  ⟨rfl, rfl, ⟨_, rfl, rfl⟩⟩

end UiCells.KotlinJvmVerification
