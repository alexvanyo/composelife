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

private def selHandleSingletonLamSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt.lambda__1272467086$lambda$0:(Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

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
  | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt", "<init>" => some 0
  | "LambdaMetafactory", m =>
    if m == selHandleSingletonLamSig then some 0
    else if m == selHandleLam1Sig then some 5
    else none
  | _, _ => none

/-- Compose JVM hooks for `SelectionHandleKt` and `ComposableSingletons$SelectionHandleKt`. -/
def selHandleHooksWith (runSurfaceContent : String → List UiNode) : Jvm.JvmHooks SelHandleExt SelHandleHeap :=
  mkComposeHooks
    (userCheckCast := fun cls u =>
      match u, cls with
      | .dpState _, "androidx/compose/ui/unit/Dp" => some (.ext (.user u))
      | .circleShape, "androidx/compose/ui/graphics/Shape" => some (.ext (.user u))
      | _, _ => none)
    (userArity := selHandleUserArity)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt", "INSTANCE" =>
        some (.ext (.user .singletonsObj))
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/State", "getValue", [.ext (.user (.dpState d))] =>
        some (some (.ext (.user (.dpState d))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/unit/Dp", "unbox-impl", [.ext (.user (.dpState d))] =>
        some (some (.f32 d), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/cells/ComposableSingletons$SelectionHandleKt",
          "getLambda$-1272467086$ComposeLife_ui_cells", _ =>
        some (some (.ext (.composableLambda 3022500210 selHandleSingletonLamSig 0)), st.jvmHeap, st.heap)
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
          [modVal, shapeVal, .i64 color, _, _, .f32 elev, _, contentVal, _, _, _] =>
        let shapeNm := match shapeVal with | .ext (.user .circleShape) => "CircleShape" | _ => ""
        let props :=
          [ ("shape", shapeNm),
            ("isSecondaryColor", if color == 0xFF625B71 then "true" else "false") ]
        let mods := extractMods modVal ++ [.custom "shadowElevation" [toString elev.toBits]]
        let children :=
          match contentVal with
          | .ext (.composableLambda _ t _) | .ext (.lambda t _) => runSurfaceContent t
          | _ => []
        some (none, st.jvmHeap, emitNode st.heap (.custom "Surface" props mods children))
      | "com/alexvanyo/composelife/ui/cells/SelectionHandleKt", "SelectionHandle-FNF3uiM", _ =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

/-- Base hooks for `ComposableSingletons$SelectionHandleKt` leaf methods. -/
def selHandleBaseHooks : Jvm.JvmHooks SelHandleExt SelHandleHeap :=
  selHandleHooksWith (fun _ => [])

/-- Real lifted execution of `ComposableSingletons$SelectionHandleKt`'s empty Surface content lambda. -/
def selHandleExecSingleton (target : String) : List UiNode :=
  if target == selHandleSingletonLamSig then
    match Jvm.runJvmRes selHandleBaseHooks 40
        ComposableSingletons_SelectionHandleKt_lambda__1272467086_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else []

/-- Compose JVM hooks for `SelectionHandleKt` wired to the real lifted `ComposableSingletons$SelectionHandleKt` lambda. -/
def selHandleHooks : Jvm.JvmHooks SelHandleExt SelHandleHeap :=
  selHandleHooksWith selHandleExecSingleton

private theorem selHandle_singleton_empty_equiv :
    ∃ endSt,
      Jvm.runJvmRes selHandleBaseHooks 40
        ComposableSingletons_SelectionHandleKt_lambda__1272467086_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [] :=
  runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem selHandle_case_false (runContent : String → List UiNode) :
    runComposeUi (selHandleHooksWith runContent) 460 SelectionHandleKt_SelectionHandle_prog
      (initComposeState
        [(0, .i32 0), (1, .ext (.modifier [])), (2, .i64 0),
         (4, .ext .composer), (5, .i32 0), (6, .i32 4)]) =
      some (.unit,
        [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
          [.custom "Surface" [("shape", "CircleShape"), ("isSecondaryColor", "true")]
            [.sizeDp (Jvm.i32ToFloat32 16).toBits,
             .custom "shadowElevation" [toString (Jvm.i32ToFloat32 0).toBits]]
            (runContent selHandleSingletonLamSig)]],
        false, true) :=
  rfl

private theorem selHandle_case_true (runContent : String → List UiNode) :
    runComposeUi (selHandleHooksWith runContent) 460 SelectionHandleKt_SelectionHandle_prog
      (initComposeState
        [(0, .i32 1), (1, .ext (.modifier [])), (2, .i64 0),
         (4, .ext .composer), (5, .i32 0), (6, .i32 4)]) =
      some (.unit,
        [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
          [.custom "Surface" [("shape", "CircleShape"), ("isSecondaryColor", "true")]
            [.sizeDp (Jvm.i32ToFloat32 24).toBits,
             .custom "shadowElevation" [toString (Jvm.i32ToFloat32 4).toBits]]
            (runContent selHandleSingletonLamSig)]],
        false, true) :=
  rfl

private theorem selHandleExecSingleton_eq :
    selHandleExecSingleton selHandleSingletonLamSig = [] := by
  have ⟨_, hr, hn⟩ := selHandle_singleton_empty_equiv
  unfold selHandleExecSingleton
  simp only [beq_self_eq_true, ↓reduceIte, hr, hn]

/-- UI Theorem 1: `SelectionHandle` always wraps a `CircleShape` `Surface` (whose content is proved empty
    by executing the lifted `ComposableSingletons$SelectionHandleKt` lambda) inside a `48.dp` touch-target `Box`,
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
  · have h := runComposeUi_ui_and_updateScope (sk := false) rfl (selHandle_case_false selHandleExecSingleton)
    rw [selHandleExecSingleton_eq] at h
    exact h
  · have h := runComposeUi_ui_and_updateScope (sk := false) rfl (selHandle_case_true selHandleExecSingleton)
    rw [selHandleExecSingleton_eq] at h
    exact h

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

/-- UI Theorem 3: `ComposableSingletons$SelectionHandleKt` `<init>`, `<clinit>`, getter, and empty content lambda. -/
theorem selectionHandle_singletons_equiv :
    Jvm.runJvm selHandleBaseHooks 10 ComposableSingletons_SelectionHandleKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes selHandleBaseHooks 30 ComposableSingletons_SelectionHandleKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm selHandleBaseHooks 10
        ComposableSingletons_SelectionHandleKt_getLambda__1272467086_ComposeLife_ui_cells_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 3022500210 selHandleSingletonLamSig 0))) ∧
    (∃ endSt,
      Jvm.runJvmRes selHandleBaseHooks 40
        ComposableSingletons_SelectionHandleKt_lambda__1272467086_lambda_0_prog
        (initComposeState [(0, .ext .composer), (1, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = []) :=
  ⟨rfl, ⟨_, rfl, rfl⟩, selHandle_singleton_empty_equiv⟩

end UiCells.KotlinJvmVerification
