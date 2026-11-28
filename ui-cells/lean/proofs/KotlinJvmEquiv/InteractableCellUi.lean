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
import models.InteractableCellUiModel
import theorems.InteractableCellUiModelTheorems

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open UiCells.InteractableCellUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `InteractableCellKt` Compose UI bytecode verification. -/
inductive CellUiUserExt where
  | themeObj
  | drawState (s : CellDrawState)
  | roundRectShape
  | onValueChangeFn
  | semanticsReceiver
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking semantics writes, click callbacks, canvas draw commands, and recompositions. -/
structure CellUiUserHeap where
  toggledTo : Option Bool := none
  contentDesc : Option String := none
  toggleState : Option String := none
  drawnColor : Option UInt64 := none
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev CellUiExt := ComposeExt CellUiUserExt
abbrev CellUiHeap := ComposeHeap CellUiUserExt CellUiUserHeap
abbrev CellUiVal := Jvm.JvmVal CellUiExt

private def cellLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$0$0:(Lkotlin/jvm/functions/Function1;Z)Lkotlin/Unit;"

private def cellLam10Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$1$0:(Ljava/lang/String;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

private def cellLam20Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$2$0:(Landroidx/compose/ui/state/ToggleableState;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

private def cellLam30Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$3$0:(Lcom/alexvanyo/composelife/ui/cells/DrawState;JJJLcom/alexvanyo/composelife/preferences/CurrentShape;Landroidx/compose/ui/graphics/drawscope/DrawScope;)Lkotlin/Unit;"

private def cellLam4Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$4:(Landroidx/compose/ui/Modifier;Lcom/alexvanyo/composelife/ui/cells/DrawState;Lcom/alexvanyo/composelife/preferences/CurrentShape;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def cellUiUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getAliveCellColor" => some 2
  | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getPendingAliveCellColor" => some 2
  | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getPendingDeadCellColor" => some 2
  | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction" => some 0
  | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction" => some 0
  | "java/lang/Enum", "ordinal" => some 0
  | "java/lang/Boolean", "valueOf" => some 1
  | "java/lang/Float", "floatToRawIntBits" => some 1
  | "java/lang/Float", "intBitsToFloat" => some 1
  | "com/alexvanyo/composelife/ui/cells/InteractableCellKt", "InteractableCell" => some 9
  | "LambdaMetafactory", m =>
    if m == cellLam10Sig || m == cellLam20Sig then some 1
    else if m == cellLam00Sig then some 2
    else if m == cellLam30Sig then some 5
    else if m == cellLam4Sig then some 8
    else none
  | _, _ => none

/-- Distinct non-Unspecified ARGB colors for alive / pendingAlive / pendingDead cells. -/
def cellAliveColor : UInt64 := 0xFF00FF00
def cellPendingAliveColor : UInt64 := 0xFF88FF88
def cellPendingDeadColor : UInt64 := 0xFF444444

/-- Compose JVM hooks for `InteractableCellKt`. -/
def cellUiHooks : Jvm.JvmHooks CellUiExt CellUiHeap :=
  mkComposeHooks
    (userArity := cellUiUserArity)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .roundRectShape, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .roundRectShape, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" => some (.ext (.user u))
      | _, _ => none)
    (userGetStatic := fun _ cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "INSTANCE" =>
        some (.ext (.user .themeObj))
      | "com/alexvanyo/composelife/ui/cells/DrawState$Alive", "INSTANCE" =>
        some (.ext (.user (.drawState .alive)))
      | "com/alexvanyo/composelife/ui/cells/DrawState$PendingAlive", "INSTANCE" =>
        some (.ext (.user (.drawState .pendingAlive)))
      | "com/alexvanyo/composelife/ui/cells/DrawState$Dead", "INSTANCE" =>
        some (.ext (.user (.drawState .dead)))
      | "com/alexvanyo/composelife/ui/cells/DrawState$PendingDead", "INSTANCE" =>
        some (.ext (.user (.drawState .pendingDead)))
      | _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getAliveCellColor", _ =>
        some (some (.i64 cellAliveColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getPendingAliveCellColor", _ =>
        some (some (.i64 cellPendingAliveColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getPendingDeadCellColor", _ =>
        some (some (.i64 cellPendingDeadColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction", _ =>
        some (some (.f32 (Float32.ofBits 0x3f800000)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction", _ =>
        some (some (.f32 (Float32.ofBits 0x00000000)), st.jvmHeap, st.heap)
      | "java/lang/Enum", "ordinal", [.ext (.toggleableState "On")] =>
        some (some (.i32 0), st.jvmHeap, st.heap)
      | "java/lang/Enum", "ordinal", [.ext (.toggleableState "Off")] =>
        some (some (.i32 1), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "kotlin/jvm/functions/Function1", "invoke", [.ext (.user .onValueChangeFn), .boxedBool b] =>
        some (some (.ext .unitObj), st.jvmHeap, { st.heap with user := { st.heap.user with toggledTo := some b } })
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "getSize-NH-jbRc", _ =>
        some (some (.i64 0), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "java/lang/Boolean", "valueOf", [b] =>
        some (some (.boxedBool (extractBool b)), st.jvmHeap, st.heap)
      | "java/lang/Float", "floatToRawIntBits", [.f32 f] =>
        some (some (.i32 f.toBits), st.jvmHeap, st.heap)
      | "java/lang/Float", "intBitsToFloat", [.i32 bits] =>
        some (some (.f32 (Float32.ofBits bits)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setContentDescription", [_, .str desc] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with contentDesc := some desc } })
      | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setToggleableState", [_, .ext (.toggleableState s)] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with toggleState := some s } })
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRoundRect-u-Aw5IA$default",
          _ :: .i64 color :: _ =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with drawnColor := some color } })
      | "com/alexvanyo/composelife/ui/cells/InteractableCellKt", "InteractableCell", _ =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | _, _, _ => none)

private def expectedCellCaptures (drawState : CellDrawState) (endSt : Jvm.JvmState CellUiExt CellUiHeap) : Bool :=
  hasCapturedLambda endSt.heap cellLam00Sig
    [.ext (.user .onValueChangeFn), .i32 (if drawState.isAliveValue then 1 else 0)] &&
  hasCapturedLambda endSt.heap cellLam10Sig [.str "Cell (0, 0)"] &&
  hasCapturedLambda endSt.heap cellLam20Sig [.ext (.toggleableState drawState.toggleableStateName)] &&
  hasCapturedLambda endSt.heap cellLam30Sig
    [.ext (.user (.drawState drawState)),
     .i64 cellAliveColor, .i64 cellPendingAliveColor, .i64 cellPendingDeadColor,
     .ext (.user .roundRectShape)]

private def runInteractableCellCheck (drawState : CellDrawState) (hasLongClick : Bool) :
    Option (Jvm.JvmVal CellUiExt × List UiNode × Bool × Bool) :=
  match Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
      InteractableCellKt_InteractableCell_prog
      (initComposeState
        [(0, .ext (.modifier [])), (1, .ext (.user (.drawState drawState))),
         (2, .ext (.user .roundRectShape)), (3, .str "Cell (0, 0)"),
         (4, .ext (.user .onValueChangeFn)),
         (5, if hasLongClick then .ext (.lambda "onLongClick" 0) else .null),
         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) with
  | some (ret, endSt) =>
    some (ret, endSt.heap.rootNodes, endSt.heap.updateScopeLambda.isSome, expectedCellCaptures drawState endSt)
  | none => none

private theorem interactableCell_ui_tree_case (drawState : CellDrawState) (hasLongClick : Bool)
    (h : runInteractableCellCheck drawState hasLongClick =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
        (if hasLongClick then some "onLongClick" else none), true, true)) :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .ext (.user (.drawState drawState))),
           (2, .ext (.user .roundRectShape)), (3, .str "Cell (0, 0)"),
           (4, .ext (.user .onValueChangeFn)),
           (5, if hasLongClick then .ext (.lambda "onLongClick" 0) else .null),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
          (if hasLongClick then some "onLongClick" else none) ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      expectedCellCaptures drawState endSt = true := by
  unfold runInteractableCellCheck at h
  cases hr : Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
      InteractableCellKt_InteractableCell_prog
      (initComposeState
        [(0, .ext (.modifier [])), (1, .ext (.user (.drawState drawState))),
         (2, .ext (.user .roundRectShape)), (3, .str "Cell (0, 0)"),
         (4, .ext (.user .onValueChangeFn)),
         (5, if hasLongClick then .ext (.lambda "onLongClick" 0) else .null),
         (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) with
  | none => simp [hr] at h
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h1, h2, h3⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hr, h1, h2, h3⟩

private theorem interactableCell_ui_alive (b : Bool) :
    runInteractableCellCheck .alive b =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
        (if b then some "onLongClick" else none), true, true) := by
  cases b <;> rfl

private theorem interactableCell_ui_pendingAlive (b : Bool) :
    runInteractableCellCheck .pendingAlive b =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
        (if b then some "onLongClick" else none), true, true) := by
  cases b <;> rfl

private theorem interactableCell_ui_dead (b : Bool) :
    runInteractableCellCheck .dead b =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
        (if b then some "onLongClick" else none), true, true) := by
  cases b <;> rfl

private theorem interactableCell_ui_pendingDead (b : Bool) :
    runInteractableCellCheck .pendingDead b =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
        (if b then some "onLongClick" else none), true, true) := by
  cases b <;> rfl

/-- UI Theorem 1: `InteractableCell` emits a `Canvas` with `semantics(desc)`, `combinedClickable(Role.Switch)`,
    and `semantics(toggleableState)`, and captures the exact arguments for all 4 inner lambdas
    (`onClick`, `contentDescription`, `toggleableState`, and `onDraw`) for every `CellDrawState` and `hasLongClick`. -/
theorem interactableCell_ui_tree_equiv (drawState : CellDrawState) (hasLongClick : Bool) :
    let longVal : CellUiVal := if hasLongClick then .ext (.lambda "onLongClick" 0) else .null
    let longOpt : Option String := if hasLongClick then some "onLongClick" else none
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .ext (.user (.drawState drawState))),
           (2, .ext (.user .roundRectShape)), (3, .str "Cell (0, 0)"),
           (4, .ext (.user .onValueChangeFn)), (5, longVal),
           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig longOpt ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      expectedCellCaptures drawState endSt = true := by
  cases drawState
  · exact interactableCell_ui_tree_case .alive hasLongClick (interactableCell_ui_alive hasLongClick)
  · exact interactableCell_ui_tree_case .pendingAlive hasLongClick (interactableCell_ui_pendingAlive hasLongClick)
  · exact interactableCell_ui_tree_case .dead hasLongClick (interactableCell_ui_dead hasLongClick)
  · exact interactableCell_ui_tree_case .pendingDead hasLongClick (interactableCell_ui_pendingDead hasLongClick)

/-- UI Theorem 2: Clicking the cell (`lambda$0$0`) flips its alive state (`onValueChange(!isAlive)`). -/
theorem interactableCell_onClick_flips_alive (drawState : CellDrawState) :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 25 InteractableCellKt_InteractableCell_lambda_0_0_prog
        (initComposeState [(0, .ext (.user .onValueChangeFn)), (1, .i32 (if drawState.isAliveValue then 1 else 0))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.toggledTo = some (!drawState.isAliveValue) := by
  cases drawState <;> exact ⟨_, rfl, rfl⟩

/-- UI Theorem 3: Both semantics lambdas (`lambda$1$0`, `lambda$2$0`) set the exact `contentDescription`
    and `ToggleableState` (`On` iff `Alive`/`PendingAlive`, `Off` iff `Dead`/`PendingDead`). -/
theorem interactableCell_semantics_lambdas_equiv (drawState : CellDrawState) (desc : String) :
    (∃ endSt,
      Jvm.runJvmRes cellUiHooks 20 InteractableCellKt_InteractableCell_lambda_1_0_prog
        (initComposeState [(0, .str desc), (1, .ext (.user .semanticsReceiver))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.contentDesc = some desc) ∧
    (∃ endSt,
      Jvm.runJvmRes cellUiHooks 20 InteractableCellKt_InteractableCell_lambda_2_0_prog
        (initComposeState [(0, .ext (.toggleableState drawState.toggleableStateName)), (1, .ext (.user .semanticsReceiver))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.toggleState = some drawState.toggleableStateName) := by
  cases drawState <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- UI Theorem 4: Canvas draw lambda (`lambda$3$0`) draws the exact theme color for `Alive`/`PendingAlive`/`PendingDead`
    and draws nothing (`drawnColor = none`) when `Dead` (`Color.Unspecified`). -/
theorem interactableCell_draw_lambda_equiv (drawState : CellDrawState) :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 250 InteractableCellKt_InteractableCell_lambda_3_0_prog
        (initComposeState
          [(0, .ext (.user (.drawState drawState))),
           (1, .i64 cellAliveColor), (3, .i64 cellPendingAliveColor), (5, .i64 cellPendingDeadColor),
           (7, .ext (.user .roundRectShape)), (8, .ext .drawScope)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.drawnColor = drawState.drawnColor? cellAliveColor cellPendingAliveColor cellPendingDeadColor := by
  cases drawState <;> exact ⟨_, rfl, rfl⟩

/-- UI Theorem 5: `updateScope` recomposition lambda (`lambda$4`) re-invokes `InteractableCell`. -/
theorem interactableCell_updateScope_lambda_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 30 InteractableCellKt_InteractableCell_lambda_4_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .ext (.user (.drawState .alive))),
           (2, .ext (.user .roundRectShape)), (3, .str "Cell (0, 0)"),
           (4, .ext (.user .onValueChangeFn)), (5, .null),
           (6, .i32 0), (7, .i32 0), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

end UiCells.KotlinJvmVerification
