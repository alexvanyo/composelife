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
set_option maxHeartbeats 1600000

/-- Domain extension for `InteractableCellKt` Compose UI bytecode verification. -/
inductive CellUiUserExt where
  | themeObj
  | drawState (s : CellDrawState)
  | roundRectShape (sizeFraction cornerFraction : Float32)
  | onValueChangeFn
  | semanticsReceiver
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking click callbacks and full canvas `drawRoundRect` parameters. -/
structure CellUiUserHeap where
  toggledTo : Option Bool := none
  drawnColor : Option UInt64 := none
  drawnTopLeft : Option UInt64 := none
  drawnSize : Option UInt64 := none
  drawnCornerRadius : Option UInt64 := none
  deriving DecidableEq, Repr, Inhabited

abbrev CellUiExt := ComposeExt CellUiUserExt
abbrev CellUiHeap := ComposeHeap CellUiUserExt CellUiUserHeap
abbrev CellUiVal := Jvm.JvmVal CellUiExt

def cellLam00Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$0$0:(Lkotlin/jvm/functions/Function1;Z)Lkotlin/Unit;"

def cellLam10Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$1$0:(Ljava/lang/String;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

def cellLam20Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$2$0:(Landroidx/compose/ui/state/ToggleableState;Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

def cellLam30Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/InteractableCellKt.InteractableCell$lambda$3$0:(Lcom/alexvanyo/composelife/ui/cells/DrawState;JJJLcom/alexvanyo/composelife/preferences/CurrentShape;Landroidx/compose/ui/graphics/drawscope/DrawScope;)Lkotlin/Unit;"

/-- Distinct non-Unspecified ARGB colors for alive / pendingAlive / pendingDead cells. -/
def cellAliveColor : UInt64 := 0xFF00FF00
def cellPendingAliveColor : UInt64 := 0xFF88FF88
def cellPendingDeadColor : UInt64 := 0xFF444444

/-- Compose JVM hooks for `InteractableCellKt`:
    preserves `sizeFraction`, `cornerFraction`, `drawRoundRect` geometry, and exact `recomposeArgs`. -/
def cellUiHooks : Jvm.JvmHooks CellUiExt CellUiHeap :=
  mkComposeHooks
    (descArity := liftedDescArity)
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .roundRectShape _ _, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .roundRectShape _ _, "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" =>
        some (.ext (.user u))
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
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction",
          [.ext (.user (.roundRectShape sf _))] =>
        some (some (.f32 sf), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction",
          [.ext (.user (.roundRectShape _ cf))] =>
        some (some (.f32 cf), st.jvmHeap, st.heap)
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
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRoundRect-u-Aw5IA$default",
          _ :: .i64 color :: .i64 topLeft :: .i64 sz :: .i64 cornerRad :: _ =>
        some (none, st.jvmHeap,
          { st.heap with
            user := { st.heap.user with
              drawnColor := some color
              drawnTopLeft := some topLeft
              drawnSize := some sz
              drawnCornerRadius := some cornerRad } })
      | "com/alexvanyo/composelife/ui/cells/InteractableCellKt", "InteractableCell", _ =>
        some (none, st.jvmHeap, recordRecompose st.heap args)
      | _, _, _ => none)

def expectedCellCaptures (drawState : CellDrawState) (contentDesc : String)
    (sizeFraction cornerFraction : Float32) (endSt : Jvm.JvmState CellUiExt CellUiHeap) : Bool :=
  hasCapturedLambda endSt.heap cellLam00Sig
    [.ext (.user .onValueChangeFn), .i32 (if drawState.isAliveValue then 1 else 0)] &&
  hasCapturedLambda endSt.heap cellLam10Sig [.str contentDesc] &&
  hasCapturedLambda endSt.heap cellLam20Sig [.ext (.toggleableState drawState.toggleableStateName)] &&
  hasCapturedLambda endSt.heap cellLam30Sig
    [.ext (.user (.drawState drawState)),
     .i64 cellAliveColor, .i64 cellPendingAliveColor, .i64 cellPendingDeadColor,
     .ext (.user (.roundRectShape sizeFraction cornerFraction))]

private theorem hasCapturedLambda_of_mem_tail {hp : CellUiHeap} {id : Nat} {target : String}
    {caps : List CellUiVal} (hmem : (id, target, caps) ∈ hp.lambdas.tail)
    (hrefl : ComposeJvm.beqJvmValList caps caps = true) :
    hasCapturedLambda hp target caps = true := by
  unfold hasCapturedLambda
  exact List.any_eq_true.mpr ⟨(id, target, caps), List.mem_of_mem_tail hmem, by simp [hrefl]⟩

def cellInitState (drawState : CellDrawState) (contentDesc : String)
    (sizeFraction cornerFraction : Float32) (hasLongClick : Bool)
    (hp : CellUiHeap := { user := {} }) (jh : Jvm.JvmHeap CellUiExt := {}) : Jvm.JvmState CellUiExt CellUiHeap :=
  initComposeState
    [(0, .ext (.modifier [])), (1, .ext (.user (.drawState drawState))),
     (2, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (3, .str contentDesc),
     (4, .ext (.user .onValueChangeFn)),
     (5, if hasLongClick then .ext (.lambda "onLongClick" 0) else .null),
     (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    hp jh

def expectedCellLambdasTail (drawState : CellDrawState) (contentDesc : String)
    (sizeFraction cornerFraction : Float32) : List (Nat × String × List CellUiVal) :=
  [ (3, cellLam30Sig,
      [.ext (.user (.drawState drawState)),
       .i64 cellAliveColor, .i64 cellPendingAliveColor, .i64 cellPendingDeadColor,
       .ext (.user (.roundRectShape sizeFraction cornerFraction))]),
    (2, cellLam20Sig, [.ext (.toggleableState drawState.toggleableStateName)]),
    (1, cellLam10Sig, [.str contentDesc]),
    (0, cellLam00Sig, [.ext (.user .onValueChangeFn), .i32 (if drawState.isAliveValue then 1 else 0)]) ]

def runInteractableCellCheck (drawState : CellDrawState) (contentDesc : String)
    (sizeFraction cornerFraction : Float32) (hasLongClick : Bool) :
    Option (Jvm.JvmVal CellUiExt × List UiNode × Bool × List (Nat × String × List CellUiVal)) :=
  match Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
      InteractableCellKt_InteractableCell_prog
      (cellInitState drawState contentDesc sizeFraction cornerFraction hasLongClick) with
  | some (ret, endSt) =>
    some (ret, endSt.heap.rootNodes, endSt.heap.updateScopeLambda.isSome, endSt.heap.lambdas.tail)
  | none => none

theorem interactableCell_ui_tree_case (drawState : CellDrawState) (contentDesc : String)
    (sizeFraction cornerFraction : Float32) (hasLongClick : Bool)
    (h : runInteractableCellCheck drawState contentDesc sizeFraction cornerFraction hasLongClick =
      some (.unit, interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
        (if hasLongClick then some "onLongClick" else none), true,
        expectedCellLambdasTail drawState contentDesc sizeFraction cornerFraction)) :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (cellInitState drawState contentDesc sizeFraction cornerFraction hasLongClick) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig
          (if hasLongClick then some "onLongClick" else none) ∧
      endSt.heap.updateScopeLambda.isSome = true ∧
      expectedCellCaptures drawState contentDesc sizeFraction cornerFraction endSt = true := by
  unfold runInteractableCellCheck at h
  cases hr : Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
      InteractableCellKt_InteractableCell_prog
      (cellInitState drawState contentDesc sizeFraction cornerFraction hasLongClick) with
  | none => simp [hr] at h
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h1, h2, htail⟩
      refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hr, h1, h2, ?_⟩
      have hc0 : hasCapturedLambda endSt.heap cellLam00Sig
          [.ext (.user .onValueChangeFn), .i32 (if drawState.isAliveValue then 1 else 0)] = true :=
        hasCapturedLambda_of_mem_tail (id := 0) (by rw [htail]; simp [expectedCellLambdasTail])
          (by simp [ComposeJvm.beqJvmValList, Jvm.JvmVal.beqVal])
      have hc1 : hasCapturedLambda endSt.heap cellLam10Sig [.str contentDesc] = true :=
        hasCapturedLambda_of_mem_tail (id := 1) (by rw [htail]; simp [expectedCellLambdasTail])
          (by simp [ComposeJvm.beqJvmValList, Jvm.JvmVal.beqVal])
      have hc2 : hasCapturedLambda endSt.heap cellLam20Sig
          [.ext (.toggleableState drawState.toggleableStateName)] = true :=
        hasCapturedLambda_of_mem_tail (id := 2) (by rw [htail]; simp [expectedCellLambdasTail])
          (by simp [ComposeJvm.beqJvmValList, Jvm.JvmVal.beqVal])
      have hc3 : hasCapturedLambda endSt.heap cellLam30Sig
          [.ext (.user (.drawState drawState)),
           .i64 cellAliveColor, .i64 cellPendingAliveColor, .i64 cellPendingDeadColor,
           .ext (.user (.roundRectShape sizeFraction cornerFraction))] = true :=
        hasCapturedLambda_of_mem_tail (id := 3) (by rw [htail]; simp [expectedCellLambdasTail])
          (by simp [ComposeJvm.beqJvmValList, Jvm.JvmVal.beqVal])
      simp [expectedCellCaptures, hc0, hc1, hc2, hc3]

def cellRunTwoPass (drawState : CellDrawState) :
    Option (CellUiVal × CellUiVal × Bool × List UiNode) :=
  match Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
      InteractableCellKt_InteractableCell_prog (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false) with
  | none => none
  | some (r1, st1) =>
    match Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
        InteractableCellKt_InteractableCell_prog
        (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => none
    | some (r2, st2) =>
      some (r1, r2, st2.heap.skipped, st2.heap.rootNodes)

theorem interactableCell_skipping_case (drawState : CellDrawState)
    (heval : cellRunTwoPass drawState = some (.unit, .unit, true, [])) :
    ∃ st1 st2,
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false) = some (.unit, st1) ∧
      Jvm.runJvmRes cellUiHooks 600 InteractableCellKt_InteractableCell_prog
        (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false (beginRecomposeHeap st1.heap) st1.jvmHeap) =
        some (.unit, st2) ∧
      st2.heap.skipped = true ∧
      st2.heap.rootNodes = [] := by
  unfold cellRunTwoPass at heval
  cases h1 : Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
      InteractableCellKt_InteractableCell_prog (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false) with
  | none => simp [h1] at heval
  | some p1 =>
    rcases p1 with ⟨r1, st1⟩
    simp only [h1] at heval
    cases h2 : Jvm.runJvmResFast cellUiHooks 600 InteractableCellKt_InteractableCell_prog 0
        InteractableCellKt_InteractableCell_prog
        (cellInitState drawState "Cell (0, 0)" 0.9 0.25 false (beginRecomposeHeap st1.heap) st1.jvmHeap) with
    | none => simp [h2] at heval
    | some p2 =>
      rcases p2 with ⟨r2, st2⟩
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl, hsk, hrn⟩
      exact ⟨st1, st2,
        Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h1,
        Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl h2,
        hsk, hrn⟩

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
      endSt.heap.contentDesc = some desc) ∧
    (∃ endSt,
      Jvm.runJvmRes cellUiHooks 20 InteractableCellKt_InteractableCell_lambda_2_0_prog
        (initComposeState [(0, .ext (.toggleableState drawState.toggleableStateName)), (1, .ext (.user .semanticsReceiver))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.toggleState = some drawState.toggleableStateName) := by
  cases drawState <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- UI Theorem 4: Canvas draw lambda (`lambda$3$0`) draws the exact theme color for `Alive`/`PendingAlive`/`PendingDead`
    across symbolic `sizeFraction` and `cornerFraction`, and draws nothing (`drawnColor = none`) when `Dead`. -/
theorem interactableCell_draw_lambda_equiv (drawState : CellDrawState)
    (sizeFraction cornerFraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 250 InteractableCellKt_InteractableCell_lambda_3_0_prog
        (initComposeState
          [(0, .ext (.user (.drawState drawState))),
           (1, .i64 cellAliveColor), (3, .i64 cellPendingAliveColor), (5, .i64 cellPendingDeadColor),
           (7, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (8, .ext .drawScope)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.drawnColor = drawState.drawnColor? cellAliveColor cellPendingAliveColor cellPendingDeadColor := by
  cases drawState <;> exact ⟨_, rfl, rfl⟩

/-- UI Theorem 5: `updateScope` recomposition lambda (`lambda$4`) forwards exact parameters +
    `updateChangedFlags (changed ||| 1)` + `defMask`. -/
theorem interactableCell_updateScope_lambda_equiv (drawState : CellDrawState) (contentDesc : String)
    (sizeFraction cornerFraction : Float32) (changed defMask : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 30 InteractableCellKt_InteractableCell_lambda_4_prog
        (initComposeState
          [(0, .ext (.modifier [])), (1, .ext (.user (.drawState drawState))),
           (2, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (3, .str contentDesc),
           (4, .ext (.user .onValueChangeFn)), (5, .null),
           (6, .i32 changed), (7, .i32 defMask), (8, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 ∧
      endSt.heap.recomposeArgs =
        [[.ext (.modifier []), .ext (.user (.drawState drawState)),
          .ext (.user (.roundRectShape sizeFraction cornerFraction)), .str contentDesc,
          .ext (.user .onValueChangeFn), .null, .ext .composer,
          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]] := by
  cases drawState <;> exact ⟨_, rfl, rfl, rfl⟩

end UiCells.KotlinJvmVerification
