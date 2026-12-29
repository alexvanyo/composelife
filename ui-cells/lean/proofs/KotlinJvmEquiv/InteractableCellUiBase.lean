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

/-- Domain heap tracking canvas size (`drawWidthBits`, `drawHeightBits`), click callbacks, and full `drawRoundRect` geometry. -/
structure CellUiUserHeap where
  drawWidthBits : UInt32 := (100.0 : Float32).toBits
  drawHeightBits : UInt32 := (100.0 : Float32).toBits
  toggledTo : Option Bool := none
  drawnColor : Option UInt64 := none
  drawnTopLeft : Option UInt64 := none
  drawnSize : Option UInt64 := none
  drawnCornerRadius : Option UInt64 := none
  deriving DecidableEq, Repr, Inhabited

/-- Pack two 32-bit IEEE-754 float bit patterns into a Compose 64-bit value class (`Size` / `Offset` / `CornerRadius`). -/
def packU32Pair (a b : UInt32) : UInt64 :=
  (a.toUInt64 <<< 32) ||| b.toUInt64

private theorem packU32Pair_hi (a b : UInt32) : (packU32Pair a b >>> 32).toUInt32 = a := by
  apply UInt32.eq_of_toBitVec_eq; ext i hi
  unfold packU32Pair
  simp [BitVec.getElem_setWidth, show 32 + i < 64 by omega, hi]

private theorem packU32Pair_hiSshr (a b : UInt32) :
    (UInt64.ofBitVec ((packU32Pair a b).toBitVec.sshiftRight 32)).toUInt32 = a := by
  apply UInt32.eq_of_toBitVec_eq; ext i hi
  unfold packU32Pair
  simp [BitVec.getLsbD_sshiftRight, show 32 + i < 64 by omega, show ¬(64 ≤ i) by omega,
    show ¬(32 + i < 32) by omega, hi]

private theorem packU32Pair_lo (a b : UInt32) : (packU32Pair a b &&& 4294967295).toUInt32 = b := by
  apply UInt32.eq_of_toBitVec_eq; ext i hi
  unfold packU32Pair
  simp
  intro _
  change Nat.testBit (4294967295 % 2^32) i = true
  have h1 : 4294967295 % 2^32 = 2^32 - 1 := by decide
  rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi

private theorem packU32Pair_loRaw (a b : UInt32) : (packU32Pair a b).toUInt32 = b := by
  apply UInt32.eq_of_toBitVec_eq; ext i hi
  unfold packU32Pair
  simp

private theorem packU32Pair_signExtend (a b : UInt32) :
    ((UInt64.ofBitVec (a.toBitVec.signExtend 64)) <<< 32) |||
      ((UInt64.ofBitVec (b.toBitVec.signExtend 64)) &&& 4294967295) = packU32Pair a b := by
  apply UInt64.eq_of_toBitVec_eq; ext i hi
  unfold packU32Pair
  by_cases h32 : i < 32
  · simp [BitVec.getElem_signExtend, h32]
    intro _
    change Nat.testBit (4294967295 % 2^64) i = true
    have h1 : 4294967295 % 2^64 = 2^32 - 1 := by decide
    rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h32
  · have hsub : i - 32 < 32 := by omega
    have hm : (4294967295#64)[i] = false := by
      change Nat.testBit (4294967295 % 2^64) i = false
      have h1 : 4294967295 % 2^64 = 2^32 - 1 := by decide
      rw [h1, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h32
    have hlsb : b.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge b.toBitVec i (by omega)
    simp [BitVec.getElem_signExtend, h32, hsub, hm, hlsb]

/-- Expected `topLeft` `Offset` passed to `drawRoundRect`:
    `Offset(size.width * (1 - sizeFraction) / 2, size.height * (1 - sizeFraction) / 2)`. -/
def expectedCellTopLeft (drawWidthBits drawHeightBits : UInt32) (sizeFraction : Float32) : UInt64 :=
  let w := Float32.ofBits drawWidthBits
  let h := Float32.ofBits drawHeightBits
  packU32Pair
    (w * (Float32.ofBits 1065353216 - sizeFraction) / Float32.ofBits 1073741824).toBits
    (h * (Float32.ofBits 1065353216 - sizeFraction) / Float32.ofBits 1073741824).toBits

/-- Expected `size` passed to `drawRoundRect`: `Size(size.width * sizeFraction, size.height * sizeFraction)`. -/
def expectedCellSize (drawWidthBits drawHeightBits : UInt32) (sizeFraction : Float32) : UInt64 :=
  packU32Pair
    (Float32.ofBits drawWidthBits * sizeFraction).toBits
    (Float32.ofBits drawHeightBits * sizeFraction).toBits

/-- Expected `cornerRadius` passed to `drawRoundRect`:
    `CornerRadius(size.width * sizeFraction * cornerFraction)` (symmetric x & y). -/
def expectedCellCornerRadius (drawWidthBits : UInt32) (sizeFraction cornerFraction : Float32) : UInt64 :=
  let r := (Float32.ofBits drawWidthBits * sizeFraction * cornerFraction).toBits
  packU32Pair r r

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

private def cellUiDescArity (cls method desc : String) : Option Nat :=
  match method with
  | "<init>" | "endRestartGroup" | "getCornerFraction" | "getEmpty" | "getSize-NH-jbRc"
  | "getSizeFraction" | "getSwitch-o7Vup1c" | "getUnspecified-0d7_KjU" | "isTraceInProgress"
  | "ordinal" | "rememberedValue" | "skipToGroupEnd" | "traceEventEnd" => some 0
  | "ToggleableState" | "box-impl" | "changed" | "changedInstance" | "constructor-impl"
  | "floatToRawIntBits" | "intBitsToFloat" | "invoke" | "sourceInformationMarkerEnd"
  | "startRestartGroup" | "throwNoWhenBranchMatchedException" | "updateChangedFlags"
  | "updateRememberedValue" | "updateScope" | "valueOf" => some 1
  | "areEqual" | "checkNotNullParameter" | "getAliveCellColor" | "getPendingAliveCellColor"
  | "getPendingDeadCellColor" | "setContentDescription" | "setToggleableState"
  | "shouldExecute" | "sourceInformation" | "times-7Ah8Wj8" => some 2
  | "sourceInformationMarkerStart" => some 3
  | "Canvas" | "traceEventStart" => some 4
  | "semantics$default" => some 5
  | "InteractableCell" => some 9
  | "drawRoundRect-u-Aw5IA$default" => some 11
  | "combinedClickable-hoGz1lA$default" => some 12
  | "LambdaMetafactory" =>
    if cls == "<invokedynamic-packed>" then
      match desc with
      | "(Landroidx/compose/ui/state/ToggleableState;)Lkotlin/jvm/functions/Function1;"
      | "(Ljava/lang/String;)Lkotlin/jvm/functions/Function1;" => some 17
      | "(Lkotlin/jvm/functions/Function1;Z)Lkotlin/jvm/functions/Function0;" => some 32
      | "(Lcom/alexvanyo/composelife/ui/cells/DrawState;JJJLcom/alexvanyo/composelife/preferences/CurrentShape;)Lkotlin/jvm/functions/Function1;" => some 81
      | _ => some 130
    else none
  | _ => none

/-- Compose JVM hooks for `InteractableCellKt`:
    preserves `sizeFraction`, `cornerFraction`, `drawRoundRect` geometry, and exact `recomposeArgs`. -/
def cellUiHooks : Jvm.JvmHooks CellUiExt CellUiHeap :=
  mkComposeHooks
    (descArity := cellUiDescArity)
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
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getAliveCellColor",
          [.ext (.user .themeObj), .ext .composer, _] =>
        some (some (.i64 cellAliveColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getPendingAliveCellColor",
          [.ext (.user .themeObj), .ext .composer, _] =>
        some (some (.i64 cellPendingAliveColor), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "getPendingDeadCellColor",
          [.ext (.user .themeObj), .ext .composer, _] =>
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
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "getSize-NH-jbRc", [.ext .drawScope] =>
        some (some (.i64 (packU32Pair st.heap.user.drawWidthBits st.heap.user.drawHeightBits)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRoundRect-u-Aw5IA$default",
          [.ext .drawScope, .i64 color, .i64 topLeft, .i64 sz, .i64 cornerRad,
           _, _, _, _, .i32 defaultMask, marker] =>
        -- Bits 0..3 correspond to verified args (color, topLeft, size, cornerRadius).
        if !marker.isNull || (defaultMask &&& 15) != 0 then none
        else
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
    (userEqualsModeled := fun
      | .themeObj
      | .drawState _
      | .onValueChangeFn => true
      | .roundRectShape sf cf => !sf.isNaN && !cf.isNaN
      | _ => false)
    (userRefEq? := fun a b =>
      match a, b with
      | .themeObj, .themeObj => some true
      | .drawState s1, .drawState s2 => some (s1 == s2)
      | .onValueChangeFn, .onValueChangeFn => some true
      | .roundRectShape _ _, .roundRectShape _ _ => none
      | .semanticsReceiver, .semanticsReceiver => none
      | _, _ => some false)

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

private def drawLambdaRawTopLeft (wBits hBits : UInt32) (sf : Float32) : UInt64 :=
  let sz := packU32Pair wBits hBits
  let ox := Float32.ofBits (UInt64.ofBitVec (sz.toBitVec.sshiftRight 32)).toUInt32 *
    (Float32.ofBits 1065353216 - sf) / Float32.ofBits 1073741824
  let oy := Float32.ofBits (sz &&& 4294967295).toUInt32 *
    (Float32.ofBits 1065353216 - sf) / Float32.ofBits 1073741824
  ((UInt64.ofBitVec (ox.toBits.toBitVec.signExtend 64)) <<< 32) |||
    ((UInt64.ofBitVec (oy.toBits.toBitVec.signExtend 64)) &&& 4294967295)

private def drawLambdaRawSize (wBits hBits : UInt32) (sf : Float32) : UInt64 :=
  let sz := packU32Pair wBits hBits
  packU32Pair
    (Float32.ofBits (sz >>> 32).toUInt32 * sf).toBits
    (Float32.ofBits sz.toUInt32 * sf).toBits

private def drawLambdaRawCornerRadius (wBits hBits : UInt32) (sf cf : Float32) : UInt64 :=
  let sz := packU32Pair wBits hBits
  let r := Float32.ofBits (UInt64.ofBitVec (sz.toBitVec.sshiftRight 32)).toUInt32 * sf * cf
  ((UInt64.ofBitVec (r.toBits.toBitVec.signExtend 64)) <<< 32) |||
    ((UInt64.ofBitVec (r.toBits.toBitVec.signExtend 64)) &&& 4294967295)

private theorem drawLambdaRawTopLeft_eq (wBits hBits : UInt32) (sf : Float32) :
    drawLambdaRawTopLeft wBits hBits sf = expectedCellTopLeft wBits hBits sf := by
  dsimp only [drawLambdaRawTopLeft, expectedCellTopLeft]
  rw [packU32Pair_hiSshr, packU32Pair_lo, packU32Pair_signExtend]

private theorem drawLambdaRawSize_eq (wBits hBits : UInt32) (sf : Float32) :
    drawLambdaRawSize wBits hBits sf = expectedCellSize wBits hBits sf := by
  dsimp only [drawLambdaRawSize, expectedCellSize]
  rw [packU32Pair_hi, packU32Pair_loRaw]

private theorem drawLambdaRawCornerRadius_eq (wBits hBits : UInt32) (sf cf : Float32) :
    drawLambdaRawCornerRadius wBits hBits sf cf = expectedCellCornerRadius wBits sf cf := by
  dsimp only [drawLambdaRawCornerRadius, expectedCellCornerRadius]
  rw [packU32Pair_hiSshr, packU32Pair_signExtend]

private def runDrawLambdaCheck (drawState : CellDrawState)
    (wBits hBits : UInt32) (sf cf : Float32) :
    Option (CellUiVal × Option UInt64 × Option UInt64 × Option UInt64 × Option UInt64) :=
  match Jvm.runJvmResFast cellUiHooks 250 InteractableCellKt_InteractableCell_lambda_3_0_prog 0
      InteractableCellKt_InteractableCell_lambda_3_0_prog
      (initComposeState
        [(0, .ext (.user (.drawState drawState))),
         (1, .i64 cellAliveColor), (3, .i64 cellPendingAliveColor), (5, .i64 cellPendingDeadColor),
         (7, .ext (.user (.roundRectShape sf cf))), (8, .ext .drawScope)]
        { user := { drawWidthBits := wBits, drawHeightBits := hBits } }) with
  | some (r, endSt) =>
    some (r, endSt.heap.user.drawnColor, endSt.heap.user.drawnTopLeft,
      endSt.heap.user.drawnSize, endSt.heap.user.drawnCornerRadius)
  | none => none

/-- UI Theorem 4: Canvas draw lambda (`lambda$3$0`) draws the exact theme color AND exact `drawRoundRect`
    geometry (`topLeft`, `size`, `cornerRadius`) for `Alive`/`PendingAlive`/`PendingDead` across symbolic
    `drawWidthBits`, `drawHeightBits`, `sizeFraction`, and `cornerFraction`, and draws nothing when `Dead`. -/
theorem interactableCell_draw_lambda_equiv (drawState : CellDrawState)
    (drawWidthBits drawHeightBits : UInt32) (sizeFraction cornerFraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cellUiHooks 250 InteractableCellKt_InteractableCell_lambda_3_0_prog
        (initComposeState
          [(0, .ext (.user (.drawState drawState))),
           (1, .i64 cellAliveColor), (3, .i64 cellPendingAliveColor), (5, .i64 cellPendingDeadColor),
           (7, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (8, .ext .drawScope)]
          { user := { drawWidthBits := drawWidthBits, drawHeightBits := drawHeightBits } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.drawnColor =
        drawState.drawnColor? cellAliveColor cellPendingAliveColor cellPendingDeadColor ∧
      endSt.heap.user.drawnTopLeft =
        (if drawState == .dead then none else some (expectedCellTopLeft drawWidthBits drawHeightBits sizeFraction)) ∧
      endSt.heap.user.drawnSize =
        (if drawState == .dead then none else some (expectedCellSize drawWidthBits drawHeightBits sizeFraction)) ∧
      endSt.heap.user.drawnCornerRadius =
        (if drawState == .dead then none
         else some (expectedCellCornerRadius drawWidthBits sizeFraction cornerFraction)) := by
  have heval : runDrawLambdaCheck drawState drawWidthBits drawHeightBits sizeFraction cornerFraction =
      some (.ext .unitObj,
        drawState.drawnColor? cellAliveColor cellPendingAliveColor cellPendingDeadColor,
        if drawState == .dead then none else some (drawLambdaRawTopLeft drawWidthBits drawHeightBits sizeFraction),
        if drawState == .dead then none else some (drawLambdaRawSize drawWidthBits drawHeightBits sizeFraction),
        if drawState == .dead then none
        else some (drawLambdaRawCornerRadius drawWidthBits drawHeightBits sizeFraction cornerFraction)) := by
    cases drawState <;> rfl
  unfold runDrawLambdaCheck at heval
  cases hr : Jvm.runJvmResFast cellUiHooks 250 InteractableCellKt_InteractableCell_lambda_3_0_prog 0
      InteractableCellKt_InteractableCell_lambda_3_0_prog
      (initComposeState
        [(0, .ext (.user (.drawState drawState))),
         (1, .i64 cellAliveColor), (3, .i64 cellPendingAliveColor), (5, .i64 cellPendingDeadColor),
         (7, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (8, .ext .drawScope)]
        { user := { drawWidthBits := drawWidthBits, drawHeightBits := drawHeightBits } }) with
  | none => simp [hr] at heval
  | some p =>
    rcases p with ⟨r, endSt⟩
    simp only [hr, Option.some.injEq, Prod.mk.injEq] at heval
    rcases heval with ⟨rfl, hcol, htl, hsz, hcr⟩
    rw [drawLambdaRawTopLeft_eq] at htl
    rw [drawLambdaRawSize_eq] at hsz
    rw [drawLambdaRawCornerRadius_eq] at hcr
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast _ _ _ 0 _ _ _ rfl rfl hr, hcol, htl, hsz, hcr⟩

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
