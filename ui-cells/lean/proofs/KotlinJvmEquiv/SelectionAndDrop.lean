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

import Jvm.Semantics
import SelectionDropJvmSemantics
import KotlinJvmBytecode
import models.SelectionAndDropModel
import theorems.SelectionAndDropModelTheorems

namespace UiCells.KotlinJvmVerification

open UiCells.SelectionDropJvmSemantics
open UiCells.KotlinJvmBytecode
open UiCells.SelectionDropModel
open ComposeJvm

set_option maxRecDepth 4000

def sdResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewport.<init>:(JF)V" =>
    some CellWindowViewport_init_prog
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewport.<init>:(JFLkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
    some CellWindowViewport_init_1_prog
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewport.copy-3MmeM6k:(JF)Lcom/alexvanyo/composelife/ui/cells/CellWindowViewport;" =>
    some CellWindowViewport_copy_prog
  | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview.<init>:(JLcom/alexvanyo/composelife/model/CellState;)V" =>
    some CellStateDropState_DropPreview_init_prog
  | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview.<init>:(JLcom/alexvanyo/composelife/model/CellState;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
    some CellStateDropState_DropPreview_init_1_prog
  | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview.copy-3MmeM6k:(JLcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview;" =>
    some CellStateDropState_DropPreview_copy_prog
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed.<init>:(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;Ljava/util/List;)V" =>
    some ViewportInteractionConfig_Fixed_init_prog
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable.<init>:(Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState;Ljava/util/List;)V" =>
    some ViewportInteractionConfig_Navigable_init_prog
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking.<init>:(Lcom/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState;Landroidx/compose/animation/core/AnimationSpec;Ljava/util/List;)V" =>
    some ViewportInteractionConfig_Tracking_init_prog
  | _ => none

def sdHooks : Jvm.JvmHooks SdExt SdHeap := mkSdHooks sdResolveProg 40

/-! ### `CellWindowViewport` -/

private def mkViewportHeap (off : UInt64) (sc : Float32) : Jvm.JvmHeap SdExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
      [("offset", .i64 off), ("scale", .f32 sc)]] }

theorem viewport_init_and_init1_equiv (off : UInt64) (sc : Float32) (hp : SdHeap) :
    let jh : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellWindowViewport" []] }
    (∃ endSt,
      Jvm.runJvmRes sdBaseHooks 20 CellWindowViewport_init_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off), (3, .f32 sc)] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      getField? endSt.jvmHeap 0 "scale" = some (.f32 sc)) ∧
    (∃ endSt,
      Jvm.runJvmRes sdHooks 15 CellWindowViewport_init_1_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off), (3, .f32 sc)] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      getField? endSt.jvmHeap 0 "scale" = some (.f32 sc)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem viewport_getters_and_clinit_equiv (off : UInt64) (sc : Float32) (hp : SdHeap) :
    let jh := mkViewportHeap off sc
    Jvm.runJvm sdBaseHooks 10 CellWindowViewport_getOffset_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i64 off) ∧
    Jvm.runJvm sdBaseHooks 10 CellWindowViewport_getScale_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.f32 sc) ∧
    Jvm.runJvm sdBaseHooks 10 CellWindowViewport_component1_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i64 off) ∧
    Jvm.runJvm sdBaseHooks 10 CellWindowViewport_component2_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.f32 sc) ∧
    Jvm.runJvm sdBaseHooks 5 CellWindowViewport_clinit_prog (initSdJvmState [] hp {}) = some .unit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `CellWindowViewport.copy` and `copy$default` across ALL 4 bitmask combinations (`0, 1, 2, 3`),
    executing the real lifted `copy-3MmeM6k` and `<init>` bytecode and verifying both fields on the new instance. -/
theorem viewport_copy_and_default_equiv (off0 off1 : UInt64) (sc0 sc1 : Float32)
    (keepOff keepSc : Bool) (hp : SdHeap) :
    let mask : UInt32 := (if keepOff then 1 else 0) ||| (if keepSc then 2 else 0)
    (∃ endSt,
      Jvm.runJvmRes sdHooks 25 CellWindowViewport_copy_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off1), (3, .f32 sc1)] hp (mkViewportHeap off0 sc0)) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "offset" = some (.i64 off1) ∧
      getField? endSt.jvmHeap 1 "scale" = some (.f32 sc1)) ∧
    (∃ endSt,
      Jvm.runJvmRes sdHooks 30 CellWindowViewport_copy_3MmeM6k_default_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off1), (3, .f32 sc1), (4, .i32 mask)]
          hp (mkViewportHeap off0 sc0)) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "offset" = some (.i64 (if keepOff then off0 else off1)) ∧
      getField? endSt.jvmHeap 1 "scale" = some (.f32 (if keepSc then sc0 else sc1))) := by
  cases keepOff <;> cases keepSc <;> exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem viewport_equals_hashCode_toString_equiv (off : UInt64) (sc : Float32) (hp : SdHeap) :
    let jh := mkViewportHeap off sc
    let jhWrong : Jvm.JvmHeap SdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
            [("offset", .i64 off), ("scale", .f32 sc)],
          .instance "java/lang/Object" []] }
    Jvm.runJvm sdBaseHooks 15 CellWindowViewport_equals_prog (initSdJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) =
      some (.i32 1) ∧
    Jvm.runJvm sdBaseHooks 15 CellWindowViewport_equals_prog (initSdJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
      some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 15 CellWindowViewport_equals_prog (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jhWrong) =
      some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 25 CellWindowViewport_hashCode_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (viewportHashCode hp.offsetHash Jvm.floatToIntBits ⟨off, sc⟩)) ∧
    Jvm.runJvm sdBaseHooks 20 CellWindowViewport_toString_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.str ("CellWindowViewport(offset=" ++ hp.offsetToString off ++ ", scale=" ++ hp.floatToString sc ++ ")")) :=
  ⟨rfl, rfl, rfl, rfl, by
    change some (Jvm.JvmVal.str _) = some (Jvm.JvmVal.str _)
    congr 2
    simp only [String.append_assoc]
    rfl⟩

/-- `CellWindowViewport.equals` across distinct instances: equal, unequal offset, unequal scale,
    signed zero distinction (`-0.0 ≠ +0.0`), and canonical NaN equality (`NaN == NaN`) under IEEE-754 `Float.compare`. -/
theorem viewport_equals_distinct_instances_equiv :
    let hp : SdHeap := {}
    let mk2 (o1 : UInt64) (s1 : Float32) (o2 : UInt64) (s2 : Float32) : Jvm.JvmHeap SdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/cells/CellWindowViewport" [("offset", .i64 o1), ("scale", .f32 s1)],
          .instance "com/alexvanyo/composelife/ui/cells/CellWindowViewport" [("offset", .i64 o2), ("scale", .f32 s2)]] }
    Jvm.runJvm sdBaseHooks 35 CellWindowViewport_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp (mk2 42 (1.5 : Float32) 42 (1.5 : Float32))) =
      some (.i32 1) ∧
    Jvm.runJvm sdBaseHooks 35 CellWindowViewport_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp (mk2 42 (1.5 : Float32) 99 (1.5 : Float32))) =
      some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 35 CellWindowViewport_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp (mk2 42 (1.5 : Float32) 42 (2.0 : Float32))) =
      some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 35 CellWindowViewport_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp
        (mk2 42 (Float32.ofBits 0x80000000) 42 (Float32.ofBits 0x00000000))) =
      some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 35 CellWindowViewport_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp
        (mk2 42 (Float32.ofBits 0x7fc00000) 42 (Float32.ofBits 0x7fc00001))) =
      some (.i32 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ### `ViewportInteractionConfig` (`Fixed`, `Navigable`, `Tracking`) -/

theorem config_fixed_equiv (vsId : Nat) (sl : List Nat) (hp : SdHeap) :
    let jhEmpty : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed" []] }
    let jhFull : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed"
          [("cellWindowViewportState", .ext (.viewportState vsId)),
           ("syncableMutableCellWindowViewportStates", .ext (.syncList sl))]] }
    (∃ endSt,
      Jvm.runJvmRes sdBaseHooks 25 ViewportInteractionConfig_Fixed_init_prog
        (initSdJvmState [(0, .heapRef 0), (1, .ext (.viewportState vsId)), (2, .ext (.syncList sl))] hp jhEmpty) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "cellWindowViewportState" = some (.ext (.viewportState vsId))) ∧
    (∃ endSt,
      Jvm.runJvmRes sdHooks 25 ViewportInteractionConfig_Fixed_init_1_prog
        (initSdJvmState [(0, .heapRef 0), (1, .ext (.viewportState vsId)), (2, .null), (3, .i32 2)] hp jhEmpty) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "syncableMutableCellWindowViewportStates" = some (.ext (.syncList []))) ∧
    Jvm.runJvm sdBaseHooks 10 ViewportInteractionConfig_Fixed_getCellWindowViewportState_prog
      (initSdJvmState [(0, .heapRef 0)] hp jhFull) = some (.ext (.viewportState vsId)) ∧
    Jvm.runJvm sdBaseHooks 10 ViewportInteractionConfig_Fixed_getSyncableMutableCellWindowViewportStates_prog
      (initSdJvmState [(0, .heapRef 0)] hp jhFull) = some (.ext (.syncList sl)) ∧
    (∃ endSt,
      Jvm.runJvmRes sdBaseHooks 10 ViewportInteractionConfig_Fixed_clinit_prog (initSdJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed" "$stable" =
        some (.i32 8)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl, rfl⟩⟩

theorem config_navigable_equiv (vsId : Nat) (sl : List Nat) (hp : SdHeap) :
    let jhEmpty : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable" []] }
    let jhFull : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable"
          [("mutableCellWindowViewportState", .ext (.mutableViewportState vsId)),
           ("syncableMutableCellWindowViewportStates", .ext (.syncList sl))]] }
    (∃ endSt,
      Jvm.runJvmRes sdBaseHooks 25 ViewportInteractionConfig_Navigable_init_prog
        (initSdJvmState [(0, .heapRef 0), (1, .ext (.mutableViewportState vsId)), (2, .ext (.syncList sl))] hp jhEmpty) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "mutableCellWindowViewportState" = some (.ext (.mutableViewportState vsId))) ∧
    (∃ endSt,
      Jvm.runJvmRes sdHooks 25 ViewportInteractionConfig_Navigable_init_1_prog
        (initSdJvmState [(0, .heapRef 0), (1, .ext (.mutableViewportState vsId)), (2, .null), (3, .i32 2)] hp jhEmpty) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "syncableMutableCellWindowViewportStates" = some (.ext (.syncList []))) ∧
    Jvm.runJvm sdBaseHooks 10 ViewportInteractionConfig_Navigable_getMutableCellWindowViewportState_prog
      (initSdJvmState [(0, .heapRef 0)] hp jhFull) = some (.ext (.mutableViewportState vsId)) ∧
    Jvm.runJvm sdBaseHooks 10 ViewportInteractionConfig_Navigable_getSyncableMutableCellWindowViewportStates_prog
      (initSdJvmState [(0, .heapRef 0)] hp jhFull) = some (.ext (.syncList sl)) ∧
    (∃ endSt,
      Jvm.runJvmRes sdBaseHooks 10 ViewportInteractionConfig_Navigable_clinit_prog (initSdJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable" "$stable" =
        some (.i32 8)) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl, rfl⟩⟩

theorem config_tracking_equiv (vsId specId : Nat) (sl : List Nat) (hp : SdHeap) :
    let jhEmpty : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking" []] }
    let jhFull : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking"
          [("trackingCellWindowViewportState", .ext (.trackingViewportState vsId)),
           ("trackingAnimationSpec", .ext (.animSpec specId)),
           ("syncableMutableCellWindowViewportStates", .ext (.syncList sl))]] }
    (∃ endSt,
      Jvm.runJvmRes sdBaseHooks 30 ViewportInteractionConfig_Tracking_init_prog
        (initSdJvmState [(0, .heapRef 0), (1, .ext (.trackingViewportState vsId)),
          (2, .ext (.animSpec specId)), (3, .ext (.syncList sl))] hp jhEmpty) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "trackingAnimationSpec" = some (.ext (.animSpec specId))) ∧
    (∃ endSt,
      Jvm.runJvmRes sdHooks 35 ViewportInteractionConfig_Tracking_init_1_prog
        (initSdJvmState [(0, .heapRef 0), (1, .ext (.trackingViewportState vsId)),
          (2, .null), (3, .null), (4, .i32 6)] hp jhEmpty) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "trackingAnimationSpec" = some (.ext (.animSpec 0)) ∧
      getField? endSt.jvmHeap 0 "syncableMutableCellWindowViewportStates" = some (.ext (.syncList []))) ∧
    Jvm.runJvm sdBaseHooks 10 ViewportInteractionConfig_Tracking_getTrackingCellWindowViewportState_prog
      (initSdJvmState [(0, .heapRef 0)] hp jhFull) = some (.ext (.trackingViewportState vsId)) ∧
    Jvm.runJvm sdBaseHooks 10 ViewportInteractionConfig_Tracking_getTrackingAnimationSpec_prog
      (initSdJvmState [(0, .heapRef 0)] hp jhFull) = some (.ext (.animSpec specId)) ∧
    Jvm.runJvm sdBaseHooks 10 ViewportInteractionConfig_Tracking_getSyncableMutableCellWindowViewportStates_prog
      (initSdJvmState [(0, .heapRef 0)] hp jhFull) = some (.ext (.syncList sl)) ∧
    Jvm.runJvm sdBaseHooks 5 ViewportInteractionConfig_Tracking_clinit_prog (initSdJvmState [] hp {}) = some .unit :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-! ### `SelectionStateKt` -/

private def rememberSelInitLamSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionStateKt.rememberMutableSelectionStateHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl;"

theorem selectionState_factories_equiv (svId compId : Nat) :
    let hp0 : SdHeap := { rememberedHolder := svId }
    Jvm.runJvm sdBaseHooks 20 SelectionStateKt_SelectionStateHolder_prog
      (initSdJvmState [(0, .ext (.selectionSessionVal svId))] hp0 {}) = some (.ext (.selectionHolder svId)) ∧
    Jvm.runJvm sdBaseHooks 20 SelectionStateKt_MutableSelectionStateHolder_prog
      (initSdJvmState [(0, .ext (.selectionSessionVal svId))] hp0 {}) = some (.ext (.mutableSelectionHolder svId)) ∧
    Jvm.runJvm sdBaseHooks 15 SelectionStateKt_rememberMutableSelectionStateHolder_lambda_0_0_prog
      (initSdJvmState [(0, .ext (.selectionSessionVal svId))] hp0 {}) = some (.ext (.mutableSelectionHolder svId)) ∧
    (∃ st1,
      Jvm.runJvmRes sdBaseHooks 130 SelectionStateKt_rememberMutableSelectionStateHolder_prog
        (initSdJvmState [(0, .ext (.selectionSessionVal svId)), (1, .ext (.composer compId)), (2, .i32 0)] hp0 {}) =
        some (.ext (.mutableSelectionHolder svId), st1) ∧
      st1.heap.lastRememberSerializable =
        some (.heapRef 0, .ext .kSerializer, .null, .ext (.lambda rememberSelInitLamSig (some svId)))) :=
  ⟨rfl, rfl, rfl, ⟨_, rfl, rfl⟩⟩

/-- Two-pass Composer slot-table caching for `rememberMutableSelectionStateHolder`:
    recomposition with the same `SessionValue` hits the `remember` cache (`rememberWriteCount` stays 1),
    while changing it misses the cache and updates the remembered lambda (`rememberWriteCount` increments to 2). -/
theorem selectionState_remember_caching_equiv :
    let hp0 : SdHeap := { rememberedHolder := 7 }
    ∃ st1 st2 st3,
      Jvm.runJvmRes sdBaseHooks 130 SelectionStateKt_rememberMutableSelectionStateHolder_prog
        (initSdJvmState [(0, .ext (.selectionSessionVal 7)), (1, .ext (.composer 0)), (2, .i32 0)] hp0 {}) =
        some (.ext (.mutableSelectionHolder 7), st1) ∧
      st1.heap.rememberWriteCount = 1 ∧
      st1.heap.lastRememberSerializable =
        some (.heapRef 0, .ext .kSerializer, .null, .ext (.lambda rememberSelInitLamSig (some 7))) ∧
      Jvm.runJvmRes sdBaseHooks 130 SelectionStateKt_rememberMutableSelectionStateHolder_prog
        (initSdJvmState [(0, .ext (.selectionSessionVal 7)), (1, .ext (.composer 0)), (2, .i32 0)]
          { st1.heap with composer := Compose.startRestartGroup (Compose.beginRecompose st1.heap.composer) 0 } {}) =
        some (.ext (.mutableSelectionHolder 7), st2) ∧
      st2.heap.rememberWriteCount = 1 ∧
      st2.heap.lastRememberSerializable =
        some (.heapRef 0, .ext .kSerializer, .null, .ext (.lambda rememberSelInitLamSig (some 7))) ∧
      Jvm.runJvmRes sdBaseHooks 130 SelectionStateKt_rememberMutableSelectionStateHolder_prog
        (initSdJvmState [(0, .ext (.selectionSessionVal 8)), (1, .ext (.composer 0)), (2, .i32 0)]
          { st2.heap with composer := Compose.startRestartGroup (Compose.beginRecompose st2.heap.composer) 0 } {}) =
        some (.ext (.mutableSelectionHolder 7), st3) ∧
      st3.heap.rememberWriteCount = 2 ∧
      st3.heap.lastRememberSerializable =
        some (.heapRef 0, .ext .kSerializer, .null, .ext (.lambda rememberSelInitLamSig (some 8))) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### `CellStateDropState$DropPreview` -/

private def mkDropPreviewHeap (off : UInt64) (csId : Nat) : Jvm.JvmHeap SdExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview"
      [("offset", .i64 off), ("cellState", .ext (.cellState csId))]] }

theorem dropPreview_init_and_init1_equiv (off : UInt64) (csId : Nat) (hp : SdHeap) :
    let jh : Jvm.JvmHeap SdExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview" []] }
    (∃ endSt,
      Jvm.runJvmRes sdBaseHooks 25 CellStateDropState_DropPreview_init_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off), (3, .ext (.cellState csId))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      getField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellState csId))) ∧
    (∃ endSt,
      Jvm.runJvmRes sdHooks 15 CellStateDropState_DropPreview_init_1_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off), (3, .ext (.cellState csId))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "offset" = some (.i64 off) ∧
      getField? endSt.jvmHeap 0 "cellState" = some (.ext (.cellState csId))) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem dropPreview_getters_and_clinit_equiv (off : UInt64) (csId : Nat) (hp : SdHeap) :
    let jh := mkDropPreviewHeap off csId
    Jvm.runJvm sdBaseHooks 10 CellStateDropState_DropPreview_getOffset_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i64 off) ∧
    Jvm.runJvm sdBaseHooks 10 CellStateDropState_DropPreview_getCellState_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.cellState csId)) ∧
    Jvm.runJvm sdBaseHooks 10 CellStateDropState_DropPreview_component1_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i64 off) ∧
    Jvm.runJvm sdBaseHooks 10 CellStateDropState_DropPreview_component2_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.cellState csId)) ∧
    Jvm.runJvm sdBaseHooks 5 CellStateDropState_DropPreview_clinit_prog (initSdJvmState [] hp {}) = some .unit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `DropPreview.copy` and `copy$default` across ALL 4 bitmask combinations (`0, 1, 2, 3`),
    executing the real lifted `copy-3MmeM6k` and `<init>` bytecode and verifying both fields on the new instance. -/
theorem dropPreview_copy_and_default_equiv (off0 off1 : UInt64) (cs0 cs1 : Nat)
    (keepOff keepCs : Bool) (hp : SdHeap) :
    let mask : UInt32 := (if keepOff then 1 else 0) ||| (if keepCs then 2 else 0)
    (∃ endSt,
      Jvm.runJvmRes sdHooks 25 CellStateDropState_DropPreview_copy_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off1), (3, .ext (.cellState cs1))] hp (mkDropPreviewHeap off0 cs0)) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "offset" = some (.i64 off1) ∧
      getField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellState cs1))) ∧
    (∃ endSt,
      Jvm.runJvmRes sdHooks 30 CellStateDropState_DropPreview_copy_3MmeM6k_default_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off1), (3, .ext (.cellState cs1)), (4, .i32 mask)]
          hp (mkDropPreviewHeap off0 cs0)) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "offset" = some (.i64 (if keepOff then off0 else off1)) ∧
      getField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellState (if keepCs then cs0 else cs1)))) := by
  cases keepOff <;> cases keepCs <;> exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

theorem dropPreview_equals_hashCode_toString_equiv (off : UInt64) (csId : Nat) (hp : SdHeap) :
    let jh := mkDropPreviewHeap off csId
    let jhWrong : Jvm.JvmHeap SdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview"
            [("offset", .i64 off), ("cellState", .ext (.cellState csId))],
          .instance "java/lang/Object" []] }
    Jvm.runJvm sdBaseHooks 15 CellStateDropState_DropPreview_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm sdBaseHooks 15 CellStateDropState_DropPreview_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 15 CellStateDropState_DropPreview_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jhWrong) = some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 25 CellStateDropState_DropPreview_hashCode_prog
      (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (dropPreviewHashCode hp.offsetHash hp.cellStateHash ⟨off, csId⟩)) ∧
    Jvm.runJvm sdBaseHooks 20 CellStateDropState_DropPreview_toString_prog
      (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.str ("DropPreview(offset=" ++ hp.offsetToString off ++ ", cellState=" ++ hp.cellStateToString csId ++ ")")) :=
  ⟨rfl, rfl, rfl, rfl, by
    change some (Jvm.JvmVal.str _) = some (Jvm.JvmVal.str _)
    congr 2
    simp only [String.append_assoc]
    rfl⟩

/-- `DropPreview.equals` across distinct instances: equal, unequal offset, and unequal `cellState`. -/
theorem dropPreview_equals_distinct_instances_equiv :
    let hp : SdHeap := {}
    let mk2 (o1 : UInt64) (c1 : Nat) (o2 : UInt64) (c2 : Nat) : Jvm.JvmHeap SdExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview"
            [("offset", .i64 o1), ("cellState", .ext (.cellState c1))],
          .instance "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview"
            [("offset", .i64 o2), ("cellState", .ext (.cellState c2))]] }
    Jvm.runJvm sdBaseHooks 35 CellStateDropState_DropPreview_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp (mk2 7 3 7 3)) = some (.i32 1) ∧
    Jvm.runJvm sdBaseHooks 35 CellStateDropState_DropPreview_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp (mk2 7 3 8 3)) = some (.i32 0) ∧
    Jvm.runJvm sdBaseHooks 35 CellStateDropState_DropPreview_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp (mk2 7 3 7 4)) = some (.i32 0) :=
  ⟨rfl, rfl, rfl⟩

end UiCells.KotlinJvmVerification
