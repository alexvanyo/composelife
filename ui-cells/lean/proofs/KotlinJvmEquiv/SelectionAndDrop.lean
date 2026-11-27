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

set_option maxRecDepth 4000

def sdResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewport.<init>:(JF)V" =>
    some CellWindowViewport_init_prog
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewport.<init>:(JFLkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
    some CellWindowViewport_init_1_prog
  | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview.<init>:(JLcom/alexvanyo/composelife/model/CellState;)V" =>
    some CellStateDropState_DropPreview_init_prog
  | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview.<init>:(JLcom/alexvanyo/composelife/model/CellState;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
    some CellStateDropState_DropPreview_init_1_prog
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

theorem viewport_copy_and_default_equiv (off : UInt64) (sc : Float32) (hp : SdHeap) :
    (∃ endSt,
      Jvm.runJvmRes
        { sdBaseHooks with
          stepInvokeSpecial := fun st cls method desc =>
            match cls, method, desc, st.stack with
            | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "<init>",
                "(JFLkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: vsc :: voff :: recv :: rest =>
              match Jvm.runJvmRes sdBaseHooks 20 CellWindowViewport_init_prog
                (initSdJvmState [(0, recv), (1, voff), (3, vsc)] st.heap st.jvmHeap) with
              | some (_, es) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := es.heap, jvmHeap := es.jvmHeap })
              | none => .inr none
            | _, _, _, _ => sdBaseHooks.stepInvokeSpecial st cls method desc }
        20 CellWindowViewport_copy_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off), (3, .f32 sc)] hp (mkViewportHeap 0 (Float32.ofBits 0))) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "offset" = some (.i64 off) ∧
      getField? endSt.jvmHeap 1 "scale" = some (.f32 sc)) ∧
    Jvm.runJvm
      { sdBaseHooks with
        stepInvokeVirtual := fun st cls method desc =>
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "copy-3MmeM6k", _, _ :: _ :: recv :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := recv :: rest })
          | _, _, _, _ => sdBaseHooks.stepInvokeVirtual st cls method desc }
      25 CellWindowViewport_copy_3MmeM6k_default_prog
      (initSdJvmState [(0, .heapRef 0), (1, .i64 0), (3, .f32 (Float32.ofBits 0)), (4, .i32 3)]
        hp (mkViewportHeap off sc)) =
      some (.heapRef 0) :=
  ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩

theorem viewport_equals_hashCode_toString_equiv (off : UInt64) (sc : Float32) (hp : SdHeap) :
    let jh := mkViewportHeap off sc
    Jvm.runJvm sdBaseHooks 10 CellWindowViewport_equals_prog (initSdJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) =
      some (.i32 1) ∧
    Jvm.runJvm sdBaseHooks 25 CellWindowViewport_hashCode_prog (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (viewportHashCode hp.offsetHash hp.floatHash ⟨off, sc⟩)) ∧
    Jvm.runJvm sdBaseHooks 15 CellWindowViewport_toString_prog (initSdJvmState [(0, .heapRef 0)] hp jh) = none :=
  ⟨rfl, rfl, rfl⟩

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

theorem selectionState_factories_equiv (svId compId : Nat) (hp : SdHeap) :
    Jvm.runJvm sdBaseHooks 20 SelectionStateKt_SelectionStateHolder_prog
      (initSdJvmState [(0, .ext (.selectionSessionVal svId))] hp {}) = some (.ext (.selectionHolder svId)) ∧
    Jvm.runJvm sdBaseHooks 20 SelectionStateKt_MutableSelectionStateHolder_prog
      (initSdJvmState [(0, .ext (.selectionSessionVal svId))] hp {}) = some (.ext (.mutableSelectionHolder svId)) ∧
    Jvm.runJvm sdBaseHooks 15 SelectionStateKt_rememberMutableSelectionStateHolder_lambda_0_0_prog
      (initSdJvmState [(0, .ext (.selectionSessionVal svId))] hp {}) = some (.ext (.mutableSelectionHolder svId)) ∧
    Jvm.runJvm sdBaseHooks 130 SelectionStateKt_rememberMutableSelectionStateHolder_prog
      (initSdJvmState [(0, .ext (.selectionSessionVal svId)), (1, .ext (.composer compId)), (2, .i32 0)] hp {}) =
      some (.ext (.mutableSelectionHolder hp.rememberedHolder)) :=
  ⟨rfl, rfl, rfl, rfl⟩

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
      getField? endSt.jvmHeap 0 "offset" = some (.i64 off)) :=
  ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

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

theorem dropPreview_copy_and_default_equiv (off : UInt64) (csId : Nat) (hp : SdHeap) :
    (∃ endSt,
      Jvm.runJvmRes
        { sdBaseHooks with
          stepInvokeSpecial := fun st cls method desc =>
            match cls, method, desc, st.stack with
            | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview", "<init>",
                "(JLcom/alexvanyo/composelife/model/CellState;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
                _ :: vcs :: voff :: recv :: rest =>
              match Jvm.runJvmRes sdBaseHooks 25 CellStateDropState_DropPreview_init_prog
                (initSdJvmState [(0, recv), (1, voff), (3, vcs)] st.heap st.jvmHeap) with
              | some (_, es) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := es.heap, jvmHeap := es.jvmHeap })
              | none => .inr none
            | _, _, _, _ => sdBaseHooks.stepInvokeSpecial st cls method desc }
        25 CellStateDropState_DropPreview_copy_prog
        (initSdJvmState [(0, .heapRef 0), (1, .i64 off), (3, .ext (.cellState csId))] hp (mkDropPreviewHeap 0 0)) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "offset" = some (.i64 off) ∧
      getField? endSt.jvmHeap 1 "cellState" = some (.ext (.cellState csId))) ∧
    Jvm.runJvm
      { sdBaseHooks with
        stepInvokeVirtual := fun st cls method desc =>
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview", "copy-3MmeM6k", _, _ :: _ :: recv :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := recv :: rest })
          | _, _, _, _ => sdBaseHooks.stepInvokeVirtual st cls method desc }
      25 CellStateDropState_DropPreview_copy_3MmeM6k_default_prog
      (initSdJvmState [(0, .heapRef 0), (1, .i64 0), (3, .null), (4, .i32 3)] hp (mkDropPreviewHeap off csId)) =
      some (.heapRef 0) :=
  ⟨⟨_, rfl, rfl, rfl⟩, rfl⟩

theorem dropPreview_equals_hashCode_toString_equiv (off : UInt64) (csId : Nat) (hp : SdHeap) :
    let jh := mkDropPreviewHeap off csId
    Jvm.runJvm sdBaseHooks 10 CellStateDropState_DropPreview_equals_prog
      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm sdBaseHooks 25 CellStateDropState_DropPreview_hashCode_prog
      (initSdJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (dropPreviewHashCode hp.offsetHash hp.cellStateHash ⟨off, csId⟩)) ∧
    Jvm.runJvm sdBaseHooks 15 CellStateDropState_DropPreview_toString_prog
      (initSdJvmState [(0, .heapRef 0)] hp jh) = none :=
  ⟨rfl, rfl, rfl⟩

end UiCells.KotlinJvmVerification
