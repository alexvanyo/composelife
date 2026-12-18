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
import Jvm.Proofs
import RuntimeUtilsJvmSemantics
import KotlinJvmBytecode
import models.RuntimeUtilsModel
import theorems.RuntimeUtilsModelTheorems

namespace UiCommon.KotlinJvmVerification

open UiCommon.RuntimeUtilsJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.RuntimeUtilsModel

set_option maxRecDepth 8000

/-! ### Layered Lifted-Bytecode Dispatch Hooks for `PredictiveBackHandler` -/

/-- Level 0 hooks: dispatch leaf constructors, `Info.getId`, and inner state-delegate lambdas
    directly to their lifted `*_prog`s. -/
def pbHooks0 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { runtimeBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running", "<init>",
          "(FFFLcom/alexvanyo/composelife/ui/util/BackEventEdge;)V",
          edge :: prog :: ty :: tx :: recv :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 25 CompletablePredictiveBackState_Running_init_prog 0
            CompletablePredictiveBackState_Running_init_prog
            (initRuntimeJvmState [(0, recv), (1, tx), (2, ty), (3, prog), (4, edge)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo", "<init>",
          "(Lkotlin/uuid/Uuid;)V", idVal :: recv :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 15 CompletablePredictiveBackStateInfo_init_prog 0
            CompletablePredictiveBackStateInfo_init_prog
            (initRuntimeJvmState [(0, recv), (1, idVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt$rememberCompletablePredictiveBackStateHolder$1$1",
          "<init>",
          "(Lkotlin/uuid/Uuid;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/State;)V",
          preSt :: compSt :: idVal :: recv :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 20
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_init_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_init_prog
            (initRuntimeJvmState [(0, recv), (1, idVal), (2, compSt), (3, preSt)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => runtimeBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo", "getId",
          "()Lkotlin/uuid/Uuid;", recv :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 10 CompletablePredictiveBackStateInfo_getId_prog 0
            CompletablePredictiveBackStateInfo_getId_prog
            (initRuntimeJvmState [(0, recv)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => runtimeBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "rememberCompletablePredictiveBackStateHolder$lambda$1",
          "(Landroidx/compose/runtime/State;)Landroidx/navigationevent/NavigationEventHistory;",
          sVal :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 20
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_1_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_1_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "rememberCompletablePredictiveBackStateHolder$lambda$2",
          "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackState;",
          sVal :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 20
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_2_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_2_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "rememberCompletablePredictiveBackStateHolder$lambda$4",
          "(Landroidx/compose/runtime/MutableState;)Z",
          sVal :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 20
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_4_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_4_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "rememberCompletablePredictiveBackStateHolder$lambda$5",
          "(Landroidx/compose/runtime/MutableState;Z)V",
          bVal :: sVal :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 25
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_5_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_5_prog
            (initRuntimeJvmState [(0, sVal), (1, bVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "CompletablePredictiveBackStateHandler$lambda$0",
          "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function0;",
          sVal :: rest =>
        match Jvm.runJvmResFast runtimeBaseHooks 20
            PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_0_prog 0
            PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_0_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => runtimeBaseHooks.stepInvokeStatic st cls method desc }

/-- Level 1 hooks: add synthetic accessor forwarders and `copy` dispatches. -/
def pbHooks1 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { pbHooks0 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running", "copy",
          "(FFFLcom/alexvanyo/composelife/ui/util/BackEventEdge;)Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running;",
          edge :: prog :: ty :: tx :: recv :: rest =>
        match Jvm.runJvmResFast pbHooks0 20 CompletablePredictiveBackState_Running_copy_prog 0
            CompletablePredictiveBackState_Running_copy_prog
            (initRuntimeJvmState [(0, recv), (1, tx), (2, ty), (3, prog), (4, edge)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo", "copy",
          "(Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo;",
          idVal :: recv :: rest =>
        match Jvm.runJvmResFast pbHooks0 15 CompletablePredictiveBackStateInfo_copy_prog 0
            CompletablePredictiveBackStateInfo_copy_prog
            (initRuntimeJvmState [(0, recv), (1, idVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => pbHooks0.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "access$rememberCompletablePredictiveBackStateHolder$lambda$2",
          "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackState;",
          sVal :: rest =>
        match Jvm.runJvmResFast pbHooks0 10
            PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_2_prog 0
            PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_2_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "access$rememberCompletablePredictiveBackStateHolder$lambda$4",
          "(Landroidx/compose/runtime/MutableState;)Z",
          sVal :: rest =>
        match Jvm.runJvmResFast pbHooks0 10
            PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_4_prog 0
            PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_4_prog
            (initRuntimeJvmState [(0, sVal)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "access$rememberCompletablePredictiveBackStateHolder$lambda$5",
          "(Landroidx/compose/runtime/MutableState;Z)V",
          bVal :: sVal :: rest =>
        match Jvm.runJvmResFast pbHooks0 10
            PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_5_prog 0
            PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_5_prog
            (initRuntimeJvmState [(0, sVal), (1, bVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => pbHooks0.stepInvokeStatic st cls method desc }

/-- Level 2 hooks: dispatch `CompletablePredictiveBackStateHolderImpl` interface methods directly to
    the lifted `$rememberCompletablePredictiveBackStateHolder$1$1` programs. -/
def pbHooks2 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { pbHooks1 with
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolderImpl", "getId",
          "()Lkotlin/uuid/Uuid;", recv :: rest =>
        match Jvm.runJvmResFast pbHooks1 10
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog
            (initRuntimeJvmState [(0, recv)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolderImpl", "setCompleted",
          "(Z)V", bVal :: recv :: rest =>
        match Jvm.runJvmResFast pbHooks1 15
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_setCompleted_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_setCompleted_prog
            (initRuntimeJvmState [(0, recv), (1, bVal)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder", "getValue",
          "()Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackState;", recv :: rest =>
        match Jvm.runJvmResFast pbHooks1 20
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog 0
            PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
            (initRuntimeJvmState [(0, recv)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => pbHooks1.stepInvokeInterface st cls method desc }

/-- Level 3 hooks: dispatch recursive recomposition call from `CompletablePredictiveBackStateHandler$lambda$2`
    to `CompletablePredictiveBackStateHandler`. -/
def pbHooks3 : Jvm.JvmHooks RuntimeExt RuntimeHeap :=
  { pbHooks2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt",
          "CompletablePredictiveBackStateHandler",
          "(Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder;ZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)V",
          ch :: comp :: onBack :: en :: holder :: rest =>
        match Jvm.runJvmResFast pbHooks2 260 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog 0
            PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog
            (initRuntimeJvmState [(0, holder), (1, en), (2, onBack), (3, comp), (4, ch)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => pbHooks2.stepInvokeStatic st cls method desc }

/-- Helper to convert a `CompletablePredictiveBackState` model value into a `(RVal, JvmHeap)` pair. -/
def mkRunningHeap (tx ty pr : Float32) (edge : BackEventEdge) : Jvm.JvmHeap RuntimeExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running"
      [("touchX", .f32 tx), ("touchY", .f32 ty), ("progress", .f32 pr),
       ("backEventEdge", .ext (.backEventEdge edge))]] }

def mkInfoHeap (id : String) : Jvm.JvmHeap RuntimeExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo"
      [("id", .ext (.uuid id))]] }

def mkHolderHeap (id : String) (isCompleted : Bool) (preState : RVal)
    (extraObjs : Array (Jvm.HeapObj RuntimeExt) := #[]) : Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "androidx/compose/runtime/MutableState" [("value", .boxedBool isCompleted)],
      .instance "androidx/compose/runtime/MutableState" [("value", preState)],
      .instance "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt$rememberCompletablePredictiveBackStateHolder$1$1"
        [("id", .ext (.uuid id)),
         ("$isCompleted$delegate", .heapRef 0),
         ("$currentPreCompletedState$delegate", .heapRef 1)]
    ] ++ extraObjs }

private theorem pbHooks1_beqExt : pbHooks1.beqExt = runtimeBeqExt := rfl
private theorem pbHooks2_beqExt : pbHooks2.beqExt = runtimeBeqExt := rfl
private theorem pbHooks1_isZero? (v : RVal) : pbHooks1.isZero? v = v.asI32?.map (fun x => x == 0) := rfl

theorem pbHooks1_hiteZ (v : RVal) (t e : Option RVal) :
    pbHooks1.iteZero? v t e =
      match pbHooks1.isZero? v with | some true => t | some false => e | none => none := by
  have h1 : pbHooks1.iteZero? v t e =
      match v.asI32? with | some x => Jvm.defaultIteVal (x == 0) t e | none => none := rfl
  rw [h1, pbHooks1_isZero?]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

theorem pbHooks1_hiteNZ (v : RVal) (t e : Option RVal) :
    pbHooks1.iteNonZero? v t e =
      match pbHooks1.isZero? v with | some true => e | some false => t | none => none := by
  have h1 : pbHooks1.iteNonZero? v t e =
      match v.asI32? with | some x => Jvm.defaultIteVal (!(x == 0)) t e | none => none := rfl
  rw [h1, pbHooks1_isZero?]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

theorem equalsModeled_uuid_pbHooks1 (jh : Jvm.JvmHeap RuntimeExt) (id : String) :
    (Jvm.JvmVal.ext (RuntimeExt.uuid id)).equalsModeled jh (fun e => pbHooks1.beqExt e e) = true := by
  simp [Jvm.JvmVal.equalsModeled, pbHooks1_beqExt, runtimeBeqExt]

theorem equalsModeled_uuid_pbHooks2 (jh : Jvm.JvmHeap RuntimeExt) (id : String) :
    (Jvm.JvmVal.ext (RuntimeExt.uuid id)).equalsModeled jh (fun e => pbHooks2.beqExt e e) = true := by
  simp [Jvm.JvmVal.equalsModeled, pbHooks2_beqExt, runtimeBeqExt]

theorem equalsModeled_navTransInProgress_pbHooks2 (jh : Jvm.JvmHeap RuntimeExt) (ev : NavigationEventSnapshot) :
    (Jvm.JvmVal.ext (RuntimeExt.navTransInProgress ev)).equalsModeled jh (fun e => pbHooks2.beqExt e e) = true := by
  simp [Jvm.JvmVal.equalsModeled, pbHooks2_beqExt, runtimeBeqExt, UiCommon.Model.floatBitEq]

theorem equalsModeled_navTransIdle_pbHooks2 (jh : Jvm.JvmHeap RuntimeExt) :
    (Jvm.JvmVal.ext RuntimeExt.navTransIdle).equalsModeled jh (fun e => pbHooks2.beqExt e e) = true := by
  simp [Jvm.JvmVal.equalsModeled, pbHooks2_beqExt, runtimeBeqExt]

/-! ### `CompletablePredictiveBackState$Running` (15 methods) -/

theorem running_init_and_clinit_equiv (tx ty pr : Float32) (edge : BackEventEdge) (hp : RuntimeHeap) :
    let jh0 : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running" []] }
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 25 CompletablePredictiveBackState_Running_init_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .f32 tx), (2, .f32 ty), (3, .f32 pr),
          (4, .ext (.backEventEdge edge))] hp jh0) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "touchX" = some (.f32 tx) ∧
      rGetField? endSt.jvmHeap 0 "touchY" = some (.f32 ty) ∧
      rGetField? endSt.jvmHeap 0 "progress" = some (.f32 pr) ∧
      rGetField? endSt.jvmHeap 0 "backEventEdge" = some (.ext (.backEventEdge edge))) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 10 CompletablePredictiveBackState_Running_clinit_prog
        (initRuntimeJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running" "$stable" =
        some (.i32 8)) :=
  ⟨⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem running_getters_and_components_equiv (tx ty pr : Float32) (edge : BackEventEdge) (hp : RuntimeHeap) :
    let jh := mkRunningHeap tx ty pr edge
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_getTouchX_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.f32 tx) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_getTouchY_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.f32 ty) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_getProgress_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.f32 pr) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_getBackEventEdge_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.ext (.backEventEdge edge)) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_component1_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.f32 tx) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_component2_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.f32 ty) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_component3_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.f32 pr) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackState_Running_component4_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.ext (.backEventEdge edge)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem running_copy_and_copyDefault_equiv (tx ty pr tx' ty' pr' : Float32)
    (edge edge' : BackEventEdge) (hp : RuntimeHeap) :
    let jh := mkRunningHeap tx ty pr edge
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 20 CompletablePredictiveBackState_Running_copy_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .f32 tx'), (2, .f32 ty'), (3, .f32 pr'),
          (4, .ext (.backEventEdge edge'))] hp jh) = some (.heapRef 1, endSt) ∧
      rGetField? endSt.jvmHeap 1 "touchX" = some (.f32 tx') ∧
      rGetField? endSt.jvmHeap 1 "touchY" = some (.f32 ty') ∧
      rGetField? endSt.jvmHeap 1 "progress" = some (.f32 pr') ∧
      rGetField? endSt.jvmHeap 1 "backEventEdge" = some (.ext (.backEventEdge edge'))) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 45 CompletablePredictiveBackState_Running_copy_default_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .f32 tx'), (2, .f32 ty'), (3, .f32 pr'),
          (4, .ext (.backEventEdge edge')), (5, .i32 15), (6, .null)] hp jh) = some (.heapRef 1, endSt) ∧
      rGetField? endSt.jvmHeap 1 "touchX" = some (.f32 tx) ∧
      rGetField? endSt.jvmHeap 1 "touchY" = some (.f32 ty) ∧
      rGetField? endSt.jvmHeap 1 "progress" = some (.f32 pr) ∧
      rGetField? endSt.jvmHeap 1 "backEventEdge" = some (.ext (.backEventEdge edge))) :=
  ⟨⟨_, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem running_toString_and_hashCode_equiv (tx ty pr : Float32) (edge : BackEventEdge) (hp : RuntimeHeap) :
    let jh := mkRunningHeap tx ty pr edge
    Jvm.runJvm pbHooks1 20 CompletablePredictiveBackState_Running_toString_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) =
      some (.str ("Running(touchX=" ++ runtimeFormatFloat32 tx ++
        ", touchY=" ++ runtimeFormatFloat32 ty ++
        ", progress=" ++ runtimeFormatFloat32 pr ++
        ", backEventEdge=" ++ backEventEdgeToString edge ++ ")")) ∧
    Jvm.runJvm pbHooks1 40 CompletablePredictiveBackState_Running_hashCode_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (((javaFloatHashCode tx * 31 + javaFloatHashCode ty) * 31 + javaFloatHashCode pr) * 31 +
        backEventEdgeHashCode edge)) := by
  refine ⟨?_, rfl⟩
  have h : Jvm.runJvm pbHooks1 20 CompletablePredictiveBackState_Running_toString_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp (mkRunningHeap tx ty pr edge)) =
      some (.str ("Running(touchX=" ++ (runtimeFormatFloat32 tx ++
        (", touchY=" ++ (runtimeFormatFloat32 ty ++
        (", progress=" ++ (runtimeFormatFloat32 pr ++
        (", backEventEdge=" ++ (backEventEdgeToString edge ++ ")"))))))))) := rfl
  simpa [String.append_assoc] using h

private theorem javaFloatCompare_eq_zero_iff_floatCompareEq (a b : Float32) :
    (javaFloatCompare a b == 0) = floatCompareEq a b := by
  unfold javaFloatCompare floatCompareEq
  by_cases ha : a.isNaN = true
  · by_cases hb : b.isNaN = true <;> simp [ha, hb]
  · have ha' : a.isNaN = false := Bool.eq_false_iff.mpr ha
    by_cases hb : b.isNaN = true
    · simp [ha', hb]
    · have hb' : b.isNaN = false := Bool.eq_false_iff.mpr hb
      simp only [ha', hb', Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : a < b
      · simp [hlt]
      · by_cases hgt : b < a
        · simp [hlt, hgt]
        · by_cases hbits : a.toBits == b.toBits
          · simp [hlt, hgt, hbits]
          · by_cases hneg : a.toBits == 0x80000000
            · simp [hlt, hgt, hbits, hneg]
            · simp [hlt, hgt, hbits, hneg]

private theorem int32_toUInt32_eq_zero (x : Int32) :
    (x.toUInt32 == 0) = (x == 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have h' : x.toUInt32 ≠ 0 := by
      intro hu; apply h
      cases x with | ofUInt32 u =>
      simp at hu; subst hu; rfl
    rw [beq_false_of_ne h', beq_false_of_ne h]

private def mkTwoRunningHeap (tx1 ty1 pr1 tx2 ty2 pr2 : Float32) (e1 e2 : BackEventEdge) :
    Jvm.JvmHeap RuntimeExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running"
        [("touchX", .f32 tx1), ("touchY", .f32 ty1), ("progress", .f32 pr1),
         ("backEventEdge", .ext (.backEventEdge e1))],
      .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running"
        [("touchX", .f32 tx2), ("touchY", .f32 ty2), ("progress", .f32 pr2),
         ("backEventEdge", .ext (.backEventEdge e2))]
    ] }

private theorem pb1_valFast_step_ifeq (prog : List JvmInstr) (pc target f : Nat)
    (rest : List JvmInstr) (v : UInt32) (stk : List RVal) (locs : Nat → RVal)
    (jh : Jvm.JvmHeap RuntimeExt) (hp : RuntimeHeap) :
    Jvm.runJvmValFast pbHooks1 (f + 1) prog pc (.ifeq target :: rest)
      ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
    if v == 0 then
      Jvm.runJvmValFast pbHooks1 f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
    else
      Jvm.runJvmValFast pbHooks1 f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  have hz : pbHooks1.isZero? (.i32 v) = some (v == 0) := rfl
  conv => lhs; unfold Jvm.runJvmValFast
  dsimp only [Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
  rw [hz]
  cases v == 0 <;> rfl

private theorem running_eq_step_0_to_18 (tx1 ty1 pr1 tx2 ty2 pr2 : Float32)
    (e1 e2 : BackEventEdge) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkTwoRunningHeap tx1 ty1 pr1 tx2 ty2 pr2 e1 e2
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    let locs12 := setLocal st0.locals 2 (.heapRef 1)
    Jvm.runJvmValFast pbHooks1 (f + 14) CompletablePredictiveBackState_Running_equals_prog 0
      CompletablePredictiveBackState_Running_equals_prog st0 =
    Jvm.runJvmValFast pbHooks1 f CompletablePredictiveBackState_Running_equals_prog 18
      (CompletablePredictiveBackState_Running_equals_prog.drop 18)
      ⟨18, [.i32 (javaFloatCompare tx1 tx2).toUInt32], locs12, jh, hp⟩ := rfl

private theorem running_eq_step_21_to_26 (tx1 ty1 pr1 tx2 ty2 pr2 : Float32)
    (e1 e2 : BackEventEdge) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkTwoRunningHeap tx1 ty1 pr1 tx2 ty2 pr2 e1 e2
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    let locs12 := setLocal st0.locals 2 (.heapRef 1)
    Jvm.runJvmValFast pbHooks1 (f + 5) CompletablePredictiveBackState_Running_equals_prog 21
      (CompletablePredictiveBackState_Running_equals_prog.drop 21)
      ⟨21, [], locs12, jh, hp⟩ =
    Jvm.runJvmValFast pbHooks1 f CompletablePredictiveBackState_Running_equals_prog 26
      (CompletablePredictiveBackState_Running_equals_prog.drop 26)
      ⟨26, [.i32 (javaFloatCompare ty1 ty2).toUInt32], locs12, jh, hp⟩ := rfl

private theorem running_eq_step_29_to_34 (tx1 ty1 pr1 tx2 ty2 pr2 : Float32)
    (e1 e2 : BackEventEdge) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkTwoRunningHeap tx1 ty1 pr1 tx2 ty2 pr2 e1 e2
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    let locs12 := setLocal st0.locals 2 (.heapRef 1)
    Jvm.runJvmValFast pbHooks1 (f + 5) CompletablePredictiveBackState_Running_equals_prog 29
      (CompletablePredictiveBackState_Running_equals_prog.drop 29)
      ⟨29, [], locs12, jh, hp⟩ =
    Jvm.runJvmValFast pbHooks1 f CompletablePredictiveBackState_Running_equals_prog 34
      (CompletablePredictiveBackState_Running_equals_prog.drop 34)
      ⟨34, [.i32 (javaFloatCompare pr1 pr2).toUInt32], locs12, jh, hp⟩ := rfl

private theorem running_eq_step_37_to_end (tx1 ty1 pr1 tx2 ty2 pr2 : Float32)
    (e1 e2 : BackEventEdge) (hp : RuntimeHeap) (f : Nat) :
    let jh := mkTwoRunningHeap tx1 ty1 pr1 tx2 ty2 pr2 e1 e2
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    let locs12 := setLocal st0.locals 2 (.heapRef 1)
    Jvm.runJvmValFast pbHooks1 (f + 10) CompletablePredictiveBackState_Running_equals_prog 37
      (CompletablePredictiveBackState_Running_equals_prog.drop 37)
      ⟨37, [], locs12, jh, hp⟩ =
    some (.i32 (if e1 == e2 then 1 else 0)) := by
  cases e1 <;> cases e2 <;> rfl

theorem running_equals_equiv (tx1 ty1 pr1 tx2 ty2 pr2 : Float32)
    (e1 e2 : BackEventEdge) (hp : RuntimeHeap) :
    let jh := mkTwoRunningHeap tx1 ty1 pr1 tx2 ty2 pr2 e1 e2
    Jvm.runJvm pbHooks1 60 CompletablePredictiveBackState_Running_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm pbHooks1 60 CompletablePredictiveBackState_Running_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm pbHooks1 60 CompletablePredictiveBackState_Running_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      some (.i32 (if CompletablePredictiveBackState.structEq
          (.running tx1 ty1 pr1 e1) (.running tx2 ty2 pr2 e2) then 1 else 0)) := by
  refine ⟨Jvm.runJvm_of_runJvmValFast0 pbHooks1 pbHooks1_hiteZ pbHooks1_hiteNZ 60 _ _ _ rfl rfl,
          Jvm.runJvm_of_runJvmValFast0 pbHooks1 pbHooks1_hiteZ pbHooks1_hiteNZ 60 _ _ _ rfl rfl, ?_⟩
  have hstruct : CompletablePredictiveBackState.structEq
      (.running tx1 ty1 pr1 e1) (.running tx2 ty2 pr2 e2) =
      ((javaFloatCompare tx1 tx2 == 0) && (javaFloatCompare ty1 ty2 == 0) &&
       (javaFloatCompare pr1 pr2 == 0) && (e1 == e2)) := by
    simp only [CompletablePredictiveBackState.structEq, ← javaFloatCompare_eq_zero_iff_floatCompareEq]
  rw [hstruct]
  apply Jvm.runJvm_of_runJvmValFast0 pbHooks1 pbHooks1_hiteZ pbHooks1_hiteNZ 60 _ _ _ rfl
  rw [show (60 : Nat) = 46 + 14 by rfl, running_eq_step_0_to_18 tx1 ty1 pr1 tx2 ty2 pr2 e1 e2 hp 46]
  have hd18 : CompletablePredictiveBackState_Running_equals_prog.drop 18 =
      .ifeq 21 :: CompletablePredictiveBackState_Running_equals_prog.drop 19 := rfl
  have hd26 : CompletablePredictiveBackState_Running_equals_prog.drop 26 =
      .ifeq 29 :: CompletablePredictiveBackState_Running_equals_prog.drop 27 := rfl
  have hd34 : CompletablePredictiveBackState_Running_equals_prog.drop 34 =
      .ifeq 37 :: CompletablePredictiveBackState_Running_equals_prog.drop 35 := rfl
  rw [hd18, show (46 : Nat) = 45 + 1 by rfl, pb1_valFast_step_ifeq]
  cases hx : (javaFloatCompare tx1 tx2).toUInt32 == 0
  · have hx0 : (javaFloatCompare tx1 tx2 == 0) = false := by rw [← int32_toUInt32_eq_zero]; exact hx
    rw [hx0]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
  · have hx0 : (javaFloatCompare tx1 tx2 == 0) = true := by rw [← int32_toUInt32_eq_zero]; exact hx
    rw [hx0]; simp only [Bool.true_and, ↓reduceIte]
    rw [show (45 : Nat) = 40 + 5 by rfl, running_eq_step_21_to_26 tx1 ty1 pr1 tx2 ty2 pr2 e1 e2 hp 40]
    rw [hd26, show (40 : Nat) = 39 + 1 by rfl, pb1_valFast_step_ifeq]
    cases hy : (javaFloatCompare ty1 ty2).toUInt32 == 0
    · have hy0 : (javaFloatCompare ty1 ty2 == 0) = false := by rw [← int32_toUInt32_eq_zero]; exact hy
      rw [hy0]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    · have hy0 : (javaFloatCompare ty1 ty2 == 0) = true := by rw [← int32_toUInt32_eq_zero]; exact hy
      rw [hy0]; simp only [Bool.true_and, ↓reduceIte]
      rw [show (39 : Nat) = 34 + 5 by rfl, running_eq_step_29_to_34 tx1 ty1 pr1 tx2 ty2 pr2 e1 e2 hp 34]
      rw [hd34, show (34 : Nat) = 33 + 1 by rfl, pb1_valFast_step_ifeq]
      cases hp' : (javaFloatCompare pr1 pr2).toUInt32 == 0
      · have hp0 : (javaFloatCompare pr1 pr2 == 0) = false := by rw [← int32_toUInt32_eq_zero]; exact hp'
        rw [hp0]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hp0 : (javaFloatCompare pr1 pr2 == 0) = true := by rw [← int32_toUInt32_eq_zero]; exact hp'
        rw [hp0]; simp only [Bool.true_and, ↓reduceIte]
        rw [show (33 : Nat) = 23 + 10 by rfl]
        exact running_eq_step_37_to_end tx1 ty1 pr1 tx2 ty2 pr2 e1 e2 hp 23

/-! ### `CompletablePredictiveBackStateInfo` (8 methods) -/

theorem backStateInfo_methods_equiv (id id' : String) (hp : RuntimeHeap) :
    let jh0 : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" []] }
    let jh := mkInfoHeap id
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 15 CompletablePredictiveBackStateInfo_init_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .ext (.uuid id))] hp jh0) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "id" = some (.ext (.uuid id))) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackStateInfo_getId_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.ext (.uuid id)) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackStateInfo_component1_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) = some (.ext (.uuid id)) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 15 CompletablePredictiveBackStateInfo_copy_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .ext (.uuid id'))] hp jh) = some (.heapRef 1, endSt) ∧
      rGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid id'))) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 20 CompletablePredictiveBackStateInfo_copy_default_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .ext (.uuid id')), (2, .i32 1), (3, .null)] hp jh) =
        some (.heapRef 1, endSt) ∧
      rGetField? endSt.jvmHeap 1 "id" = some (.ext (.uuid id))) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackStateInfo_toString_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) =
      some (.str ("CompletablePredictiveBackStateInfo(id=" ++ id ++ ")")) ∧
    Jvm.runJvm pbHooks1 10 CompletablePredictiveBackStateInfo_hashCode_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (runtimeStringHashCode id)) :=
  ⟨⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl⟩

private theorem info_eq_step_0_to_17 (id1 id2 : String) (hp : RuntimeHeap) (f : Nat) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id1))],
          .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id2))]
        ] }
    let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
    let locs12 := setLocal st0.locals 2 (.heapRef 1)
    Jvm.runJvmValFast pbHooks1 (f + 13) CompletablePredictiveBackStateInfo_equals_prog 0
      CompletablePredictiveBackStateInfo_equals_prog st0 =
    Jvm.runJvmValFast pbHooks1 f CompletablePredictiveBackStateInfo_equals_prog 17
      (CompletablePredictiveBackStateInfo_equals_prog.drop 17)
      ⟨17, [.ext (.uuid id2), .ext (.uuid id1)], locs12, jh, hp⟩ := rfl

theorem backStateInfo_equals_equiv (id1 id2 : String) (hp : RuntimeHeap) :
    let jh : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id1))],
          .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id2))]
        ] }
    Jvm.runJvm pbHooks1 30 CompletablePredictiveBackStateInfo_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) = some (.i32 1) ∧
    Jvm.runJvm pbHooks1 30 CompletablePredictiveBackStateInfo_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .null)] hp jh) = some (.i32 0) ∧
    Jvm.runJvm pbHooks1 30 CompletablePredictiveBackStateInfo_equals_prog
      (initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      some (.i32 (if id1 == id2 then 1 else 0)) := by
  refine ⟨rfl, rfl, ?_⟩
  apply Jvm.runJvm_of_runJvmValFast0 pbHooks1 pbHooks1_hiteZ pbHooks1_hiteNZ 30 _ _ _ rfl
  let jh : Jvm.JvmHeap RuntimeExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id1))],
        .instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id2))]
      ] }
  let st0 := initRuntimeJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  let locs12 := setLocal st0.locals 2 (.heapRef 1)
  rw [show (30 : Nat) = 17 + 13 by rfl, info_eq_step_0_to_17 id1 id2 hp 17]
  have hd17 : CompletablePredictiveBackStateInfo_equals_prog.drop 17 =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
        CompletablePredictiveBackStateInfo_equals_prog.drop 18 := rfl
  rw [hd17]
  have hstep17 : Jvm.stepInstr pbHooks1
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨17, [.ext (.uuid id2), .ext (.uuid id1)], locs12, jh, hp⟩ =
      .inl (some ⟨18, [.bool (id1 == id2)], locs12, jh, hp⟩) :=
    Jvm.stepInstr_areEqual pbHooks1 (equalsModeled_uuid_pbHooks1 jh id1) (equalsModeled_uuid_pbHooks1 jh id2)
  conv => lhs; unfold Jvm.runJvmValFast
  dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
  rw [hstep17]
  cases heq : (id1 == id2) <;> rfl

/-! ### `PredictiveBackHandlerKt` Lambdas, Accessors, & `$1$1` Holder (17 methods) -/

theorem predictiveBack_delegate_lambdas_and_accessors_equiv
    (merged : List (Option String)) (idx : UInt32) (b b' : Bool) (hp : RuntimeHeap) :
    let jhHist : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "androidx/compose/runtime/MutableState"
          [("value", .ext (.navHistory merged idx))]] }
    let jhPre : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "androidx/compose/runtime/MutableState"
          [("value", .ext .backStateNotRunning)]] }
    let jhBool : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "androidx/compose/runtime/MutableState"
          [("value", .boxedBool b)]] }
    let jhCb : Jvm.JvmHeap RuntimeExt :=
      { objects := #[.instance "androidx/compose/runtime/MutableState"
          [("value", .ext (.callback "onBack"))]] }
    Jvm.runJvm pbHooks1 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_1_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhHist) = some (.ext (.navHistory merged idx)) ∧
    Jvm.runJvm pbHooks1 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_2_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhPre) = some (.ext .backStateNotRunning) ∧
    Jvm.runJvm pbHooks1 20 PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_2_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhPre) = some (.ext .backStateNotRunning) ∧
    Jvm.runJvm pbHooks1 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_4_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhBool) = some (.i32 (if b then 1 else 0)) ∧
    Jvm.runJvm pbHooks1 20 PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_4_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhBool) = some (.i32 (if b then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 25 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_5_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .bool b')] hp jhBool) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.boxedBool b')) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 25 PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_5_prog
        (initRuntimeJvmState [(0, .heapRef 0), (1, .bool b')] hp jhBool) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.boxedBool b')) ∧
    Jvm.runJvm pbHooks1 20 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_0_prog
      (initRuntimeJvmState [(0, .heapRef 0)] hp jhCb) = some (.ext (.callback "onBack")) ∧
    Jvm.runJvm pbHooks1 10 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_0_0_prog
      (initRuntimeJvmState [] hp {}) = some (.ext (.uuid hp.randomUuid)) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks1 15 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_3_0_prog
        (initRuntimeJvmState [] hp {}) = some (.heapRef 0, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.boxedBool false)) := by
  cases b <;> cases b' <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl, rfl⟩⟩

theorem predictiveBack_holder_inner_equiv (id : String) (isCompleted newComp : Bool) (hp : RuntimeHeap) :
    let jhInit : Jvm.JvmHeap RuntimeExt :=
      { objects := #[
          .instance "androidx/compose/runtime/MutableState" [("value", .boxedBool isCompleted)],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext .backStateNotRunning)],
          .instance "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt$rememberCompletablePredictiveBackStateHolder$1$1" []
        ] }
    let jh := mkHolderHeap id isCompleted (.ext .backStateNotRunning)
    (∃ endSt,
      Jvm.runJvmRes pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_init_prog
        (initRuntimeJvmState [(0, .heapRef 2), (1, .ext (.uuid id)), (2, .heapRef 0), (3, .heapRef 1)] hp jhInit) =
        some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 2 "id" = some (.ext (.uuid id))) ∧
    Jvm.runJvm pbHooks2 10 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog
      (initRuntimeJvmState [(0, .heapRef 2)] hp jh) = some (.ext (.uuid id)) ∧
    Jvm.runJvm pbHooks2 15 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_isCompleted_prog
      (initRuntimeJvmState [(0, .heapRef 2)] hp jh) = some (.i32 (if isCompleted then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes pbHooks2 15 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_setCompleted_prog
        (initRuntimeJvmState [(0, .heapRef 2), (1, .bool newComp)] hp jh) = some (.unit, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.boxedBool newComp)) ∧
    Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
      (initRuntimeJvmState [(0, .heapRef 2)] hp jh) =
      some (if isCompleted then .ext .backStateCompleted else .ext .backStateNotRunning) := by
  cases isCompleted <;> cases newComp <;>
    exact ⟨⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl, rfl⟩, rfl⟩

/-- Universal bytecode equivalence of `CompletablePredictiveBackStateHandler$lambda$1$0` (`onBackCompleted`):
    sets `isCompleted := true`, invokes `onBack`, and forces subsequent `holder.value` to `Completed`. -/
theorem predictiveBack_onBackCompleted_lambda_equiv (id : String) (initCompleted : Bool)
    (calls : Nat) :
    let hp : RuntimeHeap := { onBackCalls := calls }
    let jh := mkHolderHeap id initCompleted (.ext .backStateNotRunning)
      #[.instance "androidx/compose/runtime/MutableState" [("value", .ext (.callback "onBack"))]]
    let expected := onBackCompleted { isCompleted := initCompleted, onBackCalls := calls }
    ∃ endSt,
      Jvm.runJvmRes pbHooks2 25 PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_1_0_prog
        (initRuntimeJvmState [(0, .heapRef 2), (1, .heapRef 3)] hp jh) = some (.ext .unitObj, endSt) ∧
      rGetField? endSt.jvmHeap 0 "value" = some (.boxedBool expected.isCompleted) ∧
      endSt.heap.onBackCalls = expected.onBackCalls ∧
      Jvm.runJvm pbHooks2 20 PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
        (initRuntimeJvmState [(0, .heapRef 2)] endSt.heap endSt.jvmHeap) = some (.ext .backStateCompleted) := by
  cases initCompleted <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

end UiCommon.KotlinJvmVerification
