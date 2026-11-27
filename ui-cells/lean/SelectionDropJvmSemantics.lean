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

import Jvm
import models.SelectionAndDropModel

namespace UiCells.SelectionDropJvmSemantics

export Jvm (JvmInstr setLocal)

open UiCells.SelectionDropModel

inductive SdExt where
  | viewportState (id : Nat)
  | mutableViewportState (id : Nat)
  | trackingViewportState (id : Nat)
  | animSpec (id : Nat)
  | syncList (xs : List Nat)
  | selectionSessionVal (id : Nat)
  | selectionHolder (svId : Nat)
  | mutableSelectionHolder (svId : Nat)
  | cellState (id : Nat)
  | composer (id : Nat)
  | composerEmpty
  | companion (cls : String)
  | kSerializer
  | lambda (target : String)
  deriving DecidableEq, Repr, Inhabited

structure SdHeap where
  offsetHash : UInt64 → UInt32 := fun _ => 0
  floatHash : Float32 → UInt32 := fun _ => 0
  floatCmp : Float32 → Float32 → UInt32 := fun a b => if a == b then 0 else 1
  cellStateHash : Nat → UInt32 := fun _ => 0
  rememberedHolder : Nat := 0

abbrev SdVal := Jvm.JvmVal SdExt
abbrev SdState := Jvm.JvmState SdExt SdHeap

def initSdJvmState (slots : List (Nat × SdVal))
    (hp : SdHeap := {}) (jh : Jvm.JvmHeap SdExt := {}) : SdState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def getField? (jh : Jvm.JvmHeap SdExt) (addr : Nat) (field : String) : Option SdVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def sdBaseHooks : Jvm.JvmHooks SdExt SdHeap where
  beqExt a b := a == b
  beqRefExt a b :=
    match a, b with
    | .composerEmpty, .composerEmpty => some true
    | _, _ => none
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/animation/core/AnimationSpec", .ext (.animSpec _) => some v
    | "com/alexvanyo/composelife/ui/cells/SelectionStateHolder", .ext (.selectionHolder _) => some v
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder", .ext (.mutableSelectionHolder _) => some v
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", .ext (.mutableSelectionHolder _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.lambda _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", "Companion" =>
      some (.ext (.companion "MutableSelectionStateHolderImpl"))
    | "androidx/compose/runtime/Composer", "Companion" =>
      some (.ext (.companion "Composer"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/cells/SelectionStateKt$SelectionStateHolder$1", "<init>",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        .ext (.selectionSessionVal svId) :: .heapRef addr :: rest =>
      let v : SdVal := .ext (.selectionHolder svId)
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", "<init>",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        .ext (.selectionSessionVal svId) :: .heapRef addr :: rest =>
      let v : SdVal := .ext (.mutableSelectionHolder svId)
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "toString-impl", "(J)Ljava/lang/String;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str "Offset" :: rest })
    | "androidx/compose/ui/geometry/Offset", "hashCode-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some o => .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.offsetHash o) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb => .inl (some { st with pc := st.pc + 1, stack := .bool (va == vb) :: rest })
      | _, _ => .inr none
    | "java/lang/Float", "hashCode", "(F)I", v :: rest =>
      match v.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.floatHash f) :: rest })
      | none => .inr none
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some fa, some fb => .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.floatCmp fa fb) :: rest })
      | _, _ => .inr none
    | "kotlin/collections/CollectionsKt", "emptyList", "()Ljava/util/List;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.syncList []) :: rest })
    | "androidx/compose/animation/core/AnimationSpecKt", "spring$default",
        "(FFLjava/lang/Object;ILjava/lang/Object;)Landroidx/compose/animation/core/SpringSpec;",
        _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec 0) :: rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V", _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/saveable/RememberSerializableKt", "rememberSerializable",
        "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
        _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableSelectionHolder st.heap.rememberedHolder) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Companion", "serializer",
        "()Lkotlinx/serialization/KSerializer;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .kSerializer :: rest })
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "com/alexvanyo/composelife/model/CellState", "hashCode", "()I", .ext (.cellState cid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellStateHash cid) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm, desc, st.stack with
    | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/jvm/functions/Function0;",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name) :: rest })
    | _, _, _ => .inr none

def mkSdHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks SdExt SdHeap :=
  { sdBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "<init>", "(JF)V", sc :: off :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sdBaseHooks subFuel prog (initSdJvmState [(0, recv), (1, off), (3, sc)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "<init>",
          "(JFLkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: sc :: off :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sdBaseHooks subFuel prog (initSdJvmState [(0, recv), (1, off), (3, sc)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview", "<init>",
          "(JLcom/alexvanyo/composelife/model/CellState;)V", cs :: off :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sdBaseHooks subFuel prog (initSdJvmState [(0, recv), (1, off), (3, cs)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview", "<init>",
          "(JLcom/alexvanyo/composelife/model/CellState;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _ :: cs :: off :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sdBaseHooks subFuel prog (initSdJvmState [(0, recv), (1, off), (3, cs)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed", "<init>", _,
          sl :: vs :: recv :: rest
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable", "<init>", _,
          sl :: vs :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sdBaseHooks subFuel prog (initSdJvmState [(0, recv), (1, vs), (2, sl)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking", "<init>", _,
          sl :: spec :: vs :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sdBaseHooks subFuel prog (initSdJvmState [(0, recv), (1, vs), (2, spec), (3, sl)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => sdBaseHooks.stepInvokeSpecial st cls method desc }

end UiCells.SelectionDropJvmSemantics
