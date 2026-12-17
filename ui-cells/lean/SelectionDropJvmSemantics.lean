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
import ComposerRuntime
import models.SelectionAndDropModel

namespace UiCells.SelectionDropJvmSemantics

export Jvm (JvmInstr setLocal)

open UiCells.SelectionDropModel
open ComposeJvm

/-- Exact IEEE-754 `java.lang.Float.compare(a, b)` semantics:
    returns `-1` (`0xffffffff`), `0`, or `+1`, ordering `-0.0 < +0.0` and `NaN == NaN > +Infinity`. -/
def ieeeFloat32Compare (a b : Float32) : UInt32 :=
  if a.isNaN then
    if b.isNaN then 0 else 1
  else if b.isNaN then
    0xffffffff
  else if a.toBits == b.toBits then
    0
  else if a.toBits == 0x80000000 && b.toBits == 0x00000000 then
    0xffffffff
  else if a.toBits == 0x00000000 && b.toBits == 0x80000000 then
    1
  else if a < b then
    0xffffffff
  else
    1

/-- Exact `java.lang.Float.hashCode(f)` semantics: canonicalizes all NaNs to `0x7fc00000`. -/
def ieeeFloat32HashCode (f : Float32) : UInt32 :=
  if f.isNaN then 0x7fc00000 else f.toBits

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
  | lambda (target : String) (cap : Option Nat := none)
  deriving DecidableEq, Repr, Inhabited

abbrev SdVal := Jvm.JvmVal SdExt

structure SdHeap where
  offsetHash : UInt64 → UInt32 := fun _ => 0
  offsetToString : UInt64 → String := fun o => "Offset(" ++ toString o ++ ")"
  floatHash : Float32 → UInt32 := ieeeFloat32HashCode
  floatCmp : Float32 → Float32 → UInt32 := ieeeFloat32Compare
  floatToString : Float32 → String := fun f => "Float#" ++ toString f.toBits
  cellStateHash : Nat → UInt32 := fun _ => 0
  cellStateToString : Nat → String := fun cid => "CellState#" ++ toString cid
  composer : Compose.ComposerModel SdVal := Compose.startRestartGroup {} 0
  rememberWriteCount : Nat := 0
  rememberedHolder : Nat := 0
  lastRememberSerializable : Option (SdVal × SdVal × SdVal × SdVal) := none

abbrev SdState := Jvm.JvmState SdExt SdHeap

def initSdJvmState (slots : List (Nat × SdVal))
    (hp : SdHeap := {}) (jh : Jvm.JvmHeap SdExt := {}) : SdState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def getField? (jh : Jvm.JvmHeap SdExt) (addr : Nat) (field : String) : Option SdVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def sdFormatConcatArg (hp : SdHeap) : SdVal → Option String
  | .f32 f => some (hp.floatToString f)
  | .ext (.cellState cid) => some (hp.cellStateToString cid)
  | _ => none

def sdRefEq? : SdExt → SdExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .companion a, .companion b => some (a == b)
  | .kSerializer, .kSerializer => some true
  | .selectionSessionVal a, .selectionSessionVal b => some (a == b)
  | .composer a, .composer b => some (a == b)
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .companion _, _ | _, .companion _ => some false
  | .kSerializer, _ | _, .kSerializer => some false
  | .selectionSessionVal _, _ | _, .selectionSessionVal _ => some false
  | .composer _, _ | _, .composer _ => some false
  | _, _ => none

/-- Structural equality on `SdExt` for `Intrinsics.areEqual`, returning `false` for unmodeled/reference-identity
    constructors so `JvmVal.equalsModeled` fails closed. `.cellState id` denotes a canonical `CellState` value
    equivalence class ID (disjoint from reference identity in `sdRefEq?`). -/
def sdBeqExt : SdExt → SdExt → Bool
  | .composerEmpty, .composerEmpty => true
  | .companion a, .companion b => a == b
  | .cellState a, .cellState b => a == b
  | _, _ => false

def sdBaseHooks : Jvm.JvmHooks SdExt SdHeap where
  beqExt := sdBeqExt
  beqRefExt := sdRefEq?
  formatConcatArgExt _st hp v := sdFormatConcatArg hp v
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/animation/core/AnimationSpec", .ext (.animSpec _) => some v
    | "com/alexvanyo/composelife/ui/cells/SelectionStateHolder", .ext (.selectionHolder _) => some v
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder", .ext (.mutableSelectionHolder _) => some v
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", .ext (.mutableSelectionHolder _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.lambda _ _) => some v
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
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      match recv with
      | .null => .inr none
      | _ =>
        if recv.isRef then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionStateKt$SelectionStateHolder$1", "<init>",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        .ext (.selectionSessionVal svId) :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/cells/SelectionStateKt$SelectionStateHolder$1" _) =>
        let v : SdVal := .ext (.selectionHolder svId)
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl", "<init>",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        .ext (.selectionSessionVal svId) :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl" _) =>
        let v : SdVal := .ext (.mutableSelectionHolder svId)
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "toString-impl", "(J)Ljava/lang/String;", v :: rest =>
      match v.asI64? with
      | some o => .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.offsetToString o) :: rest })
      | none => .inr none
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
        handler :: mask :: _vis :: stiff :: damp :: rest =>
      if handler.isNull && mask.asI32?.isSome && stiff.asF32?.isSome && damp.asF32?.isSome then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec 0) :: rest })
      else .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V", _ :: _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composer.traceEnabled :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/saveable/RememberSerializableKt", "rememberSerializable",
        "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
        _def :: _chg :: .ext (.composer _) :: initLam :: config :: ser :: inputs :: rest =>
      let hp' := { st.heap with lastRememberSerializable := some (inputs, ser, config, initLam) }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableSelectionHolder st.heap.rememberedHolder) :: rest, heap := hp' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolderImpl$Companion", "serializer",
        "()Lkotlinx/serialization/KSerializer;", .ext (.companion "MutableSelectionStateHolderImpl") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .kSerializer :: rest })
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext (.companion "Composer") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "com/alexvanyo/composelife/model/CellState", "hashCode", "()I", .ext (.cellState cid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellStateHash cid) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z",
        v :: .ext (.composer _) :: rest =>
      match Compose.checkChangedSlotWith?
          (fun a b => Jvm.JvmVal.refEq? sdRefEq? a b (fun | .composerEmpty => true | _ => false))
          st.heap.composer v with
      | some (changed, c') =>
        .inl (some { st with pc := st.pc + 1, stack := .bool changed :: rest, heap := { st.heap with composer := c' } })
      | none => .inr none
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext (.composer _) :: rest =>
      match Compose.readRememberSlot? st.heap.composer with
      | some (val?, c') =>
        let ret := match val? with | some v => v | none => .ext .composerEmpty
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := { st.heap with composer := c' } })
      | none => .inr none
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext (.composer _) :: rest =>
      match Compose.writeRememberSlot? st.heap.composer v with
      | some c' =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with composer := c', rememberWriteCount := st.heap.rememberWriteCount + 1 } })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm, desc, st.stack with
    | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/jvm/functions/Function0;",
        .ext (.selectionSessionVal svId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name (some svId)) :: rest })
    | _, _, _ => .inr none

def mkSdHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks SdExt SdHeap :=
  let innerHooks : Jvm.JvmHooks SdExt SdHeap :=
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
          match resolveProg "com/alexvanyo/composelife/ui/cells/CellWindowViewport.<init>:(JF)V" with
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
          match resolveProg "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview.<init>:(JLcom/alexvanyo/composelife/model/CellState;)V" with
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
  { innerHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "copy-3MmeM6k",
          "(JF)Lcom/alexvanyo/composelife/ui/cells/CellWindowViewport;", sc :: off :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes innerHooks subFuel prog (initSdJvmState [(0, recv), (1, off), (3, sc)] st.heap st.jvmHeap) with
          | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview", "copy-3MmeM6k",
          "(JLcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview;",
          cs :: off :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes innerHooks subFuel prog (initSdJvmState [(0, recv), (1, off), (3, cs)] st.heap st.jvmHeap) with
          | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => innerHooks.stepInvokeVirtual st cls method desc }

end UiCells.SelectionDropJvmSemantics
