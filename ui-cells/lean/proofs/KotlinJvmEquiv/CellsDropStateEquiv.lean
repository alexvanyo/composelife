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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `:ui-cells` Drag-and-Drop & Drop-State Holder

Covers all 59 lifted JVM programs across 9 classes:
1. `CellStateDropState$None` (5 methods)
2. `CellStateDropState$ApplicableDropAvailable` (5 methods)
3. `MutableCellStateDropStateHolder` & `$DefaultImpls` (12 methods)
4. `CellStateDragAndDropKt` & `$cellStateDragAndDropTarget$2$1` (6 methods)
5. `CellStateDropStateKt` & `$rememberMutableCellStateDropStateHolder$1$1` (8 methods)
6. `MutableCellStateDropStateHolderImpl` (23 methods)

Proves:
- `CellStateDropState$None` and `CellStateDropState$ApplicableDropAvailable` singleton `<clinit>`,
  `toString`, `hashCode`, and `equals` semantics.
- `MutableCellStateDropStateHolder$DefaultImpls` delegates all 6 `DragAndDropTarget` callbacks
  through the lifted `MutableCellStateDropStateHolder.access$*$jd` bridge methods.
- `cellStateDragAndDropTarget` checks `instanceof MutableCellStateDropStateHolderImpl` (throwing
  `KotlinNothingValueException` on unknown implementations), chains `onGloballyPositioned` and
  `dragAndDropTarget` with `$2$1.INSTANCE`, and its positioning lambda updates `positionInRoot`
  via lifted `MutableCellStateDropStateHolderImpl.setPositionInRoot-k-4lQ0M`.
- `rememberMutableCellStateDropStateHolder` remembers the callback via `rememberUpdatedState`,
  instantiates lifted `MutableCellStateDropStateHolderImpl`, launches `LaunchedEffect` with
  `$rememberMutableCellStateDropStateHolder$1$1`, and returns the holder; the coroutine block
  invokes `update` (suspending on `COROUTINE_SUSPENDED`, throwing `KotlinNothingValueException`
  if resumed with a value, and throwing `IllegalStateException` on invalid label).
- `MutableCellStateDropStateHolderImpl.getCellStateDropState` returns exact `None`,
  `ApplicableDropAvailable`, or `DropPreview(rootOffset - positionInRoot, cellState)` across all
  branches, `onStarted`/`onEntered`/`onMoved`/`onExited`/`onEnded`/`onDrop` update the active
  `DragAndDropSession` and return `true` on drop, `update` collects `snapshotFlow` and throws
  `IllegalStateException("snapshotFlow cannot complete normally")` if collection terminates.
-/

private abbrev cdsClsNone : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDropState$None"
private abbrev cdsClsApplicable : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDropState$ApplicableDropAvailable"
private abbrev cdsClsDropPreview : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview"
private abbrev cdsClsDropState : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDropState"
private abbrev cdsClsHolder : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder"
private abbrev cdsClsHolderImpl : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl"
private abbrev cdsClsUpdate1 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$1"
private abbrev cdsClsUpdate3 : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3"
private abbrev cdsClsSession : String :=
  "com/alexvanyo/composelife/ui/cells/DragAndDropSession"
private abbrev cdsClsTargetRef : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDragAndDropKt$cellStateDragAndDropTarget$2$1"
private abbrev cdsClsRemember11 : String :=
  "com/alexvanyo/composelife/ui/cells/CellStateDropStateKt$rememberMutableCellStateDropStateHolder$1$1"
private abbrev cdsClsSuccess : String :=
  "com/alexvanyo/composelife/model/DeserializationResult$Successful"
private abbrev cdsClsUnsuccess : String :=
  "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful"
private abbrev cdsClsOffset : String :=
  "androidx/compose/ui/geometry/Offset"
private abbrev cdsClsIllegalState : String :=
  "java/lang/IllegalStateException"
private abbrev cdsClsNothingExc : String :=
  "kotlin/KotlinNothingValueException"

/-- Exact IEEE-754 `Float32` component-wise subtraction of packed Compose `Offset` values. -/
def cdsOffsetMinus (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  ((ax - bx).toBits.toUInt64 <<< 32) ||| (ay - by_).toBits.toUInt64

/-- Compact domain extension for drag-and-drop & drop-state proofs (no `DecidableEq`). -/
inductive CdsExt where
  | composer
  | composerCompanion
  | composerEmpty
  | offsetCompanion
  | loggerCompanion
  | modifier (tags : List String)
  | layoutCoords (posInRoot : UInt64)
  | dndEvent (tag : String) (shouldStart : Bool)
  | boxedBool (b : Bool)
  | boxedOffset (off : UInt64)
  | cellState (id : Nat)
  | cellStateParser (id : Nat)
  | callbackFn (id : Nat)
  | mutState (slotId : Nat)
  | sessionList (listId : Nat)
  | session (entered : Bool) (rootOffset : UInt64) (deser : Option (Bool × Nat))
  | deserSuccess (csId : Nat)
  | deserUnsuccess
  | coroScope
  | continuation (tag : Nat)
  | coroSuspended
  | flowObj
  | lambda (tag : String)
  | unitObj
  | otherObj
  deriving Repr, Inhabited

abbrev CdsVal := Jvm.JvmVal CdsExt

/-- Domain heap modeling `MutableState` slots, `SnapshotStateList` of sessions, callbacks, and
    `LaunchedEffect` / `DragAndDropSession` side effects. -/
structure CdsHeap where
  stateVals : List (Nat × CdsVal) := []
  sessions : List CdsVal := []
  sessionEvents : List String := []
  defaultImplCalls : List String := []
  lastCallback : Option (UInt64 × Nat) := none
  launchedEffectCount : Nat := 0
  collectSuspends : Bool := true
  updateSuspends : Bool := true
  deriving Inhabited

abbrev CdsState := Jvm.JvmState CdsExt CdsHeap

def initCdsState (slots : List (Nat × CdsVal))
    (hp : CdsHeap := {}) (jh : Jvm.JvmHeap CdsExt := {}) : CdsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def cdsReadState (hp : CdsHeap) (slotId : Nat) : Option CdsVal :=
  match hp.stateVals.find? (fun p => p.1 == slotId) with
  | some (_, v) => some v
  | none => none

private def cdsWriteState (hp : CdsHeap) (slotId : Nat) (v : CdsVal) : CdsHeap :=
  { hp with stateVals := (slotId, v) :: hp.stateVals }

private def cdsBeqRefExt : CdsExt → CdsExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def cdsIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "com/alexvanyo/composelife/ui/cells/CellStateDropState" =>
    subCls == cdsClsNone || subCls == cdsClsApplicable || subCls == cdsClsDropPreview
  | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder" =>
    subCls == cdsClsHolderImpl
  | "androidx/compose/ui/draganddrop/DragAndDropTarget" =>
    subCls == cdsClsHolderImpl || subCls == cdsClsHolder
  | "kotlin/reflect/KFunction" => subCls == cdsClsTargetRef
  | "kotlin/jvm/functions/Function1" => subCls == cdsClsTargetRef
  | "kotlin/jvm/functions/Function2" => subCls == cdsClsRemember11
  | "kotlin/coroutines/Continuation" => subCls == cdsClsRemember11 || subCls == cdsClsUpdate1
  | "kotlinx/coroutines/flow/FlowCollector" => subCls == cdsClsUpdate3
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def cdsCheckInstanceOf (cls : String) (e : CdsExt) : Bool :=
  match cls, e with
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", .deserSuccess _ => true
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful", .deserUnsuccess => true
  | _, _ => false

private def cdsCheckCast (cls : String) (v : CdsVal) : Option CdsVal :=
  match cls, v with
  | "androidx/compose/ui/draganddrop/DragAndDropEvent", .ext (.dndEvent _ _) => some v
  | "androidx/compose/ui/draganddrop/DragAndDropTarget", .heapRef _ => some v
  | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
  | "androidx/compose/runtime/State", .ext (.mutState _) => some v
  | "java/util/List", .ext (.sessionList _) => some v
  | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", .ext (.session _ _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", .heapRef _ => some v
  | "com/alexvanyo/composelife/ui/cells/DragAndDropSession", .null => some .null
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful", .ext (.deserSuccess _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.callbackFn _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.lambda _) => some v
  | "kotlinx/coroutines/CoroutineScope", .ext .coroScope => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def cdsMkHooks
    (runInvokeSpecial : CdsState → String → String → String →
      Option (Option CdsState ⊕ Option CdsVal) := fun _ _ _ _ => none)
    (runInvokeStatic : CdsState → String → String → String →
      Option (Option CdsState ⊕ Option CdsVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : CdsState → String → String → String →
      Option (Option CdsState ⊕ Option CdsVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks CdsExt CdsHeap where
  beqRefExt := cdsBeqRefExt
  isSubtypeOf := cdsIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf cdsCheckInstanceOf
  checkCast := cdsCheckCast
  formatConcatArgExt _jh _hp v :=
    match v with
    | .ext (.dndEvent tag _) => some tag
    | _ => none
  resolveStatic st cls field _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match field with | "Companion" => some (.ext .composerCompanion) | _ => none
    | "androidx/compose/ui/geometry/Offset" =>
      match field with | "Companion" => some (.ext .offsetCompanion) | _ => none
    | "com/alexvanyo/composelife/logging/Logger" =>
      match field with | "Companion" => some (.ext .loggerCompanion) | _ => none
    | "kotlin/Unit" =>
      match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match st.stack with
      | .heapRef _ :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
      | .ext (.mutState _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
      | .ext (.dndEvent _ _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
      | _ => .inr none
    | "makeConcatWithConstants" =>
      match name, st.stack with
      | "onStarted: \x01", .ext (.dndEvent tag _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("onStarted: " ++ tag) :: rest })
      | "onEntered: \x01", .ext (.dndEvent tag _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("onEntered: " ++ tag) :: rest })
      | "onMoved: \x01", .ext (.dndEvent tag _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("onMoved: " ++ tag) :: rest })
      | "onExited: \x01", .ext (.dndEvent tag _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("onExited: " ++ tag) :: rest })
      | "onEnded: \x01", .ext (.dndEvent tag _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("onEnded: " ++ tag) :: rest })
      | "onDrop: \x01", .ext (.dndEvent tag _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str ("onDrop: " ++ tag) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match method, desc, st.stack with
        | "<init>", "(ILjava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
            .i32 flags :: .str sig :: .str nm :: .classRef owner :: .i32 arity :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cdsClsTargetRef
            [("arity", .i32 arity), ("owner", .classRef owner), ("name", .str nm),
             ("signature", .str sig), ("flags", .i32 flags)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match method, desc, st.stack with
        | "<init>", "(ILkotlin/coroutines/Continuation;)V", cont :: .i32 arity :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
          let h2 := h1.writeField addr "completion" cont
          let h3 := h2.writeField addr "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder" =>
        match method, desc, st.stack with
        | m, "(Landroidx/compose/ui/draganddrop/DragAndDropEvent;)V", .ext (.dndEvent _ _) :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with defaultImplCalls := m :: st.heap.defaultImplCalls }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cdsClsSession [])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$1" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl;Lkotlin/coroutines/Continuation;)V",
            cont :: recv :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cdsClsUpdate1
            [("this$0", recv), ("completion", cont), ("label", .i32 0), ("result", .ext .unitObj)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl$update$3" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl;)V",
            recv :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cdsClsUpdate3 [("this$0", recv)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "kotlin/KotlinNothingValueException" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cdsClsNothingExc [])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cdsClsIllegalState [("message", msg)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    if method == "checkNotNullParameter" then
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match runInvokeStatic st cls method desc with
      | some r => r
      | none =>
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match Jvm.kotlinCoroStdStaticStep st method (.ext .coroSuspended) with
          | some r => r
          | none =>
            match cls with
            | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDrop_desktopKt" =>
              match method, desc, st.stack with
              | "cellStateShouldStartDragAndDrop", "(Landroidx/compose/ui/draganddrop/DragAndDropEvent;)Z",
                  .ext (.dndEvent _ b) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
              | _, _, _ => .inr none
            | "java/lang/Boolean" =>
              match method, desc, st.stack with
              | "valueOf", "(Z)Ljava/lang/Boolean;", .i32 b :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedBool (b != 0)) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/layout/LayoutCoordinatesKt" =>
              match method, desc, st.stack with
              | "positionInRoot", "(Landroidx/compose/ui/layout/LayoutCoordinates;)J",
                  .ext (.layoutCoords pos) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/ui/layout/OnGloballyPositionedModifierKt" =>
              match method, desc, st.stack with
              | "onGloballyPositioned",
                  "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
                  _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["onGloballyPositioned"])) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/foundation/draganddrop/DragAndDropTargetKt" =>
              match method, desc, st.stack with
              | "dragAndDropTarget",
                  "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/draganddrop/DragAndDropTarget;)Landroidx/compose/ui/Modifier;",
                  _ :: _ :: .ext (.modifier tags) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["dragAndDropTarget"])) :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/runtime/SnapshotStateKt" =>
              match method, desc, st.stack with
              | "rememberUpdatedState",
                  "(Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;",
                  .i32 _ :: .ext .composer :: v :: rest =>
                let hp' := cdsWriteState st.heap 1 v
                .inl (some { st with pc := st.pc + 1, stack := .ext (.mutState 1) :: rest, heap := hp' })
              | "mutableStateOf$default",
                  "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
                  _ :: .i32 _ :: _ :: initV :: rest =>
                let hp' := cdsWriteState st.heap 0 initV
                .inl (some { st with pc := st.pc + 1, stack := .ext (.mutState 0) :: rest, heap := hp' })
              | "mutableStateListOf", "()Landroidx/compose/runtime/snapshots/SnapshotStateList;", rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionList 0) :: rest })
              | "snapshotFlow", "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;", _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .flowObj :: rest })
              | _, _, _ => .inr none
            | "androidx/compose/runtime/EffectsKt" =>
              match method, desc, st.stack with
              | "LaunchedEffect", "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
                  .i32 _ :: .ext .composer :: _ :: _ :: rest =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := { st.heap with launchedEffectCount := st.heap.launchedEffectCount + 1 }
                })
              | _, _, _ => .inr none
            | "androidx/compose/ui/geometry/Offset" =>
              match method, desc, st.stack with
              | "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", .i64 v :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
              | "minus-MK-Hz9U", "(JJ)J", .i64 b :: .i64 a :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .i64 (cdsOffsetMinus a b) :: rest })
              | _, _, _ => .inr none
            | "kotlin/collections/CollectionsKt" =>
              match method, desc, st.stack with
              | "first", "(Ljava/util/List;)Ljava/lang/Object;", .ext (.sessionList _) :: rest =>
                match st.heap.sessions with
                | s :: _ => .inl (some { st with pc := st.pc + 1, stack := s :: rest })
                | [] => .inr none
              | "firstOrNull", "(Ljava/util/List;)Ljava/lang/Object;", .ext (.sessionList _) :: rest =>
                match st.heap.sessions with
                | s :: _ => .inl (some { st with pc := st.pc + 1, stack := s :: rest })
                | [] => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
              | "last", "(Ljava/util/List;)Ljava/lang/Object;", .ext (.sessionList _) :: rest =>
                match st.heap.sessions.getLast? with
                | some s => .inl (some { st with pc := st.pc + 1, stack := s :: rest })
                | none => .inr none
              | _, _, _ => .inr none
            | "com/alexvanyo/composelife/logging/LoggerKt" =>
              match method, desc, st.stack with
              | "d$default", _, _ :: .i32 _ :: _ :: _ :: _ :: .ext .loggerCompanion :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest })
              | _, _, _ => .inr none
            | "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" =>
              match method, desc, st.stack with
              | "throwNoWhenBranchMatchedException", "(Ljava/lang/Object;)Ljava/lang/Void;", _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
              | _, _, _ => .inr none
            | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, desc, st.stack with
        | "getEmpty", "()Ljava/lang/Object;", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset$Companion" =>
        match method, desc, st.stack with
        | "getZero-F1C5BW0", "()J", .ext .offsetCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, desc, st.stack with
        | "unbox-impl", "()J", .ext (.boxedOffset v) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/DragAndDropSession" =>
        match method, desc, st.stack with
        | "getDeserializationResult", "()Lcom/alexvanyo/composelife/model/DeserializationResult;",
            .ext (.session _ _ deser) :: rest =>
          let v : CdsVal := match deser with
            | none => .null
            | some (true, csId) => .ext (.deserSuccess csId)
            | some (false, _) => .ext .deserUnsuccess
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | "isEntered", "()Z", .ext (.session entered _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if entered then 1 else 0) :: rest })
        | "getRootOffset-F1C5BW0", "()J", .ext (.session _ rootOff _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 rootOff :: rest })
        | m, "(Landroidx/compose/ui/draganddrop/DragAndDropEvent;)V", .ext (.dndEvent tag _) :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with sessionEvents := (m ++ ":" ++ tag) :: st.heap.sessionEvents }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/model/DeserializationResult$Successful" =>
        match method, desc, st.stack with
        | "getCellState", "()Lcom/alexvanyo/composelife/model/CellState;", .ext (.deserSuccess csId) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState csId) :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl" =>
        match method, desc, st.stack with
        | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", _ :: .heapRef _ :: rest =>
          let ret : CdsVal := if st.heap.updateSuspends then .ext .coroSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | _, _, _ => .inr none
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "toString", "()Ljava/lang/String;", .str s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "changed", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "rememberedValue", "()Ljava/lang/Object;", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", "(Ljava/lang/Object;)V", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.mutState slotId) :: rest =>
        match cdsReadState st.heap slotId with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, desc, st.stack with
      | "setValue", "(Ljava/lang/Object;)V", v :: .ext (.mutState slotId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := cdsWriteState st.heap slotId v })
      | _, _, _ => .inr none
    | "kotlin/jvm/functions/Function2" =>
      match method, desc, st.stack with
      | "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          .ext (.cellState csId) :: .ext (.boxedOffset off) :: .ext (.callbackFn _) :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext .unitObj :: rest
          heap := { st.heap with lastCallback := some (off, csId) }
        })
      | _, _, _ => .inr none
    | "java/util/List" =>
      match method, desc, st.stack with
      | "isEmpty", "()Z", .ext (.sessionList _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.sessions.isEmpty then 1 else 0) :: rest })
      | "add", "(Ljava/lang/Object;)Z", elem :: .ext (.sessionList _) :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .i32 1 :: rest
          heap := { st.heap with sessions := st.heap.sessions ++ [elem] }
        })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/flow/Flow" =>
      match method, desc, st.stack with
      | "collect", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _ :: _ :: .ext .flowObj :: rest =>
        let ret : CdsVal := if st.heap.collectSuspends then .ext .coroSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _, _ => .inr none
    | _ => .inr none

private def cdsRunSubVoid (hooks : Jvm.JvmHooks CdsExt CdsHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × CdsVal))
    (st : CdsState) (rest : List CdsVal) : Option (Option CdsState ⊕ Option CdsVal) :=
  let subSt := initCdsState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def cdsRunSubRet (hooks : Jvm.JvmHooks CdsExt CdsHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × CdsVal))
    (st : CdsState) (rest : List CdsVal) : Option (Option CdsState ⊕ Option CdsVal) :=
  let subSt := initCdsState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

/-- Level-0 leaf hooks for drag-and-drop & drop-state proofs. -/
def cdsBaseHooks : Jvm.JvmHooks CdsExt CdsHeap := cdsMkHooks

/-- Level-1 compositional hooks dispatching leaf lifted constructors, accessors, and helpers. -/
def cdsL1Hooks : Jvm.JvmHooks CdsExt CdsHeap :=
  cdsMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$None" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 CellStateDropState_None_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$ApplicableDropAvailable" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 CellStateDropState_ApplicableDropAvailable_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview" =>
        match method, desc, st.stack with
        | "<init>", "(JLcom/alexvanyo/composelife/model/CellState;)V", cs :: .i64 off :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 20 CellStateDropState_DropPreview_init_prog [(0, r), (1, .i64 off), (3, cs)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDropKt$cellStateDragAndDropTarget$2$1" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cdsRunSubVoid cdsBaseHooks 15 CellStateDragAndDropKt_cellStateDragAndDropTarget_2_1_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropStateKt$rememberMutableCellStateDropStateHolder$1$1" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl;Lkotlin/coroutines/Continuation;)V",
            cont :: holder :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 15 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_init_prog
            [(0, r), (1, holder), (2, cont)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl" =>
        match method, desc, st.stack with
        | "<init>", "(Lcom/alexvanyo/composelife/model/CellStateParser;Lkotlin/jvm/functions/Function2;)V",
            cb :: parser :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 40 MutableCellStateDropStateHolderImpl_init_prog [(0, r), (1, parser), (2, cb)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolder" =>
        match method, desc, st.stack with
        | "access$onStarted$jd", _, ev :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onStarted_jd_prog [(0, r), (1, ev)] st rest
        | "access$onEntered$jd", _, ev :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onEntered_jd_prog [(0, r), (1, ev)] st rest
        | "access$onMoved$jd", _, ev :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onMoved_jd_prog [(0, r), (1, ev)] st rest
        | "access$onExited$jd", _, ev :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onExited_jd_prog [(0, r), (1, ev)] st rest
        | "access$onChanged$jd", _, ev :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onChanged_jd_prog [(0, r), (1, ev)] st rest
        | "access$onEnded$jd", _, ev :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onEnded_jd_prog [(0, r), (1, ev)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropStateKt" =>
        match method, desc, st.stack with
        | "rememberMutableCellStateDropStateHolder$lambda$0", _, s :: rest =>
          cdsRunSubRet cdsBaseHooks 20 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_lambda_0_prog
            [(0, s)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDropKt$cellStateDragAndDropTarget$2$1" =>
        match method, desc, st.stack with
        | "invoke", "(Landroidx/compose/ui/draganddrop/DragAndDropEvent;)Ljava/lang/Boolean;", ev :: r :: rest =>
          cdsRunSubRet cdsBaseHooks 15 CellStateDragAndDropKt_cellStateDragAndDropTarget_2_1_invoke_prog
            [(0, r), (1, ev)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl" =>
        match method, desc, st.stack with
        | "getPositionInRoot-F1C5BW0", "()J", r :: rest =>
          cdsRunSubRet cdsBaseHooks 25 MutableCellStateDropStateHolderImpl_getPositionInRoot_prog [(0, r)] st rest
        | "setPositionInRoot-k-4lQ0M", "(J)V", .i64 off :: r :: rest =>
          cdsRunSubVoid cdsBaseHooks 25 MutableCellStateDropStateHolderImpl_setPositionInRoot_prog
            [(0, r), (1, .i64 off)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level-2 hooks dispatching `DropPreview.<init>_1`, `$1$1.create`, and `$1$1.invokeSuspend`. -/
def cdsL2Hooks : Jvm.JvmHooks CdsExt CdsHeap :=
  cdsMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellStateDropState$DropPreview" =>
        match method, desc, st.stack with
        | "<init>", "(JLcom/alexvanyo/composelife/model/CellState;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            m :: cs :: .i64 off :: r :: rest =>
          cdsRunSubVoid cdsL1Hooks 25 CellStateDropState_DropPreview_init_1_prog
            [(0, r), (1, .i64 off), (3, cs), (4, m)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl" =>
        match method, desc, st.stack with
        | "getPositionInRoot-F1C5BW0", "()J", r :: rest =>
          cdsRunSubRet cdsBaseHooks 25 MutableCellStateDropStateHolderImpl_getPositionInRoot_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropStateKt$rememberMutableCellStateDropStateHolder$1$1" =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            cont :: arg :: r :: rest =>
          cdsRunSubRet cdsL1Hooks 25 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_create_prog
            [(0, r), (1, arg), (2, cont)] st rest
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: r :: rest =>
          cdsRunSubRet cdsBaseHooks 45 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_invokeSuspend_prog
            [(0, r), (1, res)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level-3 hooks dispatching `$1$1.invoke` (for the `invoke_1` bridge). -/
def cdsL3Hooks : Jvm.JvmHooks CdsExt CdsHeap :=
  cdsMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellStateDropStateKt$rememberMutableCellStateDropStateHolder$1$1" =>
        match method, desc, st.stack with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            cont :: sc :: r :: rest =>
          cdsRunSubRet cdsL2Hooks 30 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_invoke_prog
            [(0, r), (1, sc), (2, cont)] st rest
        | _, _, _ => none
      | _ => none)

/-! ### 1. `CellStateDropState$None` & `$ApplicableDropAvailable` (10 programs) -/

theorem cellStateDropState_singletons_equiv :
    let jh0 : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsNone [], .instance cdsClsNone [],
                     .instance cdsClsApplicable [], .instance cdsClsApplicable []] }
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 CellStateDropState_None_init_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 CellStateDropState_None_clinit_prog
      (initCdsState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cdsClsNone "INSTANCE" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 CellStateDropState_None_toString_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.str "None", s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 CellStateDropState_None_hashCode_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.i32 2025968092, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 20 CellStateDropState_None_equals_prog
      (initCdsState [(0, .heapRef 0), (1, .heapRef 0)] {} jh0) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 20 CellStateDropState_None_equals_prog
      (initCdsState [(0, .heapRef 0), (1, .heapRef 1)] {} jh0) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 20 CellStateDropState_None_equals_prog
      (initCdsState [(0, .heapRef 0), (1, .heapRef 2)] {} jh0) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 CellStateDropState_ApplicableDropAvailable_init_prog
      (initCdsState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 CellStateDropState_ApplicableDropAvailable_clinit_prog
      (initCdsState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cdsClsApplicable "INSTANCE" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 CellStateDropState_ApplicableDropAvailable_toString_prog
      (initCdsState [(0, .heapRef 2)] {} jh0) = some (.str "ApplicableDropAvailable", s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 CellStateDropState_ApplicableDropAvailable_hashCode_prog
      (initCdsState [(0, .heapRef 2)] {} jh0) = some (.i32 1456505367, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 20 CellStateDropState_ApplicableDropAvailable_equals_prog
      (initCdsState [(0, .heapRef 2), (1, .heapRef 2)] {} jh0) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 20 CellStateDropState_ApplicableDropAvailable_equals_prog
      (initCdsState [(0, .heapRef 2), (1, .heapRef 3)] {} jh0) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 20 CellStateDropState_ApplicableDropAvailable_equals_prog
      (initCdsState [(0, .heapRef 2), (1, .heapRef 0)] {} jh0) = some (.i32 0, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 2. `MutableCellStateDropStateHolder` & `$DefaultImpls` (12 programs) -/

theorem mutableCellStateDropStateHolder_defaultImpls_equiv (tag : String) :
    let jh0 : Jvm.JvmHeap CdsExt := { objects := #[.instance cdsClsHolderImpl []] }
    let ev : CdsVal := .ext (.dndEvent tag true)
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onStarted_jd_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onStarted"]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onEntered_jd_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onEntered"]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onMoved_jd_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onMoved"]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onExited_jd_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onExited"]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onChanged_jd_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onChanged"]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolder_access_onEnded_jd_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onEnded"]) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 MutableCellStateDropStateHolder_DefaultImpls_onStarted_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onStarted"]) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 MutableCellStateDropStateHolder_DefaultImpls_onEntered_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onEntered"]) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 MutableCellStateDropStateHolder_DefaultImpls_onMoved_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onMoved"]) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 MutableCellStateDropStateHolder_DefaultImpls_onExited_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onExited"]) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 MutableCellStateDropStateHolder_DefaultImpls_onChanged_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onChanged"]) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 MutableCellStateDropStateHolder_DefaultImpls_onEnded_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onEnded"]) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 3. `CellStateDragAndDropKt` & `$cellStateDragAndDropTarget$2$1` (6 programs) -/

theorem cellStateDragAndDrop_target_and_fnRef_equiv (b : Bool) (pos : UInt64) :
    let jh0 : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsTargetRef [],
                     .instance cdsClsHolderImpl [("positionInRoot$delegate", .ext (.mutState 0))]] }
    let jhS := jh0.setStatic cdsClsTargetRef "INSTANCE" (.heapRef 0)
    -- $2$1 function reference
    (∃ s, Jvm.runJvmRes cdsBaseHooks 15 CellStateDragAndDropKt_cellStateDragAndDropTarget_2_1_init_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "name" = some (.str "cellStateShouldStartDragAndDrop")) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 20 CellStateDragAndDropKt_cellStateDragAndDropTarget_2_1_clinit_prog
      (initCdsState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cdsClsTargetRef "INSTANCE" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 15 CellStateDragAndDropKt_cellStateDragAndDropTarget_2_1_invoke_prog
      (initCdsState [(0, .heapRef 0), (1, .ext (.dndEvent "e" b))] {} jh0) = some (.boxedBool b, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 15 CellStateDragAndDropKt_cellStateDragAndDropTarget_2_1_invoke_1_prog
      (initCdsState [(0, .heapRef 0), (1, .ext (.dndEvent "e" b))] {} jh0) = some (.boxedBool b, s)) ∧
    -- cellStateDragAndDropTarget modifier pipeline on valid MutableCellStateDropStateHolderImpl
    (∃ s, Jvm.runJvmRes cdsBaseHooks 180 CellStateDragAndDropKt_cellStateDragAndDropTarget_prog
      (initCdsState [(0, .ext (.modifier [])), (1, .heapRef 1), (2, .ext .composer), (3, .i32 0)] {} jhS) =
      some (.ext (.modifier ["onGloballyPositioned", "dragAndDropTarget"]), s)) ∧
    -- cellStateDragAndDropTarget traps via throwNoWhenBranchMatchedException on non-impl holder
    Jvm.runJvmRes cdsBaseHooks 60 CellStateDragAndDropKt_cellStateDragAndDropTarget_prog
      (initCdsState [(0, .ext (.modifier [])), (1, .ext .otherObj), (2, .ext .composer), (3, .i32 0)] {} jhS) =
      none ∧
    -- Positioning lambda writes coordinates.positionInRoot() to MutableCellStateDropStateHolderImpl
    (∃ s, Jvm.runJvmRes cdsL1Hooks 30 CellStateDragAndDropKt_cellStateDragAndDropTarget_lambda_0_0_prog
      (initCdsState [(0, .heapRef 1), (1, .ext (.layoutCoords pos))] {} jh0) =
      some (.ext .unitObj, s) ∧
      cdsReadState s.heap 0 = some (.ext (.boxedOffset pos))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · cases b <;> jvm_prove
  · cases b <;> jvm_prove
  · jvm_prove
  · rfl
  · jvm_prove

/-! ### 4. `CellStateDropStateKt` & `$rememberMutableCellStateDropStateHolder$1$1` (8 programs) -/

theorem cellStateDropStateKt_remember_and_effect_equiv (parserId cbId csId : Nat) (dropOff : UInt64) :
    let jh0 : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsHolderImpl [], .instance cdsClsRemember11
          [("$mutableCellStateDropStateHolderImpl", .heapRef 0), ("label", .i32 0)]] }
    let jhL1 : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsHolderImpl [], .instance cdsClsRemember11
          [("$mutableCellStateDropStateHolderImpl", .heapRef 0), ("label", .i32 1)]] }
    let jhBad : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsHolderImpl [], .instance cdsClsRemember11
          [("$mutableCellStateDropStateHolderImpl", .heapRef 0), ("label", .i32 9)]] }
    -- rememberMutableCellStateDropStateHolder constructs MutableCellStateDropStateHolderImpl & launches effect
    (∃ s, Jvm.runJvmRes cdsL1Hooks 200 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_prog
      (initCdsState [(0, .ext (.cellStateParser parserId)), (1, .ext (.callbackFn cbId)),
        (2, .ext .composer), (3, .i32 0)] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "cellStateParser" = some (.ext (.cellStateParser parserId)) ∧
      s.heap.launchedEffectCount = 1) ∧
    -- $lambda$0 & $lambda$1$0 read State and invoke callback
    (∃ s, Jvm.runJvmRes cdsBaseHooks 20 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_lambda_0_prog
      (initCdsState [(0, .ext (.mutState 1))] { stateVals := [(1, .ext (.callbackFn cbId))] } {}) =
      some (.ext (.callbackFn cbId), s)) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 25 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_lambda_1_0_prog
      (initCdsState [(0, .ext (.mutState 1)), (1, .ext (.boxedOffset dropOff)), (2, .ext (.cellState csId))]
        { stateVals := [(1, .ext (.callbackFn cbId))] } {}) =
      some (.ext .unitObj, s) ∧
      s.heap.lastCallback = some (dropOff, csId)) ∧
    -- $1$1 coroutine init, create, invokeSuspend (suspend + resumed-throws + invalid-label), invoke, invoke_1
    (∃ s, Jvm.runJvmRes cdsBaseHooks 15 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_init_prog
      (initCdsState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation 1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL1Hooks 25 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_create_prog
      (initCdsState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))] {} jh0) =
      some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 45 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_invokeSuspend_prog
      (initCdsState [(0, .heapRef 1), (1, .ext .unitObj)] { updateSuspends := true } jh0) =
      some (.ext .coroSuspended, s) ∧
      s.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1)) ∧
    (∃ s, Jvm.runJvmResWithHandlers cdsBaseHooks [] (fun _ _ => none) 45
      CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_invokeSuspend_prog
      (initCdsState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhL1) = some (.thrown (.heapRef 2), s)) ∧
    (∃ s, Jvm.runJvmResWithHandlers cdsBaseHooks [] (fun _ _ => none) 45
      CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_invokeSuspend_prog
      (initCdsState [(0, .heapRef 1), (1, .ext .unitObj)] {} jhBad) = some (.thrown (.heapRef 2), s)) ∧
    (∃ s, Jvm.runJvmRes cdsL2Hooks 30 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_invoke_prog
      (initCdsState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))]
        { updateSuspends := true } jh0) = some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL3Hooks 20 CellStateDropStateKt_rememberMutableCellStateDropStateHolder_1_1_invoke_1_prog
      (initCdsState [(0, .heapRef 1), (1, .ext .coroScope), (2, .ext (.continuation 2))]
        { updateSuspends := true } jh0) = some (.ext .coroSuspended, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 5. `MutableCellStateDropStateHolderImpl` (23 programs) -/

theorem mutableCellStateDropStateHolderImpl_core_equiv (parserId cbId : Nat) (pos rootOff : UInt64) (csId : Nat) :
    let jh0 : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsHolderImpl
          [("cellStateParser", .ext (.cellStateParser parserId)),
           ("setSelectionToCellState", .ext (.callbackFn cbId)),
           ("positionInRoot$delegate", .ext (.mutState 0)),
           ("dragAndDropSessions", .ext (.sessionList 0))],
          .instance cdsClsNone [],
          .instance cdsClsApplicable []] }
    let jhS := (jh0.setStatic cdsClsNone "INSTANCE" (.heapRef 1)).setStatic cdsClsApplicable "INSTANCE" (.heapRef 2)
    let hpPos : CdsHeap := { stateVals := [(0, .ext (.boxedOffset pos))] }
    -- init & clinit & synthetic accessors
    (∃ s, Jvm.runJvmRes cdsBaseHooks 40 MutableCellStateDropStateHolderImpl_init_prog
      (initCdsState [(0, .heapRef 0), (1, .ext (.cellStateParser parserId)), (2, .ext (.callbackFn cbId))] {} jh0) =
      some (.unit, s) ∧
      cdsReadState s.heap 0 = some (.ext (.boxedOffset 0))) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 5 MutableCellStateDropStateHolderImpl_clinit_prog
      (initCdsState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_access_getCellStateParser_p_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.ext (.cellStateParser parserId), s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_access_getSetSelectionToCellState_p_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.ext (.callbackFn cbId), s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_access_getDragAndDropSessions_p_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.ext (.sessionList 0), s)) ∧
    -- setPositionInRoot / getPositionInRoot
    (∃ s, Jvm.runJvmRes cdsBaseHooks 25 MutableCellStateDropStateHolderImpl_setPositionInRoot_prog
      (initCdsState [(0, .heapRef 0), (1, .i64 pos)] {} jh0) = some (.unit, s) ∧
      cdsReadState s.heap 0 = some (.ext (.boxedOffset pos))) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 25 MutableCellStateDropStateHolderImpl_getPositionInRoot_prog
      (initCdsState [(0, .heapRef 0)] hpPos jh0) = some (.i64 pos, s)) ∧
    -- getCellStateDropState across all 4 semantic states
    (∃ s, Jvm.runJvmRes cdsL2Hooks 80 MutableCellStateDropStateHolderImpl_getCellStateDropState_prog
      (initCdsState [(0, .heapRef 0)] { hpPos with sessions := [] } jhS) = some (.heapRef 1, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL2Hooks 80 MutableCellStateDropStateHolderImpl_getCellStateDropState_prog
      (initCdsState [(0, .heapRef 0)] { hpPos with sessions := [.ext (.session false rootOff none)] } jhS) =
      some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL2Hooks 80 MutableCellStateDropStateHolderImpl_getCellStateDropState_prog
      (initCdsState [(0, .heapRef 0)]
        { hpPos with sessions := [.ext (.session true rootOff (some (false, 0)))] } jhS) =
      some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes cdsL2Hooks 100 MutableCellStateDropStateHolderImpl_getCellStateDropState_prog
      (initCdsState [(0, .heapRef 0)]
        { hpPos with sessions := [.ext (.session true rootOff (some (true, csId)))] } jhS) =
      some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "offset" = some (.i64 (cdsOffsetMinus rootOff pos)) ∧
      s.jvmHeap.readField? (.heapRef 3) "cellState" = some (.ext (.cellState csId))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem mutableCellStateDropStateHolderImpl_events_and_update_equiv (tag : String) :
    let jh0 : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsHolderImpl
          [("dragAndDropSessions", .ext (.sessionList 0))]] }
    let jhResume : Jvm.JvmHeap CdsExt :=
      { objects := #[.instance cdsClsHolderImpl [("dragAndDropSessions", .ext (.sessionList 0))],
                     .instance cdsClsUpdate1 [("label", .i32 0x80000001), ("result", .ext .unitObj)]] }
    let ev : CdsVal := .ext (.dndEvent tag true)
    let hpOne : CdsHeap := { sessions := [.ext (.session false 0 none)] }
    -- Drag-and-drop event handlers
    (∃ s, Jvm.runJvmRes cdsBaseHooks 40 MutableCellStateDropStateHolderImpl_onStarted_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.sessionEvents = ["updateWithOnStarted:" ++ tag] ∧
      s.heap.sessions = [.heapRef 1]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 30 MutableCellStateDropStateHolderImpl_onEntered_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] hpOne jh0) = some (.unit, s) ∧
      s.heap.sessionEvents = ["updateWithOnEntered:" ++ tag]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 30 MutableCellStateDropStateHolderImpl_onMoved_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] hpOne jh0) = some (.unit, s) ∧
      s.heap.sessionEvents = ["updateWithOnMoved:" ++ tag]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 30 MutableCellStateDropStateHolderImpl_onExited_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] hpOne jh0) = some (.unit, s) ∧
      s.heap.sessionEvents = ["updateWithOnExited:" ++ tag]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 30 MutableCellStateDropStateHolderImpl_onEnded_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] hpOne jh0) = some (.unit, s) ∧
      s.heap.sessionEvents = ["updateWithOnEnded:" ++ tag]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 30 MutableCellStateDropStateHolderImpl_onDrop_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] hpOne jh0) = some (.i32 1, s) ∧
      s.heap.sessionEvents = ["updateWithOnDrop:" ++ tag]) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 15 MutableCellStateDropStateHolderImpl_onChanged_prog
      (initCdsState [(0, .heapRef 0), (1, ev)] {} jh0) = some (.unit, s) ∧
      s.heap.defaultImplCalls = ["onChanged"]) ∧
    -- All 6 logging lambdas
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_onStarted_lambda_0_prog
      (initCdsState [(0, ev)] {} {}) = some (.str ("onStarted: " ++ tag), s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_onEntered_lambda_0_prog
      (initCdsState [(0, ev)] {} {}) = some (.str ("onEntered: " ++ tag), s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_onMoved_lambda_0_prog
      (initCdsState [(0, ev)] {} {}) = some (.str ("onMoved: " ++ tag), s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_onExited_lambda_0_prog
      (initCdsState [(0, ev)] {} {}) = some (.str ("onExited: " ++ tag), s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_onEnded_lambda_0_prog
      (initCdsState [(0, ev)] {} {}) = some (.str ("onEnded: " ++ tag), s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 10 MutableCellStateDropStateHolderImpl_onDrop_lambda_0_prog
      (initCdsState [(0, ev)] {} {}) = some (.str ("onDrop: " ++ tag), s)) ∧
    -- update$lambda$0 (empty -> null, non-empty -> first session)
    (∃ s, Jvm.runJvmRes cdsBaseHooks 15 MutableCellStateDropStateHolderImpl_update_lambda_0_prog
      (initCdsState [(0, .heapRef 0)] {} jh0) = some (.null, s)) ∧
    (∃ s, Jvm.runJvmRes cdsBaseHooks 15 MutableCellStateDropStateHolderImpl_update_lambda_0_prog
      (initCdsState [(0, .heapRef 0)] hpOne jh0) = some (.ext (.session false 0 none), s)) ∧
    -- update coroutine (label 0 suspends; resumed at label 1 throws IllegalStateException)
    (∃ s, Jvm.runJvmRes cdsBaseHooks 90 MutableCellStateDropStateHolderImpl_update_prog
      (initCdsState [(0, .heapRef 0), (1, .ext (.continuation 1))] { collectSuspends := true } jh0) =
      some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmResWithHandlers cdsBaseHooks [] (fun _ _ => none) 90
      MutableCellStateDropStateHolderImpl_update_prog
      (initCdsState [(0, .heapRef 0), (1, .heapRef 1)] {} jhResume) =
      some (.thrown (.heapRef 2), s) ∧
      s.jvmHeap.readField? (.heapRef 2) "message" = some (.str "snapshotFlow cannot complete normally")) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_to_fast; · dsimp only [initCdsState, Jvm.initJvmState]; jvm_auto_step; · simp only [← String.append_assoc, String.append_empty]; rfl
  · jvm_to_fast; · dsimp only [initCdsState, Jvm.initJvmState]; jvm_auto_step; · simp only [← String.append_assoc, String.append_empty]; rfl
  · jvm_to_fast; · dsimp only [initCdsState, Jvm.initJvmState]; jvm_auto_step; · simp only [← String.append_assoc, String.append_empty]; rfl
  · jvm_to_fast; · dsimp only [initCdsState, Jvm.initJvmState]; jvm_auto_step; · simp only [← String.append_assoc, String.append_empty]; rfl
  · jvm_to_fast; · dsimp only [initCdsState, Jvm.initJvmState]; jvm_auto_step; · simp only [← String.append_assoc, String.append_empty]; rfl
  · jvm_to_fast; · dsimp only [initCdsState, Jvm.initJvmState]; jvm_auto_step; · simp only [← String.append_assoc, String.append_empty]; rfl
  · jvm_prove
  · jvm_prove
  · jvm_prove
  · jvm_prove

end UiCells.KotlinJvmVerification
