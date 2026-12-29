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
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    Wave 9F (Part 2) — `InlineEditPaneCtxKt` ClipboardWatchingEnabled Verification (52 progs)
      1. `MutableState` delegate lambdas, `access$*` bridges & `retain` factories (16 progs)
      2. `LaunchedEffect` coroutine `$1$1` (`init`, `create`, `invoke`, `invoke$1`,
         `invokeSuspend` with loading flag, dedup, history prepend + max-4 trim, UUID rotation) (5 progs)
      3. Current `ClipboardPreviewState` `$2$1$clipboardPreviewStates$1$1` (8 progs)
      4. History `ClipboardPreviewState` `$2$1$clipboardPreviewStates$2$1` (9 progs)
      5. `PinnedClipboardPreviewState` `$2$1$pinnedClipboardPreviewStates$1$1` (7 progs)
      6. `ClipboardWatchingEnabled` state object `$2$1` (5 progs)
      7. Top-level composables `rememberClipboardWatchingEnabledState` (2 overloads) (2 progs)
    ============================================================================ -/

private def w9fEnClsCtxKt : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt"

private def w9fEnClsEff11 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$1$1"

private def w9fEnClsState21 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1"

private def w9fEnClsPrev11 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1$clipboardPreviewStates$1$1"

private def w9fEnClsPrev21 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1$clipboardPreviewStates$2$1"

private def w9fEnClsPinned11 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingEnabledState$2$1$pinnedClipboardPreviewStates$1$1"

/-- Pure representation of `DeserializationResult` for Wave 9F EnabledState proofs. -/
inductive W9FEnDeserResult where
  | successful (cellStateId : Nat)
  | unsuccessful (errId : Nat)
  deriving DecidableEq, Repr, Inhabited

private inductive W9FEnExt where
  | cellStateParser (id : Nat)
  | clipboardReader (id : Nat)
  | clipboardKey (id : Nat)
  | loadedPrefs (id : Nat)
  | cellState (id : Nat)
  | deserResult (res : W9FEnDeserResult)
  | uuid (id : Nat)
  | uuidCompanion
  | setSelectionFn (id : Nat)
  | onViewInfoFn (id : Nat)
  | mutableState (slotId : Nat)
  | listRef (listId : Nat)
  | iterRef (iterId : Nat)
  | retainCalcLam (kind : Nat)
  | removePredLam (kind : Nat) (capId : Nat)
  | coroutineScope (id : Nat)
  | outerCont (id : Nat)
  | composer
  | composerCompanion
  | composerEmpty
  | coroutineSuspended
  | unitObj
  deriving Repr, Inhabited

private abbrev W9FEnVal := Jvm.JvmVal W9FEnExt

private structure W9FEnHeap where
  stateCells : List (Nat × W9FEnVal) := []
  nextStateId : Nat := 0
  lists : List (Nat × List W9FEnVal) := []
  nextListId : Nat := 0
  iters : List (Nat × List W9FEnVal) := []
  nextIterId : Nat := 0
  nextUuid : Nat := 100
  suspendParse : Bool := false
  nextParseResult : W9FEnDeserResult := .unsuccessful 0
  parseCalls : List (Nat × Nat) := []
  setSelectionCalls : List (Nat × W9FEnVal) := []
  onViewInfoCalls : List (Nat × W9FEnVal) := []
  sharedElemSupported : Bool := true
  sharedElemCalls : List (Nat × Bool) := []
  clipboardKeyId : Nat := 50
  paramChanged : Bool := false
  rememberSlots : List W9FEnVal := []
  updatedRemembered : List W9FEnVal := []
  retainCalls : List Nat := []
  launchedEffects : List (Nat × Nat × Nat × W9FEnVal) := []
  deriving Inhabited

private abbrev W9FEnState := Jvm.JvmState W9FEnExt W9FEnHeap

private def w9fEnInit (slots : List (Nat × W9FEnVal))
    (hp : W9FEnHeap := {}) (jh : Jvm.JvmHeap W9FEnExt := {}) : W9FEnState :=
  Jvm.initJvmState slots .null hp jh

private def w9fEnReadCell (cells : List (Nat × W9FEnVal)) (slotId : Nat) : Option W9FEnVal :=
  match cells with
  | [] => none
  | (k, v) :: rest => if k == slotId then some v else w9fEnReadCell rest slotId

private def w9fEnWriteCell (cells : List (Nat × W9FEnVal)) (slotId : Nat) (v : W9FEnVal) :
    List (Nat × W9FEnVal) :=
  match cells with
  | [] => [(slotId, v)]
  | (k, old) :: rest => if k == slotId then (k, v) :: rest else (k, old) :: w9fEnWriteCell rest slotId v

private def w9fEnReadList (ls : List (Nat × List W9FEnVal)) (id : Nat) : Option (List W9FEnVal) :=
  match ls with
  | [] => none
  | (k, v) :: rest => if k == id then some v else w9fEnReadList rest id

private def w9fEnWriteList (ls : List (Nat × List W9FEnVal)) (id : Nat) (v : List W9FEnVal) :
    List (Nat × List W9FEnVal) :=
  match ls with
  | [] => [(id, v)]
  | (k, old) :: rest => if k == id then (k, v) :: rest else (k, old) :: w9fEnWriteList rest id v

private def w9fEnInsertAt (idx : Nat) (elem : W9FEnVal) : List W9FEnVal → List W9FEnVal
  | [] => [elem]
  | x :: xs => match idx with
    | 0 => elem :: x :: xs
    | n + 1 => x :: w9fEnInsertAt n elem xs

private def w9fEnRemoveLast? : List W9FEnVal → Option (List W9FEnVal × W9FEnVal)
  | [] => none
  | [x] => some ([], x)
  | x :: xs =>
    match w9fEnRemoveLast? xs with
    | some (ys, last) => some (x :: ys, last)
    | none => none

private def w9fEnBeqExt : W9FEnExt → W9FEnExt → Bool
  | .uuid a, .uuid b => a == b
  | .deserResult a, .deserResult b => a == b
  | .cellState a, .cellState b => a == b
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .composerEmpty, .composerEmpty => true
  | _, _ => false

private def w9fEnBeqRefExt : W9FEnExt → W9FEnExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9fEnIsSubtype (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match supCls with
  | "kotlin/coroutines/Continuation" => subCls == w9fEnClsEff11
  | "kotlin/coroutines/jvm/internal/SuspendLambda" => subCls == w9fEnClsEff11
  | "kotlin/jvm/functions/Function2" => subCls == w9fEnClsEff11
  | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled" =>
    subCls == w9fEnClsState21
  | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState" =>
    subCls == w9fEnClsState21
  | "com/alexvanyo/composelife/ui/app/action/ClipboardPreviewState" =>
    subCls == w9fEnClsPrev11 || subCls == w9fEnClsPrev21
  | "com/alexvanyo/composelife/ui/app/action/PinnedClipboardPreviewState" =>
    subCls == w9fEnClsPinned11
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9fEnExtInstanceOf (cls : String) (e : W9FEnExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .deserResult (.successful _) =>
    cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful" ||
    cls == "com/alexvanyo/composelife/model/DeserializationResult"
  | .deserResult (.unsuccessful _) =>
    cls == "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" ||
    cls == "com/alexvanyo/composelife/model/DeserializationResult"
  | .uuid _ => cls == "kotlin/uuid/Uuid"
  | .cellState _ => cls == "com/alexvanyo/composelife/model/CellState"
  | .mutableState _ =>
    cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
  | .listRef _ =>
    cls == "java/util/List" || cls == "java/util/Collection" || cls == "java/lang/Iterable" ||
    cls == "java/util/ArrayList" || cls == "androidx/compose/runtime/snapshots/SnapshotStateList"
  | .iterRef _ => cls == "java/util/Iterator"
  | .retainCalcLam _ => cls == "kotlin/jvm/functions/Function0"
  | .removePredLam _ _ => cls == "kotlin/jvm/functions/Function1"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .outerCont _ => cls == "kotlin/coroutines/Continuation"
  | _ => false

private def w9fEnExtCheckCast (cls : String) (e : W9FEnExt) : Option W9FEnVal :=
  if w9fEnExtInstanceOf cls e then some (.ext e) else none

private def w9fEnNewClassFields (cls : String) : List (String × W9FEnVal) :=
  if cls == w9fEnClsEff11 then
    [("label", .i32 0), ("$parser", .null), ("$clipboardReader", .null),
     ("$previousClipboardCellStates", .null), ("$isLoading$delegate", .null),
     ("$currentDeserializationResult$delegate", .null),
     ("$currentClipboardCellStateId$delegate", .null),
     ("completion", .null), ("arity", .i32 0)]
  else if cls == w9fEnClsPrev11 then
    [("$result", .null), ("$pinnedClipboardCellStates", .null),
     ("$setSelectionToCellState", .null), ("$onViewDeserializationInfo", .null),
     ("id", .null), ("deserializationResult", .null)]
  else if cls == w9fEnClsPrev21 then
    [("$id", .null), ("$deserializationResult", .null),
     ("$pinnedClipboardCellStates", .null), ("$setSelectionToCellState", .null),
     ("$onViewDeserializationInfo", .null), ("id", .null), ("deserializationResult", .null)]
  else if cls == w9fEnClsPinned11 then
    [("$id", .null), ("$deserializationResult", .null),
     ("$setSelectionToCellState", .null), ("$pinnedClipboardCellStates", .null),
     ("$onViewDeserializationInfo", .null), ("id", .null), ("deserializationResult", .null)]
  else if cls == w9fEnClsState21 then
    [("$isLoading$delegate", .null), ("$previousClipboardCellStates", .null),
     ("$currentDeserializationResult$delegate", .null),
     ("$currentClipboardCellStateId$delegate", .null),
     ("$pinnedClipboardCellStates", .null),
     ("$setSelectionToCellState", .null), ("$onViewDeserializationInfo", .null),
     ("useSharedElementForCellStatePreviews", .i32 0)]
  else if cls == "java/lang/IllegalStateException" then
    [("message", .null)]
  else []

/-- Base (Level-0) hooks for Wave 9F EnabledState: models `MutableState`, `List`/`ArrayList`/`Iterator`,
    `Pair` destructuring, `Uuid.Companion.random()`, `DeserializationResult.Successful.getCellState()`,
    `Function1.invoke()`, `Composer`, `EffectsKt.LaunchedEffect`, `ClipboardCellStateParser.parseCellState`. -/
private def w9fEnHooks0 : Jvm.JvmHooks W9FEnExt W9FEnHeap where
  beqExt := w9fEnBeqExt
  beqRefExt := w9fEnBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9fEnIsSubtype
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9fEnExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9fEnExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "com/alexvanyo/composelife/model/CellStateParser", "$stable" => some (.i32 0)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    if cls == "java/util/ArrayList" then
      let id := st.heap.nextListId
      let hp' := { st.heap with
        lists := w9fEnWriteList st.heap.lists id [],
        nextListId := id + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: st.stack, heap := hp' })
    else
      let (addr, h') := st.jvmHeap.allocFast (.instance cls (w9fEnNewClassFields cls))
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "java/lang/Object" =>
      match method, st.stack with
      | "<init>", _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "java/util/ArrayList" =>
      match method, st.stack with
      | "<init>", _cap :: .ext (.listRef _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
      match method, st.stack with
      | "<init>", cont :: .i32 arity :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
        let h2 := h1.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | _, _ => .inr none
    | "java/lang/IllegalStateException" =>
      match method, st.stack with
      | "<init>", msg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "message" msg
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match method, st.stack with
    | "checkNotNullParameter", _ :: v :: rest =>
      if v.isNull then .inl none else .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _ =>
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
        | some r => r
        | none =>
          match cls with
          | "kotlin/TuplesKt" =>
            match method, st.stack with
            | "to", b :: a :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
            | _, _ => .inr none
          | "androidx/compose/runtime/SnapshotStateKt" =>
            match method, st.stack with
            | "mutableStateOf$default", _ :: _ :: _ :: initVal :: rest =>
              let id := st.heap.nextStateId
              let hp' := { st.heap with
                stateCells := w9fEnWriteCell st.heap.stateCells id initVal,
                nextStateId := id + 1 }
              .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState id) :: rest, heap := hp' })
            | "mutableStateListOf", rest =>
              let id := st.heap.nextListId
              let hp' := { st.heap with
                lists := w9fEnWriteList st.heap.lists id [],
                nextListId := id + 1 }
              .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: rest, heap := hp' })
            | _, _ => .inr none
          | "kotlin/collections/CollectionsKt" =>
            match method, st.stack with
            | "removeLast", .ext (.listRef lid) :: rest =>
              match w9fEnReadList st.heap.lists lid with
              | some xs =>
                match w9fEnRemoveLast? xs with
                | some (xs', last) =>
                  let hp' := { st.heap with lists := w9fEnWriteList st.heap.lists lid xs' }
                  .inl (some { st with pc := st.pc + 1, stack := last :: rest, heap := hp' })
                | none => .inr none
              | none => .inr none
            | "listOfNotNull", v :: rest =>
              let id := st.heap.nextListId
              let elems := if v.isNull then [] else [v]
              let hp' := { st.heap with
                lists := w9fEnWriteList st.heap.lists id elems,
                nextListId := id + 1 }
              .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: rest, heap := hp' })
            | "collectionSizeOrDefault", .i32 dflt :: .ext (.listRef lid) :: rest =>
              let sz := match w9fEnReadList st.heap.lists lid with
                | some xs => UInt32.ofNat xs.length
                | none => dflt
              .inl (some { st with pc := st.pc + 1, stack := .i32 sz :: rest })
            | "plus", .ext (.listRef lid2) :: .ext (.listRef lid1) :: rest =>
              match w9fEnReadList st.heap.lists lid1, w9fEnReadList st.heap.lists lid2 with
              | some xs, some ys =>
                let id := st.heap.nextListId
                let hp' := { st.heap with
                  lists := w9fEnWriteList st.heap.lists id (xs ++ ys),
                  nextListId := id + 1 }
                .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef id) :: rest, heap := hp' })
              | _, _ => .inr none
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/app/ClipboardCellStateParser_nonAndroidKt" =>
            match method, st.stack with
            | "parseCellState", _cont :: .ext (.clipboardReader rId) :: .ext (.cellStateParser pId) :: rest =>
              let hp' := { st.heap with parseCalls := st.heap.parseCalls ++ [(pId, rId)] }
              let ret : W9FEnVal :=
                if hp'.suspendParse then .ext .coroutineSuspended
                else .ext (.deserResult hp'.nextParseResult)
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/util/ClipboardState_nonAndroidKt" =>
            match method, st.stack with
            | "getClipboardStateKey", .ext (.clipboardReader _) :: rest =>
              .inl (some { st with pc := st.pc + 1,
                                   stack := .ext (.clipboardKey st.heap.clipboardKeyId) :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt" =>
            match method, st.stack with
            | "isSharedElementForCellsSupported",
              _ch :: .ext .composer :: .i32 isThumb :: .ext (.loadedPrefs lpId) :: rest =>
              let hp' := { st.heap with
                sharedElemCalls := st.heap.sharedElemCalls ++ [(lpId, isThumb != 0)] }
              let ret : UInt32 := if st.heap.sharedElemSupported then 1 else 0
              .inl (some { st with pc := st.pc + 1, stack := .i32 ret :: rest, heap := hp' })
            | _, _ => .inr none
          | "androidx/compose/runtime/EffectsKt" =>
            match method, st.stack with
            | "LaunchedEffect",
              _ch :: .ext .composer :: block :: .ext (.cellStateParser pId) ::
              .ext (.clipboardKey kId) :: .ext (.clipboardReader rId) :: rest =>
              let hp' := { st.heap with
                launchedEffects := st.heap.launchedEffects ++ [(rId, kId, pId, block)] }
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
            | _, _ => .inr none
          | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.mutableState sid) :: rest =>
        match w9fEnReadCell st.heap.stateCells sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, st.stack with
      | "setValue", v :: .ext (.mutableState sid) :: rest =>
        let hp' := { st.heap with stateCells := w9fEnWriteCell st.heap.stateCells sid v }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "java/util/Collection" =>
      match method, st.stack with
      | "isEmpty", .ext (.listRef lid) :: rest =>
        match w9fEnReadList st.heap.lists lid with
        | some xs =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.isEmpty then 1 else 0) :: rest })
        | none => .inr none
      | "add", elem :: .ext (.listRef lid) :: rest =>
        match w9fEnReadList st.heap.lists lid with
        | some xs =>
          let hp' := { st.heap with lists := w9fEnWriteList st.heap.lists lid (xs ++ [elem]) }
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
        | none => .inr none
      | _, _ => .inr none
    | "java/util/List" =>
      match method, st.stack with
      | "add", elem :: .i32 idx :: .ext (.listRef lid) :: rest =>
        match w9fEnReadList st.heap.lists lid with
        | some xs =>
          let xs' := w9fEnInsertAt idx.toNat elem xs
          let hp' := { st.heap with lists := w9fEnWriteList st.heap.lists lid xs' }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | none => .inr none
      | "add", elem :: .ext (.listRef lid) :: rest =>
        match w9fEnReadList st.heap.lists lid with
        | some xs =>
          let hp' := { st.heap with lists := w9fEnWriteList st.heap.lists lid (xs ++ [elem]) }
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
        | none => .inr none
      | "size", .ext (.listRef lid) :: rest =>
        match w9fEnReadList st.heap.lists lid with
        | some xs =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, st.stack with
      | "iterator", .ext (.listRef lid) :: rest =>
        match w9fEnReadList st.heap.lists lid with
        | some xs =>
          let iid := st.heap.nextIterId
          let hp' := { st.heap with
            iters := w9fEnWriteList st.heap.iters iid xs,
            nextIterId := iid + 1 }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp' })
        | none => .inr none
      | _, _ => .inr none
    | "java/util/Iterator" =>
      match method, st.stack with
      | "hasNext", .ext (.iterRef iid) :: rest =>
        match w9fEnReadList st.heap.iters iid with
        | some xs =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.isEmpty then 0 else 1) :: rest })
        | none => .inr none
      | "next", .ext (.iterRef iid) :: rest =>
        match w9fEnReadList st.heap.iters iid with
        | some (x :: xs) =>
          let hp' := { st.heap with iters := w9fEnWriteList st.heap.iters iid xs }
          .inl (some { st with pc := st.pc + 1, stack := x :: rest, heap := hp' })
        | _ => .inr none
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function1" =>
      match method, st.stack with
      | "invoke", arg :: .ext (.setSelectionFn fnId) :: rest =>
        let hp' := { st.heap with setSelectionCalls := st.heap.setSelectionCalls ++ [(fnId, arg)] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
      | "invoke", arg :: .ext (.onViewInfoFn fnId) :: rest =>
        let hp' := { st.heap with onViewInfoCalls := st.heap.onViewInfoCalls ++ [(fnId, arg)] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "rememberedValue", .ext .composer :: rest =>
        match st.heap.rememberSlots with
        | v :: more =>
          .inl (some { st with pc := st.pc + 1, stack := v :: rest,
                               heap := { st.heap with rememberSlots := more } })
        | [] =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", v :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedRemembered := st.heap.updatedRemembered ++ [v] } })
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls with
    | "kotlin/Pair" =>
      match method, st.stack with
      | "component1", .pair a _ :: rest => .inl (some { st with pc := st.pc + 1, stack := a :: rest })
      | "component2", .pair _ b :: rest => .inl (some { st with pc := st.pc + 1, stack := b :: rest })
      | _, _ => .inr none
    | "kotlin/uuid/Uuid$Companion" =>
      match method, st.stack with
      | "random", .ext .uuidCompanion :: rest =>
        let uid := st.heap.nextUuid
        let hp' := { st.heap with nextUuid := uid + 1 }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid uid) :: rest, heap := hp' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/DeserializationResult$Successful" =>
      match method, st.stack with
      | "getCellState", .ext (.deserResult (.successful csId)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState csId) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, st.stack with
      | "getEmpty", .ext .composerCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _ => .inr none
    | "java/lang/Class" =>
      match method, st.stack with
      | "getName", .classRef cname :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str cname :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.pc with
      | 86 => Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.retainCalcLam 0))
      | 153 => Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.retainCalcLam 1))
      | 220 => Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.retainCalcLam 2))
      | 287 => Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.retainCalcLam 3))
      | 12 =>
        match st.stack with
        | .heapRef addr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.removePredLam 1 addr) :: rest })
        | _ => .inr none
      | 7 =>
        match st.stack with
        | .ext (.uuid uid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.removePredLam 2 uid) :: rest })
        | _ => .inr none
      | 4 =>
        match st.stack with
        | .ext (.uuid uid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.removePredLam 3 uid) :: rest })
        | _ => .inr none
      | _ => .inr none
    else .inr none

/-- Level-1 hooks:
    - Dispatches `rememberClipboardWatchingEnabledState$lambda$1/2/4/5/7/8` to real lifted progs.
    - Dispatches `getId` and `getDeserializationResult` on preview state objects to real lifted progs. -/
private def w9fEnHooks1 : Jvm.JvmHooks W9FEnExt W9FEnHeap :=
  { w9fEnHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt" =>
        match method, st.stack with
        | "rememberClipboardWatchingEnabledState$lambda$1", ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks0 25
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_1_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_1_prog
              (w9fEnInit [(0, ms)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "rememberClipboardWatchingEnabledState$lambda$2", v :: ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks0 25
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_2_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_2_prog
              (w9fEnInit [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "rememberClipboardWatchingEnabledState$lambda$4", ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks0 25
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_4_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_4_prog
              (w9fEnInit [(0, ms)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "rememberClipboardWatchingEnabledState$lambda$5", v :: ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks0 25
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_5_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_5_prog
              (w9fEnInit [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "rememberClipboardWatchingEnabledState$lambda$7", ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks0 25
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_7_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_7_prog
              (w9fEnInit [(0, ms)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "rememberClipboardWatchingEnabledState$lambda$8", v :: ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks0 25
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_8_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_8_prog
              (w9fEnInit [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _ => w9fEnHooks0.stepInvokeStatic st cls method desc
      | _ => w9fEnHooks0.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "getId", recv :: rest =>
        if cls == w9fEnClsPrev11 then
          match Jvm.runJvmResFast w9fEnHooks0 10
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_getId_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_getId_prog
              (w9fEnInit [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else w9fEnHooks0.stepInvokeVirtual st cls method desc
      | "getDeserializationResult", recv :: rest =>
        if cls == w9fEnClsPrev21 then
          match Jvm.runJvmResFast w9fEnHooks0 10
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_getDeserializationResult_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_getDeserializationResult_prog
              (w9fEnInit [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else w9fEnHooks0.stepInvokeVirtual st cls method desc
      | _, _ => w9fEnHooks0.stepInvokeVirtual st cls method desc }

/-- Evaluates one of the 3 real lifted `removeAll` predicate lambdas against every element
    in `xs`, filtering out matching entries and reporting whether any element was removed. -/
private def w9fEnRunRemoveAll (kind capId : Nat) (hp : W9FEnHeap) (jh : Jvm.JvmHeap W9FEnExt) :
    List W9FEnVal → Option (List W9FEnVal × Bool)
  | [] => some ([], false)
  | x :: xs =>
    let (prog, capVal) : List Jvm.JvmInstr × W9FEnVal :=
      match kind with
      | 1 => (InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_onPinChanged_lambda_1_prog,
              .heapRef capId)
      | 2 => (InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_onPinChanged_lambda_1_prog,
              .ext (.uuid capId))
      | _ => (InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_onUnpin_lambda_0_prog,
              .ext (.uuid capId))
    match Jvm.runJvmResFast w9fEnHooks1 20 prog 0 prog (w9fEnInit [(0, capVal), (1, x)] hp jh) with
    | some (res, _) =>
      let remove := match res with
        | .bool b => b
        | .i32 v => v != 0
        | _ => false
      match w9fEnRunRemoveAll kind capId hp jh xs with
      | some (ys, anyRem) =>
        if remove then some (ys, true) else some (x :: ys, anyRem)
      | none => none
    | none => none

/-- Level-2 hooks:
    - Dispatches `access$rememberClipboardWatchingEnabledState$lambda$*` to real lifted access progs.
    - Dispatches `CollectionsKt.removeAll` to real lifted predicate lambdas via `w9fEnRunRemoveAll`.
    - Dispatches `RetainKt.retain` to real lifted `lambda$3/6/9/10$0` factory progs.
    - Dispatches `isPinned` on `$1$1` / `$2$1` preview states to real lifted `isPinned_prog`.
    - Dispatches `<init>` for all 5 inner classes to real lifted `*_init_prog`. -/
private def w9fEnHooks2 : Jvm.JvmHooks W9FEnExt W9FEnHeap :=
  { w9fEnHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt" =>
        match method, st.stack with
        | "access$rememberClipboardWatchingEnabledState$lambda$1", ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks1 15
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_1_prog 0
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_1_prog
              (w9fEnInit [(0, ms)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "access$rememberClipboardWatchingEnabledState$lambda$2", v :: ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks1 15
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_2_prog 0
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_2_prog
              (w9fEnInit [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "access$rememberClipboardWatchingEnabledState$lambda$4", ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks1 15
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_4_prog 0
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_4_prog
              (w9fEnInit [(0, ms)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "access$rememberClipboardWatchingEnabledState$lambda$5", v :: ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks1 15
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_5_prog 0
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_5_prog
              (w9fEnInit [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "access$rememberClipboardWatchingEnabledState$lambda$7", ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks1 15
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_7_prog 0
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_7_prog
              (w9fEnInit [(0, ms)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "access$rememberClipboardWatchingEnabledState$lambda$8", v :: ms :: rest =>
          match Jvm.runJvmResFast w9fEnHooks1 15
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_8_prog 0
              InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_8_prog
              (w9fEnInit [(0, ms), (1, v)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _ => w9fEnHooks1.stepInvokeStatic st cls method desc
      | "kotlin/collections/CollectionsKt" =>
        match method, st.stack with
        | "removeAll", .ext (.removePredLam kind capId) :: .ext (.listRef lid) :: rest =>
          match w9fEnReadList st.heap.lists lid with
          | some xs =>
            match w9fEnRunRemoveAll kind capId st.heap st.jvmHeap xs with
            | some (xs', anyRem) =>
              let hp' := { st.heap with lists := w9fEnWriteList st.heap.lists lid xs' }
              .inl (some { st with pc := st.pc + 1, stack := .i32 (if anyRem then 1 else 0) :: rest,
                                   heap := hp' })
            | none => .inr none
          | none => .inr none
        | _, _ => w9fEnHooks1.stepInvokeStatic st cls method desc
      | "androidx/compose/runtime/retain/RetainKt" =>
        match method, st.stack with
        | "retain", _ch :: .ext .composer :: .ext (.retainCalcLam kind) :: _keyHash :: rest =>
          let lamProg := match kind with
            | 0 => InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_3_0_prog
            | 1 => InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_6_0_prog
            | 2 => InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_9_0_prog
            | _ => InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_10_0_prog
          let hp0 := { st.heap with retainCalls := st.heap.retainCalls ++ [kind] }
          match Jvm.runJvmResFast w9fEnHooks0 20 lamProg 0 lamProg (w9fEnInit [] hp0 st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _ => w9fEnHooks1.stepInvokeStatic st cls method desc
      | _ => w9fEnHooks1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "isPinned", recv :: rest =>
        if cls == w9fEnClsPrev11 then
          match Jvm.runJvmResFast w9fEnHooks1 120
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_isPinned_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_isPinned_prog
              (w9fEnInit [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else if cls == w9fEnClsPrev21 then
          match Jvm.runJvmResFast w9fEnHooks1 120
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_isPinned_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_isPinned_prog
              (w9fEnInit [(0, recv)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else w9fEnHooks1.stepInvokeVirtual st cls method desc
      | _, _ => w9fEnHooks1.stepInvokeVirtual st cls method desc
    stepInvokeSpecial := fun st cls method desc =>
      match method with
      | "<init>" =>
        if cls == w9fEnClsEff11 then
          match st.stack with
          | cont :: curId :: curRes :: isL :: prev :: rdr :: prs :: recv :: rest =>
            match Jvm.runJvmResFast w9fEnHooks0 35
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_init_prog 0
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_init_prog
                (w9fEnInit [(0, recv), (1, prs), (2, rdr), (3, prev),
                            (4, isL), (5, curRes), (6, curId), (7, cont)]
                  st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fEnClsPrev21 then
          match st.stack with
          | onView :: setSel :: pinned :: res :: uid :: recv :: rest =>
            match Jvm.runJvmResFast w9fEnHooks0 35
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_init_prog 0
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_init_prog
                (w9fEnInit [(0, recv), (1, uid), (2, res), (3, pinned), (4, setSel), (5, onView)]
                  st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fEnClsPinned11 then
          match st.stack with
          | onView :: pinned :: setSel :: res :: uid :: recv :: rest =>
            match Jvm.runJvmResFast w9fEnHooks0 35
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_init_prog 0
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_init_prog
                (w9fEnInit [(0, recv), (1, uid), (2, res), (3, setSel), (4, pinned), (5, onView)]
                  st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fEnClsState21 then
          match st.stack with
          | onView :: setSel :: pinned :: curId :: curRes :: prev :: isL :: useShared :: recv :: rest =>
            match Jvm.runJvmResFast w9fEnHooks0 40
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_init_prog 0
                InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_init_prog
                (w9fEnInit [(0, recv), (1, useShared), (2, isL), (3, prev), (4, curRes),
                            (5, curId), (6, pinned), (7, setSel), (8, onView)]
                  st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else w9fEnHooks1.stepInvokeSpecial st cls method desc
      | _ => w9fEnHooks1.stepInvokeSpecial st cls method desc }

/-- Level-3 hooks:
    - Dispatches `$1$1.<init>` for `$2$1$clipboardPreviewStates$1$1` (which calls `access$...$lambda$4`).
    - Dispatches `create` and `invokeSuspend` on `$1$1` (`LaunchedEffect` coroutine) to real lifted progs.
    - Dispatches 7-arg `rememberClipboardWatchingEnabledState` to real lifted `_1_prog`. -/
private def w9fEnHooks3 : Jvm.JvmHooks W9FEnExt W9FEnHeap :=
  { w9fEnHooks2 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" && cls == w9fEnClsPrev11 then
        match st.stack with
        | onView :: setSel :: pinned :: curIdMs :: res :: recv :: rest =>
          match Jvm.runJvmResFast w9fEnHooks2 35
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_init_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_init_prog
              (w9fEnInit [(0, recv), (1, res), (2, curIdMs), (3, pinned), (4, setSel), (5, onView)]
                st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _ => .inr none
      else w9fEnHooks2.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if cls == w9fEnClsEff11 then
        match method, st.stack with
        | "create", cont :: obj :: recv :: rest =>
          match Jvm.runJvmResFast w9fEnHooks2 35
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_create_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_create_prog
              (w9fEnInit [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "invokeSuspend", resVal :: recv :: rest =>
          match Jvm.runJvmResFast w9fEnHooks2 180
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invokeSuspend_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invokeSuspend_prog
              (w9fEnInit [(0, recv), (1, resVal)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _ => w9fEnHooks2.stepInvokeVirtual st cls method desc
      else w9fEnHooks2.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == w9fEnClsCtxKt && method == "rememberClipboardWatchingEnabledState" then
        match st.stack with
        | ch :: comp :: onView :: setSel :: parser :: reader :: useShared :: rest =>
          match Jvm.runJvmResFast w9fEnHooks2 700
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_prog
              (w9fEnInit [(0, useShared), (1, reader), (2, parser),
                          (3, setSel), (4, onView), (5, comp), (6, ch)]
                st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _ => .inr none
      else w9fEnHooks2.stepInvokeStatic st cls method desc }

/-- Level-4 hooks: dispatches typed `invoke(CoroutineScope, Continuation)` on `$1$1`
    for testing synthetic bridge `invoke(Object, Object)`. -/
private def w9fEnHooks4 : Jvm.JvmHooks W9FEnExt W9FEnHeap :=
  { w9fEnHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      if cls == w9fEnClsEff11 && method == "invoke" then
        match st.stack with
        | cont :: scope :: recv :: rest =>
          match Jvm.runJvmResFast w9fEnHooks3 30
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invoke_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invoke_prog
              (w9fEnInit [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _ => .inr none
      else w9fEnHooks3.stepInvokeVirtual st cls method desc }

/-! ============================================================================
    SECTION 1 — Delegate Lambdas, `access$*` Bridges & `retain` Factories (16 progs)
    ============================================================================ -/

theorem enabledState_isLoading_lambda_getSet_equiv (b0 b1 : Bool) :
    let hp0 : W9FEnHeap := { stateCells := [(0, .boxedBool b0)] }
    let stGet := w9fEnInit [(0, .ext (.mutableState 0))] hp0
    let stSet := w9fEnInit [(0, .ext (.mutableState 0)), (1, .i32 (if b1 then 1 else 0))] hp0
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 25
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_1_prog stGet =
          some (.i32 (if b0 then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 25
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_2_prog stSet =
          some (.unit, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 0 = some (.boxedBool b1)) := by
  refine ⟨?_, ?_⟩
  · cases b0 <;> jvm_prove
  · cases b1 <;> jvm_prove

theorem enabledState_currentId_lambda_getSet_equiv (u0 u1 : Nat) :
    let hp0 : W9FEnHeap := { stateCells := [(1, .ext (.uuid u0))] }
    let stGet := w9fEnInit [(0, .ext (.mutableState 1))] hp0
    let stSet := w9fEnInit [(0, .ext (.mutableState 1)), (1, .ext (.uuid u1))] hp0
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 25
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_4_prog stGet =
          some (.ext (.uuid u0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 25
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_5_prog stSet =
          some (.unit, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.uuid u1))) := by
  refine ⟨?_, ?_⟩ <;> jvm_prove

theorem enabledState_currentResult_lambda_getSet_equiv
    (r0? : Option W9FEnDeserResult) (r1 : W9FEnDeserResult) :
    let v0 : W9FEnVal := match r0? with | none => .null | some r => .ext (.deserResult r)
    let hp0 : W9FEnHeap := { stateCells := [(2, v0)] }
    let stGet := w9fEnInit [(0, .ext (.mutableState 2))] hp0
    let stSet := w9fEnInit [(0, .ext (.mutableState 2)), (1, .ext (.deserResult r1))] hp0
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 25
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_7_prog stGet =
          some (v0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 25
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_8_prog stSet =
          some (.unit, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 2 = some (.ext (.deserResult r1))) := by
  refine ⟨?_, ?_⟩
  · rcases r0? with _ | ⟨cs | err⟩ <;> jvm_prove
  · jvm_prove

theorem enabledState_accessBridges_equiv (b0 b1 : Bool) (u0 u1 : Nat) (r0 r1 : W9FEnDeserResult) :
    let hp0 : W9FEnHeap :=
      { stateCells := [(0, .boxedBool b0), (1, .ext (.uuid u0)), (2, .ext (.deserResult r0))] }
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 15
        InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_1_prog
        (w9fEnInit [(0, .ext (.mutableState 0))] hp0) =
          some (.i32 (if b0 then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 15
        InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_2_prog
        (w9fEnInit [(0, .ext (.mutableState 0)), (1, .i32 (if b1 then 1 else 0))] hp0) =
          some (.unit, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 0 = some (.boxedBool b1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 15
        InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_4_prog
        (w9fEnInit [(0, .ext (.mutableState 1))] hp0) =
          some (.ext (.uuid u0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 15
        InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_5_prog
        (w9fEnInit [(0, .ext (.mutableState 1)), (1, .ext (.uuid u1))] hp0) =
          some (.unit, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.uuid u1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 15
        InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_7_prog
        (w9fEnInit [(0, .ext (.mutableState 2))] hp0) =
          some (.ext (.deserResult r0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 15
        InlineEditPaneCtxKt_access_rememberClipboardWatchingEnabledState_lambda_8_prog
        (w9fEnInit [(0, .ext (.mutableState 2)), (1, .ext (.deserResult r1))] hp0) =
          some (.unit, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 2 = some (.ext (.deserResult r1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases b0 <;> jvm_prove
  · cases b1 <;> jvm_prove
  · jvm_prove
  · jvm_prove
  · cases r0 <;> jvm_prove
  · jvm_prove

theorem enabledState_retainFactoryLambdas_equiv :
    let hp0 : W9FEnHeap := { nextUuid := 500, nextStateId := 10, nextListId := 20 }
    let st0 := w9fEnInit [] hp0
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_3_0_prog st0 =
          some (.ext (.mutableState 10), endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 10 = some (.ext (.uuid 500)) ∧
      endSt.heap.nextUuid = 501) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_6_0_prog st0 =
          some (.ext (.mutableState 10), endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 10 = some .null) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_9_0_prog st0 =
          some (.ext (.listRef 20), endSt) ∧
      w9fEnReadList endSt.heap.lists 20 = some []) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_lambda_10_0_prog st0 =
          some (.ext (.listRef 20), endSt) ∧
      w9fEnReadList endSt.heap.lists 20 = some []) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ============================================================================
    SECTION 2 — `LaunchedEffect` Coroutine `$1$1` (5 progs)
    ============================================================================ -/

theorem enabledState_effect11_init_equiv (parserId readerId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsEff11 (w9fEnNewClassFields w9fEnClsEff11)] }
    let st0 := w9fEnInit
      [(0, .heapRef 0), (1, .ext (.cellStateParser parserId)),
       (2, .ext (.clipboardReader readerId)), (3, .ext (.listRef 0)),
       (4, .ext (.mutableState 0)), (5, .ext (.mutableState 1)),
       (6, .ext (.mutableState 2)), (7, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 35
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_init_prog st0 =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$parser" = some (.ext (.cellStateParser parserId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$clipboardReader" = some (.ext (.clipboardReader readerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerCont contId)) := by
  jvm_prove

/-- `$1$1.invokeSuspend` from `label = 0` when `parseCellState` suspends:
    sets `isLoading = true`, advances `label = 1`, records `parseCellState(parser, reader)`,
    and returns `COROUTINE_SUSPENDED`. -/
theorem enabledState_effect11_invokeSuspend_suspends_equiv (parserId readerId : Nat) :
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsEff11
          [("label", .i32 0), ("$parser", .ext (.cellStateParser parserId)),
           ("$clipboardReader", .ext (.clipboardReader readerId)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$isLoading$delegate", .ext (.mutableState 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FEnHeap :=
      { stateCells := [(0, .boxedBool false), (1, .null), (2, .ext (.uuid 10))],
        lists := [(0, [])], suspendParse := true }
    let st0 := w9fEnInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 100
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invokeSuspend_prog st0 =
          some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      w9fEnReadCell endSt.heap.stateCells 0 = some (.boxedBool true) ∧
      endSt.heap.parseCalls = [(parserId, readerId)] := by
  jvm_prove

/-- `$1$1.invokeSuspend` deduplication: when the newly parsed result equals
    `currentDeserializationResult`, clears `isLoading = false` and leaves history,
    current ID, and current result untouched. -/
theorem enabledState_effect11_invokeSuspend_sameResult_noop_equiv
    (parserId readerId curUuid : Nat) :
    let curRes := W9FEnDeserResult.successful 10
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsEff11
          [("label", .i32 0), ("$parser", .ext (.cellStateParser parserId)),
           ("$clipboardReader", .ext (.clipboardReader readerId)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$isLoading$delegate", .ext (.mutableState 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FEnHeap :=
      { stateCells := [(0, .boxedBool false), (1, .ext (.deserResult curRes)), (2, .ext (.uuid curUuid))],
        lists := [(0, [])], nextUuid := 200, suspendParse := false, nextParseResult := curRes }
    let st0 := w9fEnInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 120
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invokeSuspend_prog st0 =
          some (.ext .unitObj, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 0 = some (.boxedBool false) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.deserResult curRes)) ∧
      w9fEnReadCell endSt.heap.stateCells 2 = some (.ext (.uuid curUuid)) ∧
      w9fEnReadList endSt.heap.lists 0 = some [] ∧
      endSt.heap.nextUuid = 200 := by
  jvm_prove

/-- `$1$1.invokeSuspend` history promotion & max-4 trimming:
    when `currentDeserializationResult` is `Successful(10)` with `curUuid = 1`, history already has
    4 entries `[h1, h2, h3, h4]`, and the newly parsed result is `Successful(99)` (differing),
    resuming at `label = 1`:
    1. sets `isLoading = false`,
    2. prepends `(Uuid(1), Successful(10))` at index 0,
    3. trims the 5th (oldest) entry `h4` via `CollectionsKt.removeLast` so history has length 4,
    4. rotates `currentClipboardCellStateId` to fresh `Uuid(300)`,
    5. updates `currentDeserializationResult` to `Successful(99)`. -/
theorem enabledState_effect11_invokeSuspend_promoteAndTrimHistory_equiv
    (parserId readerId : Nat) :
    let prevRes := W9FEnDeserResult.successful 10
    let newRes := W9FEnDeserResult.successful 99
    let h1 : W9FEnVal := .pair (.ext (.uuid 11)) (.ext (.deserResult (.successful 1)))
    let h2 : W9FEnVal := .pair (.ext (.uuid 12)) (.ext (.deserResult (.successful 2)))
    let h3 : W9FEnVal := .pair (.ext (.uuid 13)) (.ext (.deserResult (.successful 3)))
    let h4 : W9FEnVal := .pair (.ext (.uuid 14)) (.ext (.deserResult (.successful 4)))
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsEff11
          [("label", .i32 1), ("$parser", .ext (.cellStateParser parserId)),
           ("$clipboardReader", .ext (.clipboardReader readerId)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$isLoading$delegate", .ext (.mutableState 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FEnHeap :=
      { stateCells := [(0, .boxedBool true), (1, .ext (.deserResult prevRes)), (2, .ext (.uuid 1))],
        lists := [(0, [h1, h2, h3, h4])], nextUuid := 300 }
    let st0 := w9fEnInit [(0, .heapRef 0), (1, .ext (.deserResult newRes))] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 180
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invokeSuspend_prog st0 =
          some (.ext .unitObj, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 0 = some (.boxedBool false) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.deserResult newRes)) ∧
      w9fEnReadCell endSt.heap.stateCells 2 = some (.ext (.uuid 300)) ∧
      w9fEnReadList endSt.heap.lists 0 =
        some [.pair (.ext (.uuid 1)) (.ext (.deserResult prevRes)), h1, h2, h3] := by
  jvm_prove

/-- `$1$1.invokeSuspend` from `null` or `Unsuccessful` previous result:
    updates `currentDeserializationResult` WITHOUT promoting the previous result into history
    and WITHOUT rotating `currentClipboardCellStateId`. -/
theorem enabledState_effect11_invokeSuspend_nonSuccessfulPrev_noHistory_equiv
    (parserId readerId curUuid : Nat) (prevWasNull : Bool) :
    let prevVal : W9FEnVal :=
      if prevWasNull then .null else .ext (.deserResult (.unsuccessful 7))
    let newRes := W9FEnDeserResult.successful 42
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsEff11
          [("label", .i32 1), ("$parser", .ext (.cellStateParser parserId)),
           ("$clipboardReader", .ext (.clipboardReader readerId)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$isLoading$delegate", .ext (.mutableState 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FEnHeap :=
      { stateCells := [(0, .boxedBool true), (1, prevVal), (2, .ext (.uuid curUuid))],
        lists := [(0, [])], nextUuid := 400 }
    let st0 := w9fEnInit [(0, .heapRef 0), (1, .ext (.deserResult newRes))] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 140
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invokeSuspend_prog st0 =
          some (.ext .unitObj, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 0 = some (.boxedBool false) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.deserResult newRes)) ∧
      w9fEnReadCell endSt.heap.stateCells 2 = some (.ext (.uuid curUuid)) ∧
      w9fEnReadList endSt.heap.lists 0 = some [] := by
  cases prevWasNull <;> jvm_prove

theorem enabledState_effect11_create_equiv (parserId readerId newContId : Nat) :
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsEff11
          [("label", .i32 0), ("$parser", .ext (.cellStateParser parserId)),
           ("$clipboardReader", .ext (.clipboardReader readerId)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$isLoading$delegate", .ext (.mutableState 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fEnInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.outerCont newContId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 40
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_create_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$parser" = some (.ext (.cellStateParser parserId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$clipboardReader" = some (.ext (.clipboardReader readerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.outerCont newContId)) := by
  jvm_prove

theorem enabledState_effect11_invoke_and_bridge_equiv
    (parserId readerId scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsEff11
          [("label", .i32 0), ("$parser", .ext (.cellStateParser parserId)),
           ("$clipboardReader", .ext (.clipboardReader readerId)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$isLoading$delegate", .ext (.mutableState 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FEnHeap :=
      { stateCells := [(0, .boxedBool false), (1, .null), (2, .ext (.uuid 10))],
        lists := [(0, [])], suspendParse := false, nextParseResult := .successful 55 }
    let st0 := w9fEnInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks3 30
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invoke_prog st0 =
          some (.ext .unitObj, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.deserResult (.successful 55))) ∧
      endSt.heap.parseCalls = [(parserId, readerId)]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks4 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_1_invoke_1_prog st0 =
          some (.ext .unitObj, endSt) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.deserResult (.successful 55))) ∧
      endSt.heap.parseCalls = [(parserId, readerId)]) := by
  refine ⟨?_, ?_⟩ <;> jvm_prove

/-! ============================================================================
    SECTION 3 — Current `ClipboardPreviewState` `$2$1$clipboardPreviewStates$1$1` (8 progs)
    ============================================================================ -/

theorem enabledState_prev11_init_and_getters_equiv
    (res : W9FEnDeserResult) (uid setSelId onViewId : Nat) :
    let hp0 : W9FEnHeap := { stateCells := [(2, .ext (.uuid uid))] }
    let jhInit : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev11 (w9fEnNewClassFields w9fEnClsPrev11)] }
    let stInit := w9fEnInit
      [(0, .heapRef 0), (1, .ext (.deserResult res)), (2, .ext (.mutableState 2)),
       (3, .ext (.listRef 1)), (4, .ext (.setSelectionFn setSelId)),
       (5, .ext (.onViewInfoFn onViewId))] hp0 jhInit
    let jhReady : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev11
          [("$result", .ext (.deserResult res)), ("$pinnedClipboardCellStates", .ext (.listRef 1)),
           ("$setSelectionToCellState", .ext (.setSelectionFn setSelId)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn onViewId)),
           ("id", .ext (.uuid uid)), ("deserializationResult", .ext (.deserResult res))]] }
    let stReady := w9fEnInit [(0, .heapRef 0)] {} jhReady
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 35
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_init_prog stInit =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "id" = some (.ext (.uuid uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "deserializationResult" = some (.ext (.deserResult res))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 10
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_getId_prog stReady =
          some (.ext (.uuid uid), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 10
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_getDeserializationResult_prog stReady =
          some (.ext (.deserResult res), endSt)) := by
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

theorem enabledState_prev11_isPinned_equiv (pinnedEmpty hasMatch : Bool) :
    let pinnedElems : List W9FEnVal :=
      if pinnedEmpty then []
      else if hasMatch then
        [.pair (.ext (.uuid 1)) (.ext (.deserResult (.successful 1))),
         .pair (.ext (.uuid 42)) (.ext (.deserResult (.successful 2)))]
      else
        [.pair (.ext (.uuid 1)) (.ext (.deserResult (.successful 1)))]
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev11
          [("$result", .ext (.deserResult (.successful 2))),
           ("$pinnedClipboardCellStates", .ext (.listRef 0)),
           ("$setSelectionToCellState", .ext (.setSelectionFn 0)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn 0)),
           ("id", .ext (.uuid 42)),
           ("deserializationResult", .ext (.deserResult (.successful 2)))]] }
    let hp0 : W9FEnHeap := { lists := [(0, pinnedElems)] }
    let st0 := w9fEnInit [(0, .heapRef 0)] hp0 jh0
    let expected : UInt32 := if !pinnedEmpty && hasMatch then 1 else 0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 120
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_isPinned_prog st0 =
          some (.i32 expected, endSt) := by
  cases pinnedEmpty <;> cases hasMatch <;> jvm_prove

theorem enabledState_prev11_onPaste_and_onView_equiv
    (res : W9FEnDeserResult) (setSelId onViewId : Nat) :
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev11
          [("$result", .ext (.deserResult res)),
           ("$pinnedClipboardCellStates", .ext (.listRef 0)),
           ("$setSelectionToCellState", .ext (.setSelectionFn setSelId)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn onViewId)),
           ("id", .ext (.uuid 42)), ("deserializationResult", .ext (.deserResult res))]] }
    let st0 := w9fEnInit [(0, .heapRef 0)] {} jh0
    let expectedPaste : List (Nat × W9FEnVal) :=
      match res with
      | .successful csId => [(setSelId, .ext (.cellState csId))]
      | .unsuccessful _ => []
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 40
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_onPaste_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.setSelectionCalls = expectedPaste) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_onViewDeserializationInfo_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.onViewInfoCalls = [(onViewId, .ext (.deserResult res))]) := by
  refine ⟨?_, ?_⟩
  · cases res <;> jvm_prove
  · jvm_prove

theorem enabledState_prev11_onPinChanged_and_lambda_equiv (alreadyPinned : Bool) (isSucc : Bool) :
    let res : W9FEnDeserResult := if isSucc then .successful 9 else .unsuccessful 3
    let other : W9FEnVal := .pair (.ext (.uuid 1)) (.ext (.deserResult (.successful 1)))
    let selfPair : W9FEnVal := .pair (.ext (.uuid 42)) (.ext (.deserResult res))
    let pinned0 : List W9FEnVal := if alreadyPinned then [other, selfPair] else [other]
    let pinnedExpected : List W9FEnVal :=
      if !isSucc then pinned0
      else if alreadyPinned then [other]
      else [other, selfPair]
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev11
          [("$result", .ext (.deserResult res)),
           ("$pinnedClipboardCellStates", .ext (.listRef 0)),
           ("$setSelectionToCellState", .ext (.setSelectionFn 0)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn 0)),
           ("id", .ext (.uuid 42)), ("deserializationResult", .ext (.deserResult res))]] }
    let hp0 : W9FEnHeap := { lists := [(0, pinned0)] }
    let st0 := w9fEnInit [(0, .heapRef 0)] hp0 jh0
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 80
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_onPinChanged_prog st0 =
          some (.unit, endSt) ∧
      w9fEnReadList endSt.heap.lists 0 = some pinnedExpected) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_onPinChanged_lambda_1_prog
        (w9fEnInit [(0, .heapRef 0), (1, selfPair)] {} jh0) = some (.bool true, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_1_1_onPinChanged_lambda_1_prog
        (w9fEnInit [(0, .heapRef 0), (1, other)] {} jh0) = some (.bool false, endSt)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases isSucc <;> cases alreadyPinned <;> jvm_prove
  · cases isSucc <;> jvm_prove
  · cases isSucc <;> jvm_prove

/-! ============================================================================
    SECTION 4 — History `ClipboardPreviewState` `$2$1$clipboardPreviewStates$2$1` (9 progs)
    ============================================================================ -/

theorem enabledState_prev21_init_and_getters_equiv
    (uid csId setSelId onViewId : Nat) :
    let res := W9FEnDeserResult.successful csId
    let jhInit : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev21 (w9fEnNewClassFields w9fEnClsPrev21)] }
    let stInit := w9fEnInit
      [(0, .heapRef 0), (1, .ext (.uuid uid)), (2, .ext (.deserResult res)),
       (3, .ext (.listRef 1)), (4, .ext (.setSelectionFn setSelId)),
       (5, .ext (.onViewInfoFn onViewId))] {} jhInit
    let jhReady : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev21
          [("$id", .ext (.uuid uid)), ("$deserializationResult", .ext (.deserResult res)),
           ("$pinnedClipboardCellStates", .ext (.listRef 1)),
           ("$setSelectionToCellState", .ext (.setSelectionFn setSelId)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn onViewId)),
           ("id", .ext (.uuid uid)), ("deserializationResult", .ext (.deserResult res))]] }
    let stReady := w9fEnInit [(0, .heapRef 0)] {} jhReady
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 35
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_init_prog stInit =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "id" = some (.ext (.uuid uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "deserializationResult" = some (.ext (.deserResult res))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 10
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_getId_prog stReady =
          some (.ext (.uuid uid), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 10
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_getDeserializationResult_prog stReady =
          some (.ext (.deserResult res), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks1 15
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_getDeserializationResult_1_prog stReady =
          some (.ext (.deserResult res), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem enabledState_prev21_isPinned_and_callbacks_equiv
    (alreadyPinned : Bool) (csId setSelId onViewId : Nat) :
    let res := W9FEnDeserResult.successful csId
    let other : W9FEnVal := .pair (.ext (.uuid 1)) (.ext (.deserResult (.successful 1)))
    let selfPair : W9FEnVal := .pair (.ext (.uuid 77)) (.ext (.deserResult res))
    let pinned0 : List W9FEnVal := if alreadyPinned then [other, selfPair] else [other]
    let pinnedAfter : List W9FEnVal := if alreadyPinned then [other] else [other, selfPair]
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPrev21
          [("$id", .ext (.uuid 77)), ("$deserializationResult", .ext (.deserResult res)),
           ("$pinnedClipboardCellStates", .ext (.listRef 0)),
           ("$setSelectionToCellState", .ext (.setSelectionFn setSelId)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn onViewId)),
           ("id", .ext (.uuid 77)), ("deserializationResult", .ext (.deserResult res))]] }
    let hp0 : W9FEnHeap := { lists := [(0, pinned0)] }
    let st0 := w9fEnInit [(0, .heapRef 0)] hp0 jh0
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 120
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_isPinned_prog st0 =
          some (.i32 (if alreadyPinned then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_onPaste_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.setSelectionCalls = [(setSelId, .ext (.cellState csId))]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_onViewDeserializationInfo_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.onViewInfoCalls = [(onViewId, .ext (.deserResult res))]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 80
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_onPinChanged_prog st0 =
          some (.unit, endSt) ∧
      w9fEnReadList endSt.heap.lists 0 = some pinnedAfter) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_onPinChanged_lambda_1_prog
        (w9fEnInit [(0, .ext (.uuid 77)), (1, selfPair)] {}) = some (.bool true, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_clipboardPreviewStates_2_1_onPinChanged_lambda_1_prog
        (w9fEnInit [(0, .ext (.uuid 77)), (1, other)] {}) = some (.bool false, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases alreadyPinned <;> jvm_prove
  · jvm_prove
  · jvm_prove
  · cases alreadyPinned <;> jvm_prove
  · jvm_prove
  · jvm_prove

/-! ============================================================================
    SECTION 5 — `PinnedClipboardPreviewState` `$2$1$pinnedClipboardPreviewStates$1$1` (7 progs)
    ============================================================================ -/

theorem enabledState_pinned11_all_equiv (csId setSelId onViewId : Nat) :
    let res := W9FEnDeserResult.successful csId
    let other : W9FEnVal := .pair (.ext (.uuid 1)) (.ext (.deserResult (.successful 1)))
    let selfPair : W9FEnVal := .pair (.ext (.uuid 88)) (.ext (.deserResult res))
    let jhInit : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPinned11 (w9fEnNewClassFields w9fEnClsPinned11)] }
    let stInit := w9fEnInit
      [(0, .heapRef 0), (1, .ext (.uuid 88)), (2, .ext (.deserResult res)),
       (3, .ext (.setSelectionFn setSelId)), (4, .ext (.listRef 0)),
       (5, .ext (.onViewInfoFn onViewId))] {} jhInit
    let jhReady : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsPinned11
          [("$id", .ext (.uuid 88)), ("$deserializationResult", .ext (.deserResult res)),
           ("$setSelectionToCellState", .ext (.setSelectionFn setSelId)),
           ("$pinnedClipboardCellStates", .ext (.listRef 0)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn onViewId)),
           ("id", .ext (.uuid 88)), ("deserializationResult", .ext (.deserResult res))]] }
    let hp0 : W9FEnHeap := { lists := [(0, [other, selfPair])] }
    let stReady := w9fEnInit [(0, .heapRef 0)] hp0 jhReady
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 35
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_init_prog stInit =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "id" = some (.ext (.uuid 88)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "deserializationResult" = some (.ext (.deserResult res))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 10
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_getId_prog stReady =
          some (.ext (.uuid 88), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 10
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_getDeserializationResult_prog stReady =
          some (.ext (.deserResult res), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_onPaste_prog stReady =
          some (.unit, endSt) ∧
      endSt.heap.setSelectionCalls = [(setSelId, .ext (.cellState csId))]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_onViewDeserializationInfo_prog stReady =
          some (.unit, endSt) ∧
      endSt.heap.onViewInfoCalls = [(onViewId, .ext (.deserResult res))]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 40
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_onUnpin_prog stReady =
          some (.unit, endSt) ∧
      w9fEnReadList endSt.heap.lists 0 = some [other]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_onUnpin_lambda_0_prog
        (w9fEnInit [(0, .ext (.uuid 88)), (1, selfPair)] {}) = some (.bool true, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_pinnedClipboardPreviewStates_1_1_onUnpin_lambda_0_prog
        (w9fEnInit [(0, .ext (.uuid 88)), (1, other)] {}) = some (.bool false, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ============================================================================
    SECTION 6 — `ClipboardWatchingEnabled` State Object `$2$1` (5 progs)
    ============================================================================ -/

theorem enabledState_state21_init_and_flags_equiv
    (useShared isLoadingVal : Bool) (setSelId onViewId : Nat) :
    let jhInit : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsState21 (w9fEnNewClassFields w9fEnClsState21)] }
    let stInit := w9fEnInit
      [(0, .heapRef 0), (1, .i32 (if useShared then 1 else 0)),
       (2, .ext (.mutableState 0)), (3, .ext (.listRef 0)),
       (4, .ext (.mutableState 1)), (5, .ext (.mutableState 2)),
       (6, .ext (.listRef 1)), (7, .ext (.setSelectionFn setSelId)),
       (8, .ext (.onViewInfoFn onViewId))] {} jhInit
    let jhReady : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsState21
          [("$isLoading$delegate", .ext (.mutableState 0)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("$pinnedClipboardCellStates", .ext (.listRef 1)),
           ("$setSelectionToCellState", .ext (.setSelectionFn setSelId)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn onViewId)),
           ("useSharedElementForCellStatePreviews", .i32 (if useShared then 1 else 0))]] }
    let hp0 : W9FEnHeap := { stateCells := [(0, .boxedBool isLoadingVal)] }
    let stReady := w9fEnInit [(0, .heapRef 0)] hp0 jhReady
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 40
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_init_prog stInit =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "useSharedElementForCellStatePreviews" =
        some (.i32 (if useShared then 1 else 0))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 20
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_isLoading_prog stReady =
          some (.i32 (if isLoadingVal then 1 else 0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fEnHooks0 10
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_getUseSharedElementForCellStatePreviews_prog stReady =
          some (.i32 (if useShared then 1 else 0), endSt)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases useShared <;> jvm_prove
  · cases useShared <;> cases isLoadingVal <;> jvm_prove
  · cases useShared <;> jvm_prove

/-- `$2$1.getClipboardPreviewStates`:
    - When `currentDeserializationResult != null` and `previousClipboardCellStates` has 1 entry,
      returns a 2-element list `[currentPreview($1$1), historyPreview($2$1)]`.
    - When `currentDeserializationResult == null` and `previousClipboardCellStates` has 1 entry,
      omits the current entry via `listOfNotNull(null)` and returns `[historyPreview($2$1)]`. -/
theorem enabledState_state21_getClipboardPreviewStates_equiv (hasCurrent : Bool) :
    let curVal : W9FEnVal := if hasCurrent then .ext (.deserResult (.successful 10)) else .null
    let histEntry : W9FEnVal := .pair (.ext (.uuid 2)) (.ext (.deserResult (.successful 20)))
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsState21
          [("$isLoading$delegate", .ext (.mutableState 0)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("$pinnedClipboardCellStates", .ext (.listRef 1)),
           ("$setSelectionToCellState", .ext (.setSelectionFn 3)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn 4)),
           ("useSharedElementForCellStatePreviews", .i32 1)]] }
    let hp0 : W9FEnHeap :=
      { stateCells := [(0, .boxedBool false), (1, curVal), (2, .ext (.uuid 1))],
        lists := [(0, [histEntry]), (1, [])], nextListId := 2 }
    let st0 := w9fEnInit [(0, .heapRef 0)] hp0 jh0
    let expectedElems : List W9FEnVal :=
      if hasCurrent then [.heapRef 1, .heapRef 2] else [.heapRef 1]
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks3 240
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_getClipboardPreviewStates_prog st0 =
          some (.ext (.listRef 4), endSt) ∧
      w9fEnReadList endSt.heap.lists 4 = some expectedElems ∧
      (if hasCurrent then
         endSt.jvmHeap.readField? (.heapRef 1) "id" = some (.ext (.uuid 1)) ∧
         endSt.jvmHeap.readField? (.heapRef 2) "id" = some (.ext (.uuid 2))
       else
         endSt.jvmHeap.readField? (.heapRef 1) "id" = some (.ext (.uuid 2))) := by
  cases hasCurrent <;> jvm_prove

/-- `$2$1.getPinnedClipboardPreviewStates`:
    maps every `(id, Successful)` pair in `pinnedClipboardCellStates` to a fresh
    `PinnedClipboardPreviewState` (`$pinned$1$1`) preserving `id` and `deserializationResult`. -/
theorem enabledState_state21_getPinnedClipboardPreviewStates_equiv :
    let p1 : W9FEnVal := .pair (.ext (.uuid 5)) (.ext (.deserResult (.successful 50)))
    let p2 : W9FEnVal := .pair (.ext (.uuid 6)) (.ext (.deserResult (.successful 60)))
    let jh0 : Jvm.JvmHeap W9FEnExt :=
      { objects := #[.instance w9fEnClsState21
          [("$isLoading$delegate", .ext (.mutableState 0)),
           ("$previousClipboardCellStates", .ext (.listRef 0)),
           ("$currentDeserializationResult$delegate", .ext (.mutableState 1)),
           ("$currentClipboardCellStateId$delegate", .ext (.mutableState 2)),
           ("$pinnedClipboardCellStates", .ext (.listRef 1)),
           ("$setSelectionToCellState", .ext (.setSelectionFn 3)),
           ("$onViewDeserializationInfo", .ext (.onViewInfoFn 4)),
           ("useSharedElementForCellStatePreviews", .i32 1)]] }
    let hp0 : W9FEnHeap := { lists := [(0, []), (1, [p1, p2])], nextListId := 2 }
    let st0 := w9fEnInit [(0, .heapRef 0)] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 200
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_2_1_getPinnedClipboardPreviewStates_prog st0 =
          some (.ext (.listRef 2), endSt) ∧
      w9fEnReadList endSt.heap.lists 2 = some [.heapRef 1, .heapRef 2] ∧
      endSt.jvmHeap.readField? (.heapRef 1) "id" = some (.ext (.uuid 5)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "id" = some (.ext (.uuid 6)) := by
  jvm_prove

/-! ============================================================================
    SECTION 7 — Top-Level `@Composable rememberClipboardWatchingEnabledState` (2 progs)
    ============================================================================ -/

/-- `rememberClipboardWatchingEnabledState` (7-arg main overload `_1_prog`):
    1. Remembers `isLoading = mutableStateOf(false)` (slot 0),
    2. Retains `currentClipboardCellStateId` (`lambda$3$0`, slot 1), `currentDeserializationResult`
       (`lambda$6$0`, slot 2), `previousClipboardCellStates` (`lambda$9$0`, list 0), and
       `pinnedClipboardCellStates` (`lambda$10$0`, list 1),
    3. Schedules `LaunchedEffect(clipboardReader, key, parser, $1$1)` with real lifted `$1$1.<init>`,
    4. Remembers and returns `$2$1` (`ClipboardWatchingEnabled`) initialized with `useShared`. -/
theorem rememberClipboardWatchingEnabledState_main_equiv
    (useShared : Bool) (readerId parserId setSelId onViewId : Nat) :
    let hp0 : W9FEnHeap := { nextUuid := 700, clipboardKeyId := 91 }
    let st0 := w9fEnInit
      [(0, .i32 (if useShared then 1 else 0)), (1, .ext (.clipboardReader readerId)),
       (2, .ext (.cellStateParser parserId)), (3, .ext (.setSelectionFn setSelId)),
       (4, .ext (.onViewInfoFn onViewId)), (5, .ext .composer), (6, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks2 700
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_1_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.heap.retainCalls = [0, 1, 2, 3] ∧
      endSt.heap.launchedEffects = [(readerId, 91, parserId, .heapRef 0)] ∧
      w9fEnReadCell endSt.heap.stateCells 0 = some (.boxedBool false) ∧
      w9fEnReadCell endSt.heap.stateCells 1 = some (.ext (.uuid 700)) ∧
      w9fEnReadCell endSt.heap.stateCells 2 = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 1) "useSharedElementForCellStatePreviews" =
        some (.i32 (if useShared then 1 else 0)) := by
  cases useShared <;> jvm_prove

/-- `rememberClipboardWatchingEnabledState` (preferences overload `_prog`):
    queries `NonInteractableCells_skikoKt.isSharedElementForCellsSupported(preferences, isThumbnail = true)`
    and delegates directly to the real lifted 7-arg overload `_1_prog`. -/
theorem rememberClipboardWatchingEnabledState_prefsWrapper_equiv
    (sharedSupported : Bool) (parserId readerId lpId setSelId onViewId : Nat) :
    let hp0 : W9FEnHeap :=
      { sharedElemSupported := sharedSupported, nextUuid := 800, clipboardKeyId := 92 }
    let st0 := w9fEnInit
      [(0, .ext (.cellStateParser parserId)), (1, .ext (.clipboardReader readerId)),
       (2, .ext (.loadedPrefs lpId)), (3, .ext (.setSelectionFn setSelId)),
       (4, .ext (.onViewInfoFn onViewId)), (5, .ext .composer), (6, .i32 0)] hp0
    ∃ endSt,
      Jvm.runJvmRes w9fEnHooks3 120
        InlineEditPaneCtxKt_rememberClipboardWatchingEnabledState_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.heap.sharedElemCalls = [(lpId, true)] ∧
      endSt.heap.retainCalls = [0, 1, 2, 3] ∧
      endSt.heap.launchedEffects = [(readerId, 92, parserId, .heapRef 0)] ∧
      endSt.jvmHeap.readField? (.heapRef 1) "useSharedElementForCellStatePreviews" =
        some (.i32 (if sharedSupported then 1 else 0)) := by
  cases sharedSupported <;> jvm_prove

end UiApp.KotlinJvmVerification
