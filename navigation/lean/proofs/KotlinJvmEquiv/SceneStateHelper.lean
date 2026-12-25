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
import Jvm.Tactics
import KotlinJvmBytecode

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Local JVM Semantics & Hooks for `SceneStateKt` (`rememberSceneState` and Lambdas) -/

/-- Domain extension values for `SceneStateKt.rememberSceneState` and its helper lambdas. -/
inductive SshExt where
  | unitObj
  | composer
  | composerCompanion
  | composerEmpty
  | stateObj (fnId : Nat)
  | fn0 (id : Nat)
  | onBackLambda (stateVal : Jvm.JvmVal SshExt)
  | sceneStrategy (id : Nat)
  | sharedEntryDecorator
  | sceneSetupDecorator
  | lifecycleDecorator
  | entryList (entries : List Nat)
  | scene (id : Nat) (prevEntries : List Nat)
  | overlayScene (id : Nat) (overlaidEntries : List Nat) (prevEntries : List Nat)
  | valList (items : List (Jvm.JvmVal SshExt))
  deriving Inhabited

abbrev SshVal := Jvm.JvmVal SshExt

/-- Heap and oracle state for `SceneStateKt` bytecode verification. -/
structure SshHeap where
  invokedFn0s : List Nat := []
  composerChanged : Bool := false
  rememberedVal : Option SshVal := none
  decorateEntries : List Nat → List Nat := fun xs => xs
  calcScene : Nat → List Nat → Option SshExt := fun _ _ => none

abbrev SshState := Jvm.JvmState SshExt SshHeap

def sshInitState (slots : List (Nat × SshVal))
    (hp : SshHeap := {}) (jh : Jvm.JvmHeap SshExt := {}) : SshState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def sshSceneStateCls : String :=
  "com/alexvanyo/composelife/navigation3/scene/SceneState"

private def sshLambda10BsmArg : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneStateKt.rememberSceneState$lambda$1$0:(Landroidx/compose/runtime/State;)Lkotlin/Unit;"

private def sshBeqExt : SshExt → SshExt → Bool
  | .unitObj, .unitObj => true
  | .composerEmpty, .composerEmpty => true
  | .scene id1 p1, .scene id2 p2 => id1 == id2 && p1 == p2
  | .overlayScene id1 o1 p1, .overlayScene id2 o2 p2 => id1 == id2 && o1 == o2 && p1 == p2
  | .entryList xs, .entryList ys => xs == ys
  | _, _ => false

private def sshBeqRefExt : SshExt → SshExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def sshIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  (subCls == "java/util/ArrayList" &&
   (supCls == "java/util/List" || supCls == "java/util/Collection" || supCls == "java/lang/Iterable")) ||
  (subCls == "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator" &&
   supCls == "androidx/navigation3/runtime/NavEntryDecorator") ||
  (subCls == "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator" &&
   supCls == "androidx/navigation3/runtime/NavEntryDecorator") ||
  Jvm.defaultIsSubtypeOf subCls supCls

private def sshCheckInstanceOf (cls : String) (v : SshVal) : Bool :=
  match cls, v with
  | "kotlin/Unit", .ext .unitObj => true
  | "androidx/compose/runtime/Composer", .ext .composer => true
  | "androidx/compose/runtime/Composer$Companion", .ext .composerCompanion => true
  | "androidx/compose/runtime/State", .ext (.stateObj _) => true
  | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => true
  | "kotlin/jvm/functions/Function0", .ext (.onBackLambda _) => true
  | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", .ext (.sceneStrategy _) => true
  | "androidx/navigation3/runtime/NavEntryDecorator", .ext .sharedEntryDecorator => true
  | "androidx/navigation3/runtime/NavEntryDecorator", .ext .sceneSetupDecorator => true
  | "androidx/navigation3/runtime/NavEntryDecorator", .ext .lifecycleDecorator => true
  | "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator",
      .ext .sharedEntryDecorator => true
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator",
      .ext .sceneSetupDecorator => true
  | "java/util/List", .ext (.entryList _) => true
  | "java/util/Collection", .ext (.entryList _) => true
  | "java/util/List", .ext (.valList _) => true
  | "java/util/Collection", .ext (.valList _) => true
  | "androidx/navigation3/scene/Scene", .ext (.scene _ _) => true
  | "androidx/navigation3/scene/Scene", .ext (.overlayScene _ _ _) => true
  | "androidx/navigation3/scene/OverlayScene", .ext (.overlayScene _ _ _) => true
  | "androidx/navigation3/scene/OverlayScene", .ext (.scene _ _) => false
  | "java/lang/Object", .ext _ => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def sshCheckCast (cls : String) (v : SshVal) : Option SshVal :=
  match cls, v with
  | "kotlin/Unit", .ext .unitObj => some v
  | "androidx/compose/runtime/Composer", .ext .composer => some v
  | "androidx/compose/runtime/State", .ext (.stateObj _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.onBackLambda _) => some v
  | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", .ext (.sceneStrategy _) => some v
  | "java/util/List", .ext (.entryList _) => some v
  | "java/util/Collection", .ext (.entryList _) => some v
  | "java/util/List", .ext (.valList _) => some v
  | "java/util/Collection", .ext (.valList _) => some v
  | "androidx/navigation3/scene/Scene", .ext (.scene _ _) => some v
  | "androidx/navigation3/scene/Scene", .ext (.overlayScene _ _ _) => some v
  | "androidx/navigation3/scene/OverlayScene", .ext (.overlayScene _ _ _) => some v
  | "java/lang/Object", .ext _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def sshReadList? (jh : Jvm.JvmHeap SshExt) : SshVal → Option (List SshVal)
  | .ext (.valList xs) => some xs
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "elems" with
    | some (.ext (.valList xs)) => some xs
    | _ => none
  | _ => none

private def sshRemoveFirst (target : SshVal) : List SshVal → List SshVal × Bool
  | [] => ([], false)
  | x :: xs =>
    if Jvm.JvmVal.beqVal sshBeqExt x target then (xs, true)
    else
      let (rest, removed) := sshRemoveFirst target xs
      (x :: rest, removed)

private def sshInsertAt : Nat → SshVal → List SshVal → List SshVal
  | 0, x, xs => x :: xs
  | _ + 1, x, [] => [x]
  | n + 1, x, y :: ys => y :: sshInsertAt n x ys

private def sshMkHooks
    (runInvokeStatic : SshState → String → String → String →
      Option (Option SshState ⊕ Option SshVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : SshState → String → String → String →
      Option (Option SshState ⊕ Option SshVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks SshExt SshHeap where
  beqExt := sshBeqExt
  beqRefExt := sshBeqRefExt
  extDisjointFromHeap := fun e => match e with | .composerEmpty => true | _ => false
  isSubtypeOf := sshIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  checkInstanceOf := sshCheckInstanceOf
  checkCast := sshCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, bsmArg, desc, st.stack with
    | "LambdaMetafactory", arg, "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function0;",
        stateVal :: rest =>
      if arg == sshLambda10BsmArg then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.onBackLambda stateVal) :: rest })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/util/ArrayList", "<init>", "(I)V", .i32 _ :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "elems" (.ext (.valList []))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
          .str msg :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;",
        .ext (.stateObj fnId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 fnId) :: rest })
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext (.fn0 fnId) :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := .ext .unitObj :: rest,
        heap := { st.heap with invokedFn0s := st.heap.invokedFn0s ++ [fnId] } })
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z",
        _arg :: .ext .composer :: rest =>
      let b : UInt32 := if st.heap.composerChanged then 1 else 0
      .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext .composer :: rest =>
      let rv := st.heap.rememberedVal.getD (.ext .composerEmpty)
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext .composer :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest,
        heap := { st.heap with rememberedVal := some v } })
    | "androidx/navigation3/scene/OverlayScene", "getOverlaidEntries", "()Ljava/util/List;",
        .ext (.overlayScene _ overlaid _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList overlaid) :: rest })
    | "androidx/navigation3/scene/Scene", "getPreviousEntries", "()Ljava/util/List;",
        .ext (.scene _ prev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList prev) :: rest })
    | "androidx/navigation3/scene/Scene", "getPreviousEntries", "()Ljava/util/List;",
        .ext (.overlayScene _ _ prev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList prev) :: rest })
    | "java/util/Collection", "isEmpty", "()Z", .ext (.entryList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.isEmpty then 1 else 0) :: rest })
    | "java/util/Collection", "size", "()I", listVal :: rest
    | "java/util/List", "size", "()I", listVal :: rest =>
      match sshReadList? st.jvmHeap listVal with
      | some xs => .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
      | none => .inr none
    | "java/util/List", "get", "(I)Ljava/lang/Object;", .i32 idx :: listVal :: rest =>
      match sshReadList? st.jvmHeap listVal with
      | some xs =>
        match xs[idx.toNat]? with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | none => .inr none
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
      match sshReadList? st.jvmHeap (.heapRef addr) with
      | some xs =>
        let jh1 := st.jvmHeap.writeField addr "elems" (.ext (.valList (xs ++ [elem])))
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh1 })
      | none => .inr none
    | "java/util/List", "add", "(ILjava/lang/Object;)V", elem :: .i32 idx :: .heapRef addr :: rest =>
      match sshReadList? st.jvmHeap (.heapRef addr) with
      | some xs =>
        let jh1 := st.jvmHeap.writeField addr "elems" (.ext (.valList (sshInsertAt idx.toNat elem xs)))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | none => .inr none
    | "java/util/List", "remove", "(Ljava/lang/Object;)Z", target :: .heapRef addr :: rest =>
      match sshReadList? st.jvmHeap (.heapRef addr) with
      | some xs =>
        let (xs', removed) := sshRemoveFirst target xs
        let jh1 := st.jvmHeap.writeField addr "elems" (.ext (.valList xs'))
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if removed then 1 else 0) :: rest, jvmHeap := jh1 })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match runInvokeStatic st cls method desc with
      | some r => r
      | none =>
        match cls, method, desc, st.stack with
        | "androidx/compose/runtime/SnapshotStateKt", "rememberUpdatedState",
            "(Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;",
            .i32 _ :: .ext .composer :: .ext (.fn0 fnId) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateObj fnId) :: rest })
        | "com/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecoratorKt",
            "rememberSharedEntryInSceneNavEntryDecorator",
            "(Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation3/scene/SharedEntryInSceneNavEntryDecorator;",
            .i32 _ :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .sharedEntryDecorator :: rest })
        | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt",
            "rememberSceneSetupNavEntryDecorator",
            "(Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator;",
            .i32 _ :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .sceneSetupDecorator :: rest })
        | "com/alexvanyo/composelife/navigation3/scene/BackStackAwareLifecycleNavEntryDecoratorKt",
            "rememberBackStackAwareLifecycleNavEntryDecorator",
            "(Ljava/util/List;Landroidx/compose/runtime/Composer;I)Landroidx/navigation3/runtime/NavEntryDecorator;",
            .i32 _ :: .ext .composer :: .ext (.entryList _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .lifecycleDecorator :: rest })
        | "androidx/navigation3/runtime/DecoratedNavEntriesKt", "rememberDecoratedNavEntries",
            "(Ljava/util/List;Ljava/util/List;Landroidx/compose/runtime/Composer;II)Ljava/util/List;",
            .i32 _ :: .i32 _ :: .ext .composer :: .heapRef _ :: .ext (.entryList entries) :: rest =>
          let dec := st.heap.decorateEntries entries
          .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList dec) :: rest })
        | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneKt",
            "calculateSceneWithSinglePaneFallback",
            "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;",
            .ext (.entryList entries) :: .heapRef _scopeAddr :: .ext (.sceneStrategy stratId) :: rest =>
          match st.heap.calcScene stratId entries with
          | some sc => .inl (some { st with pc := st.pc + 1, stack := .ext sc :: rest })
          | none => .inr none
        | "kotlin/collections/CollectionsKt", "mutableListOf", "([Ljava/lang/Object;)Ljava/util/List;",
            .heapRef arrAddr :: rest =>
          match st.jvmHeap.get? arrAddr with
          | some (.objArray _ elems) =>
            let (listAddr, h') := st.jvmHeap.alloc (.instance "java/util/ArrayList" [("elems", .ext (.valList elems.toList))])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
          | _ => .inr none
        | "kotlin/collections/CollectionsKt", "last", "(Ljava/util/List;)Ljava/lang/Object;",
            listVal :: rest =>
          match sshReadList? st.jvmHeap listVal with
          | some xs =>
            match xs.getLast? with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | none => .inr none
        | "kotlin/collections/CollectionsKt", "first", "(Ljava/util/List;)Ljava/lang/Object;",
            listVal :: rest =>
          match sshReadList? st.jvmHeap listVal with
          | some (v :: _) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | _ => .inr none
        | "kotlin/collections/CollectionsKt", "firstOrNull", "(Ljava/util/List;)Ljava/lang/Object;",
            listVal :: rest =>
          match sshReadList? st.jvmHeap listVal with
          | some xs =>
            let v := xs.head?.getD .null
            .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "kotlin/collections/CollectionsKt", "dropLast", "(Ljava/util/List;I)Ljava/util/List;",
            .i32 n :: listVal :: rest =>
          match sshReadList? st.jvmHeap listVal with
          | some xs =>
            let out := xs.take (xs.length - n.toNat)
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valList out) :: rest })
          | none => .inr none
        | _, _, _, _ => .inr none

/-- Base hooks for leaf `SceneStateKt` methods. -/
def sshBaseHooks : Jvm.JvmHooks SshExt SshHeap := sshMkHooks

/-- Compositional hooks executing lifted `SceneStateKt.rememberSceneState$lambda$0`,
    `SceneStrategyScope.<init>`, and `SceneState.<init>`. -/
def sshHooks : Jvm.JvmHooks SshExt SshHeap :=
  sshMkHooks
    (runInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/navigation3/scene/SceneStateKt",
          "rememberSceneState$lambda$0", "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function0;",
          stateVal :: rest =>
        let subSt := sshInitState [(0, stateVal)] st.heap st.jvmHeap
        match Jvm.runJvmResFast sshBaseHooks 25 SceneStateKt_rememberSceneState_lambda_0_prog 0
            SceneStateKt_rememberSceneState_lambda_0_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)
    (runInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope",
          "<init>", "(Lkotlin/jvm/functions/Function0;)V", onBack :: recv :: rest =>
        let subSt := sshInitState [(0, recv), (1, onBack)] st.heap st.jvmHeap
        match Jvm.runJvmResFast sshBaseHooks 20 SceneStrategyScope_init_prog 0
            SceneStrategyScope_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/navigation3/scene/SceneState",
          "<init>", "(Ljava/util/List;Ljava/util/List;Landroidx/navigation3/scene/Scene;Ljava/util/List;)V",
          prev :: cur :: overlays :: entries :: recv :: rest =>
        let subSt := sshInitState [(0, recv), (1, entries), (2, overlays), (3, cur), (4, prev)] st.heap st.jvmHeap
        match Jvm.runJvmResFast sshBaseHooks 40 SceneState_init_prog 0
            SceneState_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-! ### 1. `SceneStateKt.rememberSceneState$lambda$0` -/

theorem sceneStateKt_rememberSceneState_lambda_0_equiv (fnId : Nat) (hp : SshHeap) :
    ∃ endSt,
      Jvm.runJvmRes sshBaseHooks 20 SceneStateKt_rememberSceneState_lambda_0_prog
        (sshInitState [(0, .ext (.stateObj fnId))] hp) =
        some (.ext (.fn0 fnId), endSt) ∧
      endSt.heap = hp := by
  jvm_prove

/-! ### 2. `SceneStateKt.rememberSceneState$lambda$1$0` -/

theorem sceneStateKt_rememberSceneState_lambda_1_0_equiv (fnId : Nat) (hp : SshHeap) :
    ∃ endSt,
      Jvm.runJvmRes sshHooks 20 SceneStateKt_rememberSceneState_lambda_1_0_prog
        (sshInitState [(0, .ext (.stateObj fnId))] hp) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.invokedFn0s = hp.invokedFn0s ++ [fnId] := by
  jvm_prove

/-! ### 3. `SceneStateKt.rememberSceneState` -/

/-- Cache-hit path: when `sceneStrategy` and `decoratedEntries` are unchanged and `rememberedValue`
    holds a `SceneState`, `rememberSceneState` returns the cached `SceneState` without recalculating. -/
theorem sceneStateKt_rememberSceneState_cacheHit_equiv
    (entries : List Nat) (stratId fnId : Nat) :
    let jh0 : Jvm.JvmHeap SshExt := { objects := #[.instance sshSceneStateCls []] }
    let hp0 : SshHeap := { composerChanged := false, rememberedVal := some (.heapRef 0) }
    ∃ endSt,
      Jvm.runJvmRes sshHooks 200 SceneStateKt_rememberSceneState_prog
        (sshInitState
          [(0, .ext (.entryList entries)), (1, .ext (.sceneStrategy stratId)),
           (2, .ext (.fn0 fnId)), (3, .ext .composer), (4, .i32 0)]
          hp0 jh0) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.rememberedVal = some (.heapRef 0) := by
  jvm_prove

/-- Cache-miss path with a single non-overlay scene (no previous entries):
    produces `SceneState(entries = decorated, overlayScenes = [], currentScene = sc, previousScenes = [])`. -/
theorem sceneStateKt_rememberSceneState_singleScene_equiv
    (stratId fnId : Nat) :
    let sc : SshExt := .scene 10 []
    let hp0 : SshHeap :=
      { composerChanged := true
        rememberedVal := none
        calcScene := fun _ _ => some sc }
    ∃ endSt,
      Jvm.runJvmRes sshHooks 450 SceneStateKt_rememberSceneState_prog
        (sshInitState
          [(0, .ext (.entryList [1])), (1, .ext (.sceneStrategy stratId)),
           (2, .ext (.fn0 fnId)), (3, .ext .composer), (4, .i32 0)]
          hp0) =
        some (.heapRef 8, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "entries" = some (.ext (.entryList [1])) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "currentScene" = some (.ext sc) ∧
      (endSt.jvmHeap.readField? (.heapRef 8) "overlayScenes" >>= sshReadList? endSt.jvmHeap) = some [] ∧
      (endSt.jvmHeap.readField? (.heapRef 8) "previousScenes" >>= sshReadList? endSt.jvmHeap) = some [] ∧
      endSt.heap.rememberedVal = some (.heapRef 8) := by
  jvm_prove

/-- Cache-miss path with an `OverlayScene` atop a base `Scene` that itself has a previous `Scene`:
    exercises both the overlay loop, `dropLast`/`fastMap`, and the `previousScenes` loop + `remove(currentScene)`. -/
theorem sceneStateKt_rememberSceneState_overlayAndPrevious_equiv
    (stratId fnId : Nat) :
    let scPrev : SshExt := .scene 1 []
    let scBase : SshExt := .scene 2 [1]
    let scOverlay : SshExt := .overlayScene 3 [1, 2] [1, 2]
    let hp0 : SshHeap :=
      { composerChanged := true
        rememberedVal := none
        calcScene := fun _ es =>
          match es with
          | [1, 2, 3] => some scOverlay
          | [1, 2] => some scBase
          | [1] => some scPrev
          | _ => none }
    ∃ endSt,
      Jvm.runJvmRes sshHooks 700 SceneStateKt_rememberSceneState_prog
        (sshInitState
          [(0, .ext (.entryList [1, 2, 3])), (1, .ext (.sceneStrategy stratId)),
           (2, .ext (.fn0 fnId)), (3, .ext .composer), (4, .i32 0)]
          hp0) =
        some (.heapRef 8, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "entries" = some (.ext (.entryList [1, 2, 3])) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "currentScene" = some (.ext scBase) ∧
      (endSt.jvmHeap.readField? (.heapRef 8) "overlayScenes" >>= sshReadList? endSt.jvmHeap) =
        some [.ext scOverlay] ∧
      (endSt.jvmHeap.readField? (.heapRef 8) "previousScenes" >>= sshReadList? endSt.jvmHeap) =
        some [.ext scPrev, .ext scOverlay] ∧
      endSt.heap.rememberedVal = some (.heapRef 8) := by
  jvm_prove

end Navigation.KotlinJvmVerification
