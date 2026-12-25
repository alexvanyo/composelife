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
import models.SceneStrategyModel

namespace Navigation.SceneJvmSemantics

export Jvm (JvmInstr setLocal)

open Navigation.SceneModel

/-- Domain extension values for Navigation3 scene classes in `:navigation`. -/
inductive SceneExt where
  | strategy (id : Nat)
  | chainedStrategy (id1 id2 : Nat)
  | scope (id : Nat)
  | onBackFn (id : Nat)
  | navEntry (id : Nat) (contentKey : Nat)
  | entryList (xs : List (Nat × Nat))
  | scene (id : Nat)
  | sceneList (xs : List Nat)
  | keyVal (k : Nat)
  | metadataMap
  | unitObj
  | clsTag (name : String)
  | composableLambda (tag : String) (recvAddr : Nat)
  | composer (id : Nat)
  deriving DecidableEq, Repr, Inhabited

structure SceneHeap where
  evalStrategy : Nat → Nat → List (Nat × Nat) → Option Nat := fun _ _ _ => none
  extEq : SceneExt → SceneExt → Option Bool := fun _ _ => none
  hashOf : SceneExt → UInt32 := fun _ => 0
  toStringOf : SceneExt → String := fun _ => ""
  shouldExecute : Bool := true
  contentRendered : Option Nat := none
  skippedToGroupEnd : Bool := false

abbrev ScVal := Jvm.JvmVal SceneExt
abbrev ScState := Jvm.JvmState SceneExt SceneHeap

def initSceneJvmState (slots : List (Nat × ScVal))
    (hp : SceneHeap := {}) (jh : Jvm.JvmHeap SceneExt := {}) : ScState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def getField? (jh : Jvm.JvmHeap SceneExt) (addr : Nat) (field : String) : Option ScVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def sceneIsSubtypeOf (a b : String) : Bool :=
  match a, b with
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene", "androidx/navigation3/scene/Scene" => true
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene",
      "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" => true
  | "com/alexvanyo/composelife/navigation3/scene/SceneState",
      "com/alexvanyo/composelife/navigation3/scene/SceneState" => true
  | "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope",
      "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope" => true
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy",
      "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy" => true
  | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy",
      "com/alexvanyo/composelife/navigation3/scene/SceneStrategy" => true
  | _, _ => Jvm.defaultIsSubtypeOf a b

def sceneBeqExt : SceneExt → SceneExt → Bool
  | .unitObj, .unitObj => true
  | .clsTag a, .clsTag b => a == b
  | _, _ => false

def sceneBaseHooks : Jvm.JvmHooks SceneExt SceneHeap where
  beqExt := sceneBeqExt
  beqRefExt a b :=
    match a, b with
    | .clsTag c1, .clsTag c2 => some (c1 == c2)
    | .unitObj, .unitObj => some true
    | _, _ => none
  isSubtypeOf := sceneIsSubtypeOf
  formatConcatArgExt _jh hp v :=
    match v with
    | .ext e => some (hp.toStringOf e)
    | _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/navigation3/runtime/NavEntry", .ext (.navEntry _ _) => true
    | "androidx/navigation3/scene/Scene", .ext (.scene _) => true
    | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", .ext (.strategy _) => true
    | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", .ext (.chainedStrategy _ _) => true
    | "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope", .ext (.scope _) => true
    | "kotlin/jvm/functions/Function0", .ext (.onBackFn _) => true
    | "kotlin/jvm/functions/Function2", .ext (.composableLambda _ _) => true
    | "java/util/List", .ext (.entryList _) => true
    | "java/util/List", .ext (.sceneList _) => true
    | "java/util/Map", .ext .metadataMap => true
    | "kotlin/Unit", .ext .unitObj => true
    | "java/lang/Class", .ext (.clsTag _) => true
    | "androidx/compose/runtime/Composer", .ext (.composer _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "androidx/navigation3/runtime/NavEntry", .ext (.navEntry _ _) => some v
    | "androidx/navigation3/scene/Scene", .ext (.scene _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.composableLambda _ _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "androidx/navigation3/scene/Scene", "getMetadata", "()Ljava/util/Map;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance cname _) =>
        if sceneIsSubtypeOf cname "androidx/navigation3/scene/Scene" then
          .inl (some { st with pc := st.pc + 1, stack := .ext .metadataMap :: rest })
        else .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        .ext b :: .ext a :: rest =>
      match st.heap.extEq a b with
      | some eq => .inl (some { st with pc := st.pc + 1, stack := .bool eq :: rest })
      | none => .inr none
    | "kotlin/collections/CollectionsKt", "listOf", "(Ljava/lang/Object;)Ljava/util/List;",
        .ext (.navEntry eid ck) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList [(eid, ck)]) :: rest })
    | "kotlin/collections/CollectionsKt", "last", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.entryList xs) :: rest =>
      match xs.getLast? with
      | some (eid, ck) => .inl (some { st with pc := st.pc + 1, stack := .ext (.navEntry eid ck) :: rest })
      | none => .inr none
    | "kotlin/collections/CollectionsKt", "dropLast", "(Ljava/util/List;I)Ljava/util/List;",
        n :: .ext (.entryList xs) :: rest =>
      match n.asI32? with
      | some 1 => .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList xs.dropLast) :: rest })
      | _ => .inr none
    | "androidx/compose/runtime/internal/ComposableLambdaKt", "composableLambdaInstance",
        "(IZLjava/lang/Object;)Landroidx/compose/runtime/internal/ComposableLambda;",
        .ext (.composableLambda tag recvAddr) :: vTracked :: vKey :: rest =>
      match vKey.asI32?, vTracked.asI32? with
      | some _, some _ =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLambda tag recvAddr) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V",
        .str _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        .str _ :: vDirty2 :: vDirty1 :: vKey :: rest =>
      match vKey.asI32?, vDirty1.asI32?, vDirty2.asI32? with
      | some _, some _, some _ =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "getClass", "()Ljava/lang/Class;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance cname _) => .inl (some { st with pc := st.pc + 1, stack := .ext (.clsTag cname) :: rest })
      | _ => .inr none
    | "java/lang/Object", "hashCode", "()I", .ext e :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.hashOf e) :: rest })
    | "androidx/navigation3/runtime/NavEntry", "hashCode", "()I",
        .ext (.navEntry eid ck) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.hashOf (.navEntry eid ck)) :: rest })
    | "androidx/navigation3/runtime/NavEntry", "getContentKey", "()Ljava/lang/Object;",
        .ext (.navEntry _ ck) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.keyVal ck) :: rest })
    | "androidx/navigation3/runtime/NavEntry", "Content", "(Landroidx/compose/runtime/Composer;I)V",
        vChanged :: .ext (.composer _) :: .ext (.navEntry eid _) :: rest =>
      match vChanged.asI32? with
      | some _ =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with contentRendered := some eid } })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", "calculateScene",
        "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;",
        .ext (.entryList xs) :: .ext (.scope scopeId) :: .ext (.strategy sid) :: rest =>
      let res : ScVal := match st.heap.evalStrategy sid scopeId xs with
        | some scId => .ext (.scene scId)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "androidx/compose/runtime/Composer", "shouldExecute", "(ZI)Z",
        vFlags :: vParam :: .ext (.composer _) :: rest =>
      match vParam.asI32?, vFlags.asI32? with
      | some _, some _ =>
        .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.shouldExecute :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer", "skipToGroupEnd", "()V", .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skippedToGroupEnd := true } })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm bsmArg desc :=
    match bsm, bsmArg, desc, st.stack with
    | "LambdaMetafactory",
        "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneStrategy.then$lambda$0:(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;",
        "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;)Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;",
        .ext (.strategy s2) :: .ext (.strategy s1) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.chainedStrategy s1 s2) :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope._init_$lambda$0:()Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function0;",
        rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.onBackFn 0) :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SinglePaneScene.content$lambda$0:(Lcom/alexvanyo/composelife/navigation3/scene/SinglePaneScene;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;",
        "(Lcom/alexvanyo/composelife/navigation3/scene/SinglePaneScene;)Lkotlin/jvm/functions/Function2;",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene" _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLambda bsmArg addr) :: rest })
      | _ => .inr none
    | _, _, _, _ => .inr none

def mkSceneHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks SceneExt SceneHeap :=
  { sceneBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/navigation3/scene/SceneStrategy", "then",
          "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;)Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategy;",
          s2 :: s1 :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sceneBaseHooks subFuel prog (initSceneJvmState [(0, s1), (1, s2)] st.heap st.jvmHeap) with
          | some (rv, endSt) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/navigation3/scene/SceneStrategyScope", "<init>",
          "(Lkotlin/jvm/functions/Function0;)V", fn :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sceneBaseHooks subFuel prog (initSceneJvmState [(0, recv), (1, fn)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene", "<init>",
          "(Ljava/lang/Object;Landroidx/navigation3/runtime/NavEntry;Ljava/util/List;)V",
          prev :: entry :: key :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sceneBaseHooks subFuel prog
            (initSceneJvmState [(0, recv), (1, key), (2, entry), (3, prev)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy", "<init>", "()V", recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sceneBaseHooks subFuel prog (initSceneJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => sceneBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene", "getKey", "()Ljava/lang/Object;", recv :: rest
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene", "getPreviousEntries", "()Ljava/util/List;", recv :: rest
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene", "getEntries", "()Ljava/util/List;", recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sceneBaseHooks subFuel prog (initSceneJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (rv, endSt) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene", "copy",
          "(Ljava/lang/Object;Landroidx/navigation3/runtime/NavEntry;Ljava/util/List;)Lcom/alexvanyo/composelife/navigation3/scene/SinglePaneScene;",
          prev :: entry :: key :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sceneBaseHooks subFuel prog
            (initSceneJvmState [(0, recv), (1, key), (2, entry), (3, prev)] st.heap st.jvmHeap) with
          | some (rv, endSt) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy", "calculateScene",
          "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;",
          entries :: scope :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes sceneBaseHooks subFuel prog
            (initSceneJvmState [(0, recv), (1, scope), (2, entries)] st.heap st.jvmHeap) with
          | some (rv, endSt) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => sceneBaseHooks.stepInvokeVirtual st cls method desc }

def mkSceneHooks2 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks SceneExt SceneHeap :=
  let h1 := mkSceneHooks resolveProg subFuel
  { h1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneScene", "copy",
          "(Ljava/lang/Object;Landroidx/navigation3/runtime/NavEntry;Ljava/util/List;)Lcom/alexvanyo/composelife/navigation3/scene/SinglePaneScene;",
          prev :: entry :: key :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog
            (initSceneJvmState [(0, recv), (1, key), (2, entry), (3, prev)] st.heap st.jvmHeap) with
          | some (rv, endSt) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/navigation3/scene/SinglePaneSceneStrategy", "calculateScene",
          "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;",
          entries :: scope :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog
            (initSceneJvmState [(0, recv), (1, scope), (2, entries)] st.heap st.jvmHeap) with
          | some (rv, endSt) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeVirtual st cls method desc }

end Navigation.SceneJvmSemantics
