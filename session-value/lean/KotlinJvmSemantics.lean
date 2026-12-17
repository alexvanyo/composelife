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
import SessionValue.Basic
import SessionValue.StateMachine

namespace SessionValue.KotlinJvmSemantics

export Jvm (JvmInstr setLocal)

/-- Captured values for `LambdaMetafactory` lambdas in `:session-value`. -/
inductive LambdaCapture where
  | none
  | fn2 (id : Nat)
  | listRef (id : Nat)
  | listLambda (tag : String) (listId : Nat)
  | svAndFn2 (sv : SessionValue Nat) (fnId : Nat)
  | svAndListLambda (sv : SessionValue Nat) (tag : String) (listId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Reference to a `SessionValueHolder` captured by `rememberAsyncSessionValueHolder$1$1`. -/
inductive HolderRefVal where
  | extRef (id : Nat)
  | heapAddr (addr : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for handwritten Kotlin bytecode in `:session-value`. -/
inductive HolderExt where
  | uuid (u : Uuid)
  | obj (v : Nat)
  | sv (v : SessionValue Nat)
  | info (i : LocalSessionInfo)
  | st (s : State Nat)
  | surrogate (upBefore : Uuid) (upVal : SessionValue Nat) (locId : Uuid) (locVal : Option (SessionValue Nat))
  | fn1 (id : Nat)
  | fn2 (id : Nat)
  | fn3 (id : Nat)
  | holderRef (id : Nat)
  | kSerializer (id : Nat)
  | serialDescriptor (name : String)
  | decoder (upBefore : Uuid) (upVal : SessionValue Nat) (locId : Uuid) (locVal : Option (SessionValue Nat))
  | encoder
  | saver (serId : Nat)
  | composer (id : Nat)
  | composerEmpty
  | companion (cls : String)
  | unitObj
  | mutableStateRef (addr : Nat)
  | mutableListRef (id : Nat)
  | lambda (target : String) (cap : LambdaCapture := .none) (arity : Nat := 0)
  | coroutineSuspended
  | resultFailure (msg : String)
  | coroutineScope
  | flow (listId : Nat)
  deriving Inhabited

/-- Advance a simulated random UUID so consecutive `Uuid.random()` calls yield distinct values. -/
def advanceUuid (u : Uuid) : Uuid :=
  ⟨u.mostSignificantBits, u.leastSignificantBits + 1⟩

/-- Mutable heap state for `:session-value` Kotlin bytecode proofs. -/
structure HolderHeap where
  nextRandomUuid : Uuid := ⟨0, 0⟩
  fn1Eval : Nat → Nat → Nat := fun _ x => x
  lastUpstreamUpdate : Option (Nat × SessionValue Nat × SessionValue Nat) := none
  lastHolderSetValue : Option (Nat × Nat × Uuid) := none
  holderSv : Nat → SessionValue Nat := fun _ => ⟨⟨0, 0⟩, ⟨0, 0⟩, 0⟩
  holderInfo : Nat → LocalSessionInfo := fun _ => .inactive ⟨0, 0⟩ ⟨0, 0⟩
  updateQueues : Nat → List (SessionValue Nat × SessionValue Nat) := fun _ => []
  nextListId : Nat := 0
  rememberedList : Option Nat := none
  rememberedHolder : Option (Jvm.JvmVal HolderExt) := none
  composerChanged : Bool := true
  composerRemembered : List (Jvm.JvmVal HolderExt) := []
  composerUpdated : Option (Jvm.JvmVal HolderExt) := none
  launchedEffectKey : Option Uuid := none
  launchedEffectBlock? : Option (Nat × HolderRefVal × Nat) := none
  lastSerializedSurrogate : Option (Uuid × SessionValue Nat × Uuid × Option (SessionValue Nat)) := none
  suspendSetUpstream : Bool := true
  suspendFlowFirst : Bool := true
  lastAsyncUpstreamUpdate : Option (Nat × SessionValue Nat × SessionValue Nat) := none
  flowFirstCalled : Bool := false

abbrev HVal := Jvm.JvmVal HolderExt
abbrev HState := Jvm.JvmState HolderExt HolderHeap

def setUpdateQueue (hp : HolderHeap) (id : Nat) (q : List (SessionValue Nat × SessionValue Nat)) : HolderHeap :=
  { hp with updateQueues := fun k => if k == id then q else hp.updateQueues k }

def getField? (jh : Jvm.JvmHeap HolderExt) (addr : Nat) (field : String) : Option HVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def putField (jh : Jvm.JvmHeap HolderExt) (addr : Nat) (field : String) (v : HVal) : Jvm.JvmHeap HolderExt :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    let fields' := (field, v) :: fields.filter (fun p => p.1 != field)
    { jh with objects := Array.mk (jh.objects.toList.set addr (.instance cls fields')) }
  | _ => jh

def initHolderJvmState (slots : List (Nat × HVal))
    (hp : HolderHeap := {}) (jh : Jvm.JvmHeap HolderExt := {}) : HState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def optSvToVal : Option (SessionValue Nat) → HVal
  | none => .null
  | some s => .ext (.sv s)

/-- Fail-closed decoder for nullable `SessionValue?`: accepts ONLY `.null` or `.ext (.sv _)`. -/
def checkOptSv : HVal → Option (Option (SessionValue Nat))
  | .null => some none
  | .ext (.sv s) => some (some s)
  | _ => none

/-- Structural equality for modeled data-class / value extensions without generic `T` payloads;
returns `false` for opaque `.obj` and `T`-containing records (`.sv`, `.st`, `.surrogate`) so
`JvmVal.equalsModeled` fails closed on arbitrary `T.equals`. -/
def beqHolderExt : HolderExt → HolderExt → Bool
  | .uuid a, .uuid b => decide (a = b)
  | .info a, .info b => decide (a = b)
  | .unitObj, .unitObj => true
  | _, _ => false

def holderIsSubtypeOf (a b : String) : Bool :=
  a == b ||
  (a == "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder" &&
   b == "com/alexvanyo/composelife/sessionvalue/SessionValueHolder") ||
  (a == "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl" &&
   b == "com/alexvanyo/composelife/sessionvalue/SessionValueHolder") ||
  (a == "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1" &&
   b == "kotlinx/serialization/KSerializer") ||
  (a == "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1" &&
   (b == "kotlin/coroutines/jvm/internal/SuspendLambda" ||
    b == "kotlin/coroutines/Continuation" ||
    b == "kotlin/jvm/functions/Function2")) ||
  (a == "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2" &&
   (b == "kotlin/coroutines/jvm/internal/SuspendLambda" ||
    b == "kotlin/coroutines/Continuation" ||
    b == "kotlin/jvm/functions/Function2")) ||
  Jvm.defaultIsSubtypeOf a b

/-- Non-recursive base hooks for `:session-value` Kotlin bytecode. -/
def holderBaseHooks : Jvm.JvmHooks HolderExt HolderHeap where
  beqExt := beqHolderExt
  isSubtypeOf := holderIsSubtypeOf
  extDisjointFromHeap := fun
    | .composerEmpty => true
    | .coroutineSuspended => true
    | _ => false
  beqRefExt a b :=
    match a, b with
    | .composerEmpty, .composerEmpty => some true
    | .composerEmpty, .lambda _ _ _ | .lambda _ _ _, .composerEmpty => some false
    | .coroutineSuspended, .coroutineSuspended => some true
    | .coroutineSuspended, .unitObj | .unitObj, .coroutineSuspended => some false
    | .coroutineSuspended, .flow _ | .flow _, .coroutineSuspended => some false
    | _, _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/runtime/State", .ext (.mutableStateRef _) => true
    | "androidx/compose/runtime/MutableState", .ext (.mutableStateRef _) => true
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", .ext (.st _) => true
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sv _) => true
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", .ext (.holderRef _) => true
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo", .ext (.info _) => true
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", .ext (.info (.active ..)) => true
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", .ext (.info (.inactive ..)) => true
    | "kotlin/uuid/Uuid", .ext (.uuid _) => true
    | "kotlin/Unit", .ext .unitObj => true
    | "kotlin/jvm/functions/Function0", .ext (.lambda _ _ 0) => true
    | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => true
    | "kotlin/jvm/functions/Function1", .ext (.lambda _ _ 1) => true
    | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => true
    | "kotlin/jvm/functions/Function2", .ext (.lambda _ _ 2) => true
    | "kotlin/jvm/functions/Function3", .ext (.fn3 _) => true
    | "java/util/Collection", .ext (.mutableListRef _) => true
    | "java/util/List", .ext (.mutableListRef _) => true
    | "java/lang/Iterable", .ext (.mutableListRef _) => true
    | "androidx/compose/runtime/snapshots/SnapshotStateList", .ext (.mutableListRef _) => true
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => true
    | "kotlinx/coroutines/CoroutineScope", .ext .coroutineScope => true
    | "kotlinx/coroutines/flow/Flow", .ext (.flow _) => true
    | "androidx/compose/runtime/Composer", .ext (.composer _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/runtime/State", .ext (.mutableStateRef _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", .ext (.st _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sv _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", .ext (.holderRef _) => some v
    | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
    | "kotlin/jvm/functions/Function1", .ext (.lambda _ _ 1) => some v
    | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.lambda _ _ 2) => some v
    | "kotlin/jvm/functions/Function0", .ext (.lambda _ _ 0) => some v
    | "kotlin/Pair", .pair _ _ => some v
    | "java/util/Collection", .ext (.mutableListRef _) => some v
    | "java/util/List", .ext (.mutableListRef _) => some v
    | "androidx/compose/runtime/snapshots/SnapshotStateList", .ext (.mutableListRef _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => some v
    | "kotlinx/coroutines/CoroutineScope", .ext .coroutineScope => some v
    | "java/lang/Number", .boxedInt _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/uuid/Uuid", "Companion" => some (.ext (.companion "kotlin/uuid/Uuid"))
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "Companion" =>
      some (.ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValue"))
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate", "Companion" =>
      some (.ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate"))
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$1", "INSTANCE" =>
      some (.ext (.lambda "SessionValueHolderImpl$Companion$serializer$1" .none 1))
    | "androidx/compose/runtime/Composer", "Companion" =>
      some (.ext (.companion "androidx/compose/runtime/Composer"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    let isHeapInst (addr : Nat) (expected : String) : Bool :=
      match st.jvmHeap.get? addr with
      | some (.instance c _) => c == expected
      | _ => false
    let isHeapSubtype (addr : Nat) (expected : String) : Bool :=
      match st.jvmHeap.get? addr with
      | some (.instance c _) => holderIsSubtypeOf c expected
      | _ => false
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      if isHeapSubtype addr "java/lang/Object" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion" then
        let v : HVal := .ext (.companion "SessionValueHolderImpl$Companion")
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      else .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "<init>",
        "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        locVal :: .ext (.uuid locId) :: .ext (.sv upVal) :: .ext (.uuid upBefore) :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/sessionvalue/SessionValueState" then
        match checkOptSv locVal with
        | some optLv =>
          let v : HVal := .ext (.st ⟨upBefore, upVal, locId, optLv⟩)
          let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
          .inl (some { st with pc := st.pc + 1, stack := stack' })
        | none => .inr none
      else .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate", "<init>",
        "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        locVal :: .ext (.uuid locId) :: .ext (.sv upVal) :: .ext (.uuid upBefore) :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate" then
        match checkOptSv locVal with
        | some optLv =>
          let v : HVal := .ext (.surrogate upBefore upVal locId optLv)
          let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
          .inl (some { st with pc := st.pc + 1, stack := stack' })
        | none => .inr none
      else .inr none
    | "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer", "<init>",
        "(Lkotlinx/serialization/KSerializer;)V", .ext (.kSerializer sid) :: .heapRef addr :: rest =>
      if isHeapInst addr "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" then
        let v : HVal := .ext (.kSerializer (sid + 100))
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      else .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>",
        "(ILkotlin/coroutines/Continuation;)V", _ :: .i32 _ :: .heapRef addr :: rest =>
      if isHeapSubtype addr "kotlin/coroutines/jvm/internal/SuspendLambda" then
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := putField st.jvmHeap addr "label" (.i32 0) })
      else .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V", .str _ :: .heapRef addr :: rest =>
      if isHeapInst addr "java/lang/IllegalStateException" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
        "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
        _ :: _ :: _ :: initVal :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance "MutableState" [("value", initVal)])
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableStateRef addr) :: rest, jvmHeap := h' })
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateListOf",
        "()Landroidx/compose/runtime/snapshots/SnapshotStateList;", rest =>
      let lid := st.heap.nextListId
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.mutableListRef lid) :: rest
        heap := { st.heap with nextListId := lid + 1 }
      })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt", "stepSetValue",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;Ljava/lang/Object;Lkotlin/uuid/Uuid;)Lkotlin/Pair;",
        .ext (.uuid vid) :: .ext (.obj v) :: .ext (.st s) :: rest =>
      let (s', (expSv, newSv)) := SessionValue.stepSetValue s v vid
      .inl (some { st with pc := st.pc + 1, stack := .pair (.ext (.st s')) (.pair (.ext (.sv expSv)) (.ext (.sv newSv))) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt", "stepSetValueFromUpstream",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;",
        .ext (.uuid nextLocId) :: .ext (.sv newUp) :: .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.st (SessionValue.stepSetValueFromUpstream s newUp nextLocId)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt", "isCurrentSessionUpdate",
        "(Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Z",
        .ext (.sv sv) :: .ext (.info info) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (info.isCurrentSessionUpdate sv) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueLeanKt", "getLocalSessionId",
        "(Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)Lkotlin/uuid/Uuid;",
        .ext (.info info) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid info.localSessionId) :: rest })
    | "kotlin/collections/CollectionsKt", "first", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.mutableListRef lid) :: rest =>
      match st.heap.updateQueues lid with
      | (a, b) :: _ =>
        .inl (some { st with pc := st.pc + 1, stack := .pair (.ext (.sv a)) (.ext (.sv b)) :: rest })
      | [] => .inr none
    | "kotlin/collections/CollectionsKt", "removeFirst", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.mutableListRef lid) :: rest =>
      match st.heap.updateQueues lid with
      | (a, b) :: tl =>
        .inl (some { st with pc := st.pc + 1, stack := .pair (.ext (.sv a)) (.ext (.sv b)) :: rest,
                             heap := setUpdateQueue st.heap lid tl })
      | [] => .inr none
    | "kotlin/TuplesKt", "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;",
        b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | "kotlin/jvm/internal/Intrinsics", "reifiedOperationMarker", "(ILjava/lang/String;)V",
        _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/MagicApiIntrinsics", "voidMagicApiCall", "(Ljava/lang/Object;)V",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlinx/serialization/SerializersKt", "serializer",
        "(Lkotlin/reflect/KType;)Lkotlinx/serialization/KSerializer;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer 0) :: rest })
    | "kotlinx/serialization/descriptors/SerialDescriptorsKt", "SerialDescriptor",
        "(Ljava/lang/String;Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/descriptors/SerialDescriptor;",
        .ext (.serialDescriptor _) :: .str name :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor name) :: rest })
    | "kotlinx/serialization/builtins/BuiltinSerializersKt", "PairSerializer",
        "(Lkotlinx/serialization/KSerializer;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSerializer b) :: .ext (.kSerializer a) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer (a + b)) :: rest })
    | "com/alexvanyo/composelife/serialization/KSerializerSaverKt", "saver$default",
        "(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;ILjava/lang/Object;)Landroidx/compose/runtime/saveable/Saver;",
        _ :: _ :: _ :: .ext (.kSerializer sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.saver sid) :: rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V", .str _ :: .i32 _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/collections/CollectionsKt", "firstOrNull", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.mutableListRef lid) :: rest =>
      let res : HVal :=
        match st.heap.updateQueues lid with
        | (a, b) :: _ => .pair (.ext (.sv a)) (.ext (.sv b))
        | [] => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "kotlin/collections/CollectionsKt", "lastOrNull", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.mutableListRef lid) :: rest =>
      let res : HVal :=
        match (st.heap.updateQueues lid).getLast? with
        | some (a, b) => .pair (.ext (.sv a)) (.ext (.sv b))
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", v :: rest =>
      match v with
      | .ext (.resultFailure _) => .inr none
      | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "androidx/compose/runtime/SnapshotStateKt", "snapshotFlow",
        "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;",
        .ext (.lambda tag (.listRef lid) 0) :: rest =>
      if tag == "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1.invokeSuspend$lambda$0:(Landroidx/compose/runtime/snapshots/SnapshotStateList;)I" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.flow lid) :: rest })
      else .inr none
    | "kotlinx/coroutines/flow/FlowKt", "first",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        .heapRef _ :: .heapRef predAddr :: .ext (.flow lid) :: rest =>
      match st.jvmHeap.get? predAddr with
      | some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2" _) =>
        if st.heap.suspendFlowFirst then
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext .coroutineSuspended :: rest
            heap := { st.heap with flowFirstCalled := true }
          })
        else
          let len := (st.heap.updateQueues lid).length
          if 0 < len then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .boxedInt (UInt32.ofNat len) :: rest
              heap := { st.heap with flowFirstCalled := true }
            })
          else .inr none
      | _ => .inr none
    | "kotlin/coroutines/jvm/internal/Boxing", "boxBoolean", "(Z)Ljava/lang/Boolean;", v :: rest =>
      match v with
      | .bool b => .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest })
      | .i32 x => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (x != 0) :: rest })
      | _ => .inr none
    | "java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;", .i32 n :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt n :: rest })
    | "androidx/compose/runtime/EffectsKt", "LaunchedEffect",
        "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        _ :: .ext (.composer _) :: .heapRef blockAddr :: .ext (.uuid key) :: rest =>
      match st.jvmHeap.get? blockAddr with
      | some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1" fields) =>
        match fields.lookup "$updateList", fields.lookup "$sessionValueHolder", fields.lookup "$setUpstreamSessionValue" with
        | some (.ext (.mutableListRef lid)), some holderVal, some (.ext (.fn3 fn3Id)) =>
          let holderRef? : Option HolderRefVal :=
            match holderVal with
            | .ext (.holderRef hid) => some (.extRef hid)
            | .heapRef hAddr =>
              match st.jvmHeap.get? hAddr with
              | some (.instance objCls _) =>
                if holderIsSubtypeOf objCls "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" then
                  some (.heapAddr hAddr)
                else none
              | _ => none
            | _ => none
          match holderRef? with
          | some href =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                launchedEffectKey := some key
                launchedEffectBlock? := some (lid, href, fn3Id)
              }
            })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/uuid/Uuid$Companion", "random", "()Lkotlin/uuid/Uuid;", .ext (.companion "kotlin/uuid/Uuid") :: rest =>
      let u := st.heap.nextRandomUuid
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.uuid u) :: rest
        heap := { st.heap with nextRandomUuid := advanceUuid u }
      })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getSessionId", "()Lkotlin/uuid/Uuid;",
        .ext (.sv sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.sessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "map",
        "(Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .ext (.fn1 fid) :: .ext (.sv sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv (sv.map (st.heap.fn1Eval fid))) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue$Companion", "serializer",
        "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSerializer sid) :: .ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValue") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer (sid + 1)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate$Companion", "serializer",
        "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSerializer sid) ::
          .ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer (sid + 2)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate",
        "getUpstreamSessionIdBeforeLocalSession", "()Lkotlin/uuid/Uuid;",
        .ext (.surrogate upBefore _ _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid upBefore) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate",
        "getUpstreamSessionValue", "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .ext (.surrogate _ upVal _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv upVal) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate",
        "getLocalSessionId", "()Lkotlin/uuid/Uuid;",
        .ext (.surrogate _ _ locId _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid locId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate",
        "getLocalSessionValue", "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .ext (.surrogate _ _ _ locVal) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optSvToVal locVal :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv s.sessionValue) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getInfo",
        "()Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.info s.info) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getUpstreamSessionIdBeforeLocalSession",
        "()Lkotlin/uuid/Uuid;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid s.upstreamSessionIdBeforeLocalSession) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getUpstreamSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv s.upstreamSessionValue) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getLocalSessionId",
        "()Lkotlin/uuid/Uuid;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid s.localSessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getLocalSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optSvToVal s.localSessionValue :: rest })
    | "kotlin/Pair", "component1", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "kotlin/Pair", "component2", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | "kotlin/Pair", "getFirst", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "kotlin/Pair", "getSecond", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotStateList", "add", "(Ljava/lang/Object;)Z",
        .pair (.ext (.sv a)) (.ext (.sv b)) :: .ext (.mutableListRef lid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest,
                           heap := setUpdateQueue st.heap lid (st.heap.updateQueues lid ++ [(a, b)]) })
    | "androidx/compose/runtime/snapshots/SnapshotStateList", "clear", "()V",
        .ext (.mutableListRef lid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := setUpdateQueue st.heap lid [] })
    | "androidx/compose/runtime/snapshots/SnapshotStateList", "size", "()I",
        .ext (.mutableListRef lid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (st.heap.updateQueues lid).length) :: rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "java/lang/Number", "intValue", "()I", .boxedInt n :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext (.companion "androidx/compose/runtime/Composer") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", .ext (.mutableStateRef addr) :: rest =>
      match getField? st.jvmHeap addr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
        v :: .ext (.mutableStateRef addr) :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "MutableState" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := putField st.jvmHeap addr "value" v })
      | _ => .inr none
    | "java/util/Collection", "isEmpty", "()Z", .ext (.mutableListRef lid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (st.heap.updateQueues lid).isEmpty :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.obj x) :: .ext (.fn1 fid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.obj (st.heap.fn1Eval fid x)) :: rest })
    | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.sv newSv) :: .ext (.sv expSv) :: .ext (.fn2 fnId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                           heap := { st.heap with lastUpstreamUpdate := some (fnId, expSv, newSv) } })
    | "kotlin/jvm/functions/Function3", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: .ext (.sv newSv) :: .ext (.sv expSv) :: .ext (.fn3 fn3Id) :: rest =>
      let ret : HVal := if st.heap.suspendSetUpstream then .ext .coroutineSuspended else .ext .unitObj
      .inl (some {
        st with
        pc := st.pc + 1
        stack := ret :: rest
        heap := { st.heap with lastAsyncUpstreamUpdate := some (fn3Id, expSv, newSv) }
      })
    | "kotlinx/serialization/KSerializer", "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;",
        .ext (.kSerializer sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDescriptor s!"kser:{sid}") :: rest })
    | "kotlinx/serialization/KSerializer", "deserialize", "(Lkotlinx/serialization/encoding/Decoder;)Ljava/lang/Object;",
        .ext (.decoder upBefore upVal locId locVal) :: .ext (.kSerializer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.surrogate upBefore upVal locId locVal) :: rest })
    | "kotlinx/serialization/KSerializer", "serialize", "(Lkotlinx/serialization/encoding/Encoder;Ljava/lang/Object;)V",
        .ext (.surrogate upBefore upVal locId locVal) :: .ext .encoder :: .ext (.kSerializer _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with lastSerializedSurrogate := some (upBefore, upVal, locId, locVal) }
      })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "getSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.holderRef hid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv (st.heap.holderSv hid)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "getInfo",
        "()Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;", .ext (.holderRef hid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.info (st.heap.holderInfo hid)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "setValue",
        "(Ljava/lang/Object;Lkotlin/uuid/Uuid;)V",
        .ext (.uuid vid) :: .ext (.obj v) :: .ext (.holderRef hid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with lastHolderSetValue := some (hid, v, vid) } })
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z", _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
    | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z", _ :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;", .ext (.composer _) :: rest =>
      match st.heap.composerRemembered with
      | [] => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | rv :: rem =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := { st.heap with composerRemembered := rem } })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext (.composer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with composerUpdated := some v } })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm, desc, st.stack with
    | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function0;",
        .ext (.fn2 fnId) :: .ext (.sv sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name (.svAndFn2 sv fnId) 0) :: rest })
    | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function0;",
        .ext (.lambda innerTag (.listRef lid) 2) :: .ext (.sv sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name (.svAndListLambda sv innerTag lid) 0) :: rest })
    | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name .none 0) :: rest })
    | "LambdaMetafactory", "(Landroidx/compose/runtime/snapshots/SnapshotStateList;)Lkotlin/jvm/functions/Function0;",
        .ext (.mutableListRef lid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name (.listRef lid) 0) :: rest })
    | "LambdaMetafactory", "(Landroidx/compose/runtime/snapshots/SnapshotStateList;)Lkotlin/jvm/functions/Function2;",
        .ext (.mutableListRef lid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name (.listRef lid) 2) :: rest })
    | "LambdaMetafactory", "(Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function1;",
        .ext (.fn2 fnId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name (.fn2 fnId) 1) :: rest })
    | "LambdaMetafactory", "(Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function1;",
        .ext (.lambda innerTag (.listRef lid) 2) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name (.listLambda innerTag lid) 1) :: rest })
    | _, _, _ => .inr none

def runResolvedSub (subHooks : Jvm.JvmHooks HolderExt HolderHeap) (subFuel : Nat)
    (resolveProg : String → Option (List JvmInstr)) (key : String)
    (args : List (Nat × HVal)) (st : HState) (rest : List HVal) (pushRet : Bool) :
    Sum (Option HState) (Option HVal) :=
  match resolveProg key with
  | some prog =>
    match Jvm.runJvmRes subHooks subFuel prog (initHolderJvmState args st.heap st.jvmHeap) with
    | some (retVal, endSt) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := if pushRet then retVal :: rest else rest
        heap := endSt.heap
        jvmHeap := endSt.jvmHeap
      })
    | none => .inr none
  | none => .inr none

theorem runResolvedSub_some {subHooks : Jvm.JvmHooks HolderExt HolderHeap} {subFuel : Nat}
    {resolveProg : String → Option (List JvmInstr)} {key : String}
    {args : List (Nat × HVal)} {st : HState} {rest : List HVal} {pushRet : Bool}
    {prog : List JvmInstr} {retVal : HVal} {endSt : HState}
    (hres : resolveProg key = some prog)
    (hrun : Jvm.runJvmRes subHooks subFuel prog (initHolderJvmState args st.heap st.jvmHeap) = some (retVal, endSt)) :
    runResolvedSub subHooks subFuel resolveProg key args st rest pushRet =
    .inl (some {
      st with
      pc := st.pc + 1
      stack := if pushRet then retVal :: rest else rest
      heap := endSt.heap
      jvmHeap := endSt.jvmHeap
    }) := by
  unfold runResolvedSub
  rw [hres]
  dsimp only
  rw [hrun]

/-- Fuel/depth-bounded recursive dispatch hooks for cross-method calls within `:session-value`. -/
def mkHolderHooksDepth (resolveProg : String → Option (List JvmInstr)) (depth subFuel : Nat) :
    Jvm.JvmHooks HolderExt HolderHeap :=
  match depth with
  | 0 => holderBaseHooks
  | d + 1 =>
    { holderBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        let call? : Option (String × List (Nat × HVal) × List HVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder", "<init>",
              "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V",
              fFrom :: fTo :: holder :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, holder), (2, fTo), (3, fFrom)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "<init>",
              "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
              locVal :: locId :: setUp :: upVal :: upBefore :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, upBefore), (2, upVal), (3, setUp), (4, locId), (5, locVal)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "getSurrogate",
              "()Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;",
              recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion", "<init>", "()V",
              recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1",
              "<init>",
              "(Ljava/lang/String;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V",
              toSurr :: fromSurr :: surrSer :: serialName :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, serialName), (2, surrSer), (3, fromSurr), (4, toSurr)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1",
              "<init>",
              "(Landroidx/compose/runtime/snapshots/SnapshotStateList;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)V",
              comp :: setUp :: holder :: listVal :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, listVal), (2, holder), (3, setUp), (4, comp)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2",
              "<init>", "(Lkotlin/coroutines/Continuation;)V", comp :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, comp)], rest, false)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg key args st rest pushRet
        | none => holderBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeStatic := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "androidx/compose/runtime/saveable/RememberSerializableKt", "rememberSerializable",
            "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
            _ :: _ :: .ext (.composer _) :: .ext (.lambda tag cap 0) :: _ :: serVal :: _ :: rest =>
          let serOk : Bool :=
            match serVal with
            | .ext (.kSerializer _) => true
            | .heapRef serAddr =>
              match st.jvmHeap.get? serAddr with
              | some (.instance objCls _) => holderIsSubtypeOf objCls "kotlinx/serialization/KSerializer"
              | _ => false
            | _ => false
          if !serOk then .inr none
          else if tag == "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$0$0:()Landroidx/compose/runtime/snapshots/SnapshotStateList;" then
            match st.heap.rememberedList with
            | some lid => .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableListRef lid) :: rest })
            | none =>
              runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
                "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$0$0:()Landroidx/compose/runtime/snapshots/SnapshotStateList;"
                [] st rest true
          else if tag == "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;" then
            match st.heap.rememberedHolder with
            | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
            | none =>
              let initArgs? : Option (SessionValue Nat × HVal) :=
                match cap with
                | .svAndFn2 sv fnId => some (sv, .ext (.fn2 fnId))
                | .svAndListLambda sv innerTag lid => some (sv, .ext (.lambda innerTag (.listRef lid) 2))
                | _ => none
              match initArgs? with
              | some (sv, setUpVal) =>
                runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
                  "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
                  [(0, .ext (.sv sv)), (1, setUpVal)] st rest true
              | none => .inr none
          else .inr none
        | _, _, _, _ =>
          let call? : Option (String × List (Nat × HVal) × List HVal × Bool) :=
            match cls, method, desc, st.stack with
            | "com/alexvanyo/composelife/sessionvalue/SessionValueSaverKt", "Saver",
                "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue$Companion;Lkotlinx/serialization/KSerializer;)Landroidx/compose/runtime/saveable/Saver;",
                ser :: comp :: rest =>
              some (cls ++ "." ++ method ++ ":" ++ desc, [(0, comp), (1, ser)], rest, true)
            | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberSessionValueHolder",
                "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;",
                ch :: comp :: ser :: setUp :: up :: rest =>
              some (cls ++ "." ++ method ++ ":" ++ desc, [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)], rest, true)
            | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberAsyncSessionValueHolder",
                "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;",
                ch :: comp :: ser :: setUp :: up :: rest =>
              some (cls ++ "." ++ method ++ ":" ++ desc, [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)], rest, true)
            | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "removeStaleUpdates",
                "(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V",
                info :: listVal :: rest =>
              some (cls ++ "." ++ method ++ ":" ++ desc, [(0, listVal), (1, info)], rest, false)
            | _, _, _, _ => none
          match call? with
          | some (key, args, rest, pushRet) =>
            runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg key args st rest pushRet
          | none => holderBaseHooks.stepInvokeStatic st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        let call? : Option (String × List (Nat × HVal) × List HVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion", "serializer",
              "(Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
              ser :: setUp :: comp :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, comp), (1, setUp), (2, ser)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "getState",
              "()Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;", recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "setState",
              "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;)V", newSt :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, newSt)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "getSetUpstreamSessionValue",
              "()Lkotlin/jvm/functions/Function2;", recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "setSetUpstreamSessionValue",
              "(Lkotlin/jvm/functions/Function2;)V", fn :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, fn)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "setValueFromUpstream",
              "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V", up :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, up)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1",
              "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
              comp :: v :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, v), (2, comp)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1",
              "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, res)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1",
              "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
              comp :: scope :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, scope), (2, comp)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2",
              "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
              comp :: v :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, v), (2, comp)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2",
              "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, res)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2",
              "invoke", "(ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
              comp :: sz :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc, [(0, recv), (1, sz), (2, comp)], rest, true)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg key args st rest pushRet
        | none => holderBaseHooks.stepInvokeVirtual st cls method desc
      stepInvokeInterface := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "getInfo",
            "()Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;", .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl" _) =>
            runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
              "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.getInfo:()Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;"
              [(0, .heapRef addr)] st rest true
          | _ => .inr none
        | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
            arg :: .ext (.lambda tag cap 1) :: rest =>
          if tag == "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;" then
            let setUpVal? : Option HVal :=
              match cap with
              | .fn2 fnId => some (.ext (.fn2 fnId))
              | .listLambda innerTag lid => some (.ext (.lambda innerTag (.listRef lid) 2))
              | _ => none
            match setUpVal? with
            | some setUpVal =>
              runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
                "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
                [(0, setUpVal), (1, arg)] st rest true
            | none => .inr none
          else if tag == "SessionValueHolderImpl$Companion$serializer$1" then
            runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
              "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl.access$getSurrogate:(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;"
              [(0, arg)] st rest true
          else .inr none
        | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
            arg2 :: arg1 :: .ext (.lambda tag cap 2) :: rest =>
          if tag == "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$1$0:(Landroidx/compose/runtime/snapshots/SnapshotStateList;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/Unit;" then
            match cap with
            | .listRef lid =>
              runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
                "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$1$0:(Landroidx/compose/runtime/snapshots/SnapshotStateList;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/Unit;"
                [(0, .ext (.mutableListRef lid)), (1, arg1), (2, arg2)] st rest true
            | _ => .inr none
          else .inr none
        | _, _, _, _ => holderBaseHooks.stepInvokeInterface st cls method desc }

/-- 1-level dispatch hooks for cross-method calls within `:session-value` Kotlin classes. -/
def mkHolderHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooksDepth resolveProg 1 subFuel

/-- 2-level dispatch hooks. -/
def mkHolderHooks2 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooksDepth resolveProg 2 subFuel

/-- 3-level dispatch hooks (e.g. `rememberAsyncSessionValueHolder` → `rememberSessionValueHolder` →
`setValueFromUpstream` → `getState`/`setState`, or `SurrogatingSerializer.serialize` → `access$getSurrogate` →
`getSurrogate` → `getState`). -/
def mkHolderHooks3 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks HolderExt HolderHeap :=
  mkHolderHooksDepth resolveProg 3 subFuel

theorem stepInstr_mkHolderHooksDepth_rememberSessionValueHolder
    (resolveProg : String → Option (List JvmInstr)) (d subFuel : Nat)
    (st : HState) (up setUp ser comp ch : HVal) (rest : List HVal)
    (hstack : st.stack = ch :: comp :: ser :: setUp :: up :: rest) :
    Jvm.stepInstr (mkHolderHooksDepth resolveProg (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberSessionValueHolder"
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
      st =
    runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
      "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;"
      [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)] st rest true := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hstack
  subst hstack
  rfl

theorem stepInstr_mkHolderHooksDepth_rememberAsyncSessionValueHolder
    (resolveProg : String → Option (List JvmInstr)) (d subFuel : Nat)
    (st : HState) (up setUp ser comp ch : HVal) (rest : List HVal)
    (hstack : st.stack = ch :: comp :: ser :: setUp :: up :: rest) :
    Jvm.stepInstr (mkHolderHooksDepth resolveProg (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberAsyncSessionValueHolder"
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
      st =
    runResolvedSub (mkHolderHooksDepth resolveProg d subFuel) subFuel resolveProg
      "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;"
      [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)] st rest true := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hstack
  subst hstack
  rfl

end SessionValue.KotlinJvmSemantics
