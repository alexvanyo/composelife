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
  | saver (serId : Nat)
  | composer (id : Nat)
  | composerEmpty
  | companion (cls : String)
  | unitObj
  | mutableStateRef (addr : Nat)
  | mutableListRef (id : Nat)
  | lambda (target : String)
  | launchedEffectBlock
  deriving Inhabited

/-- Mutable heap state for `:session-value` Kotlin bytecode proofs. -/
structure HolderHeap where
  nextRandomUuid : Uuid := ⟨0, 0⟩
  fn1Eval : Nat → Nat → Nat := fun _ x => x
  lastUpstreamUpdate : Option (SessionValue Nat × SessionValue Nat) := none
  lastHolderSetValue : Option (Nat × Uuid) := none
  holderSv : Nat → SessionValue Nat := fun _ => ⟨⟨0, 0⟩, ⟨0, 0⟩, 0⟩
  holderInfo : Nat → LocalSessionInfo := fun _ => .inactive ⟨0, 0⟩ ⟨0, 0⟩
  updateQueue : List (SessionValue Nat × SessionValue Nat) := []
  rememberedHolder : Option (Jvm.JvmVal HolderExt) := none
  launchedEffectKey : Option Uuid := none

abbrev HVal := Jvm.JvmVal HolderExt
abbrev HState := Jvm.JvmState HolderExt HolderHeap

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

def valToOptSv : HVal → Option (SessionValue Nat)
  | .ext (.sv s) => some s
  | _ => none

/-- Non-recursive base hooks for `:session-value` Kotlin bytecode. -/
def holderBaseHooks : Jvm.JvmHooks HolderExt HolderHeap where
  isSubtypeOf a b :=
    a == b ||
    (a == "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder" &&
     b == "com/alexvanyo/composelife/sessionvalue/SessionValueHolder") ||
    (a == "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl" &&
     b == "com/alexvanyo/composelife/sessionvalue/SessionValueHolder")
  beqRefExt a b :=
    match a, b with
    | .composerEmpty, .composerEmpty => some true
    | _, _ => none
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/runtime/State", .ext (.mutableStateRef _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", .ext (.st _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sv _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", .heapRef _ => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", .ext (.holderRef _) => some v
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", .heapRef _ => some v
    | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.lambda _) => some v
    | "kotlin/jvm/functions/Function2", .ext .launchedEffectBlock => some v
    | "kotlin/jvm/functions/Function0", .ext (.lambda _) => some v
    | "kotlin/Pair", .pair _ _ => some v
    | "java/util/Collection", .ext (.mutableListRef _) => some v
    | "androidx/compose/runtime/snapshots/SnapshotStateList", .ext (.mutableListRef _) => some v
    | "kotlinx/serialization/KSerializer", .ext (.kSerializer _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/uuid/Uuid", "Companion" => some (.ext (.companion "kotlin/uuid/Uuid"))
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "Companion" =>
      some (.ext (.companion "com/alexvanyo/composelife/sessionvalue/SessionValue"))
    | "androidx/compose/runtime/Composer", "Companion" =>
      some (.ext (.companion "androidx/compose/runtime/Composer"))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef addr :: rest =>
      let v : HVal := .ext (.companion "SessionValueHolderImpl$Companion")
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "<init>",
        "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        locVal :: .ext (.uuid locId) :: .ext (.sv upVal) :: .ext (.uuid upBefore) :: .heapRef addr :: rest =>
      let v : HVal := .ext (.st ⟨upBefore, upVal, locId, valToOptSv locVal⟩)
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate", "<init>",
        "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        locVal :: .ext (.uuid locId) :: .ext (.sv upVal) :: .ext (.uuid upBefore) :: .heapRef addr :: rest =>
      let v : HVal := .ext (.surrogate upBefore upVal locId (valToOptSv locVal))
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    | "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer", "<init>",
        "(Lkotlinx/serialization/KSerializer;)V", .ext (.kSerializer sid) :: .heapRef addr :: rest =>
      let v : HVal := .ext (.kSerializer (sid + 100))
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    -- Trusted coroutine-body boundary: `rememberAsyncSessionValueHolder$1$1` is a suspend
    -- state-machine class (JVM exception handlers); validate its constructor arg types here.
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1", "<init>",
        "(Landroidx/compose/runtime/snapshots/SnapshotStateList;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Lkotlin/jvm/functions/Function3;Lkotlin/coroutines/Continuation;)V",
        .null :: .ext (.fn3 _) :: .ext (.holderRef _) :: .ext (.mutableListRef _) :: .heapRef addr :: rest =>
      let v : HVal := .ext .launchedEffectBlock
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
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
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableListRef 0) :: rest })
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
        .ext (.mutableListRef _) :: rest =>
      match st.heap.updateQueue with
      | (a, b) :: _ =>
        .inl (some { st with pc := st.pc + 1, stack := .pair (.ext (.sv a)) (.ext (.sv b)) :: rest })
      | [] => .inr none
    | "kotlin/collections/CollectionsKt", "removeFirst", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.mutableListRef _) :: rest =>
      match st.heap.updateQueue with
      | (a, b) :: tl =>
        .inl (some { st with pc := st.pc + 1, stack := .pair (.ext (.sv a)) (.ext (.sv b)) :: rest,
                             heap := { st.heap with updateQueue := tl } })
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
    | "kotlinx/serialization/builtins/BuiltinSerializersKt", "PairSerializer",
        "(Lkotlinx/serialization/KSerializer;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSerializer b) :: .ext (.kSerializer a) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer (a + b)) :: rest })
    | "com/alexvanyo/composelife/serialization/KSerializerSaverKt", "saver$default",
        "(Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;ILjava/lang/Object;)Landroidx/compose/runtime/saveable/Saver;",
        _ :: _ :: _ :: .ext (.kSerializer sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.saver sid) :: rest })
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
        _ :: _ :: _ :: .ext (.lambda tag) :: _ :: _ :: _ :: rest =>
      let res :=
        if tag == "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$0$0:()Landroidx/compose/runtime/snapshots/SnapshotStateList;" then
          .ext (.mutableListRef 0)
        else
          st.heap.rememberedHolder.getD (.ext (.holderRef 0))
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "androidx/compose/runtime/EffectsKt", "LaunchedEffect",
        "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V",
        _ :: .ext (.composer _) :: .ext .launchedEffectBlock :: .ext (.uuid key) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with launchedEffectKey := some key } })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/uuid/Uuid$Companion", "random", "()Lkotlin/uuid/Uuid;", .ext (.companion "kotlin/uuid/Uuid") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.nextRandomUuid) :: rest })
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
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion", "serializer",
        "(Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
        .ext (.kSerializer sid) :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer (sid + 10)) :: rest })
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
        .pair (.ext (.sv a)) (.ext (.sv b)) :: .ext (.mutableListRef _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest,
                           heap := { st.heap with updateQueue := st.heap.updateQueue ++ [(a, b)] } })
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
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := putField st.jvmHeap addr "value" v })
    | "java/util/Collection", "isEmpty", "()Z", .ext (.mutableListRef _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.updateQueue.isEmpty :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.obj x) :: .ext (.fn1 fid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.obj (st.heap.fn1Eval fid x)) :: rest })
    | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.sv newSv) :: .ext (.sv expSv) :: .ext (.fn2 _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                           heap := { st.heap with lastUpstreamUpdate := some (expSv, newSv) } })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "getSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.holderRef hid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv (st.heap.holderSv hid)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "getInfo",
        "()Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;", .ext (.holderRef hid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.info (st.heap.holderInfo hid)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "setValue",
        "(Ljava/lang/Object;Lkotlin/uuid/Uuid;)V",
        .ext (.uuid vid) :: .ext (.obj v) :: .ext (.holderRef _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with lastHolderSetValue := some (v, vid) } })
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest })
    | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm, desc, st.stack with
    | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lkotlin/jvm/functions/Function0;",
        _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name) :: rest })
    | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name) :: rest })
    | "LambdaMetafactory", "(Landroidx/compose/runtime/snapshots/SnapshotStateList;)Lkotlin/jvm/functions/Function2;",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda name) :: rest })
    | _, _, _ => .inr none

/-- 1-level dispatch hooks for cross-method calls within `:session-value` Kotlin classes. -/
def mkHolderHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks HolderExt HolderHeap :=
  { holderBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/sessionvalue/MappedSessionValueHolder", "<init>",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V",
          fFrom :: fTo :: holder :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv), (1, holder), (2, fTo), (3, fFrom)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "<init>",
          "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
          locVal :: locId :: setUp :: upVal :: upBefore :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv), (1, upBefore), (2, upVal), (3, setUp), (4, locId), (5, locVal)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "getSurrogate",
          "()Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;",
          recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => holderBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/sessionvalue/SessionValueSaverKt", "Saver",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue$Companion;Lkotlinx/serialization/KSerializer;)Landroidx/compose/runtime/saveable/Saver;",
          ser :: comp :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, comp), (1, ser)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberSessionValueHolder",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;",
          ch :: comp :: ser :: setUp :: up :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberAsyncSessionValueHolder",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;",
          ch :: comp :: ser :: setUp :: up :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => holderBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "getState",
          "()Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;", recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "setState",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;)V", newSt :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv), (1, newSt)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "getSetUpstreamSessionValue",
          "()Lkotlin/jvm/functions/Function2;", recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "setSetUpstreamSessionValue",
          "(Lkotlin/jvm/functions/Function2;)V", fn :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv), (1, fn)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "setValueFromUpstream",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V", up :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes holderBaseHooks subFuel prog
            (initHolderJvmState [(0, recv), (1, up)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => holderBaseHooks.stepInvokeVirtual st cls method desc }

/-- 2-level dispatch hooks (e.g. `access$getSurrogate → getSurrogate → getState`,
`rememberSessionValueHolder → setValueFromUpstream → getState/setState`). -/
def mkHolderHooks2 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks HolderExt HolderHeap :=
  let h1 := mkHolderHooks resolveProg subFuel
  { h1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "getSurrogate",
          "()Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;",
          recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog (initHolderJvmState [(0, recv)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberSessionValueHolder",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;",
          ch :: comp :: ser :: setUp :: up :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog
            (initHolderJvmState [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt", "rememberAsyncSessionValueHolder",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;",
          ch :: comp :: ser :: setUp :: up :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog
            (initHolderJvmState [(0, up), (1, setUp), (2, ser), (3, comp), (4, ch)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "setValueFromUpstream",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V", up :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog (initHolderJvmState [(0, recv), (1, up)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeVirtual st cls method desc }

end SessionValue.KotlinJvmSemantics
