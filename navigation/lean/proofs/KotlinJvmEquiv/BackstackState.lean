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
import KotlinJvmBytecode
import models.BackstackStateModel
import theorems.BackstackStateModelTheorems

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Navigation.KotlinModel

set_option maxRecDepth 4000

/-- Typed domain extension values for `BackstackEntry`, `MutableBackstackNavigationControllerKt`,
and `BackstackStateKt` (eliminating raw `.str _` conflation). -/
inductive BsExt where
  | uuid (id : String)
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | kfn (tag : String)
  | kser (tag : String)
  | saver (tag : String)
  | surrogate (val : String)
  | composer (id : Nat)
  | composerEmpty
  | companion (cls : String)
  deriving DecidableEq, Repr, Inhabited

private def bsExtBeq : BsExt → BsExt → Bool
  | .uuid a, .uuid b => a == b
  | .fn0 a, .fn0 b => a == b
  | .fn1 a, .fn1 b => a == b
  | .fn2 a, .fn2 b => a == b
  | .kfn a, .kfn b => a == b
  | .kser a, .kser b => a == b
  | .saver a, .saver b => a == b
  | .surrogate a, .surrogate b => a == b
  | .composer a, .composer b => a == b
  | .composerEmpty, .composerEmpty => true
  | .companion a, .companion b => a == b
  | _, _ => false

instance : BEq BsExt := ⟨bsExtBeq⟩

instance : ReflBEq BsExt where
  rfl {a} := by cases a <;> simp [BEq.beq, bsExtBeq]

/-- Auxiliary heap state tracking `withExpectedActor` callback execution and Compose slot table. -/
structure BsHeap where
  blockInvoked : Bool := false
  rememberedSlots : List (Jvm.JvmVal BsExt) := []
  writtenRemembered : List (Jvm.JvmVal BsExt) := []
  deriving Inhabited

abbrev BsVal := Jvm.JvmVal BsExt
abbrev BsState := Jvm.JvmState BsExt BsHeap

private abbrev entryCls : String := "com/alexvanyo/composelife/navigation/BackstackEntry"
private abbrev surrCls : String := "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
private abbrev navStateCls : String := "com/alexvanyo/composelife/navigation/NavigationState"
private abbrev ctrlCls : String := "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController"
private abbrev bsStateCls : String := "com/alexvanyo/composelife/navigation/BackstackState"

def bsBeqExt : BsExt → BsExt → Bool := fun a b => a == b

def bsBeqRefExt : BsExt → BsExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .companion a, .companion b => some (a == b)
  | _, _ => none

def bsIsSubtype (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController",
      "com/alexvanyo/composelife/navigation/NavigationState" => true
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController",
      "com/alexvanyo/composelife/navigation/BackstackState" => true
  | "com/alexvanyo/composelife/navigation/BackstackState",
      "com/alexvanyo/composelife/navigation/NavigationState" => true
  | "java/util/List", "java/util/Collection" => true
  | "java/util/List", "java/lang/Iterable" => true
  | "java/util/Set", "java/util/Collection" => true
  | "java/util/Set", "java/lang/Iterable" => true
  | "java/util/LinkedHashMap", "java/util/Map" => true
  | "androidx/compose/runtime/snapshots/SnapshotStateMap", "java/util/Map" => true
  | "androidx/compose/runtime/MutableState", "androidx/compose/runtime/State" => true
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1",
      "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController" => true
  | _, _ =>
    if sub == sup || sup == "java/lang/Object" then true
    else Jvm.defaultIsSubtypeOf sub sup

/-- Real Kotlin stdlib `MapsKt.mapCapacity(expectedSize: Int): Int` formula. -/
def kotlinMapCapacity (n : UInt32) : UInt32 :=
  if n.toBitVec.slt 0#32 then n
  else if n.toBitVec.slt 3#32 then n + 1
  else if n.toBitVec.slt 0x40000000#32 then UInt32.ofNat (n.toNat + n.toNat / 3 + 1)
  else 0x7FFFFFFF

def bsSetHeapAt (h : Jvm.JvmHeap BsExt) (addr : Nat) (obj : Jvm.HeapObj BsExt) : Jvm.JvmHeap BsExt :=
  { h with objects := Array.mk (h.objects.toList.set addr obj) }

def bsHeapGetField? (h : Jvm.JvmHeap BsExt) (addr : Nat) (cls field : String) : Option BsVal :=
  match h.get? addr with
  | some obj => obj.getField? bsIsSubtype cls field
  | none => none

def bsHeapSetField (h : Jvm.JvmHeap BsExt) (addr : Nat) (cls field : String) (v : BsVal) : Jvm.JvmHeap BsExt :=
  match h.get? addr with
  | some obj =>
    match obj.setField bsIsSubtype cls field v with
    | some obj' => bsSetHeapAt h addr obj'
    | none => h
  | none => h

def bsValEq : BsVal → BsVal → Bool
  | .str a, .str b => a == b
  | .heapRef a, .heapRef b => a == b
  | .i32 a, .i32 b => a == b
  | .null, .null => true
  | .ext a, .ext b => a == b
  | _, _ => false

/-- Allocate a `List` / `Set` wrapper pointing to a backing `.objArray`. -/
def allocColl (h : Jvm.JvmHeap BsExt) (cls : String) (elems : Array BsVal) : Nat × Jvm.JvmHeap BsExt :=
  let (arrAddr, h1) := h.alloc (.objArray "java/lang/Object" elems)
  h1.alloc (.instance cls [("arr", .heapRef arrAddr)])

def getColl? (h : Jvm.JvmHeap BsExt) (addr : Nat) (cls : String) : Option (Array BsVal) :=
  match bsHeapGetField? h addr cls "arr" with
  | some (.heapRef arrAddr) =>
    match h.get? arrAddr with
    | some (.objArray _ elems) => some elems
    | _ => none
  | _ => none

def setColl (h : Jvm.JvmHeap BsExt) (addr : Nat) (cls : String) (elems : Array BsVal) : Jvm.JvmHeap BsExt :=
  match bsHeapGetField? h addr cls "arr" with
  | some (.heapRef arrAddr) => bsSetHeapAt h arrAddr (.objArray "java/lang/Object" elems)
  | _ => h

/-- Allocate a `Map` wrapper represented as an instance with an `"entries"` backing `.objArray` of `.pair`. -/
def allocMap (h : Jvm.JvmHeap BsExt) (cls : String := "java/util/Map")
    (entries : Array (BsVal × BsVal) := #[]) : Nat × Jvm.JvmHeap BsExt :=
  let pairs := Array.mk (entries.toList.map fun (k, v) => Jvm.JvmVal.pair k v)
  let (arrAddr, h1) := h.alloc (.objArray "java/lang/Object" pairs)
  h1.alloc (.instance cls [("entries", .heapRef arrAddr)])

def getMapEntries? (h : Jvm.JvmHeap BsExt) (addr : Nat) : Option (Array (BsVal × BsVal)) :=
  match bsHeapGetField? h addr "java/util/Map" "entries" with
  | some (.heapRef arrAddr) =>
    match h.get? arrAddr with
    | some (.objArray _ elems) =>
      some (Array.mk (elems.toList.filterMap fun v => match v with | .pair k val => some (k, val) | _ => none))
    | _ => none
  | _ => none

def mapLookup? (entries : Array (BsVal × BsVal)) (key : BsVal) : Option BsVal :=
  match entries.toList.find? fun (k, _) => bsValEq k key with
  | some (_, v) => some v
  | none => none

def mapPut (h : Jvm.JvmHeap BsExt) (addr : Nat) (key val : BsVal) : Jvm.JvmHeap BsExt :=
  match bsHeapGetField? h addr "java/util/Map" "entries" with
  | some (.heapRef arrAddr) =>
    match h.get? arrAddr with
    | some (.objArray cls elems) =>
      let filtered := elems.toList.filter fun v =>
        match v with | .pair k _ => !bsValEq k key | _ => true
      bsSetHeapAt h arrAddr (.objArray cls (Array.mk (filtered ++ [.pair key val])))
    | _ => h
  | _ => h

def initBsSt (locals : List (Nat × BsVal))
    (h : Jvm.JvmHeap BsExt := {}) (hp : BsHeap := {}) : BsState :=
  Jvm.initJvmState locals (.i32 0) hp h

def bsResolveProg (cls method desc : String) : Option (List Jvm.JvmInstr) :=
  match cls, method, desc with
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "BackstackMapSerializer$lambda$0$0$addEntry",
      "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V" =>
    some BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "getPreviousEntryId",
      "(Lcom/alexvanyo/composelife/navigation/BackstackState;)Lkotlin/uuid/Uuid;" =>
    some BackstackStateKt_getPreviousEntryId_prog
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "BackstackMapSerializer",
      "(Lkotlin/jvm/functions/Function1;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;" =>
    some BackstackStateKt_BackstackMapSerializer_1_prog
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "rememberBackstackMap",
      "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;" =>
    some BackstackStateKt_rememberBackstackMap_1_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "rememberMutableBackstackNavigationController",
      "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;" =>
    some MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "rememberMutableBackstackNavigationController$lambda$2",
      "(Landroidx/compose/runtime/MutableState;)Lkotlin/uuid/Uuid;" =>
    some MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_2_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "rememberMutableBackstackNavigationController$lambda$3",
      "(Landroidx/compose/runtime/MutableState;Lkotlin/uuid/Uuid;)V" =>
    some MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_3_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popUpTo",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;Z)V" =>
    some MutableBackstackNavigationControllerKt_popUpTo_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popUpTo",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/uuid/Uuid;Z)V" =>
    some MutableBackstackNavigationControllerKt_popUpTo_1_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popUpToValue",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;Z)V" =>
    some MutableBackstackNavigationControllerKt_popUpToValue_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "navigate",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V" =>
    some MutableBackstackNavigationControllerKt_navigate_prog
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "navigate",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;)V" =>
    some MutableBackstackNavigationControllerKt_navigate_1_prog
  | _, _, _ => none

private def bsEndsWith (s suf : String) : Bool :=
  suf.toList.reverse.isPrefixOf s.toList.reverse

private def bsLinearLocals (idx : Nat) : List BsVal → List (Nat × BsVal)
  | [] => []
  | v :: vs => (idx, v) :: bsLinearLocals (idx + 1) vs

/--
Fuel-bounded recursive hooks for `BackstackEntry`, `MutableBackstackNavigationControllerKt`,
and `BackstackStateKt` with typed `BsExt`, real `coerceAtLeast`/`mapCapacity`/`Set.remove`/`Map.put`,
distinct `Composer.Empty`, descriptor-parsed `LambdaMetafactory`, and recursive intra-module dispatch
to lifted bytecode (including recursive `BackstackMapSerializer$lambda$0$0$addEntry`).
-/
def mkBackstackStateHooks
    (depth : Nat := 4)
    (subFuel : Nat := 120)
    (randomUuid : String := "rand-uuid")
    (backstackNavResult : String := "next-id")
    (predResult : Bool := true)
    (surrConvert : BsVal → BsVal := fun v => match v with | .str s => .ext (.surrogate s) | _ => .ext (.surrogate "s"))
    (surrRestore : BsVal → BsVal → BsVal := fun s _ => match s with | .ext (.surrogate v) => .str v | _ => s)
    (blockResult : BsVal := .unit) :
    Jvm.JvmHooks BsExt BsHeap :=
  let baseHooks : Jvm.JvmHooks BsExt BsHeap := {
    beqExt := bsBeqExt
    beqRefExt := bsBeqRefExt
    isSubtypeOf := bsIsSubtype
    formatConcatArgExt := fun _jh _hp v =>
      match v with
      | .ext (.uuid id) => some id
      | _ => none
    checkCast := fun cls v =>
      match cls, v with
      | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
      | "java/lang/Boolean", .boxedBool _ => some v
      | "kotlin/jvm/functions/Function0", .ext (.fn0 _) => some v
      | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
      | "kotlin/jvm/functions/Function1", .ext (.kfn _) => some v
      | "kotlin/jvm/functions/Function2", .ext (.fn2 _) => some v
      | "kotlin/reflect/KFunction", .ext (.kfn _) => some v
      | "kotlinx/serialization/KSerializer", .ext (.kser _) => some v
      | "com/alexvanyo/composelife/navigation/BackstackValueSurrogate", .ext (.surrogate _) => some v
      | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
    resolveStatic := fun _st cls field _desc =>
      match cls, field with
      | "kotlin/uuid/Uuid", "Companion" => some (.ext (.companion "kotlin/uuid/Uuid$Companion"))
      | "kotlin/Unit", "INSTANCE" => some .unit
      | "androidx/compose/runtime/Composer", "Companion" => some (.ext (.companion "androidx/compose/runtime/Composer$Companion"))
      | "com/alexvanyo/composelife/navigation/ValueAsSurrogate", "Companion" =>
        some (.ext (.companion "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion"))
      | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "Companion" =>
        some (.ext (.companion "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion"))
      | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$$inlined$cache$lambda$1",
          "INSTANCE" => some (.ext (.kfn "rememberMutableBackstackNavigationController$cache$lambda$1"))
      | "com/alexvanyo/composelife/navigation/BackstackStateKt$rememberBackstackMap$$inlined$cache$lambda$1",
          "INSTANCE" => some (.ext (.kfn "rememberBackstackMap$cache$lambda$1"))
      | _, _ => none
    stepNewClass := fun st cls =>
      match cls with
      | "java/util/LinkedHashMap" =>
        let (addr, h') := allocMap st.jvmHeap "java/util/LinkedHashMap" #[]
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
      | _ =>
        let (addr, h') := st.jvmHeap.alloc (.instance cls [])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    stepInvokeDynamic := fun st name bsmArg desc =>
      if name == "LambdaMetafactory" then
        let nCaps := (Jvm.parseMethodParamTags desc).length
        if st.stack.length < nCaps then .inr none
        else
          let rest := st.stack.drop nCaps
          let fnVal : BsVal :=
            if bsEndsWith desc ")Lkotlin/jvm/functions/Function0;" then .ext (.fn0 bsmArg)
            else if bsEndsWith desc ")Lkotlin/jvm/functions/Function1;" then .ext (.fn1 bsmArg)
            else if bsEndsWith desc ")Lkotlin/jvm/functions/Function2;" then .ext (.fn2 bsmArg)
            else if bsEndsWith desc ")Lkotlin/reflect/KFunction;" then .ext (.kfn bsmArg)
            else .ext (.fn1 bsmArg)
          .inl (some { st with pc := st.pc + 1, stack := fnVal :: rest })
      else .inr none
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V", _ :: .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "java/util/LinkedHashMap", "<init>", "(I)V", cap :: .heapRef _ :: rest =>
        match cap.asI32? with
        | some _ => .inl (some { st with pc := st.pc + 1, stack := rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "<init>",
          "(Ljava/lang/Object;Lcom/alexvanyo/composelife/navigation/BackstackEntry;Lkotlin/uuid/Uuid;)V",
          .ext (.uuid id) :: prev :: val :: .heapRef addr :: rest =>
        let h1 := bsHeapSetField st.jvmHeap addr entryCls "value" val
        let h2 := bsHeapSetField h1 addr entryCls "previous" prev
        let h3 := bsHeapSetField h2 addr entryCls "id" (.ext (.uuid id))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
      | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1", "<init>",
          "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;Lkotlin/coroutines/Continuation;)V",
          _ :: _ :: .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "<init>",
          "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
          surr :: prevId :: id :: .heapRef addr :: rest =>
        let h1 := bsHeapSetField st.jvmHeap addr surrCls "id" id
        let h2 := bsHeapSetField h1 addr surrCls "previousId" prevId
        let h3 := bsHeapSetField h2 addr surrCls "surrogate" surr
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
      | "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1",
          "<init>", "(Ljava/lang/String;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V",
          _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
          "<init>", "(Ljava/util/Map;Landroidx/compose/runtime/MutableState;)V",
          _ :: _ :: .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _, _ => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
      | "kotlin/uuid/Uuid$Companion", "random", "()Lkotlin/uuid/Uuid;",
          .ext (.companion "kotlin/uuid/Uuid$Companion") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid randomUuid) :: rest })
      | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
          .ext (.companion "androidx/compose/runtime/Composer$Companion") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion", "serializer",
          "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
          .ext (.kser _) :: .ext (.companion "com/alexvanyo/composelife/navigation/ValueAsSurrogate$Companion") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.kser "ValueAsSurrogateSerializer") :: rest })
      | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion", "serializer",
          "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;",
          .ext (.kser _) :: .ext (.companion "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate$Companion") :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.kser "BackstackEntrySurrogateSerializer") :: rest })
      | "androidx/compose/runtime/snapshots/SnapshotStateMap", "putAll", "(Ljava/util/Map;)V",
          .heapRef srcMap :: .heapRef dstMap :: rest =>
        match getMapEntries? st.jvmHeap srcMap with
        | some entries =>
          let h' := entries.toList.foldl (fun acc (k, v) => mapPut acc dstMap k v) st.jvmHeap
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getId", "()Lkotlin/uuid/Uuid;",
          .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr entryCls "id" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue", "()Ljava/lang/Object;",
          .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr entryCls "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "getPrevious",
          "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;", .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr entryCls "previous" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "getId", "()Lkotlin/uuid/Uuid;",
          .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr surrCls "id" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "getPreviousId", "()Lkotlin/uuid/Uuid;",
          .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr surrCls "previousId" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "getSurrogate", "()Ljava/lang/Object;",
          .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr surrCls "surrogate" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _, _, _ => .inr none
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
          .ext (.composer _) :: rest =>
        match st.heap.rememberedSlots with
        | [] => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | v :: rem =>
          .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := { st.heap with rememberedSlots := rem } })
      | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
          v :: .ext (.composer _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with writtenRemembered := st.heap.writtenRemembered ++ [v] } })
      | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z",
          _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", .heapRef sAddr :: rest =>
        match bsHeapGetField? st.jvmHeap sAddr "androidx/compose/runtime/State" "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V", v :: .heapRef sAddr :: rest =>
        let h' := bsHeapSetField st.jvmHeap sAddr "androidx/compose/runtime/MutableState" "value" v
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | "com/alexvanyo/composelife/navigation/NavigationState", "getCurrentEntryId", "()Lkotlin/uuid/Uuid;",
          .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr ctrlCls "currentEntryId" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none =>
          match bsHeapGetField? st.jvmHeap addr bsStateCls "currentEntryId" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
      | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", "getCurrentEntryId",
          "()Lkotlin/uuid/Uuid;", .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr ctrlCls "currentEntryId" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", "setCurrentEntryId",
          "(Lkotlin/uuid/Uuid;)V", id :: .heapRef addr :: rest =>
        let h' := bsHeapSetField st.jvmHeap addr ctrlCls "currentEntryId" id
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", "getEntryMap",
          "()Ljava/util/Map;", .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr ctrlCls "entryMap" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackState", "getEntryMap", "()Ljava/util/Map;",
          .heapRef addr :: rest =>
        match bsHeapGetField? st.jvmHeap addr bsStateCls "entryMap" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;", key :: .heapRef mapAddr :: rest =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some entries =>
          let res := (mapLookup? entries key).getD .null
          .inl (some { st with pc := st.pc + 1, stack := res :: rest })
        | none => .inr none
      | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          val :: key :: .heapRef mapAddr :: rest =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some entries =>
          let prevVal := (mapLookup? entries key).getD .null
          let h' := mapPut st.jvmHeap mapAddr key val
          .inl (some { st with pc := st.pc + 1, stack := prevVal :: rest, jvmHeap := h' })
        | none => .inr none
      | "java/util/Map", "keySet", "()Ljava/util/Set;", .heapRef mapAddr :: rest =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some entries =>
          let keys := Array.mk (entries.toList.map Prod.fst)
          let (setAddr, h') := allocColl st.jvmHeap "java/util/Set" keys
          .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest, jvmHeap := h' })
        | none => .inr none
      | "java/util/Collection", "isEmpty", "()Z", .heapRef addr :: rest =>
        match getColl? st.jvmHeap addr "java/util/Collection" with
        | some elems => .inl (some { st with pc := st.pc + 1, stack := .i32 (if elems.isEmpty then 1 else 0) :: rest })
        | none => .inr none
      | "java/util/Set", "contains", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
        match getColl? st.jvmHeap addr "java/util/Set" with
        | some elems =>
          let found := elems.toList.any fun x => bsValEq x elem
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if found then 1 else 0) :: rest })
        | none => .inr none
      | "java/util/Set", "remove", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
        match getColl? st.jvmHeap addr "java/util/Set" with
        | some elems =>
          let present := elems.toList.any fun x => bsValEq x elem
          let filtered := Array.mk (elems.toList.filter fun x => !bsValEq x elem)
          let h' := setColl st.jvmHeap addr "java/util/Set" filtered
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if present then 1 else 0) :: rest, jvmHeap := h' })
        | none => .inr none
      | "java/util/List", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
        match getColl? st.jvmHeap addr "java/util/List" with
        | some elems =>
          let h' := setColl st.jvmHeap addr "java/util/List" (Array.mk (elems.toList ++ [elem]))
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
        | none => .inr none
      | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .heapRef listAddr :: rest =>
        match bsHeapGetField? st.jvmHeap listAddr "java/lang/Iterable" "arr" with
        | some (.heapRef arrAddr) =>
          let (itAddr, h') := st.jvmHeap.alloc (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := h' })
        | _ => .inr none
      | "java/util/Iterator", "hasNext", "()Z", .heapRef itAddr :: rest =>
        match bsHeapGetField? st.jvmHeap itAddr "java/util/Iterator" "arr",
              bsHeapGetField? st.jvmHeap itAddr "java/util/Iterator" "idx" with
        | some (.heapRef arrAddr), some (.i32 idx) =>
          match st.jvmHeap.get? arrAddr with
          | some (.objArray _ elems) =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if idx.toNat < elems.size then 1 else 0) :: rest })
          | _ => .inr none
        | _, _ => .inr none
      | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef itAddr :: rest =>
        match bsHeapGetField? st.jvmHeap itAddr "java/util/Iterator" "arr",
              bsHeapGetField? st.jvmHeap itAddr "java/util/Iterator" "idx" with
        | some (.heapRef arrAddr), some (.i32 idx) =>
          match st.jvmHeap.get? arrAddr with
          | some (.objArray _ elems) =>
            match elems[idx.toNat]? with
            | some e =>
              let h' := bsSetHeapAt st.jvmHeap itAddr (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))])
              .inl (some { st with pc := st.pc + 1, stack := e :: rest, jvmHeap := h' })
            | none => .inr none
          | _ => .inr none
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
          arg :: .ext (.fn1 tag) :: rest =>
        if tag == "pred" then
          .inl (some { st with pc := st.pc + 1, stack := .boxedBool predResult :: rest })
        else
          .inl (some { st with pc := st.pc + 1, stack := surrConvert arg :: rest })
      | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          _ :: _ :: .ext (.fn2 _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := blockResult :: rest, heap := { st.heap with blockInvoked := true } })
      | "com/alexvanyo/composelife/navigation/BackstackValueSurrogate", "createFromSurrogate",
          "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/Object;",
          prev :: .ext (.surrogate s) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := surrRestore (.ext (.surrogate s)) prev :: rest })
      | _, _, _, _ => .inr none
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
          "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
          .str _ :: _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
          "(Landroidx/compose/runtime/Composer;)V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "kotlin/jvm/internal/Intrinsics", "reifiedOperationMarker", "(ILjava/lang/String;)V", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/jvm/internal/Intrinsics", "needClassReification", "()V", rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/jvm/internal/MagicApiIntrinsics", "voidMagicApiCall", "(Ljava/lang/Object;)V", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlinx/serialization/SerializersKt", "serializer",
          "(Lkotlin/reflect/KType;)Lkotlinx/serialization/KSerializer;", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.kser "KSerializer") :: rest })
      | "kotlinx/serialization/builtins/BuiltinSerializersKt", "ListSerializer",
          "(Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;", .ext (.kser _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.kser "ListSerializer") :: rest })
      | "com/alexvanyo/composelife/serialization/UuidSaverKt", "getUuidSaver",
          "()Landroidx/compose/runtime/saveable/Saver;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.saver "UuidSaver") :: rest })
      | "androidx/compose/runtime/saveable/RememberSaveableKt", "rememberSaveable",
          "([Ljava/lang/Object;Landroidx/compose/runtime/saveable/Saver;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/MutableState;",
          _ :: .ext (.composer _) :: .ext (.fn0 _) :: .ext (.saver _) :: _ :: rest =>
        let (sAddr, h') := st.jvmHeap.alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid "a"))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef sAddr :: rest, jvmHeap := h' })
      | "androidx/compose/runtime/saveable/RememberSerializableKt", "rememberSerializable",
          "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
          _ :: _ :: .ext (.composer _) :: .ext (.fn0 _) :: _ :: _ :: _ :: rest =>
        let (mAddr, h') := allocMap st.jvmHeap "java/util/Map" #[]
        .inl (some { st with pc := st.pc + 1, stack := .heapRef mAddr :: rest, jvmHeap := h' })
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
          "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
          _ :: _ :: _ :: v :: rest =>
        let (sAddr, h') := st.jvmHeap.alloc (.instance "androidx/compose/runtime/MutableState" [("value", v)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef sAddr :: rest, jvmHeap := h' })
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateMapOf",
          "()Landroidx/compose/runtime/snapshots/SnapshotStateMap;", rest =>
        let (addr, h') := allocMap st.jvmHeap "androidx/compose/runtime/snapshots/SnapshotStateMap" #[]
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "kotlin/sequences/SequencesKt", "iterator", "(Lkotlin/jvm/functions/Function2;)Ljava/util/Iterator;",
          fn :: rest =>
        let (itAddr, h') := st.jvmHeap.alloc (.instance "java/util/Iterator" [("fn", fn)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := h' })
      | "com/alexvanyo/composelife/navigation/NavigationStateKt", "getCurrentEntry",
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;",
          .heapRef addr :: rest =>
        let getEntry (c : String) :=
          match bsHeapGetField? st.jvmHeap addr c "entryMap", bsHeapGetField? st.jvmHeap addr c "currentEntryId" with
          | some (.heapRef mapAddr), some curId =>
            match getMapEntries? st.jvmHeap mapAddr with
            | some entries => mapLookup? entries curId
            | none => none
          | _, _ => none
        match getEntry ctrlCls with
        | some e => .inl (some { st with pc := st.pc + 1, stack := e :: rest })
        | none =>
          match getEntry bsStateCls with
          | some e => .inl (some { st with pc := st.pc + 1, stack := e :: rest })
          | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackNavigationKt", "popUpTo",
          "(Ljava/util/Map;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function1;Z)Lkotlin/uuid/Uuid;",
          _ :: .ext (.fn1 _) :: .ext (.uuid _) :: .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid backstackNavResult) :: rest })
      | "com/alexvanyo/composelife/navigation/BackstackNavigationKt", "navigate",
          "(Ljava/util/Map;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)Lkotlin/uuid/Uuid;",
          .ext (.uuid id) :: .ext (.fn1 _) :: .ext (.uuid _) :: .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid id) :: rest })
      | "com/alexvanyo/composelife/navigation/BackstackNavigationKt", "popBackstack",
          "(Ljava/util/Map;Lkotlin/uuid/Uuid;)Lkotlin/uuid/Uuid;",
          .ext (.uuid _) :: .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid backstackNavResult) :: rest })
      | "kotlin/collections/CollectionsKt", "createListBuilder", "()Ljava/util/List;", rest =>
        let (addr, h') := allocColl st.jvmHeap "java/util/List" #[]
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "kotlin/collections/CollectionsKt", "build", "(Ljava/util/List;)Ljava/util/List;", .heapRef l :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef l :: rest })
      | "kotlin/collections/CollectionsKt", "toMutableSet", "(Ljava/lang/Iterable;)Ljava/util/Set;", .heapRef s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef s :: rest })
      | "kotlin/collections/CollectionsKt", "first", "(Ljava/lang/Iterable;)Ljava/lang/Object;",
          .heapRef addr :: rest =>
        match getColl? st.jvmHeap addr "java/lang/Iterable" with
        | some elems =>
          match elems[0]? with
          | some e => .inl (some { st with pc := st.pc + 1, stack := e :: rest })
          | none => .inr none
        | none => .inr none
      | "kotlin/collections/CollectionsKt", "last", "(Ljava/util/List;)Ljava/lang/Object;",
          .heapRef addr :: rest =>
        match getColl? st.jvmHeap addr "java/util/List" with
        | some elems =>
          match elems[elems.size - 1]? with
          | some e => .inl (some { st with pc := st.pc + 1, stack := e :: rest })
          | none => .inr none
        | none => .inr none
      | "kotlin/collections/MapsKt", "mapCapacity", "(I)I", v :: rest =>
        match v.asI32? with
        | some n => .inl (some { st with pc := st.pc + 1, stack := .i32 (kotlinMapCapacity n) :: rest })
        | none => .inr none
      | "kotlin/ranges/RangesKt", "coerceAtLeast", "(II)I", minV :: v :: rest =>
        match v.asI32?, minV.asI32? with
        | some a, some b =>
          let res := if a.toBitVec.slt b.toBitVec then b else a
          .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
        | _, _ => .inr none
      | "kotlin/collections/MapsKt", "getValue", "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
          key :: .heapRef mapAddr :: rest =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some entries =>
          match mapLookup? entries key with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => .inr none
  }
  match depth with
  | 0 => baseHooks
  | d + 1 =>
    let innerHooks := mkBackstackStateHooks d subFuel randomUuid backstackNavResult predResult
      surrConvert surrRestore blockResult
    { baseHooks with
      stepInvokeStatic := fun st cls method desc =>
        match bsResolveProg cls method desc with
        | some prog =>
          let nArgs := (Jvm.parseMethodParamTags desc).length
          if st.stack.length < nArgs then .inr none
          else
            let args := (st.stack.take nArgs).reverse
            let rest := st.stack.drop nArgs
            let subSt := initBsSt (bsLinearLocals 0 args) st.jvmHeap st.heap
            match Jvm.runJvmRes innerHooks subFuel prog subSt with
            | some (retVal, endSt) =>
              let stk' := if bsEndsWith desc ")V" then rest else retVal :: rest
              .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
        | none => baseHooks.stepInvokeStatic st cls method desc }

abbrev bsHooks : Jvm.JvmHooks BsExt BsHeap := mkBackstackStateHooks

private theorem bs_hiteZ (v : BsVal) (t e : Option BsVal) :
    bsHooks.iteZero? v t e =
      match bsHooks.isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [bsHooks, mkBackstackStateHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem bs_hiteNZ (v : BsVal) (t e : Option BsVal) :
    bsHooks.iteNonZero? v t e =
      match bsHooks.isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [bsHooks, mkBackstackStateHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem runJvm_step_areEqual_bs (hooks : Jvm.JvmHooks BsExt BsHeap)
    (hbeq : hooks.beqExt = bsBeqExt)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (st : BsState) (e1 e2 : BsExt) (rest : List BsVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext e2 :: .ext e1 :: rest) :
    Jvm.runJvm hooks (fuel + 1) prog st =
    Jvm.runJvm hooks fuel prog { st with pc := st.pc + 1, stack := .bool (e1 == e2) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  have h1 : (Jvm.JvmVal.ext e1).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; exact beq_self_eq_true e1
  have h2 : (Jvm.JvmVal.ext e2).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; exact beq_self_eq_true e2
  have hStep := Jvm.stepInstr_areEqual hooks (pc := pc) (a := .ext e1) (b := .ext e2)
    (stkRest := rest) (locs := locs) (jh := jh) (hp := hp) h1 h2
  rw [Jvm.runJvm, hinstr]
  dsimp only
  rw [hStep]
  simp only [Jvm.JvmVal.beqVal, hbeq, bsBeqExt]

/-! ### BackstackEntry proofs (8 programs) -/

theorem backstackEntry_clinit_equiv :
    Jvm.runJvm bsHooks 10 BackstackEntry_clinit_prog (initBsSt []) = some .unit := rfl

theorem backstackEntry_init_equiv (val prev : BsVal) (id : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [])
    ∃ endSt,
      Jvm.runJvmRes bsHooks 30 BackstackEntry_init_prog
        (initBsSt [(0, .heapRef addr), (1, val), (2, prev), (3, .ext (.uuid id))] h0) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "value" = some val ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "previous" = some prev ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "id" = some (.ext (.uuid id)) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- Covers `BackstackEntry.<init>$default` across masks `0`, `2`, and `4` (explicit id vs random UUID). -/
theorem backstackEntry_init_1_default_masks_equiv (val prev : BsVal) (id rand : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [])
    (∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (randomUuid := rand)) 30 BackstackEntry_init_1_prog
        (initBsSt [(0, .heapRef addr), (1, val), (2, prev), (3, .null), (4, .i32 4)] h0) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "value" = some val ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "previous" = some prev ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "id" = some (.ext (.uuid rand))) ∧
    (∃ endSt,
      Jvm.runJvmRes bsHooks 30 BackstackEntry_init_1_prog
        (initBsSt [(0, .heapRef addr), (1, val), (2, prev), (3, .ext (.uuid id)), (4, .i32 0)] h0) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "value" = some val ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "previous" = some prev ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "id" = some (.ext (.uuid id))) ∧
    (∃ endSt,
      Jvm.runJvmRes bsHooks 30 BackstackEntry_init_1_prog
        (initBsSt [(0, .heapRef addr), (1, val), (2, prev), (3, .ext (.uuid id)), (4, .i32 2)] h0) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap addr entryCls "id" = some (.ext (.uuid id))) :=
  ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

theorem backstackEntry_getValue_equiv (val prev : BsVal) (id : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("value", val), ("previous", prev), ("id", .ext (.uuid id))])
    Jvm.runJvm bsHooks 10 BackstackEntry_getValue_prog (initBsSt [(0, .heapRef addr)] h0) = some val := rfl

theorem backstackEntry_getPrevious_equiv (val prev : BsVal) (id : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("value", val), ("previous", prev), ("id", .ext (.uuid id))])
    Jvm.runJvm bsHooks 10 BackstackEntry_getPrevious_prog (initBsSt [(0, .heapRef addr)] h0) = some prev := rfl

theorem backstackEntry_getId_equiv (val prev : BsVal) (id : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("value", val), ("previous", prev), ("id", .ext (.uuid id))])
    Jvm.runJvm bsHooks 10 BackstackEntry_getId_prog (initBsSt [(0, .heapRef addr)] h0) = some (.ext (.uuid id)) := rfl

theorem backstackEntry_iterator_equiv (id : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("value", .str "v"), ("previous", .null), ("id", .ext (.uuid id))])
    ∃ itAddr endSt,
      Jvm.runJvmRes bsHooks 20 BackstackEntry_iterator_prog (initBsSt [(0, .heapRef addr)] h0) =
        some (.heapRef itAddr, endSt) :=
  ⟨2, _, rfl⟩

private def concatChars (s : String) (tail : String) : String :=
  s.toList.foldr (fun c acc => String.singleton c ++ acc) tail

private theorem concatChars_eq (s tail : String) : concatChars s tail = s ++ tail := by
  unfold concatChars
  have h : ∀ (cs : List Char) (t : String),
      cs.foldr (fun c acc => String.singleton c ++ acc) t = String.ofList cs ++ t := by
    intro cs
    induction cs with
    | nil => intro t; simp
    | cons c cs ih =>
      intro t
      rw [List.foldr, ih, ← String.append_assoc]
      congr 1
      apply String.ext
      simp only [String.toList_append, String.toList_ofList, String.toList_singleton, List.singleton_append]
  rw [h, String.ofList_toList]

theorem backstackEntry_toString_equiv (id val : String) :
    let (addr, h0) := ({} : Jvm.JvmHeap BsExt).alloc
      (.instance entryCls [("value", .str val), ("previous", .null), ("id", .ext (.uuid id))])
    Jvm.runJvm bsHooks 20 BackstackEntry_toString_prog (initBsSt [(0, .heapRef addr)] h0) =
      some (.str ("BackstackEntry(id=" ++ id ++ ", value=" ++ val ++ ", previous=null)")) := by
  change Jvm.runJvm bsHooks 20 BackstackEntry_toString_prog
    (initBsSt [(0, .heapRef 0)]
      { objects := #[.instance entryCls [("value", .str val), ("previous", .null), ("id", .ext (.uuid id))]] }) = _
  have hRun : Jvm.runJvm bsHooks 20 BackstackEntry_toString_prog
      (initBsSt [(0, .heapRef 0)]
        { objects := #[.instance entryCls [("value", .str val), ("previous", .null), ("id", .ext (.uuid id))]] }) =
      some (.str (concatChars "BackstackEntry(id="
        (id ++ concatChars ", value=" (val ++ concatChars ", previous=" ("null" ++ concatChars ")" ""))))) := rfl
  rw [hRun]
  simp [concatChars_eq, String.append_assoc]

/-! ### MutableBackstackNavigationControllerKt proofs (23 programs) -/

theorem controller_getCanNavigateBack_equiv :
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid "a"), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid "a"))])
     Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
       (initBsSt [(0, .heapRef cAddr)] h2) = some (.i32 0)) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null)])
     let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid "b")), ("previous", .heapRef e0)])
     let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid "a"), .heapRef e0), (.ext (.uuid "b"), .heapRef e1)]
     let (cAddr, h3) := h2.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid "b"))])
     Jvm.runJvm bsHooks 30 MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
       (initBsSt [(0, .heapRef cAddr)] h3) = some (.i32 1)) :=
  ⟨rfl, rfl⟩

/-- Verifies `withExpectedActor` for `null`, matching actor, and mismatched actor, asserting BOTH
the boolean return value AND `endSt.heap.blockInvoked`! -/
theorem controller_withExpectedActor_equiv :
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid "a"), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid "a"))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog
         (initBsSt [(0, .heapRef cAddr), (1, .null), (2, .ext (.fn2 "block"))] h2) =
         some (.i32 (if withExpectedActorModel "a" none then 1 else 0), endSt) ∧
       endSt.heap.blockInvoked = true) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid "a"), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid "a"))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog
         (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid "a")), (2, .ext (.fn2 "block"))] h2) =
         some (.i32 (if withExpectedActorModel "a" (some "a") then 1 else 0), endSt) ∧
       endSt.heap.blockInvoked = true) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid "a"), .heapRef e0)]
     let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid "a"))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 40 MutableBackstackNavigationControllerKt_withExpectedActor_prog
         (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid "b")), (2, .ext (.fn2 "block"))] h2) =
         some (.i32 (if withExpectedActorModel "a" (some "b") then 1 else 0), endSt) ∧
       endSt.heap.blockInvoked = false) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Verifies all `popUpTo`, `popUpToValue`, `navigate`, and `popBackstack` controller mutators
(dispatching `$default` and overload wrappers to their real lifted bytecode, covering masks `0` and `2`,
and asserting the resulting `currentEntryId` on every mutator). -/
theorem controller_popUpTo_and_navigate_equiv (curId nextId newId rand : String) :
    let (mAddr, h0) := allocMap {} "java/util/Map" #[]
    let (cAddr, h1) := h0.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid curId))])
    let hNav := mkBackstackStateHooks (randomUuid := rand) (backstackNavResult := nextId)
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid curId)), (2, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid curId)), (2, .i32 1), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpTo_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.uuid curId)), (2, .i32 1), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpToValue_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpToValue_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popUpToValue_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "pred")), (2, .i32 1), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "factory")), (2, .ext (.uuid newId))] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "factory")), (2, .null), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid rand))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_prog
        (initBsSt [(0, .heapRef cAddr), (1, .ext (.fn1 "factory")), (2, .ext (.uuid newId)), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .str "val"), (2, .ext (.uuid newId))] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .str "val"), (2, .null), (3, .i32 2)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid rand))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_navigate_default_1_prog
        (initBsSt [(0, .heapRef cAddr), (1, .str "val"), (2, .ext (.uuid newId)), (3, .i32 0)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid newId))) ∧
    (∃ endSt,
      Jvm.runJvmRes hNav 30 MutableBackstackNavigationControllerKt_popBackstack_prog
        (initBsSt [(0, .heapRef cAddr)] h1) = some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap cAddr ctrlCls "currentEntryId" = some (.ext (.uuid nextId))) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
   ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
   ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- Verifies both `true` and `false` branches of `popUpTo$lambda$0` (quantified over arbitrary `id1 id2 : String`),
as well as `popUpTo$lambda$1` and `navigate$lambda$0`. -/
theorem controller_lambdas_equiv (id1 id2 : String) (v : BsVal) (res : Bool) :
    (let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid id2))])
     Jvm.runJvm bsHooks 20 MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog
       (initBsSt [(0, .ext (.uuid id1)), (1, .heapRef eAddr)] h0) = some (.bool (id2 == id1))) ∧
    (let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("value", .str "v")])
     Jvm.runJvm (mkBackstackStateHooks (predResult := res)) 20
       MutableBackstackNavigationControllerKt_popUpTo_lambda_1_prog
       (initBsSt [(0, .ext (.fn1 "pred")), (1, .heapRef eAddr)] h0) = some (.i32 (if res then 1 else 0))) ∧
    (let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid id1))])
     Jvm.runJvm bsHooks 20 MutableBackstackNavigationControllerKt_navigate_lambda_0_prog
       (initBsSt [(0, v), (1, .heapRef eAddr)] h0) = some v) := by
  refine ⟨?_, ?_, rfl⟩
  · let h0 : Jvm.JvmHeap BsExt := { objects := #[.instance entryCls [("id", .ext (.uuid id2))]] }
    let st0 := initBsSt [(0, .ext (.uuid id1)), (1, .heapRef 0)] h0
    have hStep : ∀ k, Jvm.runJvm bsHooks (k + 6) MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog st0 =
        Jvm.runJvm bsHooks k MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog
          { st0 with pc := 6, stack := [.ext (.uuid id1), .ext (.uuid id2)] } := fun _ => rfl
    change Jvm.runJvm bsHooks 20 MutableBackstackNavigationControllerKt_popUpTo_lambda_0_prog st0 = _
    rw [hStep 14, runJvm_step_areEqual_bs bsHooks rfl 13 _ _ _ _ [] rfl rfl]
    change some (Jvm.JvmVal.bool (BsExt.uuid id2 == BsExt.uuid id1)) = _
    rfl
  · cases res <;> rfl

theorem controller_remember_helpers_equiv (id1 id2 : String) :
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     Jvm.runJvm bsHooks 25 MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_2_prog
       (initBsSt [(0, .heapRef sAddr)] h0) = some (.ext (.uuid id1))) ∧
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 25 MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_3_prog
         (initBsSt [(0, .heapRef sAddr), (1, .ext (.uuid id2))] h0) = some (.unit, endSt) ∧
       bsHeapGetField? endSt.jvmHeap sAddr "androidx/compose/runtime/MutableState" "value" = some (.ext (.uuid id2))) ∧
    (let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid id1))])
     let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef eAddr]
     ∃ sAddr endSt,
       Jvm.runJvmRes bsHooks 25 MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_1_0_prog
         (initBsSt [(0, .heapRef lAddr)] h1) = some (.heapRef sAddr, endSt) ∧
       bsHeapGetField? endSt.jvmHeap sAddr "androidx/compose/runtime/State" "value" = some (.ext (.uuid id1))) ∧
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     Jvm.runJvm bsHooks 15 MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_2_prog
       (initBsSt [(0, .heapRef sAddr)] h0) = some (.ext (.uuid id1))) ∧
    (let (sAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
     ∃ endSt,
       Jvm.runJvmRes bsHooks 15 MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_3_prog
         (initBsSt [(0, .heapRef sAddr), (1, .ext (.uuid id2))] h0) = some (.unit, endSt) ∧
       bsHeapGetField? endSt.jvmHeap sAddr "androidx/compose/runtime/MutableState" "value" = some (.ext (.uuid id2))) :=
  ⟨rfl, ⟨_, rfl, rfl⟩, ⟨3, _, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

private theorem mkBs_hiteZ (subFuel : Nat) (v : BsVal) (t e : Option BsVal) :
    (mkBackstackStateHooks (subFuel := subFuel)).iteZero? v t e =
      match (mkBackstackStateHooks (subFuel := subFuel)).isZero? v with | some true => t | some false => e | none => none := by
  dsimp [mkBackstackStateHooks, Jvm.JvmHooks.iteZero?, Jvm.JvmHooks.isZero?]
  cases hv : Jvm.JvmVal.asI32? v with
  | none => rfl
  | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl

private theorem mkBs_hiteNZ (subFuel : Nat) (v : BsVal) (t e : Option BsVal) :
    (mkBackstackStateHooks (subFuel := subFuel)).iteNonZero? v t e =
      match (mkBackstackStateHooks (subFuel := subFuel)).isZero? v with | some true => e | some false => t | none => none := by
  dsimp [mkBackstackStateHooks, Jvm.JvmHooks.iteNonZero?, Jvm.JvmHooks.isZero?]
  cases hv : Jvm.JvmVal.asI32? v with
  | none => rfl
  | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl

theorem controller_remember_main_equiv :
    let (eAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a"))])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef eAddr]
    (Jvm.runJvm (mkBackstackStateHooks (subFuel := 220)) 100
      MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_prog
      (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] h1) =
      some (.heapRef 9)) ∧
    (Jvm.runJvm (mkBackstackStateHooks (subFuel := 220)) 200
      MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
      (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h1) =
      some (.heapRef 8)) := by
  dsimp only [allocColl, Jvm.JvmHeap.alloc]
  constructor
  · exact Jvm.runJvm_of_runJvmValFast0 _ (mkBs_hiteZ 220) (mkBs_hiteNZ 220) _ _ _ _ rfl rfl
  · exact Jvm.runJvm_of_runJvmValFast0 _ (mkBs_hiteZ 220) (mkBs_hiteNZ 220) _ _ _ _ rfl rfl

/-! ### BackstackStateKt proofs (10 programs) -/

theorem backstackState_previous_equiv (idA _idB : String) :
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
     let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
     let (sAddr, h2) := h1.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
     Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog
       (initBsSt [(0, .heapRef sAddr)] h2) = some .null) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null)])
     let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid "b")), ("previous", .heapRef e0)])
     let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid "a"), .heapRef e0), (.ext (.uuid "b"), .heapRef e1)]
     let (sAddr, h3) := h2.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid "b"))])
     Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog
       (initBsSt [(0, .heapRef sAddr)] h3) = some (.ext (.uuid "a"))) ∧
    (let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null)])
     let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid "b")), ("previous", .heapRef e0)])
     let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid "a"), .heapRef e0), (.ext (.uuid "b"), .heapRef e1)]
     let (sAddr, h3) := h2.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid "b"))])
     Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntry_prog
       (initBsSt [(0, .heapRef sAddr)] h3) = some (.heapRef e0)) := by
  dsimp only [allocMap, Jvm.JvmHeap.alloc]
  refine ⟨?_,
    Jvm.runJvm_of_runJvmValFast0 _ (mkBs_hiteZ 120) (mkBs_hiteNZ 120) _ _ _ _ rfl rfl,
    Jvm.runJvm_of_runJvmValFast0 _ (mkBs_hiteZ 120) (mkBs_hiteNZ 120) _ _ _ _ rfl rfl⟩
  let h2 : Jvm.JvmHeap BsExt :=
    { objects := #[.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/Map" [("entries", .heapRef 1)],
        .instance bsStateCls [("entryMap", .heapRef 2), ("currentEntryId", .ext (.uuid idA))]] }
  let st0 := initBsSt [(0, .heapRef 3)] h2
  change Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog st0 = some .null
  have h0to5 : Jvm.runJvm bsHooks 30 BackstackStateKt_getPreviousEntryId_prog st0 =
      Jvm.runJvm bsHooks 25 BackstackStateKt_getPreviousEntryId_prog
        { st0 with pc := 5, stack := [.heapRef 3] } := rfl
  have hstep5 : Jvm.stepInstr bsHooks
      (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
        "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
      { st0 with pc := 5, stack := [.heapRef 3] } =
      .inl (some { st0 with pc := 6, stack := [.heapRef 0] }) := by
    have h5' : Jvm.stepInstr bsHooks
        (.invokestatic "com/alexvanyo/composelife/navigation/NavigationStateKt" "getCurrentEntry"
          "(Lcom/alexvanyo/composelife/navigation/NavigationState;)Lcom/alexvanyo/composelife/navigation/NavigationEntry;")
        { st0 with pc := 5, stack := [.heapRef 3] } =
        match mapLookup? #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idA)) with
        | some e => .inl (some { st0 with pc := 6, stack := [e] })
        | none => .inr none := rfl
    have hml : mapLookup? #[(.ext (.uuid idA), .heapRef 0)] (.ext (.uuid idA)) = some (.heapRef 0) := by
      simp [mapLookup?, bsValEq, BEq.beq, bsExtBeq]
    rw [h5', hml]
  rw [h0to5, Jvm.runJvm_nonbranch bsHooks 24 BackstackStateKt_getPreviousEntryId_prog _ _ rfl rfl, hstep5]
  rfl

theorem backstackState_remember_and_serializer_equiv :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    (Jvm.runJvm (mkBackstackStateHooks (subFuel := 180)) 100 BackstackStateKt_rememberBackstackMap_prog
      (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "ser")), (2, .ext (.composer 0)), (3, .i32 0), (4, .i32 0)] h1) =
      some (.heapRef 6)) ∧
    (Jvm.runJvm (mkBackstackStateHooks (subFuel := 180)) 150 BackstackStateKt_rememberBackstackMap_1_prog
      (initBsSt [(0, .heapRef lAddr), (1, .ext (.kser "mapSer")), (2, .ext (.composer 0)), (3, .i32 0)] h1) =
      some (.heapRef 5)) ∧
    (Jvm.runJvm bsHooks 30 BackstackStateKt_BackstackMapSerializer_prog
      (initBsSt [(0, .ext (.fn1 "conv"))] h1) = some (.heapRef 3)) ∧
    (Jvm.runJvm bsHooks 40 BackstackStateKt_BackstackMapSerializer_1_prog
      (initBsSt [(0, .ext (.fn1 "conv")), (1, .ext (.kser "ser"))] h1) = some (.heapRef 3)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem backstackState_rememberBackstackMap_lambda_1_0_equiv :
    let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")])
    let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
    ∃ mapAddr endSt,
      Jvm.runJvmRes bsHooks 120 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef lAddr)] h1) = some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid "a"), .heapRef e0)] := by
  have hfast :
      let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")])
      let (lAddr, h1) := allocColl h0 "java/util/List" #[.heapRef e0]
      ∃ mapAddr endSt,
        Jvm.runJvmResFast bsHooks 120 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog 0
          BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
          (initBsSt [(0, .heapRef lAddr)] h1) = some (.heapRef mapAddr, endSt) ∧
        getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid "a"), .heapRef e0)] :=
    ⟨4, _, rfl, rfl⟩
  dsimp only at hfast ⊢
  rcases hfast with ⟨mapAddr, endSt, hrun, hentries⟩
  exact ⟨mapAddr, endSt, Jvm.runJvmRes_of_runJvmResFast0 bsHooks 120 _ _ _ rfl hrun, hentries⟩

/-- Verifies recursive parent-before-child execution of `BackstackMapSerializer$lambda$0$0$addEntry`
on a 2-node chain (`root "a"` -> `child "b"`), starting from child `"b"`: proves `addEntry` recursively
invokes its own lifted bytecode on `"a"` first and emits `[surrogate("a", prev=null), surrogate("b", prev="a")]`. -/
theorem backstackMapSerializer_addEntry_chain_equiv :
    let (eRoot, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")])
    let (eChild, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid "b")), ("previous", .heapRef eRoot), ("value", .str "v1")])
    let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid "b"), .heapRef eChild), (.ext (.uuid "a"), .heapRef eRoot)]
    let (remAddr, h3) := allocColl h2 "java/util/Set" #[.ext (.uuid "b"), .ext (.uuid "a")]
    let (listAddr, h4) := allocColl h3 "java/util/List" #[]
    ∃ endSt s0 s1,
      Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog
        (initBsSt [(0, .heapRef remAddr), (1, .heapRef mAddr), (2, .heapRef listAddr), (3, .ext (.fn1 "conv")), (4, .ext (.uuid "b"))] h4) =
        some (.unit, endSt) ∧
      getColl? endSt.jvmHeap remAddr "java/util/Set" = some #[] ∧
      getColl? endSt.jvmHeap listAddr "java/util/List" = some #[.heapRef s0, .heapRef s1] ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "id" = some (.ext (.uuid "a")) ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "previousId" = some .null ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "surrogate" = some (.ext (.surrogate "v0")) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "id" = some (.ext (.uuid "b")) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "previousId" = some (.ext (.uuid "a")) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "surrogate" = some (.ext (.surrogate "v1")) ∧
      isTopologicallyOrdered [⟨"a", none, "v0"⟩, ⟨"b", some "a", "v1"⟩] = true := by
  exact ⟨_, 8, 9, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verifies `BackstackMapSerializer$lambda$0` on a child-first 2-node map (`b` before `a`),
dispatching to real recursive `addEntry` bytecode and asserting parent-before-child topological ordering! -/
theorem backstackMapSerializer_lambda_0_chain_equiv :
    let (eRoot, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid "a")), ("previous", .null), ("value", .str "v0")])
    let (eChild, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid "b")), ("previous", .heapRef eRoot), ("value", .str "v1")])
    let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid "b"), .heapRef eChild), (.ext (.uuid "a"), .heapRef eRoot)]
    ∃ listAddr endSt s0 s1,
      Jvm.runJvmRes bsHooks 80 BackstackStateKt_BackstackMapSerializer_lambda_0_prog
        (initBsSt [(0, .ext (.fn1 "conv")), (1, .heapRef mAddr)] h2) = some (.heapRef listAddr, endSt) ∧
      getColl? endSt.jvmHeap listAddr "java/util/List" = some #[.heapRef s0, .heapRef s1] ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "id" = some (.ext (.uuid "a")) ∧
      bsHeapGetField? endSt.jvmHeap s0 surrCls "previousId" = some .null ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "id" = some (.ext (.uuid "b")) ∧
      bsHeapGetField? endSt.jvmHeap s1 surrCls "previousId" = some (.ext (.uuid "a")) := by
  exact ⟨5, _, 8, 9, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verifies `BackstackMapSerializer$lambda$1` deserializes a topologically-ordered 2-node surrogate chain
(`root "a"` -> `child "b"`) into a map whose entries have the exact restored `value`, `id`, and `previous` pointers! -/
theorem backstackMapSerializer_lambda_1_equiv :
    let (s0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance surrCls [("id", .ext (.uuid "a")), ("previousId", .null), ("surrogate", .ext (.surrogate "v0"))])
    let (s1, h1) := h0.alloc (.instance surrCls [("id", .ext (.uuid "b")), ("previousId", .ext (.uuid "a")), ("surrogate", .ext (.surrogate "v1"))])
    let (listAddr, h2) := allocColl h1 "java/util/List" #[.heapRef s0, .heapRef s1]
    ∃ mapAddr endSt e0 e1,
      Jvm.runJvmRes bsHooks 120 BackstackStateKt_BackstackMapSerializer_lambda_1_prog
        (initBsSt [(0, .heapRef listAddr)] h2) = some (.heapRef mapAddr, endSt) ∧
      getMapEntries? endSt.jvmHeap mapAddr = some #[(.ext (.uuid "a"), .heapRef e0), (.ext (.uuid "b"), .heapRef e1)] ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "id" = some (.ext (.uuid "a")) ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "value" = some (.str "v0") ∧
      bsHeapGetField? endSt.jvmHeap e0 entryCls "previous" = some .null ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "id" = some (.ext (.uuid "b")) ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "value" = some (.str "v1") ∧
      bsHeapGetField? endSt.jvmHeap e1 entryCls "previous" = some (.heapRef e0) := by
  exact ⟨5, _, 7, 8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navigation.KotlinJvmVerification
