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
open Jvm (setLocal)

set_option maxRecDepth 4000

/-- Captured values preserved by `LambdaMetafactory` in `:navigation`. -/
inductive BsCap where
  | none
  | str (s : String)
  | uuid (id : String)
  | fn1 (tag : String)
  | kfn (tag : String)
  | heapRef (addr : Nat)
  | i32 (n : UInt32)
  | null
  deriving DecidableEq, Repr, Inhabited

/-- Typed domain extension values for `BackstackEntry`, `MutableBackstackNavigationControllerKt`,
and `BackstackStateKt` (eliminating raw `.str _` conflation). -/
inductive BsExt where
  | uuid (id : String)
  | fn0 (tag : String) (caps : List BsCap := [])
  | fn1 (tag : String) (caps : List BsCap := [])
  | fn2 (tag : String) (caps : List BsCap := [])
  | kfn (tag : String) (caps : List BsCap := [])
  | kser (tag : String)
  | serialDesc (name : String) (inner : String)
  | saver (tag : String)
  | surrogate (val : String)
  | composer (id : Nat)
  | composerEmpty
  | companion (cls : String)
  | seqScope
  | coroutineSuspended
  | unitVal
  | continuation
  | encoder (tag : String)
  | decoder (tag : String)
  deriving DecidableEq, Repr, Inhabited

def bsExtBeq : BsExt → BsExt → Bool
  | .uuid a, .uuid b => a == b
  | .fn0 a ca, .fn0 b cb => a == b && ca == cb
  | .fn1 a ca, .fn1 b cb => a == b && ca == cb
  | .fn2 a ca, .fn2 b cb => a == b && ca == cb
  | .kfn a ca, .kfn b cb => a == b && ca == cb
  | .kser a, .kser b => a == b
  | .serialDesc n1 i1, .serialDesc n2 i2 => n1 == n2 && i1 == i2
  | .saver a, .saver b => a == b
  | .surrogate a, .surrogate b => a == b
  | .composer a, .composer b => a == b
  | .composerEmpty, .composerEmpty => true
  | .companion a, .companion b => a == b
  | .seqScope, .seqScope => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .unitVal, .unitVal => true
  | .continuation, .continuation => true
  | .encoder a, .encoder b => a == b
  | .decoder a, .decoder b => a == b
  | _, _ => false

instance : BEq BsExt := ⟨bsExtBeq⟩

instance : ReflBEq BsExt where
  rfl {a} := by
    have hCap : ∀ (cs : List BsCap), cs.beq cs = true := fun cs => by
      induction cs with
      | nil => rfl
      | cons c cs ih => simp [List.beq, ih]
    cases a <;> simp [BEq.beq, bsExtBeq, hCap]

/-- Recorded arguments passed to `BackstackNavigationKt.{popUpTo, navigate, popBackstack}`. -/
inductive NavCallRecord where
  | popUpTo (mapAddr : Nat) (currentEntryId : String) (predTag : String) (predCaps : List BsCap) (inclusive : Bool)
  | navigate (mapAddr : Nat) (currentEntryId : String) (factoryTag : String) (factoryCaps : List BsCap) (newId : String)
  | popBackstack (mapAddr : Nat) (currentEntryId : String)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state tracking `withExpectedActor` callback execution, Compose slot table,
and recorded `BackstackNavigationKt` mutator calls with all arguments and lambda captures. -/
structure BsHeap where
  blockInvoked : Bool := false
  blockInvokedArgs : Option (Jvm.JvmVal BsExt × Jvm.JvmVal BsExt) := none
  rememberedSlots : List (Jvm.JvmVal BsExt) := []
  writtenRemembered : List (Jvm.JvmVal BsExt) := []
  lastNavCall : Option NavCallRecord := none
  restoredPrevs : List (String × Jvm.JvmVal BsExt) := []
  yieldedEntries : List (Jvm.JvmVal BsExt) := []
  serializedPayloads : List (String × String × Jvm.JvmVal BsExt) := []
  deriving Inhabited

abbrev BsVal := Jvm.JvmVal BsExt
abbrev BsState := Jvm.JvmState BsExt BsHeap

abbrev entryCls : String := "com/alexvanyo/composelife/navigation/BackstackEntry"
abbrev surrCls : String := "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate"
private abbrev navStateCls : String := "com/alexvanyo/composelife/navigation/NavigationState"
abbrev ctrlCls : String := "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController"
abbrev bsStateCls : String := "com/alexvanyo/composelife/navigation/BackstackState"

def bsExtEqualsModeled : BsExt → Bool
  | .uuid _ | .composerEmpty | .companion _
  | .coroutineSuspended | .unitVal => true
  | _ => false

def bsBeqExt (a b : BsExt) : Bool :=
  bsExtEqualsModeled a && bsExtEqualsModeled b && (a == b)

def bsBeqRefExt : BsExt → BsExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .coroutineSuspended, .coroutineSuspended => some true
  | .unitVal, .unitVal => some true
  | .coroutineSuspended, .unitVal | .unitVal, .coroutineSuspended => some false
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
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1",
      "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1",
      "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda" => true
  | "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1",
      "kotlinx/serialization/KSerializer" => true
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController" => true
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "com/alexvanyo/composelife/navigation/BackstackState" => true
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "com/alexvanyo/composelife/navigation/NavigationState" => true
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

def bsHeapSetField? (h : Jvm.JvmHeap BsExt) (addr : Nat) (cls field : String) (v : BsVal) : Option (Jvm.JvmHeap BsExt) :=
  match h.get? addr with
  | some obj =>
    match obj.setField bsIsSubtype cls field v with
    | some obj' => some (bsSetHeapAt h addr obj')
    | none => none
  | none => none

/-- Fail-closed structural equality for `Map`/`Set` hooks in `BackstackHooks`: guarded by
`JvmVal.equalsModeled` so unmodeled heap refs, closures, and interfaces fail closed (`none`). -/
def bsValEq? (jh : Jvm.JvmHeap BsExt) (a b : BsVal) : Option Bool :=
  if a.equalsModeled jh bsExtEqualsModeled && b.equalsModeled jh bsExtEqualsModeled then
    some (Jvm.JvmVal.beqVal bsBeqExt a b)
  else
    none

def bsListAnyEqAux? (jh : Jvm.JvmHeap BsExt) : List BsVal → BsVal → Option Bool
  | [], _ => some false
  | x :: xs, elem =>
    match bsValEq? jh x elem with
    | some true => some true
    | some false => bsListAnyEqAux? jh xs elem
    | none => none

def bsListAnyEq? (jh : Jvm.JvmHeap BsExt) (xs : List BsVal) (elem : BsVal) : Option Bool :=
  if !elem.equalsModeled jh bsExtEqualsModeled then none
  else bsListAnyEqAux? jh xs elem

def bsListFilterNeqAux? (jh : Jvm.JvmHeap BsExt) : List BsVal → BsVal → Option (List BsVal)
  | [], _ => some []
  | x :: xs, elem =>
    match bsValEq? jh x elem, bsListFilterNeqAux? jh xs elem with
    | some true, some rest => some rest
    | some false, some rest => some (x :: rest)
    | _, _ => none

def bsListFilterNeq? (jh : Jvm.JvmHeap BsExt) (xs : List BsVal) (elem : BsVal) : Option (List BsVal) :=
  if !elem.equalsModeled jh bsExtEqualsModeled then none
  else bsListFilterNeqAux? jh xs elem

def bsListDedupAux? (jh : Jvm.JvmHeap BsExt) (acc : List BsVal) : List BsVal → Option (List BsVal)
  | [] => some acc
  | x :: xs =>
    match bsListAnyEq? jh acc x with
    | some true => bsListDedupAux? jh acc xs
    | some false => bsListDedupAux? jh (acc ++ [x]) xs
    | none => none

def bsListDedup? (jh : Jvm.JvmHeap BsExt) (xs : List BsVal) : Option (List BsVal) :=
  bsListDedupAux? jh [] xs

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

def mapLookupList? (jh : Jvm.JvmHeap BsExt) : List (BsVal × BsVal) → BsVal → Option (Option BsVal)
  | [], _ => some none
  | (k, v) :: rest, key =>
    match bsValEq? jh k key with
    | some true => some (some v)
    | some false => mapLookupList? jh rest key
    | none => none

def mapLookup? (jh : Jvm.JvmHeap BsExt) (entries : Array (BsVal × BsVal)) (key : BsVal) :
    Option (Option BsVal) :=
  if !key.equalsModeled jh bsExtEqualsModeled then none
  else mapLookupList? jh entries.toList key

def mapFilterEntries? (jh : Jvm.JvmHeap BsExt) (key : BsVal) : List BsVal → Option (List BsVal)
  | [] => some []
  | v :: rest =>
    match v with
    | .pair k _ =>
      match bsValEq? jh k key, mapFilterEntries? jh key rest with
      | some true, some xs => some xs
      | some false, some xs => some (v :: xs)
      | _, _ => none
    | _ =>
      match mapFilterEntries? jh key rest with
      | some xs => some (v :: xs)
      | none => none

def mapPut? (h : Jvm.JvmHeap BsExt) (addr : Nat) (key val : BsVal) : Option (Jvm.JvmHeap BsExt) :=
  if !key.equalsModeled h bsExtEqualsModeled then none
  else
    match bsHeapGetField? h addr "java/util/Map" "entries" with
    | some (.heapRef arrAddr) =>
      match h.get? arrAddr with
      | some (.objArray cls elems) =>
        match mapFilterEntries? h key elems.toList with
        | some filtered => some (bsSetHeapAt h arrAddr (.objArray cls (Array.mk (filtered ++ [.pair key val]))))
        | none => none
      | _ => none
    | _ => none

def mapPutAll? (h : Jvm.JvmHeap BsExt) (addr : Nat) : List (BsVal × BsVal) → Option (Jvm.JvmHeap BsExt)
  | [] => some h
  | (k, v) :: rest =>
    match mapPut? h addr k v with
    | some h' => mapPutAll? h' addr rest
    | none => none

def initBsSt (locals : List (Nat × BsVal))
    (h : Jvm.JvmHeap BsExt := {}) (hp : BsHeap := {}) : BsState :=
  Jvm.initJvmState locals (.i32 0) hp h

/-- Resolves intra-module static calls to `(prog, nArgs, isVoid)` directly without runtime
string-parsing of JVM descriptors in kernel WHNF. -/
def bsResolveProg (cls method desc : String) : Option (List Jvm.JvmInstr × Nat × Bool) :=
  match cls, method, desc with
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "BackstackMapSerializer$lambda$0$0$addEntry",
      "(Ljava/util/Set;Ljava/util/Map;Ljava/util/List;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V" =>
    some (BackstackStateKt_BackstackMapSerializer_lambda_0_0_addEntry_prog, 5, true)
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "getPreviousEntryId",
      "(Lcom/alexvanyo/composelife/navigation/BackstackState;)Lkotlin/uuid/Uuid;" =>
    some (BackstackStateKt_getPreviousEntryId_prog, 1, false)
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "BackstackMapSerializer",
      "(Lkotlin/jvm/functions/Function1;Lkotlinx/serialization/KSerializer;)Lkotlinx/serialization/KSerializer;" =>
    some (BackstackStateKt_BackstackMapSerializer_1_prog, 2, false)
  | "com/alexvanyo/composelife/navigation/BackstackStateKt",
      "rememberBackstackMap",
      "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;" =>
    some (BackstackStateKt_rememberBackstackMap_1_prog, 4, false)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "rememberMutableBackstackNavigationController",
      "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;" =>
    some (MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog, 4, false)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "rememberMutableBackstackNavigationController$lambda$2",
      "(Landroidx/compose/runtime/MutableState;)Lkotlin/uuid/Uuid;" =>
    some (MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_2_prog, 1, false)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "rememberMutableBackstackNavigationController$lambda$3",
      "(Landroidx/compose/runtime/MutableState;Lkotlin/uuid/Uuid;)V" =>
    some (MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_3_prog, 2, true)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "access$rememberMutableBackstackNavigationController$lambda$2",
      "(Landroidx/compose/runtime/MutableState;)Lkotlin/uuid/Uuid;" =>
    some (MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_2_prog, 1, false)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "access$rememberMutableBackstackNavigationController$lambda$3",
      "(Landroidx/compose/runtime/MutableState;Lkotlin/uuid/Uuid;)V" =>
    some (MutableBackstackNavigationControllerKt_access_rememberMutableBackstackNavigationController_lambda_3_prog, 2, true)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popUpTo",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;Z)V" =>
    some (MutableBackstackNavigationControllerKt_popUpTo_prog, 3, true)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popUpTo",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/uuid/Uuid;Z)V" =>
    some (MutableBackstackNavigationControllerKt_popUpTo_1_prog, 3, true)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "popUpToValue",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;Z)V" =>
    some (MutableBackstackNavigationControllerKt_popUpToValue_prog, 3, true)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "navigate",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)V" =>
    some (MutableBackstackNavigationControllerKt_navigate_prog, 3, true)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt",
      "navigate",
      "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Ljava/lang/Object;Lkotlin/uuid/Uuid;)V" =>
    some (MutableBackstackNavigationControllerKt_navigate_1_prog, 3, true)
  | _, _, _ => none

private def bsLinearLocals (idx : Nat) : List BsVal → List (Nat × BsVal)
  | [] => []
  | v :: vs => (idx, v) :: bsLinearLocals (idx + 1) vs

abbrev iterCls : String :=
  "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1"

abbrev surrSerCls : String :=
  "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1"

abbrev ctrlImplCls : String :=
  "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1"

/-- Resolves inner-class constructors (`invokespecial <init>`) to real lifted bytecode. -/
def bsResolveSpecialProg (cls method desc : String) : Option (List Jvm.JvmInstr × Nat) :=
  match cls, method, desc with
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1", "<init>",
      "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;Lkotlin/coroutines/Continuation;)V" =>
    some (BackstackEntry_iterator_1_init_prog, 2)
  | "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1",
      "<init>",
      "(Ljava/lang/String;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)V" =>
    some (BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_init_prog, 4)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "<init>", "(Ljava/util/Map;Landroidx/compose/runtime/MutableState;)V" =>
    some (MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_init_prog, 2)
  | _, _, _ => none

/-- Resolves inner-class virtual methods (`invokevirtual`) to real lifted bytecode. -/
def bsResolveVirtualProg (cls method desc : String) : Option (List Jvm.JvmInstr × Nat × Bool) :=
  match cls, method, desc with
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1", "create",
      "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =>
    some (BackstackEntry_iterator_1_create_prog, 2, false)
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1", "invokeSuspend",
      "(Ljava/lang/Object;)Ljava/lang/Object;" =>
    some (BackstackEntry_iterator_1_invokeSuspend_prog, 1, false)
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1", "invoke",
      "(Lkotlin/sequences/SequenceScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
    some (BackstackEntry_iterator_1_invoke_prog, 2, false)
  | _, _, _ => none

/-- Resolves inner-class interface overrides (`invokeinterface` by dynamic class) to real lifted bytecode. -/
def bsResolveInterfaceProg (objCls method desc : String) : Option (List Jvm.JvmInstr × Nat × Bool) :=
  match objCls, method, desc with
  | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1", "invoke",
      "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" =>
    some (BackstackEntry_iterator_1_invoke_1_prog, 2, false)
  | "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1",
      "getDescriptor", "()Lkotlinx/serialization/descriptors/SerialDescriptor;" =>
    some (BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_getDescriptor_prog, 0, false)
  | "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1",
      "serialize", "(Lkotlinx/serialization/encoding/Encoder;Ljava/lang/Object;)V" =>
    some (BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_serialize_prog, 2, true)
  | "com/alexvanyo/composelife/navigation/BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1",
      "deserialize", "(Lkotlinx/serialization/encoding/Decoder;)Ljava/lang/Object;" =>
    some (BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_deserialize_prog, 1, false)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "getEntryMap", "()Ljava/util/Map;" =>
    some (MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_getEntryMap_prog, 0, false)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "getCurrentEntryId", "()Lkotlin/uuid/Uuid;" =>
    some (MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_getCurrentEntryId_prog, 0, false)
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1",
      "setCurrentEntryId", "(Lkotlin/uuid/Uuid;)V" =>
    some (MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_setCurrentEntryId_prog, 1, true)
  | _, _, _ => none

private def valToBsCap : BsVal → BsCap
  | .str s => .str s
  | .ext (.uuid id) => .uuid id
  | .ext (.fn1 tag _) => .fn1 tag
  | .ext (.kfn tag _) => .kfn tag
  | .heapRef addr => .heapRef addr
  | .i32 n => .i32 n
  | .null => .null
  | _ => .none

/-- Base (depth-0) hooks for `BackstackEntry`, `MutableBackstackNavigationControllerKt`,
and `BackstackStateKt` with typed `BsExt`, real `coerceAtLeast`/`mapCapacity`/`Set.remove`/`Map.put`,
distinct `Composer.Empty`, capture-preserving descriptor-parsed `LambdaMetafactory`, and full argument
recording on `BackstackNavigationKt` calls. -/
def mkBsBaseHooks
    (randomUuid : String := "rand-uuid")
    (backstackNavResult : String := "next-id")
    (predResult : Bool := true)
    (surrConvert : BsVal → BsVal := fun v => match v with | .str s => .ext (.surrogate s) | _ => .ext (.surrogate "s"))
    (surrRestore : BsVal → BsVal → BsVal := fun s _ => match s with | .ext (.surrogate v) => .str v | _ => s)
    (blockResult : BsVal := .ext .unitVal)
    (predFn : BsVal → Bool := fun _ => predResult)
    (changedInstanceResult : Bool := false)
    (deserVal : BsVal := .ext (.surrogate "decoded")) :
    Jvm.JvmHooks BsExt BsHeap := {
    beqExt := bsBeqExt
    beqRefExt := bsBeqRefExt
    extDisjointFromHeap := fun | .composerEmpty => true | _ => false
    isSubtypeOf := bsIsSubtype
    formatConcatArgExt := fun _jh _hp v =>
      match v with
      | .ext (.uuid id) => some id
      | _ => none
    checkInstanceOf := fun cls v =>
      match cls, v with
      | "kotlin/uuid/Uuid", .ext (.uuid _) => true
      | "java/lang/Boolean", .boxedBool _ => true
      | "kotlin/jvm/functions/Function0", .ext (.fn0 _ _) => true
      | "kotlin/jvm/functions/Function1", .ext (.fn1 _ _) => true
      | "kotlin/jvm/functions/Function1", .ext (.kfn _ _) => true
      | "kotlin/jvm/functions/Function2", .ext (.fn2 _ _) => true
      | "kotlin/reflect/KFunction", .ext (.kfn _ _) => true
      | "kotlinx/serialization/KSerializer", .ext (.kser _) => true
      | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDesc _ _) => true
      | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => true
      | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => true
      | "kotlin/sequences/SequenceScope", .ext .seqScope => true
      | "kotlin/coroutines/Continuation", .ext .continuation => true
      | "com/alexvanyo/composelife/navigation/BackstackValueSurrogate", .ext (.surrogate _) => true
      | "androidx/compose/runtime/Composer", .ext (.composer _) => true
      | "androidx/compose/runtime/saveable/Saver", .ext (.saver _) => true
      | "kotlin/Unit", .ext .unitVal => true
      | "java/lang/Object", .ext _ => true
      | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
    checkCast := fun cls v =>
      match cls, v with
      | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
      | "java/lang/Boolean", .boxedBool _ => some v
      | "kotlin/jvm/functions/Function0", .ext (.fn0 _ _) => some v
      | "kotlin/jvm/functions/Function1", .ext (.fn1 _ _) => some v
      | "kotlin/jvm/functions/Function1", .ext (.kfn _ _) => some v
      | "kotlin/jvm/functions/Function2", .ext (.fn2 _ _) => some v
      | "kotlin/reflect/KFunction", .ext (.kfn _ _) => some v
      | "kotlinx/serialization/KSerializer", .ext (.kser _) => some v
      | "kotlinx/serialization/descriptors/SerialDescriptor", .ext (.serialDesc _ _) => some v
      | "kotlinx/serialization/encoding/Encoder", .ext (.encoder _) => some v
      | "kotlinx/serialization/encoding/Decoder", .ext (.decoder _) => some v
      | "kotlin/sequences/SequenceScope", .ext .seqScope => some v
      | "kotlin/coroutines/Continuation", .ext .continuation => some v
      | "com/alexvanyo/composelife/navigation/BackstackValueSurrogate", .ext (.surrogate _) => some v
      | "kotlin/Unit", .ext .unitVal => some v
      | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
    resolveStatic := fun _st cls field _desc =>
      match cls, field with
      | "kotlin/uuid/Uuid", "Companion" => some (.ext (.companion "kotlin/uuid/Uuid$Companion"))
      | "kotlin/Unit", "INSTANCE" => some (.ext .unitVal)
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
      | "com/alexvanyo/composelife/navigation/BackstackEntry$iterator$1" =>
        let (addr, h') := st.jvmHeap.alloc (.instance cls [("label", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
      | _ =>
        let (addr, h') := st.jvmHeap.alloc (.instance cls [])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    stepInvokeDynamic := fun st name bsmArg desc =>
      match name, desc, st.stack with
      | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg []) :: rest })
      | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function1;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 bsmArg []) :: rest })
      | "LambdaMetafactory", "(Ljava/util/List;)Lkotlin/jvm/functions/Function0;", cap0 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg [valToBsCap cap0]) :: rest })
      | "LambdaMetafactory", "(Lkotlin/uuid/Uuid;)Lkotlin/jvm/functions/Function1;", cap0 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 bsmArg [valToBsCap cap0]) :: rest })
      | "LambdaMetafactory", "(Lkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function1;", cap0 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 bsmArg [valToBsCap cap0]) :: rest })
      | "LambdaMetafactory", "(Ljava/lang/Object;)Lkotlin/jvm/functions/Function1;", cap0 :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 bsmArg [valToBsCap cap0]) :: rest })
      | _, _, _ => .inr none
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
        match msg, st.jvmHeap.get? addr with
        | .str _, some (.instance "java/lang/IllegalArgumentException" _)
        | .null, some (.instance "java/lang/IllegalArgumentException" _) =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "java/util/LinkedHashMap", "<init>", "(I)V", cap :: .heapRef addr :: rest =>
        match cap.asI32?, st.jvmHeap.get? addr with
        | some c, some (.instance "java/util/LinkedHashMap" _) =>
          if !c.toBitVec.slt 0#32 then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntry", "<init>",
          "(Ljava/lang/Object;Lcom/alexvanyo/composelife/navigation/BackstackEntry;Lkotlin/uuid/Uuid;)V",
          .ext (.uuid id) :: prev :: val :: .heapRef addr :: rest =>
        match bsHeapSetField? st.jvmHeap addr entryCls "value" val with
        | some h1 =>
          match bsHeapSetField? h1 addr entryCls "previous" prev with
          | some h2 =>
            match bsHeapSetField? h2 addr entryCls "id" (.ext (.uuid id)) with
            | some h3 => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
            | none => .inr none
          | none => .inr none
        | none => .inr none
      | "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda", "<init>",
          "(ILkotlin/coroutines/Continuation;)V", _ :: .i32 _ :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if bsIsSubtype objCls "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda" then
            .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _ => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackEntrySurrogate", "<init>",
          "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
          surr :: prevId :: id :: .heapRef addr :: rest =>
        match bsHeapSetField? st.jvmHeap addr surrCls "id" id with
        | some h1 =>
          match bsHeapSetField? h1 addr surrCls "previousId" prevId with
          | some h2 =>
            match bsHeapSetField? h2 addr surrCls "surrogate" surr with
            | some h3 => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
            | none => .inr none
          | none => .inr none
        | none => .inr none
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
        match getMapEntries? st.jvmHeap srcMap,
              bsHeapGetField? st.jvmHeap dstMap "androidx/compose/runtime/snapshots/SnapshotStateMap" "entries" with
        | some entries, some (.heapRef _) =>
          match mapPutAll? st.jvmHeap dstMap entries.toList with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        | _, _ => .inr none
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
      | "kotlin/sequences/SequenceScope", "yield",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _ :: elem :: .ext .seqScope :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext .unitVal :: rest
          heap := { st.heap with yieldedEntries := st.heap.yieldedEntries ++ [elem] } })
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
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if changedInstanceResult then 1 else 0) :: rest })
      | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", .heapRef sAddr :: rest =>
        match bsHeapGetField? st.jvmHeap sAddr "androidx/compose/runtime/State" "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V", v :: .heapRef sAddr :: rest =>
        match bsHeapSetField? st.jvmHeap sAddr "androidx/compose/runtime/MutableState" "value" v with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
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
          "(Lkotlin/uuid/Uuid;)V", .ext (.uuid id) :: .heapRef addr :: rest =>
        match bsHeapSetField? st.jvmHeap addr ctrlCls "currentEntryId" (.ext (.uuid id)) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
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
          match mapLookup? st.jvmHeap entries key with
          | some optV => .inl (some { st with pc := st.pc + 1, stack := optV.getD .null :: rest })
          | none => .inr none
        | none => .inr none
      | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          val :: key :: .heapRef mapAddr :: rest =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some entries =>
          match mapLookup? st.jvmHeap entries key, mapPut? st.jvmHeap mapAddr key val with
          | some prevOpt, some h' =>
            .inl (some { st with pc := st.pc + 1, stack := prevOpt.getD .null :: rest, jvmHeap := h' })
          | _, _ => .inr none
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
          match bsListAnyEq? st.jvmHeap elems.toList elem with
          | some found => .inl (some { st with pc := st.pc + 1, stack := .i32 (if found then 1 else 0) :: rest })
          | none => .inr none
        | none => .inr none
      | "java/util/Set", "remove", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
        match getColl? st.jvmHeap addr "java/util/Set" with
        | some elems =>
          match bsListAnyEq? st.jvmHeap elems.toList elem, bsListFilterNeq? st.jvmHeap elems.toList elem with
          | some present, some filtered =>
            let h' := setColl st.jvmHeap addr "java/util/Set" (Array.mk filtered)
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if present then 1 else 0) :: rest, jvmHeap := h' })
          | _, _ => .inr none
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
          arg :: .ext (.fn1 tag _) :: rest =>
        if tag == "pred" then
          .inl (some { st with pc := st.pc + 1, stack := .boxedBool (predFn arg) :: rest })
        else if tag == "fromSurr" then
          .inl (some { st with pc := st.pc + 1, stack := surrRestore arg .null :: rest })
        else if tag == "conv" || tag == "toSurr" then
          .inl (some { st with pc := st.pc + 1, stack := surrConvert arg :: rest })
        else .inr none
      | "kotlinx/serialization/KSerializer", "getDescriptor",
          "()Lkotlinx/serialization/descriptors/SerialDescriptor;", .ext (.kser tag) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDesc tag tag) :: rest })
      | "kotlinx/serialization/KSerializer", "serialize",
          "(Lkotlinx/serialization/encoding/Encoder;Ljava/lang/Object;)V",
          val :: .ext (.encoder encTag) :: .ext (.kser tag) :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with serializedPayloads := st.heap.serializedPayloads ++ [(tag, encTag, val)] } })
      | "kotlinx/serialization/KSerializer", "deserialize",
          "(Lkotlinx/serialization/encoding/Decoder;)Ljava/lang/Object;",
          .ext (.decoder _) :: .ext (.kser _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := deserVal :: rest })
      | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          arg2 :: arg1 :: .ext (.fn2 _ _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := blockResult :: rest
          heap := { st.heap with blockInvoked := true, blockInvokedArgs := some (arg1, arg2) } })
      | "com/alexvanyo/composelife/navigation/BackstackValueSurrogate", "createFromSurrogate",
          "(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/Object;",
          prev :: .ext (.surrogate s) :: rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := surrRestore (.ext (.surrogate s)) prev :: rest
          heap := { st.heap with restoredPrevs := st.heap.restoredPrevs ++ [(s, prev)] } })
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
            | some entries =>
              match mapLookup? st.jvmHeap entries curId with
              | some (some e) => some e
              | _ => none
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
          vIncl :: .ext (.fn1 predTag predCaps) :: .ext (.uuid curId) :: .heapRef mapAddr :: rest =>
        match vIncl.asI32? with
        | some incl =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.uuid backstackNavResult) :: rest
            heap := { st.heap with lastNavCall := some (.popUpTo mapAddr curId predTag predCaps (incl != 0)) }
          })
        | none => .inr none
      | "com/alexvanyo/composelife/navigation/BackstackNavigationKt", "navigate",
          "(Ljava/util/Map;Lkotlin/uuid/Uuid;Lkotlin/jvm/functions/Function1;Lkotlin/uuid/Uuid;)Lkotlin/uuid/Uuid;",
          .ext (.uuid id) :: .ext (.fn1 fTag fCaps) :: .ext (.uuid curId) :: .heapRef mapAddr :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.uuid id) :: rest
          heap := { st.heap with lastNavCall := some (.navigate mapAddr curId fTag fCaps id) }
        })
      | "com/alexvanyo/composelife/navigation/BackstackNavigationKt", "popBackstack",
          "(Ljava/util/Map;Lkotlin/uuid/Uuid;)Lkotlin/uuid/Uuid;",
          .ext (.uuid curId) :: .heapRef mapAddr :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.uuid backstackNavResult) :: rest
          heap := { st.heap with lastNavCall := some (.popBackstack mapAddr curId) }
        })
      | "kotlin/collections/CollectionsKt", "createListBuilder", "()Ljava/util/List;", rest =>
        let (addr, h') := allocColl st.jvmHeap "java/util/List" #[]
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "kotlin/collections/CollectionsKt", "build", "(Ljava/util/List;)Ljava/util/List;", .heapRef l :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef l :: rest })
      | "kotlin/collections/CollectionsKt", "toMutableSet", "(Ljava/lang/Iterable;)Ljava/util/Set;", .heapRef s :: rest =>
        match getColl? st.jvmHeap s "java/lang/Iterable" with
        | some elems =>
          match bsListDedup? st.jvmHeap elems.toList with
          | some dedup =>
            let (setAddr, h') := allocColl st.jvmHeap "java/util/Set" (Array.mk dedup)
            .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest, jvmHeap := h' })
          | none => .inr none
        | none => .inr none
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
          match mapLookup? st.jvmHeap entries key with
          | some (some v) => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | _ => .inr none
        | none => .inr none
      | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", .ext .unitVal :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlinx/serialization/descriptors/SerialDescriptorsKt", "SerialDescriptor",
          "(Ljava/lang/String;Lkotlinx/serialization/descriptors/SerialDescriptor;)Lkotlinx/serialization/descriptors/SerialDescriptor;",
          .ext (.serialDesc _ inner) :: .str name :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.serialDesc name inner) :: rest })
      | _, _, _, _ => .inr none
  }

def bsSerOk (jh : Jvm.JvmHeap BsExt) (serVal : BsVal) : Bool :=
  match serVal with
  | .ext (.kser _) => true
  | .heapRef serAddr =>
    match jh.get? serAddr with
    | some (.instance objCls _) => bsIsSubtype objCls "kotlinx/serialization/KSerializer"
    | _ => false
  | _ => false

private def stepRememberFallback (baseHooks : Jvm.JvmHooks BsExt BsHeap) (subFuel : Nat)
    (restoredMap? : Option BsVal := none) (restoredState? : Option BsVal := none)
    (st : BsState) (cls method desc : String) : Sum (Option BsState) (Option BsVal) :=
  match cls, method, desc, st.stack with
  | "androidx/compose/runtime/saveable/RememberSerializableKt", "rememberSerializable",
      "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
      _ :: _ :: .ext (.composer _) :: .ext (.fn0 tag caps) :: _ :: serVal :: _ :: rest =>
    if !bsSerOk st.jvmHeap serVal then .inr none
    else if tag == "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.rememberBackstackMap$lambda$1$0:(Ljava/util/List;)Ljava/util/Map;" then
      match restoredMap? with
      | some mv => .inl (some { st with pc := st.pc + 1, stack := mv :: rest })
      | none =>
        match caps with
        | [.heapRef listAddr] =>
          let subSt := initBsSt [(0, .heapRef listAddr)] st.jvmHeap st.heap
          match Jvm.runJvmRes baseHooks subFuel BackstackStateKt_rememberBackstackMap_lambda_1_0_prog subSt with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _ => .inr none
    else .inr none
  | "androidx/compose/runtime/saveable/RememberSaveableKt", "rememberSaveable",
      "([Ljava/lang/Object;Landroidx/compose/runtime/saveable/Saver;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/MutableState;",
      _ :: .ext (.composer _) :: .ext (.fn0 tag caps) :: .ext (.saver _) :: _ :: rest =>
    if tag == "REF_invokeStatic com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.rememberMutableBackstackNavigationController$lambda$1$0:(Ljava/util/List;)Landroidx/compose/runtime/MutableState;" then
      match restoredState? with
      | some sv => .inl (some { st with pc := st.pc + 1, stack := sv :: rest })
      | none =>
        match caps with
        | [.heapRef listAddr] =>
          let subSt := initBsSt [(0, .heapRef listAddr)] st.jvmHeap st.heap
          match Jvm.runJvmRes baseHooks subFuel
              MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_lambda_1_0_prog subSt with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _ => .inr none
    else .inr none
  | _, _, _, _ => baseHooks.stepInvokeStatic st cls method desc

private def bsRunResolved (innerHooks : Jvm.JvmHooks BsExt BsHeap) (subFuel : Nat)
    (st : BsState) (prog : List Jvm.JvmInstr) (total : Nat) (isVoid : Bool) :
    Sum (Option BsState) (Option BsVal) :=
  if st.stack.length < total then .inr none
  else
    let args := (st.stack.take total).reverse
    let rest := st.stack.drop total
    let subSt := initBsSt (bsLinearLocals 0 args) st.jvmHeap st.heap
    match Jvm.runJvmRes innerHooks subFuel prog subSt with
    | some (retVal, endSt) =>
      let stk' := if isVoid then rest else retVal :: rest
      .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | none => .inr none

private def bsLookupInterfaceDispatch (st : BsState) (cls method desc : String) :
    Option (List Jvm.JvmInstr × Nat × Bool) :=
  let recvAddr? : Option Nat :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: _ :: .heapRef addr :: _ => some addr
    | "kotlinx/serialization/KSerializer", "getDescriptor",
        "()Lkotlinx/serialization/descriptors/SerialDescriptor;", .heapRef addr :: _ => some addr
    | "kotlinx/serialization/KSerializer", "serialize",
        "(Lkotlinx/serialization/encoding/Encoder;Ljava/lang/Object;)V", _ :: _ :: .heapRef addr :: _ => some addr
    | "kotlinx/serialization/KSerializer", "deserialize",
        "(Lkotlinx/serialization/encoding/Decoder;)Ljava/lang/Object;", _ :: .heapRef addr :: _ => some addr
    | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", "getEntryMap",
        "()Ljava/util/Map;", .heapRef addr :: _
    | "com/alexvanyo/composelife/navigation/BackstackState", "getEntryMap",
        "()Ljava/util/Map;", .heapRef addr :: _ => some addr
    | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", "getCurrentEntryId",
        "()Lkotlin/uuid/Uuid;", .heapRef addr :: _
    | "com/alexvanyo/composelife/navigation/NavigationState", "getCurrentEntryId",
        "()Lkotlin/uuid/Uuid;", .heapRef addr :: _ => some addr
    | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", "setCurrentEntryId",
        "(Lkotlin/uuid/Uuid;)V", _ :: .heapRef addr :: _ => some addr
    | _, _, _, _ => none
  match recvAddr? with
  | some addr =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) => bsResolveInterfaceProg objCls method desc
    | _ => none
  | none => none

private def mkBsStepHooks (baseHooks innerHooks : Jvm.JvmHooks BsExt BsHeap) (subFuel : Nat)
    (restoredMap? restoredState? : Option BsVal) : Jvm.JvmHooks BsExt BsHeap :=
  { baseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match bsResolveSpecialProg cls method desc with
      | some (prog, nArgs) => bsRunResolved baseHooks subFuel st prog (nArgs + 1) true
      | none => baseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match bsResolveProg cls method desc with
      | some (prog, nArgs, isVoid) => bsRunResolved innerHooks subFuel st prog nArgs isVoid
      | none => stepRememberFallback baseHooks subFuel restoredMap? restoredState? st cls method desc }

/-- Fuel-bounded recursive hooks for `BackstackEntry`, `MutableBackstackNavigationControllerKt`,
and `BackstackStateKt`, dispatching intra-module static calls and inner-class constructors to real
lifted bytecode (linear `O(depth)` term size in the kernel). -/
def mkBackstackStateHooks
    (depth : Nat := 4)
    (subFuel : Nat := 120)
    (randomUuid : String := "rand-uuid")
    (backstackNavResult : String := "next-id")
    (predResult : Bool := true)
    (surrConvert : BsVal → BsVal := fun v => match v with | .str s => .ext (.surrogate s) | _ => .ext (.surrogate "s"))
    (surrRestore : BsVal → BsVal → BsVal := fun s _ => match s with | .ext (.surrogate v) => .str v | _ => s)
    (blockResult : BsVal := .ext .unitVal)
    (predFn : BsVal → Bool := fun _ => predResult)
    (changedInstanceResult : Bool := false)
    (restoredMap? : Option BsVal := none)
    (restoredState? : Option BsVal := none)
    (deserVal : BsVal := .ext (.surrogate "decoded")) :
    Jvm.JvmHooks BsExt BsHeap :=
  let baseHooks := mkBsBaseHooks randomUuid backstackNavResult predResult surrConvert surrRestore blockResult
    predFn changedInstanceResult deserVal
  match depth with
  | 0 => baseHooks
  | d + 1 =>
    mkBsStepHooks baseHooks
      (mkBackstackStateHooks d subFuel randomUuid backstackNavResult predResult
        surrConvert surrRestore blockResult predFn changedInstanceResult restoredMap? restoredState? deserVal)
      subFuel restoredMap? restoredState?

/-- Extended hooks adding virtual/interface dispatch into lifted inner-class methods
(`BackstackEntry$iterator$1`, `SurrogatingSerializer$1`, and controller `$2$1`). -/
def mkBackstackInnerHooks (depth : Nat := 4) (subFuel : Nat := 120)
    (deserVal : BsVal := .ext (.surrogate "decoded")) : Jvm.JvmHooks BsExt BsHeap :=
  let base := mkBackstackStateHooks 3 subFuel (deserVal := deserVal)
  match depth with
  | 0 => base
  | d + 1 =>
    let inner := mkBackstackInnerHooks d subFuel deserVal
    { base with
      stepInvokeVirtual := fun st cls method desc =>
        match bsResolveVirtualProg cls method desc with
        | some (prog, nArgs, isVoid) => bsRunResolved inner subFuel st prog (nArgs + 1) isVoid
        | none => base.stepInvokeVirtual st cls method desc
      stepInvokeInterface := fun st cls method desc =>
        match bsLookupInterfaceDispatch st cls method desc with
        | some (prog, nArgs, isVoid) => bsRunResolved inner subFuel st prog (nArgs + 1) isVoid
        | none => base.stepInvokeInterface st cls method desc }

abbrev bsHooks : Jvm.JvmHooks BsExt BsHeap := mkBackstackStateHooks

theorem bs_hiteZ (v : BsVal) (t e : Option BsVal) :
    bsHooks.iteZero? v t e =
      match bsHooks.isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [bsHooks, mkBackstackStateHooks, mkBsStepHooks, mkBsBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

theorem bs_hiteNZ (v : BsVal) (t e : Option BsVal) :
    bsHooks.iteNonZero? v t e =
      match bsHooks.isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [bsHooks, mkBackstackStateHooks, mkBsStepHooks, mkBsBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

theorem runJvm_step_areEqual_bs (hooks : Jvm.JvmHooks BsExt BsHeap)
    (hbeq : hooks.beqExt = bsBeqExt)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (st : BsState) (e1 e2 : BsExt) (rest : List BsVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext e2 :: .ext e1 :: rest)
    (hm1 : bsExtEqualsModeled e1 = true) (hm2 : bsExtEqualsModeled e2 = true) :
    Jvm.runJvm hooks (fuel + 1) prog st =
    Jvm.runJvm hooks fuel prog { st with pc := st.pc + 1, stack := .bool (e1 == e2) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  have h1 : (Jvm.JvmVal.ext e1).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; simp [Jvm.JvmVal.equalsModeled, bsBeqExt, hm1]
  have h2 : (Jvm.JvmVal.ext e2).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; simp [Jvm.JvmVal.equalsModeled, bsBeqExt, hm2]
  have hStep := Jvm.stepInstr_areEqual hooks (pc := pc) (a := .ext e1) (b := .ext e2)
    (stkRest := rest) (locs := locs) (jh := jh) (hp := hp) h1 h2
  rw [Jvm.runJvm, hinstr]
  dsimp only
  rw [hStep]
  simp only [Jvm.JvmVal.beqVal, hbeq, bsBeqExt, hm1, hm2, Bool.true_and]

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

/-! ### Symbolic stepping helpers -/

theorem str_beq_symm {a b : String} (h : (a == b) = false) : (b == a) = false := by
  cases h' : (b == a) with
  | false => rfl
  | true =>
    have heq : b = a := eq_of_beq h'
    rw [heq, beq_self_eq_true] at h
    cases h

theorem runJvmRes_step_areEqual_bs (hooks : Jvm.JvmHooks BsExt BsHeap)
    (hbeq : hooks.beqExt = bsBeqExt)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (st : BsState) (e1 e2 : BsExt) (rest : List BsVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext e2 :: .ext e1 :: rest)
    (hm1 : bsExtEqualsModeled e1 = true) (hm2 : bsExtEqualsModeled e2 = true) :
    Jvm.runJvmRes hooks (fuel + 1) prog st =
    Jvm.runJvmRes hooks fuel prog { st with pc := st.pc + 1, stack := .bool (e1 == e2) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  have h1 : (Jvm.JvmVal.ext e1).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; simp [Jvm.JvmVal.equalsModeled, bsBeqExt, hm1]
  have h2 : (Jvm.JvmVal.ext e2).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    rw [hbeq]; simp [Jvm.JvmVal.equalsModeled, bsBeqExt, hm2]
  have hStep := Jvm.stepInstr_areEqual hooks (pc := pc) (a := .ext e1) (b := .ext e2)
    (stkRest := rest) (locs := locs) (jh := jh) (hp := hp) h1 h2
  rw [Jvm.runJvmRes, hinstr]
  dsimp only
  rw [hStep]
  simp only [Jvm.JvmVal.beqVal, hbeq, bsBeqExt, hm1, hm2, Bool.true_and]

theorem exists_of_runJvmResFast_eq {hooks : Jvm.JvmHooks BsExt BsHeap} {fuel : Nat}
    {prog : List Jvm.JvmInstr} {st : BsState} {ret : BsVal} {P : BsState → Prop}
    (h : match Jvm.runJvmResFast hooks fuel prog 0 prog st with
         | some (v, endSt) => v = ret ∧ P endSt
         | none => False)
    (hpc : st.pc = 0 := by rfl) :
    ∃ endSt, Jvm.runJvmRes hooks fuel prog st = some (ret, endSt) ∧ P endSt := by
  cases hrun : Jvm.runJvmResFast hooks fuel prog 0 prog st with
  | none => rw [hrun] at h; exact h.elim
  | some p =>
    rw [hrun] at h
    rcases p with ⟨v, endSt⟩
    rcases h with ⟨rfl, hp⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 hooks fuel prog st (v, endSt) hpc hrun, hp⟩

theorem stepInstr_mkBackstackStateHooks_resolved (d subFuel : Nat)
    (st : BsState) (cls method desc : String) (prog : List Jvm.JvmInstr) (nArgs : Nat) (isVoid : Bool)
    (hres : bsResolveProg cls method desc = some (prog, nArgs, isVoid))
    (_hnotfast : (method == "rememberBackstackMap") = false := by rfl)
    (hlen : st.stack.length ≥ nArgs)
    (subSt : BsState)
    (retVal : BsVal) (endSt : BsState)
    (hrun : Jvm.runJvmRes (mkBackstackStateHooks d subFuel) subFuel prog subSt = some (retVal, endSt))
    (hsub : subSt = initBsSt (bsLinearLocals 0 (st.stack.take nArgs).reverse) st.jvmHeap st.heap := by rfl)
    (hHook : Jvm.stepInstr (mkBackstackStateHooks (d + 1) subFuel) (.invokestatic cls method desc) st =
      (mkBackstackStateHooks (d + 1) subFuel).stepInvokeStatic st cls method desc := by rfl) :
    Jvm.stepInstr (mkBackstackStateHooks (d + 1) subFuel) (.invokestatic cls method desc) st =
    .inl (some {
      st with
      pc := st.pc + 1
      stack := if isVoid then st.stack.drop nArgs else retVal :: st.stack.drop nArgs
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
    }) := by
  rw [hHook]
  have hnotlt : ¬(st.stack.length < nArgs) := Nat.not_lt.mpr hlen
  change (match bsResolveProg cls method desc with
    | some (prog, nArgs, isVoid) =>
      if st.stack.length < nArgs then Sum.inr none
      else
        let args := (st.stack.take nArgs).reverse
        let rest := st.stack.drop nArgs
        let subSt' := initBsSt (bsLinearLocals 0 args) st.jvmHeap st.heap
        let innerHooks := mkBackstackStateHooks d subFuel
        let subRes := Jvm.runJvmRes innerHooks subFuel prog subSt'
        match subRes with
        | some (retVal, endSt) =>
          let stk' := if isVoid then rest else retVal :: rest
          Sum.inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => Sum.inr none
    | none => stepRememberFallback mkBsBaseHooks subFuel none none st cls method desc) = _
  rw [hres]
  dsimp only
  simp only [hnotlt, ↓reduceIte]
  rw [← hsub, hrun]

theorem stepInstr_mkBackstackStateHooks_resolved_fast (d subFuel : Nat)
    (st : BsState) (cls method desc : String) (prog : List Jvm.JvmInstr) (nArgs : Nat) (isVoid : Bool)
    (hres : bsResolveProg cls method desc = some (prog, nArgs, isVoid))
    (_hfast : (method == "rememberBackstackMap") = true)
    (hlen : st.stack.length ≥ nArgs)
    (subSt : BsState)
    (retVal : BsVal) (endSt : BsState)
    (hrun : Jvm.runJvmRes (mkBackstackStateHooks d subFuel) subFuel prog subSt = some (retVal, endSt))
    (hsub : subSt = initBsSt (bsLinearLocals 0 (st.stack.take nArgs).reverse) st.jvmHeap st.heap := by rfl)
    (hHook : Jvm.stepInstr (mkBackstackStateHooks (d + 1) subFuel) (.invokestatic cls method desc) st =
      (mkBackstackStateHooks (d + 1) subFuel).stepInvokeStatic st cls method desc := by rfl) :
    Jvm.stepInstr (mkBackstackStateHooks (d + 1) subFuel) (.invokestatic cls method desc) st =
    .inl (some {
      st with
      pc := st.pc + 1
      stack := if isVoid then st.stack.drop nArgs else retVal :: st.stack.drop nArgs
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
    }) := by
  rw [hHook]
  have hnotlt : ¬(st.stack.length < nArgs) := Nat.not_lt.mpr hlen
  change (match bsResolveProg cls method desc with
    | some (prog, nArgs, isVoid) =>
      if st.stack.length < nArgs then Sum.inr none
      else
        let args := (st.stack.take nArgs).reverse
        let rest := st.stack.drop nArgs
        let subSt' := initBsSt (bsLinearLocals 0 args) st.jvmHeap st.heap
        let innerHooks := mkBackstackStateHooks d subFuel
        let subRes := Jvm.runJvmRes innerHooks subFuel prog subSt'
        match subRes with
        | some (retVal, endSt) =>
          let stk' := if isVoid then rest else retVal :: rest
          Sum.inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => Sum.inr none
    | none => stepRememberFallback mkBsBaseHooks subFuel none none st cls method desc) = _
  rw [hres]
  dsimp only
  simp only [hnotlt, ↓reduceIte]
  rw [← hsub, hrun]

theorem stepInstr_mkBackstackStateHooks_rememberSerializable_map (d subFuel : Nat)
    (st : BsState) (c : Nat) (listAddr : Nat) (serVal arrVal : BsVal) (v1 v2 v3 : BsVal) (rest : List BsVal)
    (hstk : st.stack = v1 :: v2 :: .ext (.composer c) ::
      .ext (.fn0 "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.rememberBackstackMap$lambda$1$0:(Ljava/util/List;)Ljava/util/Map;" [.heapRef listAddr]) ::
      v3 :: serVal :: arrVal :: rest)
    (hser : bsSerOk st.jvmHeap serVal = true)
    (retVal : BsVal) (endSt : BsState)
    (hrun : Jvm.runJvmRes mkBsBaseHooks subFuel BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
      (initBsSt [(0, .heapRef listAddr)] st.jvmHeap st.heap) = some (retVal, endSt)) :
    Jvm.stepInstr (mkBackstackStateHooks (d + 1) subFuel)
      (.invokestatic "androidx/compose/runtime/saveable/RememberSerializableKt" "rememberSerializable"
        "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;")
      st =
    .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  have hHook :
      Jvm.stepInstr (mkBackstackStateHooks (d + 1) subFuel)
        (.invokestatic "androidx/compose/runtime/saveable/RememberSerializableKt" "rememberSerializable"
          "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;")
        ⟨pc, stk, locs, jh, hp⟩ =
      stepRememberFallback mkBsBaseHooks subFuel none none ⟨pc, stk, locs, jh, hp⟩
        "androidx/compose/runtime/saveable/RememberSerializableKt" "rememberSerializable"
        "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;" :=
    rfl
  rw [hHook]
  simp only at hstk hser hrun
  subst hstk
  unfold stepRememberFallback
  dsimp only
  simp only [hser, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hrun]

@[simp] theorem bsValEq?_uuid (jh : Jvm.JvmHeap BsExt) (a b : String) :
    bsValEq? jh (.ext (.uuid a)) (.ext (.uuid b)) = some (a == b) := by
  simp [bsValEq?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, Jvm.JvmVal.beqVal, bsBeqExt, BEq.beq, bsExtBeq]

theorem mapLookup_single_uuid (jh : Jvm.JvmHeap BsExt) (id : String) (v : BsVal) :
    mapLookup? jh #[(.ext (.uuid id), v)] (.ext (.uuid id)) = some (some v) := by
  simp [mapLookup?, mapLookupList?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled]

theorem mapLookup_pair_fst_uuid (jh : Jvm.JvmHeap BsExt) (idA idB : String) (vA vB : BsVal) :
    mapLookup? jh #[(.ext (.uuid idA), vA), (.ext (.uuid idB), vB)] (.ext (.uuid idA)) = some (some vA) := by
  simp [mapLookup?, mapLookupList?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled]

theorem mapLookup_pair_snd_uuid (jh : Jvm.JvmHeap BsExt) (idA idB : String) (vA vB : BsVal)
    (hne : (idA == idB) = false) :
    mapLookup? jh #[(.ext (.uuid idA), vA), (.ext (.uuid idB), vB)] (.ext (.uuid idB)) = some (some vB) := by
  simp [mapLookup?, mapLookupList?, Jvm.JvmVal.equalsModeled, bsExtEqualsModeled, hne]

end Navigation.KotlinJvmVerification
