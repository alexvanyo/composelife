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

namespace Preferences.KotlinJvmVerification
open Preferences.JvmVerification Preferences.KotlinJvmBytecode
set_option maxRecDepth 4000

/-! ### Class Name Constants for `:preferences` Metro Factories & DI Bindings -/

private abbrev pmfClsDcp :=
  "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences"
private abbrev pmfClsDcpFac :=
  "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory"
private abbrev pmfClsDcpFacComp :=
  "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory$Companion"
private abbrev pmfClsOds :=
  "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore"
private abbrev pmfClsOdsFac :=
  "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory"
private abbrev pmfClsOdsFacComp :=
  "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory$Companion"
private abbrev pmfClsBindings :=
  "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings"
private abbrev pmfClsBindingsComp :=
  "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion"
private abbrev pmfClsPathFac :=
  "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion$ProvidesDataStorePathMetroFactory"
private abbrev pmfClsPrefsDS :=
  "com/alexvanyo/composelife/preferences/PreferencesDataStore"
private abbrev pmfClsLogger :=
  "com/alexvanyo/composelife/logging/Logger"
private abbrev pmfClsDispatchers :=
  "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
private abbrev pmfClsFileSystem :=
  "okio/FileSystem"
private abbrev pmfClsPath :=
  "okio/Path"
private abbrev pmfClsProvider :=
  "dev/zacsweers/metro/Provider"
private abbrev pmfClsDoubleCheck :=
  "dev/zacsweers/metro/internal/DoubleCheck"
private abbrev pmfClsDoubleCheckComp :=
  "dev/zacsweers/metro/internal/DoubleCheck$Companion"
private abbrev pmfClsLazy :=
  "kotlin/Lazy"
private abbrev pmfClsRSLoading :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"
private abbrev pmfClsMutState :=
  "androidx/compose/runtime/MutableState"
private abbrev pmfClsMutex :=
  "kotlinx/coroutines/sync/Mutex"
private abbrev pmfClsCompDef :=
  "kotlinx/coroutines/CompletableDeferred"
private abbrev pmfClsIllegalState :=
  "java/lang/IllegalStateException"

private def pmfUpdFs (fs : List (String × PVal)) (k : String) (v : PVal) : List (String × PVal) :=
  (k, v) :: fs.filter (fun (f, _) => f != k)

private def pmfIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore",
      "com/alexvanyo/composelife/preferences/PreferencesDataStore"
  | "com/alexvanyo/composelife/preferences/PreferencesDataStore",
      "com/alexvanyo/composelife/preferences/PreferencesDataStore"
  | "com/alexvanyo/composelife/logging/Logger",
      "com/alexvanyo/composelife/logging/Logger"
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers",
      "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
  | "okio/FileSystem", "okio/FileSystem"
  | "okio/Path", "okio/Path"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => prefIsSubtypeOf subCls supCls

/-! ### Layered 2-Level Hooks for Metro Factories & DI Bindings -/

private def pmfLeafHooks : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    isSubtypeOf := pmfIsSubtypeOf
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "java/lang/IllegalStateException" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance objCls fs) =>
            let h' := st.jvmHeap.setFast a (.instance objCls (pmfUpdFs fs "message" msg))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => .inr none
      | _ => prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, desc, st.stack with
        | "mutableStateOf$default",
            "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
            .null :: .i32 2 :: _ :: initVal :: rest =>
          let (a, h') := st.jvmHeap.allocFast (.instance pmfClsMutState [("value", initVal)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/sync/MutexKt" =>
        match method, desc, st.stack with
        | "Mutex$default", "(ZILjava/lang/Object;)Lkotlinx/coroutines/sync/Mutex;",
            .null :: .i32 1 :: .i32 0 :: rest =>
          let (a, h') := st.jvmHeap.allocFast (.instance pmfClsMutex [("locked", .bool false)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/CompletableDeferredKt" =>
        match method, desc, st.stack with
        | "CompletableDeferred$default",
            "(Lkotlinx/coroutines/Job;ILjava/lang/Object;)Lkotlinx/coroutines/CompletableDeferred;",
            .null :: .i32 1 :: .null :: rest =>
          let (a, h') := st.jvmHeap.allocFast (.instance pmfClsCompDef [("completed", .bool false)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | "okio/Path" =>
        match method, desc, st.stack with
        | "resolve$default", "(Lokio/Path;Ljava/lang/String;ZILjava/lang/Object;)Lokio/Path;",
            .null :: .i32 2 :: .i32 0 :: .str child :: .heapRef baseAddr :: rest =>
          match st.jvmHeap.readField? (.heapRef baseAddr) "path" with
          | some (.str basePath) =>
            let (a, h') := st.jvmHeap.allocFast (.instance pmfClsPath [("path", .str (basePath ++ ("/" ++ child)))])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          | _ => .inr none
        | _, _, _ => .inr none
      | _ => prefBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "toString", "()Ljava/lang/String;", .str s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _, _, _ => .inr none
      | "dev/zacsweers/metro/internal/DoubleCheck$Companion" =>
        match method, desc, st.stack with
        | "lazy", "(Ldev/zacsweers/metro/Provider;)Lkotlin/Lazy;", prov :: .heapRef _ :: rest =>
          let (a, h') := st.jvmHeap.allocFast (.instance pmfClsLazy [("provider", prov)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
        | _, _, _ => .inr none
      | _ => prefBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "dev/zacsweers/metro/Provider" =>
        match method, desc, st.stack with
        | "invoke", "()Ljava/lang/Object;", .heapRef a :: rest =>
          match st.jvmHeap.readField? (.heapRef a) "provided" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => prefBaseHooks.stepInvokeInterface st cls method desc }

private def pmfHooks1 : Jvm.JvmHooks PrefExt Unit :=
  { pmfLeafHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences" =>
        match method, desc, st.stack with
        | "<init>",
            "(Lcom/alexvanyo/composelife/preferences/PreferencesDataStore;Lcom/alexvanyo/composelife/logging/Logger;)V",
            log :: pds :: self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 40 DefaultComposeLifePreferences_init_prog
              (initPrefJvmState [(0, self), (1, pds), (2, log)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore" =>
        match method, desc, st.stack with
        | "<init>",
            "(Lokio/FileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)V",
            disp :: pathLazy :: fs :: self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 40 OkioDiskPreferencesDataStore_init_prog
              (initPrefJvmState [(0, self), (1, fs), (2, pathLazy), (3, disp)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
            logP :: pdsP :: self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 20 DefaultComposeLifePreferences_MetroFactory_init_prog
              (initPrefJvmState [(0, self), (1, pdsP), (2, logP)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 10 DefaultComposeLifePreferences_MetroFactory_Companion_init_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>",
            "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
            dispP :: pathP :: fsP :: self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 25 OkioDiskPreferencesDataStore_MetroFactory_init_prog
              (initPrefJvmState [(0, self), (1, fsP), (2, pathP), (3, dispP)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 10 OkioDiskPreferencesDataStore_MetroFactory_Companion_init_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 10 PreferencesDataStoreBindings_Companion_init_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion$ProvidesDataStorePathMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 10
              PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_init_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => pmfLeafHooks.stepInvokeSpecial st cls method desc }

private def pmfHooks2 : Jvm.JvmHooks PrefExt Unit :=
  { pmfHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>",
            "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            mk :: logP :: pdsP :: self :: rest =>
          match Jvm.runJvmRes pmfHooks1 15 DefaultComposeLifePreferences_MetroFactory_init_1_prog
              (initPrefJvmState [(0, self), (1, pdsP), (2, logP), (3, mk)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", mk :: self :: rest =>
          match Jvm.runJvmRes pmfHooks1 15 DefaultComposeLifePreferences_MetroFactory_Companion_init_1_prog
              (initPrefJvmState [(0, self), (1, mk)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>",
            "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            mk :: dispP :: pathP :: fsP :: self :: rest =>
          match Jvm.runJvmRes pmfHooks1 15 OkioDiskPreferencesDataStore_MetroFactory_init_1_prog
              (initPrefJvmState [(0, self), (1, fsP), (2, pathP), (3, dispP), (4, mk)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", mk :: self :: rest =>
          match Jvm.runJvmRes pmfHooks1 15 OkioDiskPreferencesDataStore_MetroFactory_Companion_init_1_prog
              (initPrefJvmState [(0, self), (1, mk)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks1.stepInvokeSpecial st cls method desc
      | _ => pmfHooks1.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "newInstance",
            "(Lcom/alexvanyo/composelife/preferences/PreferencesDataStore;Lcom/alexvanyo/composelife/logging/Logger;)Lcom/alexvanyo/composelife/preferences/DefaultComposeLifePreferences;",
            log :: pds :: self :: rest =>
          match Jvm.runJvmRes pmfHooks1 25
              DefaultComposeLifePreferences_MetroFactory_Companion_newInstance_prog
              (initPrefJvmState [(0, self), (1, pds), (2, log)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks1.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "newInstance",
            "(Lokio/FileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)Lcom/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore;",
            disp :: pathLazy :: fs :: self :: rest =>
          match Jvm.runJvmRes pmfHooks1 25
              OkioDiskPreferencesDataStore_MetroFactory_Companion_newInstance_prog
              (initPrefJvmState [(0, self), (1, fs), (2, pathLazy), (3, disp)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks1.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion" =>
        match method, desc, st.stack with
        | "providesDataStorePath$ComposeLife_preferences", "()Lokio/Path;", self :: rest =>
          match Jvm.runJvmRes pmfLeafHooks 15
              PreferencesDataStoreBindings_Companion_providesDataStorePath_ComposeLife_preferences_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks1.stepInvokeVirtual st cls method desc
      | _ => pmfHooks1.stepInvokeVirtual st cls method desc }

private def pmfHooks3 : Jvm.JvmHooks PrefExt Unit :=
  { pmfHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create",
            "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory;",
            logP :: pdsP :: self :: rest =>
          match Jvm.runJvmRes pmfHooks2 25
              DefaultComposeLifePreferences_MetroFactory_Companion_create_prog
              (initPrefJvmState [(0, self), (1, pdsP), (2, logP)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lcom/alexvanyo/composelife/preferences/DefaultComposeLifePreferences;",
            self :: rest =>
          match Jvm.runJvmRes pmfHooks2 25 DefaultComposeLifePreferences_MetroFactory_invoke_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create",
            "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory;",
            dispP :: pathP :: fsP :: self :: rest =>
          match Jvm.runJvmRes pmfHooks2 30
              OkioDiskPreferencesDataStore_MetroFactory_Companion_create_prog
              (initPrefJvmState [(0, self), (1, fsP), (2, pathP), (3, dispP)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks2.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lcom/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore;",
            self :: rest =>
          match Jvm.runJvmRes pmfHooks2 30 OkioDiskPreferencesDataStore_MetroFactory_invoke_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks2.stepInvokeVirtual st cls method desc
      | _ => pmfHooks2.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion$ProvidesDataStorePathMetroFactory" =>
        match method, desc, st.stack with
        | "providesDataStorePath", "()Lokio/Path;", rest =>
          match Jvm.runJvmRes pmfHooks2 15
              PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_providesDataStorePath_prog
              (initPrefJvmState [] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks2.stepInvokeStatic st cls method desc
      | _ => pmfHooks2.stepInvokeStatic st cls method desc }

private def pmfHooks4 : Jvm.JvmHooks PrefExt Unit :=
  { pmfHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion$ProvidesDataStorePathMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Lokio/Path;", self :: rest =>
          match Jvm.runJvmRes pmfHooks3 15
              PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_invoke_prog
              (initPrefJvmState [(0, self)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => pmfHooks3.stepInvokeVirtual st cls method desc
      | _ => pmfHooks3.stepInvokeVirtual st cls method desc }

local instance : Jvm.HasDefaultIsZero pmfLeafHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pmfHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pmfHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pmfHooks3 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pmfHooks4 := ⟨rfl⟩

/-! ### 1. `DefaultComposeLifePreferences$MetroFactory` & `$Companion` (11 methods) -/

/-- Canonical heap for `DefaultComposeLifePreferences$MetroFactory`:
    `0` = `Companion`, `1` = `PreferencesDataStore`, `2` = `Logger`,
    `3` = `Provider<PreferencesDataStore>` (provides `1`),
    `4` = `Provider<Logger>` (provides `2`),
    `5` = `ResourceState$Loading.INSTANCE`,
    `6` = `DefaultComposeLifePreferences$MetroFactory(3, 4)`. -/
private def dcpFacHeap : Jvm.JvmHeap PrefExt :=
  { objects := #[
      .instance pmfClsDcpFacComp [],
      .instance pmfClsPrefsDS [],
      .instance pmfClsLogger [],
      .instance pmfClsProvider [("provided", .heapRef 1)],
      .instance pmfClsProvider [("provided", .heapRef 2)],
      .instance pmfClsRSLoading [],
      .instance pmfClsDcpFac [("preferencesDataStore", .heapRef 3), ("logger", .heapRef 4)]
    ]
    statics := [
      (pmfClsDcpFac, "Companion", .heapRef 0),
      (pmfClsRSLoading, "INSTANCE", .heapRef 5)
    ] }

theorem dcpMetroFactory_companion_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance pmfClsDcpFacComp []], statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 10
      DefaultComposeLifePreferences_MetroFactory_Companion_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem dcpMetroFactory_companion_init_1_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance pmfClsDcpFacComp []], statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfHooks1 15
      DefaultComposeLifePreferences_MetroFactory_Companion_init_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem dcpMetroFactory_clinit_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 15
      DefaultComposeLifePreferences_MetroFactory_clinit_prog
      (initPrefJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pmfClsDcpFac "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance pmfClsDcpFacComp []) :=
  ⟨_, rfl, rfl, rfl⟩

theorem dcpMetroFactory_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance pmfClsDcpFac [], .instance pmfClsProvider [], .instance pmfClsProvider []]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 15
      DefaultComposeLifePreferences_MetroFactory_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferencesDataStore" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "logger" = some (.heapRef 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem dcpMetroFactory_init_1_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance pmfClsDcpFac [], .instance pmfClsProvider [], .instance pmfClsProvider []]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfHooks1 15
      DefaultComposeLifePreferences_MetroFactory_init_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .null)] jh0) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferencesDataStore" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "logger" = some (.heapRef 2) :=
  ⟨_, rfl, rfl, rfl⟩

theorem dcpMetroFactory_companion_create_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 25
      DefaultComposeLifePreferences_MetroFactory_Companion_create_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 3), (2, .heapRef 4)] dcpFacHeap) =
      some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "preferencesDataStore" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logger" = some (.heapRef 4) :=
  ⟨_, rfl, rfl, rfl⟩

theorem dcpMetroFactory_create_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks3 15
      DefaultComposeLifePreferences_MetroFactory_create_prog
      (initPrefJvmState [(0, .heapRef 3), (1, .heapRef 4)] dcpFacHeap) =
      some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "preferencesDataStore" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logger" = some (.heapRef 4) :=
  ⟨_, rfl, rfl, rfl⟩

theorem dcpMetroFactory_companion_newInstance_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks1 25
      DefaultComposeLifePreferences_MetroFactory_Companion_newInstance_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] dcpFacHeap) =
      some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "preferencesDataStore" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logger" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "loadedPreferencesState$delegate" = some (.heapRef 8) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some (.heapRef 5) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem dcpMetroFactory_newInstance_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 15
      DefaultComposeLifePreferences_MetroFactory_newInstance_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 2)] dcpFacHeap) =
      some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "preferencesDataStore" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logger" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "loadedPreferencesState$delegate" = some (.heapRef 8) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem dcpMetroFactory_invoke_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 25
      DefaultComposeLifePreferences_MetroFactory_invoke_prog
      (initPrefJvmState [(0, .heapRef 6)] dcpFacHeap) =
      some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "preferencesDataStore" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logger" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "loadedPreferencesState$delegate" = some (.heapRef 8) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "value" = some (.heapRef 5) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem dcpMetroFactory_invoke_1_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks3 15
      DefaultComposeLifePreferences_MetroFactory_invoke_1_prog
      (initPrefJvmState [(0, .heapRef 6)] dcpFacHeap) =
      some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "preferencesDataStore" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "logger" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "loadedPreferencesState$delegate" = some (.heapRef 8) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### 2. `OkioDiskPreferencesDataStore$MetroFactory` & `$Companion` (11 methods) -/

/-- Canonical heap for `OkioDiskPreferencesDataStore$MetroFactory`:
    `0` = `Companion`, `1` = `DoubleCheck$Companion`, `2` = `FileSystem`,
    `3` = `Lazy<Path>`, `4` = `ComposeLifeDispatchers`,
    `5` = `Provider<FileSystem>` (provides `2`),
    `6` = `Provider<Path>`,
    `7` = `Provider<ComposeLifeDispatchers>` (provides `4`),
    `8` = `OkioDiskPreferencesDataStore$MetroFactory(5, 6, 7)`. -/
private def odsFacHeap : Jvm.JvmHeap PrefExt :=
  { objects := #[
      .instance pmfClsOdsFacComp [],
      .instance pmfClsDoubleCheckComp [],
      .instance pmfClsFileSystem [],
      .instance pmfClsLazy [],
      .instance pmfClsDispatchers [],
      .instance pmfClsProvider [("provided", .heapRef 2)],
      .instance pmfClsProvider [],
      .instance pmfClsProvider [("provided", .heapRef 4)],
      .instance pmfClsOdsFac [("fileSystem", .heapRef 5), ("path", .heapRef 6), ("dispatchers", .heapRef 7)]
    ]
    statics := [
      (pmfClsOdsFac, "Companion", .heapRef 0),
      (pmfClsDoubleCheck, "Companion", .heapRef 1)
    ] }

theorem odsMetroFactory_companion_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance pmfClsOdsFacComp []], statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 10
      OkioDiskPreferencesDataStore_MetroFactory_Companion_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem odsMetroFactory_companion_init_1_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance pmfClsOdsFacComp []], statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfHooks1 15
      OkioDiskPreferencesDataStore_MetroFactory_Companion_init_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem odsMetroFactory_clinit_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 15
      OkioDiskPreferencesDataStore_MetroFactory_clinit_prog
      (initPrefJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pmfClsOdsFac "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance pmfClsOdsFacComp []) :=
  ⟨_, rfl, rfl, rfl⟩

theorem odsMetroFactory_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance pmfClsOdsFac [], .instance pmfClsProvider [],
          .instance pmfClsProvider [], .instance pmfClsProvider []]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 20
      OkioDiskPreferencesDataStore_MetroFactory_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .heapRef 3)] jh0) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "path" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.heapRef 3) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem odsMetroFactory_init_1_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance pmfClsOdsFac [], .instance pmfClsProvider [],
          .instance pmfClsProvider [], .instance pmfClsProvider []]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfHooks1 15
      OkioDiskPreferencesDataStore_MetroFactory_init_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .heapRef 3), (4, .null)] jh0) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "path" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.heapRef 3) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem odsMetroFactory_companion_create_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 30
      OkioDiskPreferencesDataStore_MetroFactory_Companion_create_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 5), (2, .heapRef 6), (3, .heapRef 7)] odsFacHeap) =
      some (.heapRef 9, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "fileSystem" = some (.heapRef 5) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "path" = some (.heapRef 6) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "dispatchers" = some (.heapRef 7) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem odsMetroFactory_create_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks3 15
      OkioDiskPreferencesDataStore_MetroFactory_create_prog
      (initPrefJvmState [(0, .heapRef 5), (1, .heapRef 6), (2, .heapRef 7)] odsFacHeap) =
      some (.heapRef 9, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "fileSystem" = some (.heapRef 5) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "path" = some (.heapRef 6) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "dispatchers" = some (.heapRef 7) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem odsMetroFactory_companion_newInstance_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks1 25
      OkioDiskPreferencesDataStore_MetroFactory_Companion_newInstance_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .heapRef 3), (3, .heapRef 4)] odsFacHeap) =
      some (.heapRef 9, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "fileSystem" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "path" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "dispatchers" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "mutex" = some (.heapRef 10) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "dataStoreCompletable" = some (.heapRef 11) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem odsMetroFactory_newInstance_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 15
      OkioDiskPreferencesDataStore_MetroFactory_newInstance_prog
      (initPrefJvmState [(0, .heapRef 2), (1, .heapRef 3), (2, .heapRef 4)] odsFacHeap) =
      some (.heapRef 9, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "fileSystem" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "path" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "dispatchers" = some (.heapRef 4) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem odsMetroFactory_invoke_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 30
      OkioDiskPreferencesDataStore_MetroFactory_invoke_prog
      (initPrefJvmState [(0, .heapRef 8)] odsFacHeap) =
      some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "fileSystem" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "path" = some (.heapRef 9) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "provider" = some (.heapRef 6) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "dispatchers" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "mutex" = some (.heapRef 11) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "dataStoreCompletable" = some (.heapRef 12) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem odsMetroFactory_invoke_1_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks3 15
      OkioDiskPreferencesDataStore_MetroFactory_invoke_1_prog
      (initPrefJvmState [(0, .heapRef 8)] odsFacHeap) =
      some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "fileSystem" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "path" = some (.heapRef 9) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "dispatchers" = some (.heapRef 4) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-! ### 3. `PreferencesDataStoreBindings`, `$Companion`, `$ProvidesDataStorePathMetroFactory` (10 methods) -/

/-- Canonical heap for `PreferencesDataStoreBindings` parameterized by `tmpDir`:
    `0` = `FileSystem.SYSTEM_TEMPORARY_DIRECTORY` (`okio/Path(tmpDir)`),
    `1` = `PreferencesDataStoreBindings$Companion`,
    `2` = `ProvidesDataStorePathMetroFactory`. -/
private def bindingsHeap (tmpDir : String) : Jvm.JvmHeap PrefExt :=
  { objects := #[
      .instance pmfClsPath [("path", .str tmpDir)],
      .instance pmfClsBindingsComp [],
      .instance pmfClsPathFac []
    ]
    statics := [
      (pmfClsFileSystem, "SYSTEM_TEMPORARY_DIRECTORY", .heapRef 0),
      (pmfClsBindingsComp, "$$INSTANCE", .heapRef 1),
      (pmfClsBindings, "Companion", .heapRef 1),
      (pmfClsPathFac, "INSTANCE", .heapRef 2)
    ] }

theorem preferencesDataStoreBindings_companion_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance pmfClsBindingsComp []], statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 10
      PreferencesDataStoreBindings_Companion_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreBindings_companion_clinit_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks1 15
      PreferencesDataStoreBindings_Companion_clinit_prog
      (initPrefJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pmfClsBindingsComp "$$INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance pmfClsBindingsComp []) :=
  ⟨_, rfl, rfl, rfl⟩

theorem preferencesDataStoreBindings_clinit_equiv (tmpDir : String) :
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 10
      PreferencesDataStoreBindings_clinit_prog
      (initPrefJvmState [] (bindingsHeap tmpDir)) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pmfClsBindings "Companion" = some (.heapRef 1) :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreBindings_companion_providesDataStorePath_equiv (tmpDir : String) :
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 15
      PreferencesDataStoreBindings_Companion_providesDataStorePath_ComposeLife_preferences_prog
      (initPrefJvmState [(0, .heapRef 1)] (bindingsHeap tmpDir)) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "path" = some (.str (tmpDir ++ "/datastore/preferences.pb")) :=
  ⟨_, rfl, rfl⟩

theorem providesDataStorePathFactory_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance pmfClsPathFac []], statics := [] }
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 10
      PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem providesDataStorePathFactory_clinit_equiv :
    ∃ endSt, Jvm.runJvmRes pmfHooks1 15
      PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_clinit_prog
      (initPrefJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pmfClsPathFac "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance pmfClsPathFac []) :=
  ⟨_, rfl, rfl, rfl⟩

theorem providesDataStorePathFactory_create_equiv (tmpDir : String) :
    ∃ endSt, Jvm.runJvmRes pmfLeafHooks 10
      PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_create_prog
      (initPrefJvmState [] (bindingsHeap tmpDir)) = some (.heapRef 2, endSt) :=
  ⟨_, rfl⟩

theorem providesDataStorePathFactory_providesDataStorePath_equiv (tmpDir : String) :
    ∃ endSt, Jvm.runJvmRes pmfHooks2 15
      PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_providesDataStorePath_prog
      (initPrefJvmState [] (bindingsHeap tmpDir)) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "path" = some (.str (tmpDir ++ "/datastore/preferences.pb")) :=
  ⟨_, rfl, rfl⟩

theorem providesDataStorePathFactory_invoke_equiv (tmpDir : String) :
    ∃ endSt, Jvm.runJvmRes pmfHooks3 15
      PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_invoke_prog
      (initPrefJvmState [(0, .heapRef 2)] (bindingsHeap tmpDir)) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "path" = some (.str (tmpDir ++ "/datastore/preferences.pb")) :=
  ⟨_, rfl, rfl⟩

theorem providesDataStorePathFactory_invoke_1_equiv (tmpDir : String) :
    ∃ endSt, Jvm.runJvmRes pmfHooks4 15
      PreferencesDataStoreBindings_Companion_ProvidesDataStorePathMetroFactory_invoke_1_prog
      (initPrefJvmState [(0, .heapRef 2)] (bindingsHeap tmpDir)) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "path" = some (.str (tmpDir ++ "/datastore/preferences.pb")) :=
  ⟨_, rfl, rfl⟩

/-! ### 4. Metro AppScope Contribution Hint (1 method) -/

theorem metroHint_preferencesDataStoreBindings_throws_neverCalled :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance pmfClsBindings []], statics := [] }
    ∃ endSt, Jvm.runJvmResWithHandlers pmfLeafHooks [] (fun _ _ => none) 20
      ComAlexvanyoComposelifePreferencesDiPreferencesDataStoreBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" = some (.str "Never called") :=
  ⟨_, rfl, rfl⟩

end Preferences.KotlinJvmVerification
