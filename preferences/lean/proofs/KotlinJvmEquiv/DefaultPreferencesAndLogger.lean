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
import models.PreferencesModel

namespace Preferences.KotlinJvmVerification
open Preferences.JvmVerification Preferences.KotlinJvmBytecode Preferences.Model
set_option maxRecDepth 8000

/-! ## Shared Heap Field Update Helper -/

private def updFs (fs : List (String × PVal)) (k : String) (v : PVal) : List (String × PVal) :=
  (k, v) :: fs.filter (fun (f, _) => f != k)

private def setIfMissing (fs : List (String × PVal)) (k : String) (v : PVal) : List (String × PVal) :=
  if (fs.find? (fun (f, _) => f == k)).isSome then fs else (k, v) :: fs

/-! ## `DefaultComposeLifePreferences` Verification (31 progs, 1 exception table) -/

private abbrev dcpCls := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences"
private abbrev dcpClsU1 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$1"
private abbrev dcpClsU3 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3"
private abbrev dcpClsU4 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$4"
private abbrev dcpClsU5 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$5"
private abbrev dcpClsMap1 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1"
private abbrev dcpClsMap11 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$1"
private abbrev dcpClsMap12 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$2"
private abbrev dcpClsMap121 := "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$2$1"
private abbrev dcpClsTransform := "com/alexvanyo/composelife/preferences/PreferencesProtoTransform"
private abbrev dcpClsCont := "kotlin/coroutines/Continuation"
private abbrev dcpClsContImpl := "kotlin/coroutines/jvm/internal/ContinuationImpl"
private abbrev dcpClsSuspLam := "kotlin/coroutines/jvm/internal/SuspendLambda"
private abbrev dcpClsFlow := "kotlinx/coroutines/flow/Flow"
private abbrev dcpClsFlowColl := "kotlinx/coroutines/flow/FlowCollector"
private abbrev dcpClsRS := "com/alexvanyo/composelife/resourcestate/ResourceState"
private abbrev dcpClsRSLoading := "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"
private abbrev dcpClsRSSuccess := "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
private abbrev dcpClsRSFailure := "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
private abbrev dcpClsMutState := "androidx/compose/runtime/MutableState"
private abbrev dcpClsState := "androidx/compose/runtime/State"
private abbrev dcpClsMutSnap := "androidx/compose/runtime/snapshots/MutableSnapshot"
private abbrev dcpClsSnap := "androidx/compose/runtime/snapshots/Snapshot"
private abbrev dcpClsSnapComp := "androidx/compose/runtime/snapshots/Snapshot$Companion"
private abbrev dcpClsSnapRes := "androidx/compose/runtime/snapshots/SnapshotApplyResult"
private abbrev dcpClsDataStore := "androidx/datastore/core/DataStore"
private abbrev dcpClsPrefsDS := "com/alexvanyo/composelife/preferences/PreferencesDataStore"
private abbrev dcpClsFn1 := "kotlin/jvm/functions/Function1"
private abbrev dcpClsFn2 := "kotlin/jvm/functions/Function2"
private abbrev dcpClsFn0 := "kotlin/jvm/functions/Function0"
private abbrev dcpClsLogger := "com/alexvanyo/composelife/logging/Logger"

private def dcpIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$1", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3", "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$4", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$5", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$5", "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1", "kotlinx/coroutines/flow/Flow"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$1", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$2", "kotlinx/coroutines/flow/FlowCollector"
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$2$1", "kotlin/coroutines/Continuation"
  | "androidx/compose/runtime/MutableState", "androidx/compose/runtime/State"
  | "androidx/compose/runtime/snapshots/MutableSnapshot", "androidx/compose/runtime/snapshots/Snapshot"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure", "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "java/lang/RuntimeException", "java/lang/Throwable"
  | "java/lang/Exception", "java/lang/Throwable" => true
  | _, _ => prefIsSubtypeOf subCls supCls

private def dcpCheckCast (cls : String) (v : PVal) : Option PVal :=
  match cls, v with
  | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", .ext (.prefsProto _) => some v
  | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", .ext (.loadedPrefs _) => some v
  | _, _ => prefBaseHooks.checkCast cls v

private def dcpMut (v : PVal) : Jvm.HeapObj PrefExt := .instance dcpClsMutState [("value", v)]

private def dcpSuspendedVal (jh : Jvm.JvmHeap PrefExt) : PVal :=
  (jh.getStatic? "kotlin/coroutines/intrinsics/IntrinsicsKt" "COROUTINE_SUSPENDED").getD (.heapRef 0)

private def dcpLeafHooks (mapProto : PreferencesProtoModel → LoadedPrefsModel := fun _ => default) :
    Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    isSubtypeOf := dcpIsSubtypeOf
    checkCast := dcpCheckCast
    extDisjointFromHeap := fun _ => true
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls, st.stack with
        | "kotlin/coroutines/jvm/internal/ContinuationImpl", cont :: .heapRef a :: rest =>
          if desc == "(Lkotlin/coroutines/Continuation;)V" then
            match st.jvmHeap.get? a with
            | some (.instance objCls fs) =>
              let fs1 := setIfMissing (setIfMissing (updFs fs "completion" cont) "label" (.i32 0)) "result" .null
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance objCls fs1) })
            | _ => .inr none
          else prefBaseHooks.stepInvokeSpecial st cls method desc
        | "kotlin/coroutines/jvm/internal/SuspendLambda", cont :: arity :: .heapRef a :: rest =>
          if desc == "(ILkotlin/coroutines/Continuation;)V" then
            match st.jvmHeap.get? a with
            | some (.instance objCls fs) =>
              let fs1 := setIfMissing (setIfMissing (updFs (updFs fs "arity" arity) "completion" cont) "label" (.i32 0)) "result" .null
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance objCls fs1) })
            | _ => .inr none
          else prefBaseHooks.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/preferences/PreferencesProtoTransform", protoVal :: .heapRef a :: rest =>
          if desc == "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V" then
            match st.jvmHeap.get? a with
            | some (.instance "com/alexvanyo/composelife/preferences/PreferencesProtoTransform" _) =>
              let h' := st.jvmHeap.setFast a (.instance dcpClsTransform [("newPreferencesProto", protoVal)])
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            | _ => .inr none
          else prefBaseHooks.stepInvokeSpecial st cls method desc
        | "kotlin/KotlinNothingValueException", .heapRef a :: rest =>
          if desc == "()V" then
            match st.jvmHeap.get? a with
            | some (.instance "kotlin/KotlinNothingValueException" _) =>
              .inl (some { st with pc := st.pc + 1, stack := rest })
            | _ => .inr none
          else prefBaseHooks.stepInvokeSpecial st cls method desc
        | _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      else prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match Jvm.kotlinCoroStdStaticStep st method (dcpSuspendedVal st.jvmHeap) with
      | some res => res
      | none =>
        match method, st.stack with
        | "mutableStateOf$default", .null :: .i32 2 :: _ :: initVal :: rest =>
          if cls == "androidx/compose/runtime/SnapshotStateKt" &&
              desc == "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;" then
            let (a, h') := st.jvmHeap.allocFast (dcpMut initVal)
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "takeMutableSnapshot$default", .null :: .i32 3 :: .null :: .null :: .heapRef ca :: rest =>
          if cls == dcpClsSnapComp &&
              desc == "(Landroidx/compose/runtime/snapshots/Snapshot$Companion;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/runtime/snapshots/MutableSnapshot;" then
            match st.jvmHeap.get? ca with
            | some (.instance "androidx/compose/runtime/snapshots/Snapshot$Companion" _) =>
              let snapObj := .instance dcpClsMutSnap
                [("madeCurrent", .bool false), ("restored", .null), ("applied", .bool false), ("disposed", .bool false)]
              let (sa, h') := st.jvmHeap.allocFast snapObj
              .inl (some { st with pc := st.pc + 1, stack := .heapRef sa :: rest, jvmHeap := h' })
            | _ => .inr none
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "isFailure", .heapRef a :: rest =>
          if cls == "com/alexvanyo/composelife/resourcestate/ResourceStateKt" &&
              desc == "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z" then
            match st.jvmHeap.get? a with
            | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" _) =>
              .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest })
            | some (.instance _ _) =>
              .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
            | _ => .inr none
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "asResourceState", flow :: rest =>
          if cls == "com/alexvanyo/composelife/resourcestate/ResourceStateKt" &&
              desc == "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;" then
            let (a, h') := st.jvmHeap.allocFast (.instance dcpClsFlow [("kind", .str "asResourceState"), ("upstream", flow)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "onEach", fn :: flow :: rest =>
          if cls == "kotlinx/coroutines/flow/FlowKt" &&
              desc == "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;" then
            let (a, h') := st.jvmHeap.allocFast (.instance dcpClsFlow [("kind", .str "onEach"), ("upstream", flow), ("action", fn)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "retry$default", .null :: .i32 3 :: .null :: .i64 _ :: flow :: rest =>
          if cls == "kotlinx/coroutines/flow/FlowKt" &&
              desc == "(Lkotlinx/coroutines/flow/Flow;JLkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/flow/Flow;" then
            let (a, h') := st.jvmHeap.allocFast (.instance dcpClsFlow [("kind", .str "retry"), ("upstream", flow)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "collect", _cont :: _flow :: rest =>
          if cls == "kotlinx/coroutines/flow/FlowKt" &&
              desc == "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
            match st.jvmHeap.getStatic? "kotlinx/coroutines/flow/FlowKt" "collectResult" with
            | some r => .inl (some { st with pc := st.pc + 1, stack := r :: rest })
            | none => .inr none
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "awaitCancellation", _cont :: rest =>
          if cls == "kotlinx/coroutines/DelayKt" && desc == "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
            .inl (some { st with pc := st.pc + 1, stack := dcpSuspendedVal st.jvmHeap :: rest })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "access$toLoadedComposeLifePreferences", .ext (.prefsProto p) :: rest =>
          if cls == "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt" &&
              desc == "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;" then
            .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs (mapProto p)) :: rest })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "makeCurrent", .heapRef a :: rest =>
        if cls == dcpClsSnap && desc == "()Landroidx/compose/runtime/snapshots/Snapshot;" then
          match st.jvmHeap.get? a with
          | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
            let (pa, h2) := (st.jvmHeap.setFast a (.instance dcpClsMutSnap (updFs fs "madeCurrent" (.bool true)))).allocFast (.instance dcpClsSnap [])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef pa :: rest, jvmHeap := h2 })
          | _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "restoreCurrent", prev :: .heapRef a :: rest =>
        if cls == dcpClsSnap && desc == "(Landroidx/compose/runtime/snapshots/Snapshot;)V" then
          match st.jvmHeap.get? a with
          | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
            let h' := st.jvmHeap.setFast a (.instance dcpClsMutSnap (updFs fs "restored" prev))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "apply", .heapRef a :: rest =>
        if cls == dcpClsMutSnap && desc == "()Landroidx/compose/runtime/snapshots/SnapshotApplyResult;" then
          match st.jvmHeap.get? a with
          | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
            let (ra, h2) := (st.jvmHeap.setFast a (.instance dcpClsMutSnap (updFs fs "applied" (.bool true)))).allocFast
              (.instance dcpClsSnapRes [("checked", .bool false)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef ra :: rest, jvmHeap := h2 })
          | _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "check", .heapRef a :: rest =>
        if cls == dcpClsSnapRes && desc == "()V" then
          match st.jvmHeap.get? a with
          | some (.instance "androidx/compose/runtime/snapshots/SnapshotApplyResult" fs) =>
            let h' := st.jvmHeap.setFast a (.instance dcpClsSnapRes (updFs fs "checked" (.bool true)))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "dispose", .heapRef a :: rest =>
        if cls == dcpClsMutSnap && desc == "()V" then
          match st.jvmHeap.get? a with
          | some (.instance "androidx/compose/runtime/snapshots/MutableSnapshot" fs) =>
            let h' := st.jvmHeap.setFast a (.instance dcpClsMutSnap (updFs fs "disposed" (.bool true)))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "getThrowable", .heapRef a :: rest =>
        if cls == dcpClsRSFailure && desc == "()Ljava/lang/Throwable;" then
          match st.jvmHeap.readField? (.heapRef a) "throwable" with
          | some t => .inl (some { st with pc := st.pc + 1, stack := t :: rest })
          | none => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "getNewPreferencesProto", .heapRef a :: rest =>
        if cls == dcpClsTransform && desc == "()Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;" then
          match st.jvmHeap.readField? (.heapRef a) "newPreferencesProto" with
          | some p => .inl (some { st with pc := st.pc + 1, stack := p :: rest })
          | none => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match method, st.stack with
      | "getValue", .heapRef a :: rest =>
        if cls == dcpClsState && desc == "()Ljava/lang/Object;" then
          match st.jvmHeap.get? a with
          | some (.instance "androidx/compose/runtime/MutableState" [("value", v)]) =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "setValue", nv :: .heapRef a :: rest =>
        if cls == dcpClsMutState && desc == "(Ljava/lang/Object;)V" then
          match st.jvmHeap.get? a with
          | some (.instance "androidx/compose/runtime/MutableState" _) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (dcpMut nv) })
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "getDataStore", _cont :: .heapRef a :: rest =>
        if cls == dcpClsPrefsDS && desc == "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match st.jvmHeap.readField? (.heapRef a) "dataStoreResult" with
          | some r => .inl (some { st with pc := st.pc + 1, stack := r :: rest })
          | none => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "getData", .heapRef a :: rest =>
        if cls == dcpClsDataStore && desc == "()Lkotlinx/coroutines/flow/Flow;" then
          match st.jvmHeap.readField? (.heapRef a) "data" with
          | some f => .inl (some { st with pc := st.pc + 1, stack := f :: rest })
          | none => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "updateData", _cont :: fn :: .heapRef a :: rest =>
        if cls == dcpClsDataStore && desc == "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match st.jvmHeap.get? a with
          | some (.instance objCls fs) =>
            match (fs.find? (fun (f, _) => f == "updateDataResult")).map Prod.snd with
            | some r =>
              let h' := st.jvmHeap.setFast a (.instance objCls (updFs fs "lastTransform" fn))
              .inl (some { st with pc := st.pc + 1, stack := r :: rest, jvmHeap := h' })
            | none => .inr none
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "collect", _cont :: coll :: .heapRef a :: rest =>
        if cls == dcpClsFlow && desc == "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match st.jvmHeap.get? a with
          | some (.instance objCls fs) =>
            match (fs.find? (fun (f, _) => f == "collectResult")).map Prod.snd with
            | some r =>
              let h' := st.jvmHeap.setFast a (.instance objCls (updFs fs "lastCollector" coll))
              .inl (some { st with pc := st.pc + 1, stack := r :: rest, jvmHeap := h' })
            | none => .inr none
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "emit", _cont :: item :: .heapRef a :: rest =>
        if cls == dcpClsFlowColl && desc == "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match st.jvmHeap.get? a with
          | some (.instance objCls fs) =>
            match (fs.find? (fun (f, _) => f == "emitResult")).map Prod.snd with
            | some r =>
              let h' := st.jvmHeap.setFast a (.instance objCls (updFs fs "lastEmitted" item))
              .inl (some { st with pc := st.pc + 1, stack := r :: rest, jvmHeap := h' })
            | none => .inr none
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "invoke", arg :: .heapRef a :: rest =>
        if cls == dcpClsFn1 && desc == "(Ljava/lang/Object;)Ljava/lang/Object;" then
          match st.jvmHeap.get? a with
          | some (.instance "kotlin/jvm/functions/Function1" fs) =>
            let h1 := st.jvmHeap.setFast a (.instance dcpClsFn1 (updFs fs "invokedWith" arg))
            let h2 := match arg, (fs.find? (fun (f, _) => f == "outputProto")).map Prod.snd with
              | .heapRef ta, some newP =>
                match h1.get? ta with
                | some (.instance objCls tfs) => h1.setFast ta (.instance objCls (updFs tfs "newPreferencesProto" newP))
                | _ => h1
              | _, _ => h1
            let uVal := (st.jvmHeap.getStatic? "kotlin/Unit" "INSTANCE").getD .unit
            .inl (some { st with pc := st.pc + 1, stack := uVal :: rest, jvmHeap := h2 })
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "e", msgFn :: tag :: thr :: .heapRef a :: rest =>
        if cls == dcpClsLogger && desc == "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V" then
          match st.jvmHeap.get? a with
          | some (.instance objCls fs) =>
            let fs1 := updFs (updFs (updFs fs "lastErrorThrowable" thr) "lastErrorTag" tag) "lastErrorMsgFn" msgFn
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance objCls fs1) })
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | _, _ => prefBaseHooks.stepInvokeInterface st cls method desc
    stepInvokeDynamic := fun st bsmKind bsmArg desc =>
      if bsmKind == "LambdaMetafactory" && desc == "()Lkotlin/jvm/functions/Function0;" then
        let (a, h') := st.jvmHeap.allocFast (.instance dcpClsFn0 [("target", .str bsmArg)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: st.stack, jvmHeap := h' })
      else .inr none }

private def dcpHooks1 (mapProto : PreferencesProtoModel → LoadedPrefsModel := fun _ => default) :
    Jvm.JvmHooks PrefExt Unit :=
  let leaf := dcpLeafHooks mapProto
  { leaf with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "setLoadedPreferencesState" && cls == dcpCls &&
          desc == "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)V" then
        match st.stack with
        | rs :: sv :: rest =>
          match Jvm.runJvmRes leaf 20 DefaultComposeLifePreferences_setLoadedPreferencesState_prog
              (initPrefJvmState [(0, sv), (1, rs)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => leaf.stepInvokeSpecial st cls method desc
      else if method == "<init>" then
        match cls, st.stack with
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$1", cont :: owner :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update_1_init_prog
              (initPrefJvmState [(0, sv), (1, owner), (2, cont)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3", cont :: owner :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update_3_init_prog
              (initPrefJvmState [(0, sv), (1, owner), (2, cont)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$4", cont :: owner :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update_4_init_prog
              (initPrefJvmState [(0, sv), (1, owner), (2, cont)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$5", cont :: blk :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update_5_init_prog
              (initPrefJvmState [(0, sv), (1, blk), (2, cont)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1", fl :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update__inlined_map_1_init_prog
              (initPrefJvmState [(0, sv), (1, fl)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$1", cont :: owner :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update__inlined_map_1_1_init_prog
              (initPrefJvmState [(0, sv), (1, owner), (2, cont)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$2", coll :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update__inlined_map_1_2_init_prog
              (initPrefJvmState [(0, sv), (1, coll)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$$inlined$map$1$2$1", cont :: owner :: sv :: rest =>
          match Jvm.runJvmRes leaf 15 DefaultComposeLifePreferences_update__inlined_map_1_2_1_init_prog
              (initPrefJvmState [(0, sv), (1, owner), (2, cont)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _ => leaf.stepInvokeSpecial st cls method desc
      else leaf.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if method == "access$getLogger$p" && cls == dcpCls &&
          desc == "(Lcom/alexvanyo/composelife/preferences/DefaultComposeLifePreferences;)Lcom/alexvanyo/composelife/logging/Logger;" then
        match st.stack with
        | sv :: rest =>
          match Jvm.runJvmRes leaf 10 DefaultComposeLifePreferences_access_getLogger_p_prog
              (initPrefJvmState [(0, sv)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => leaf.stepInvokeStatic st cls method desc
      else leaf.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invokeSuspend" && cls == dcpClsU5 && desc == "(Ljava/lang/Object;)Ljava/lang/Object;" then
        match st.stack with
        | arg :: sv :: rest =>
          match Jvm.runJvmRes leaf 40 DefaultComposeLifePreferences_update_5_invokeSuspend_prog
              (initPrefJvmState [(0, sv), (1, arg)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => leaf.stepInvokeVirtual st cls method desc
      else leaf.stepInvokeVirtual st cls method desc }

private def dcpHooks2 (mapProto : PreferencesProtoModel → LoadedPrefsModel := fun _ => default) :
    Jvm.JvmHooks PrefExt Unit :=
  let h1 := dcpHooks1 mapProto
  { h1 with
    stepInvokeStatic := fun st cls method desc =>
      if method == "access$setLoadedPreferencesState" && cls == dcpCls &&
          desc == "(Lcom/alexvanyo/composelife/preferences/DefaultComposeLifePreferences;Lcom/alexvanyo/composelife/resourcestate/ResourceState;)V" then
        match st.stack with
        | rs :: sv :: rest =>
          match Jvm.runJvmRes h1 15 DefaultComposeLifePreferences_access_setLoadedPreferencesState_prog
              (initPrefJvmState [(0, sv), (1, rs)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h1.stepInvokeStatic st cls method desc
      else h1.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "create", cont :: arg :: sv :: rest =>
        if cls == dcpClsU3 && desc == "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" then
          match Jvm.runJvmRes h1 25 DefaultComposeLifePreferences_update_3_create_prog
              (initPrefJvmState [(0, sv), (1, arg), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else if cls == dcpClsU5 && desc == "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" then
          match Jvm.runJvmRes h1 25 DefaultComposeLifePreferences_update_5_create_prog
              (initPrefJvmState [(0, sv), (1, arg), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h1.stepInvokeVirtual st cls method desc
      | "collect", cont :: coll :: sv :: rest =>
        if cls == dcpClsMap1 && desc == "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match Jvm.runJvmRes h1 100 DefaultComposeLifePreferences_update__inlined_map_1_collect_prog
              (initPrefJvmState [(0, sv), (1, coll), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h1.stepInvokeVirtual st cls method desc
      | "emit", cont :: item :: sv :: rest =>
        if cls == dcpClsMap12 && desc == "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match Jvm.runJvmRes h1 100 DefaultComposeLifePreferences_update__inlined_map_1_2_emit_prog
              (initPrefJvmState [(0, sv), (1, item), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h1.stepInvokeVirtual st cls method desc
      | "update", cont :: sv :: rest =>
        if cls == dcpCls && desc == "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match Jvm.runJvmRes h1 120 DefaultComposeLifePreferences_update_prog
              (initPrefJvmState [(0, sv), (1, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else if cls == dcpCls && desc == "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match rest with
          | sv' :: rest' =>
            match Jvm.runJvmRes h1 120 DefaultComposeLifePreferences_update_1_prog
                (initPrefJvmState [(0, sv'), (1, sv), (2, cont)] st.jvmHeap) with
            | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest', jvmHeap := e.jvmHeap })
            | none => .inr none
          | _ => h1.stepInvokeVirtual st cls method desc
        else h1.stepInvokeVirtual st cls method desc
      | _, _ => h1.stepInvokeVirtual st cls method desc }

private def dcpHooks3 (mapProto : PreferencesProtoModel → LoadedPrefsModel := fun _ => default) :
    Jvm.JvmHooks PrefExt Unit :=
  let h2 := dcpHooks2 mapProto
  { h2 with
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invokeSuspend" && cls == dcpClsU3 && desc == "(Ljava/lang/Object;)Ljava/lang/Object;" then
        match st.stack with
        | arg :: sv :: rest =>
          match Jvm.runJvmResWithHandlers h2 DefaultComposeLifePreferences_update_3_invokeSuspend_handlers
              (fun _ _ => none) 120 DefaultComposeLifePreferences_update_3_invokeSuspend_prog
              (initPrefJvmState [(0, sv), (1, arg)] st.jvmHeap) with
          | some (.returned rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | _ => .inr none
        | _ => h2.stepInvokeVirtual st cls method desc
      else if method == "invoke" && cls == dcpClsU5 &&
          desc == "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
        match st.stack with
        | cont :: protoVal :: sv :: rest =>
          match Jvm.runJvmRes h2 30 DefaultComposeLifePreferences_update_5_invoke_prog
              (initPrefJvmState [(0, sv), (1, protoVal), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h2.stepInvokeVirtual st cls method desc
      else h2.stepInvokeVirtual st cls method desc }

private def dcpHooks4 (mapProto : PreferencesProtoModel → LoadedPrefsModel := fun _ => default) :
    Jvm.JvmHooks PrefExt Unit :=
  let h3 := dcpHooks3 mapProto
  { h3 with
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invoke" && cls == dcpClsU3 &&
          desc == "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
        match st.stack with
        | cont :: rs :: sv :: rest =>
          match Jvm.runJvmRes h3 30 DefaultComposeLifePreferences_update_3_invoke_prog
              (initPrefJvmState [(0, sv), (1, rs), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h3.stepInvokeVirtual st cls method desc
      else h3.stepInvokeVirtual st cls method desc }

local instance : Jvm.HasDefaultIsZero (dcpLeafHooks f) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero (dcpHooks1 f) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero (dcpHooks2 f) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero (dcpHooks3 f) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero (dcpHooks4 f) := ⟨rfl⟩

/-! ### Core `DefaultComposeLifePreferences` Methods -/

theorem defaultComposeLifePreferences_clinit_equiv :
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 5 DefaultComposeLifePreferences_clinit_prog
      (initPrefJvmState [] {}) = some (.unit, endSt) ∧ endSt.jvmHeap = {} :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpCls [], .instance dcpClsPrefsDS [], .instance dcpClsLogger [], .instance dcpClsRSLoading []]
        statics := [(dcpClsRSLoading, "INSTANCE", .heapRef 3)] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 40 DefaultComposeLifePreferences_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferencesDataStore" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "logger" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "loadedPreferencesState$delegate" = some (.heapRef 4) ∧
      endSt.jvmHeap.get? 4 = some (dcpMut (.heapRef 3)) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_getLoadedPreferencesState_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpCls [("loadedPreferencesState$delegate", .heapRef 1)], dcpMut (.heapRef 2),
          .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))]]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 25 DefaultComposeLifePreferences_getLoadedPreferencesState_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.heapRef 2, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_setLoadedPreferencesState_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpCls [("loadedPreferencesState$delegate", .heapRef 1)], dcpMut (.heapRef 2),
          .instance dcpClsRSLoading [], .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))]]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 25 DefaultComposeLifePreferences_setLoadedPreferencesState_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 3)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 = some (dcpMut (.heapRef 3)) :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_access_setLoadedPreferencesState_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpCls [("loadedPreferencesState$delegate", .heapRef 1)], dcpMut (.heapRef 2),
          .instance dcpClsRSLoading [], .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))]]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1) 20 DefaultComposeLifePreferences_access_setLoadedPreferencesState_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 3)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 1 = some (dcpMut (.heapRef 3)) :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_access_getLogger_p_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpCls [("logger", .heapRef 1)], .instance dcpClsLogger []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 10 DefaultComposeLifePreferences_access_getLogger_p_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

/-! ### `$update$1` and `update()` Coroutine State Machine -/

theorem defaultComposeLifePreferences_update_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsU1 [], .instance dcpCls [], .instance dcpClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_suspends_at_getDataStore_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance dcpCls [("preferencesDataStore", .heapRef 2)],
          .instance dcpClsPrefsDS [("dataStoreResult", .heapRef 0)],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1) 150 DefaultComposeLifePreferences_update_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 3)] jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "label" = some (.i32 1) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

theorem defaultComposeLifePreferences_update_runs_pipeline_to_awaitCancellation_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpCls [("preferencesDataStore", .heapRef 3)],
          .instance dcpClsPrefsDS [("dataStoreResult", .heapRef 4)],
          .instance dcpClsDataStore [("data", .heapRef 5)],
          .instance dcpClsFlow [],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1),
          ("kotlinx/coroutines/flow/FlowKt", "collectResult", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1) 150 DefaultComposeLifePreferences_update_prog
      (initPrefJvmState [(0, .heapRef 2), (1, .heapRef 6)] jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "label" = some (.i32 3) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

theorem defaultComposeLifePreferences_update_1_invokeSuspend_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpCls [("preferencesDataStore", .heapRef 3)],
          .instance dcpClsPrefsDS [("dataStoreResult", .heapRef 0)],
          .instance dcpClsU1 [("this$0", .heapRef 2), ("label", .i32 2), ("result", .null)]]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks2) 40 DefaultComposeLifePreferences_update_1_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 4), (1, .heapRef 1)] jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "label" = some (.i32 3) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

/-! ### `$update$3` (`onEach` Lambda + Exception Handler Table) -/

theorem defaultComposeLifePreferences_update_3_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsU3 [], .instance dcpCls [], .instance dcpClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update_3_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_3_invokeSuspend_lambda_0_0_equiv :
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 10 DefaultComposeLifePreferences_update_3_invokeSuspend_lambda_0_0_prog
      (initPrefJvmState [] {}) = some (.str "Error loading preferences", endSt) ∧ endSt.jvmHeap = {} :=
  ⟨_, rfl, rfl⟩

/-- Non-failure path of `DefaultComposeLifePreferences$update$3.invokeSuspend`, verified under
    its lifted exception handler table `DefaultComposeLifePreferences_update_3_invokeSuspend_handlers`:
    updates `loadedPreferencesState`, restores snapshot, applies and checks snapshot, disposes
    snapshot, and returns `Unit.INSTANCE`. -/
theorem defaultComposeLifePreferences_update_3_invokeSuspend_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsSnapComp [],
          .instance dcpCls [("loadedPreferencesState$delegate", .heapRef 4), ("logger", .heapRef 5)],
          dcpMut (.heapRef 6),
          .instance dcpClsLogger [],
          .instance dcpClsRSLoading [],
          .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))],
          .instance dcpClsU3 [("this$0", .heapRef 3), ("L$0", .heapRef 7), ("label", .i32 0)]]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1),
          (dcpClsSnap, "Companion", .heapRef 2)] }
    ∃ endSt, Jvm.runJvmResWithHandlers (dcpHooks2) DefaultComposeLifePreferences_update_3_invokeSuspend_handlers
      (fun _ _ => none) 120 DefaultComposeLifePreferences_update_3_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 8), (1, .heapRef 1)] jh0) = some (.returned (.heapRef 1), endSt) ∧
      endSt.jvmHeap =
        { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
            .instance "kotlin/Unit" [],
            .instance dcpClsSnapComp [],
            .instance dcpCls [("loadedPreferencesState$delegate", .heapRef 4), ("logger", .heapRef 5)],
            dcpMut (.heapRef 7),
            .instance dcpClsLogger [],
            .instance dcpClsRSLoading [],
            .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))],
            .instance dcpClsU3 [("this$0", .heapRef 3), ("L$0", .heapRef 7), ("label", .i32 0)],
            .instance dcpClsMutSnap [("disposed", .bool true), ("applied", .bool true), ("restored", .heapRef 10), ("madeCurrent", .bool true)],
            .instance dcpClsSnap [],
            .instance dcpClsSnapRes [("checked", .bool true)]]
          statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
            ("kotlin/Unit", "INSTANCE", .heapRef 1),
            (dcpClsSnap, "Companion", .heapRef 2)] } := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

/-- Failure path of `DefaultComposeLifePreferences$update$3.invokeSuspend`, exercising every
    unwind branch of `DefaultComposeLifePreferences_update_3_invokeSuspend_handlers`:
    updates `loadedPreferencesState` to the failure state, logs the error via `Logger.e`,
    throws the failure's `Throwable`, restores the snapshot in the inner `finally`, marks
    `failed = true` in the `Throwable` catch block, skips `apply().check()` and calls
    `dispose()` in the outer `finally`, and rethrows the `Throwable`. -/
theorem defaultComposeLifePreferences_update_3_invokeSuspend_failure_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsSnapComp [],
          .instance dcpCls [("loadedPreferencesState$delegate", .heapRef 4), ("logger", .heapRef 5)],
          dcpMut (.heapRef 6),
          .instance dcpClsLogger [],
          .instance dcpClsRSLoading [],
          .instance "java/lang/Throwable" [],
          .instance dcpClsRSFailure [("throwable", .heapRef 7)],
          .instance dcpClsU3 [("this$0", .heapRef 3), ("L$0", .heapRef 8), ("label", .i32 0)]]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1),
          (dcpClsSnap, "Companion", .heapRef 2)] }
    ∃ endSt, Jvm.runJvmResWithHandlers (dcpHooks2) DefaultComposeLifePreferences_update_3_invokeSuspend_handlers
      (fun _ _ => none) 120 DefaultComposeLifePreferences_update_3_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 9), (1, .heapRef 1)] jh0) = some (.thrown (.heapRef 7), endSt) ∧
      endSt.jvmHeap =
        { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
            .instance "kotlin/Unit" [],
            .instance dcpClsSnapComp [],
            .instance dcpCls [("loadedPreferencesState$delegate", .heapRef 4), ("logger", .heapRef 5)],
            dcpMut (.heapRef 8),
            .instance dcpClsLogger [("lastErrorMsgFn", .heapRef 12), ("lastErrorTag", .str "DefaultComposeLifePreferences"), ("lastErrorThrowable", .heapRef 7)],
            .instance dcpClsRSLoading [],
            .instance "java/lang/Throwable" [],
            .instance dcpClsRSFailure [("throwable", .heapRef 7)],
            .instance dcpClsU3 [("this$0", .heapRef 3), ("L$0", .heapRef 8), ("label", .i32 0)],
            .instance dcpClsMutSnap [("disposed", .bool true), ("restored", .heapRef 11), ("madeCurrent", .bool true), ("applied", .bool false)],
            .instance dcpClsSnap [],
            .instance dcpClsFn0 [("target", .str "REF_invokeStatic com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$update$3.invokeSuspend$lambda$0$0:()Ljava/lang/String;")]]
          statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
            ("kotlin/Unit", "INSTANCE", .heapRef 1),
            (dcpClsSnap, "Companion", .heapRef 2)] } := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

theorem defaultComposeLifePreferences_update_3_create_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsU3 [("this$0", .heapRef 1)], .instance dcpCls [],
          .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))], .instance dcpClsCont []]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1) 30 DefaultComposeLifePreferences_update_3_create_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .heapRef 3)] jh0) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "L$0" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_3_invoke_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsSnapComp [],
          .instance dcpCls [("loadedPreferencesState$delegate", .heapRef 4), ("logger", .heapRef 5)],
          dcpMut (.heapRef 6),
          .instance dcpClsLogger [],
          .instance dcpClsRSLoading [],
          .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))],
          .instance dcpClsU3 [("this$0", .heapRef 3)],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1),
          (dcpClsSnap, "Companion", .heapRef 2)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks3) 30 DefaultComposeLifePreferences_update_3_invoke_prog
      (initPrefJvmState [(0, .heapRef 8), (1, .heapRef 7), (2, .heapRef 9)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 4 = some (dcpMut (.heapRef 7)) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

theorem defaultComposeLifePreferences_update_3_invoke_1_equiv (lp : LoadedPrefsModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsSnapComp [],
          .instance dcpCls [("loadedPreferencesState$delegate", .heapRef 4), ("logger", .heapRef 5)],
          dcpMut (.heapRef 6),
          .instance dcpClsLogger [],
          .instance dcpClsRSLoading [],
          .instance dcpClsRSSuccess [("value", .ext (.loadedPrefs lp))],
          .instance dcpClsU3 [("this$0", .heapRef 3)],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1),
          (dcpClsSnap, "Companion", .heapRef 2)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks4) 30 DefaultComposeLifePreferences_update_3_invoke_1_prog
      (initPrefJvmState [(0, .heapRef 8), (1, .heapRef 7), (2, .heapRef 9)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 4 = some (dcpMut (.heapRef 7)) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

/-! ### `$update$4`, `$update$5`, and `update(block)` Coroutine State Machine -/

theorem defaultComposeLifePreferences_update_4_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsU4 [], .instance dcpCls [], .instance dcpClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update_4_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_5_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsU5 [], .instance dcpClsFn1 [], .instance dcpClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update_5_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$block" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_5_invokeSuspend_equiv (p p' : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsFn1 [("outputProto", .ext (.prefsProto p'))],
          .instance dcpClsU5 [("$block", .heapRef 2), ("L$0", .ext (.prefsProto p)), ("label", .i32 0)]]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 50 DefaultComposeLifePreferences_update_5_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 3), (1, .heapRef 1)] jh0) = some (.ext (.prefsProto p'), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "invokedWith" = some (.heapRef 4) :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_5_create_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsU5 [("$block", .heapRef 1)], .instance dcpClsFn1 [], .instance dcpClsCont []]
        statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1) 30 DefaultComposeLifePreferences_update_5_create_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .heapRef 2)] jh0) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "$block" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "L$0" = some (.ext (.prefsProto p)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_5_invoke_equiv (p p' : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsFn1 [("outputProto", .ext (.prefsProto p'))],
          .instance dcpClsU5 [("$block", .heapRef 2)],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks2) 30 DefaultComposeLifePreferences_update_5_invoke_prog
      (initPrefJvmState [(0, .heapRef 3), (1, .ext (.prefsProto p)), (2, .heapRef 4)] jh0) =
        some (.ext (.prefsProto p'), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "invokedWith" = some (.heapRef 6) :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_5_invoke_1_equiv (p p' : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsFn1 [("outputProto", .ext (.prefsProto p'))],
          .instance dcpClsU5 [("$block", .heapRef 2)],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks3) 30 DefaultComposeLifePreferences_update_5_invoke_1_prog
      (initPrefJvmState [(0, .heapRef 3), (1, .ext (.prefsProto p)), (2, .heapRef 4)] jh0) =
        some (.ext (.prefsProto p'), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "invokedWith" = some (.heapRef 6) :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_update_1_completes_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpCls [("preferencesDataStore", .heapRef 3)],
          .instance dcpClsPrefsDS [("dataStoreResult", .heapRef 4)],
          .instance dcpClsDataStore [("updateDataResult", .heapRef 1)],
          .instance dcpClsFn1 [],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1) 150 DefaultComposeLifePreferences_update_1_prog
      (initPrefJvmState [(0, .heapRef 2), (1, .heapRef 5), (2, .heapRef 6)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "lastTransform" = some (.heapRef 8) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "$block" = some (.heapRef 5) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem defaultComposeLifePreferences_update_4_invokeSuspend_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpCls [("preferencesDataStore", .heapRef 3)],
          .instance dcpClsPrefsDS [("dataStoreResult", .heapRef 4)],
          .instance dcpClsDataStore [("updateDataResult", .heapRef 1)],
          .instance dcpClsFn1 [],
          .instance dcpClsU4 [("this$0", .heapRef 2), ("L$0", .heapRef 5), ("label", .i32 2), ("result", .null)]]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks2) 40 DefaultComposeLifePreferences_update_4_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 6), (1, .heapRef 1)] jh0) = some (.heapRef 1, endSt) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step

/-! ### `$update$$inlined$map$1` and Inner Flow/Continuation Classes -/

theorem defaultComposeLifePreferences_update__inlined_map_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsMap1 [], .instance dcpClsFlow []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update__inlined_map_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_unsafeTransform$inlined" = some (.heapRef 1) :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_update__inlined_map_1_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsMap11 [], .instance dcpClsMap1 [], .instance dcpClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update__inlined_map_1_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update__inlined_map_1_2_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsMap12 [], .instance dcpClsFlowColl []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update__inlined_map_1_2_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_unsafeFlow" = some (.heapRef 1) :=
  ⟨_, rfl, rfl⟩

theorem defaultComposeLifePreferences_update__inlined_map_1_2_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance dcpClsMap121 [], .instance dcpClsMap12 [], .instance dcpClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (dcpLeafHooks) 20 DefaultComposeLifePreferences_update__inlined_map_1_2_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifePreferences_update__inlined_map_1_collect_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsFlow [("collectResult", .heapRef 1)],
          .instance dcpClsMap1 [("$this_unsafeTransform$inlined", .heapRef 2)],
          .instance dcpClsFlowColl [],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1) 120 DefaultComposeLifePreferences_update__inlined_map_1_collect_prog
      (initPrefJvmState [(0, .heapRef 3), (1, .heapRef 4), (2, .heapRef 5)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "lastCollector" = some (.heapRef 7) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "$this_unsafeFlow" = some (.heapRef 4) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem defaultComposeLifePreferences_update__inlined_map_1_1_invokeSuspend_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsFlow [("collectResult", .heapRef 1)],
          .instance dcpClsMap1 [("$this_unsafeTransform$inlined", .heapRef 2)],
          .instance dcpClsFlowColl [],
          .instance dcpClsMap11 [("this$0", .heapRef 3), ("L$0", .heapRef 4), ("L$1", .null), ("L$2", .heapRef 4),
            ("label", .i32 1), ("result", .null)]]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks2) 40 DefaultComposeLifePreferences_update__inlined_map_1_1_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 5), (1, .heapRef 1)] jh0) = some (.heapRef 1, endSt) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step

theorem defaultComposeLifePreferences_update__inlined_map_1_2_emit_equiv
    (mapProto : PreferencesProtoModel → LoadedPrefsModel) (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsFlowColl [("emitResult", .heapRef 1)],
          .instance dcpClsMap12 [("$this_unsafeFlow", .heapRef 2)],
          .instance dcpClsCont []]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks1 mapProto) 120 DefaultComposeLifePreferences_update__inlined_map_1_2_emit_prog
      (initPrefJvmState [(0, .heapRef 3), (1, .ext (.prefsProto p)), (2, .heapRef 4)] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "lastEmitted" = some (.ext (.loadedPrefs (mapProto p))) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step
  · rfl

theorem defaultComposeLifePreferences_update__inlined_map_1_2_1_invokeSuspend_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/CoroutineSingletons" [],
          .instance "kotlin/Unit" [],
          .instance dcpClsFlowColl [("emitResult", .heapRef 1)],
          .instance dcpClsMap12 [("$this_unsafeFlow", .heapRef 2)],
          .instance dcpClsMap121 [("this$0", .heapRef 3), ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .heapRef 2),
            ("label", .i32 1), ("result", .null)]]
        statics := [("kotlin/coroutines/intrinsics/IntrinsicsKt", "COROUTINE_SUSPENDED", .heapRef 0),
          ("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (dcpHooks2) 40 DefaultComposeLifePreferences_update__inlined_map_1_2_1_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 4), (1, .heapRef 1)] jh0) = some (.heapRef 1, endSt) := by
  dsimp only; jvm_to_fast
  · jvm_auto_step

end Preferences.KotlinJvmVerification
