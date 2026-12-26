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

/-! ### Class Name Constants and Heap Helpers -/

private abbrev odsClsStore := "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore"
private abbrev odsClsCreate1 := "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$createDataStore$1"
private abbrev odsClsUpd1 := "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$1"
private abbrev odsClsUpd21 := "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1"
private abbrev odsClsUpd211 := "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1$1"
private abbrev odsClsPrefsKt := "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt"
private abbrev odsClsMig1 := "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$1"
private abbrev odsClsMig2 := "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$2"
private abbrev odsClsMig3 := "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$3"
private abbrev odsClsSer1 := "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$serializer$1"
private abbrev odsClsProto := "com/alexvanyo/composelife/preferences/proto/PreferencesProto"
private abbrev odsClsLoadedComp := "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences$Companion"
private abbrev odsClsCorrEx := "androidx/datastore/core/CorruptionException"
private abbrev odsClsCorrH := "androidx/datastore/core/handlers/ReplaceFileCorruptionHandler"
private abbrev odsClsOkioStorage := "androidx/datastore/core/okio/OkioStorage"
private abbrev odsClsDataStore := "androidx/datastore/core/DataStore"
private abbrev odsClsDSFactory := "androidx/datastore/core/DataStoreFactory"
private abbrev odsClsMutex := "kotlinx/coroutines/sync/Mutex"
private abbrev odsClsDeferred := "kotlinx/coroutines/CompletableDeferred"
private abbrev odsClsDisp := "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
private abbrev odsClsScope := "kotlinx/coroutines/CoroutineScope"
private abbrev odsClsCont := "kotlin/coroutines/Continuation"
private abbrev odsClsLazy := "kotlin/Lazy"
private abbrev odsClsAdapter := "com/squareup/wire/ProtoAdapter"
private abbrev odsClsSource := "okio/BufferedSource"
private abbrev odsClsSink := "okio/BufferedSink"
private abbrev odsClsFileSystem := "okio/FileSystem"

private structure OdsEnv where
  suspAddr : Nat := 0
  mutexSusp : Bool := false
  deriving Inhabited

private def odsUpdFs (fs : List (String × PVal)) (k : String) (v : PVal) : List (String × PVal) :=
  (k, v) :: fs.filter (fun (f, _) => f != k)

private def odsCompanionObj (rrSid rrVid spSid spVid ppSid ppVid : String) : Jvm.HeapObj PrefExt :=
  .instance odsClsLoadedComp
    [ ("rrSid", .ext (.uuid rrSid)), ("rrVid", .ext (.uuid rrVid))
    , ("spSid", .ext (.uuid spSid)), ("spVid", .ext (.uuid spVid))
    , ("ppSid", .ext (.uuid ppSid)), ("ppVid", .ext (.uuid ppVid)) ]

private def odsDefaultProto (rrSid rrVid spSid spVid ppSid ppVid : String) : PreferencesProtoModel :=
  { roundRectangleSessionId := some rrSid
  , roundRectangleValueId := some rrVid
  , syncPeriodSessionId := some spSid
  , syncPeriodValueId := some spVid
  , pruningPeriodSessionId := some ppSid
  , pruningPeriodValueId := some ppVid }

/-! ### Layered JVM Hooks -/

private def odsIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$1", "androidx/datastore/core/DataMigration"
  | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$2", "androidx/datastore/core/DataMigration"
  | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$3", "androidx/datastore/core/DataMigration"
  | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$serializer$1", "androidx/datastore/core/okio/OkioSerializer"
  | "androidx/datastore/core/okio/OkioStorage", "androidx/datastore/core/Storage"
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$createDataStore$1", "kotlin/jvm/functions/Function0"
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$1", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1", "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1$1", "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1$1", "kotlin/jvm/functions/Function2"
  | "java/io/IOException", "java/lang/Throwable"
  | "java/lang/RuntimeException", "java/lang/Throwable"
  | "androidx/datastore/core/CorruptionException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => prefIsSubtypeOf subCls supCls

private def odsCheckCast (cls : String) (v : PVal) : Option PVal :=
  match v with
  | .ext (.prefsProto _) => if cls == odsClsProto then some v else prefBaseHooks.checkCast cls v
  | _ => prefBaseHooks.checkCast cls v

private def odsCompanionGetter? (method : String) : Option String :=
  match method.utf8ByteSize with
  | 57 => if method == "getDefaultRoundRectangleSessionId$ComposeLife_preferences" then some "rrSid" else none
  | 55 => if method == "getDefaultRoundRectangleValueId$ComposeLife_preferences" then some "rrVid" else none
  | 82 => if method == "getDefaultPatternCollectionsSynchronizationPeriodSessionId$ComposeLife_preferences" then some "spSid" else none
  | 80 => if method == "getDefaultPatternCollectionsSynchronizationPeriodValueId$ComposeLife_preferences" then some "spVid" else none
  | 65 => if method == "getDefaultCellStatePruningPeriodSessionId$ComposeLife_preferences" then some "ppSid" else none
  | 63 => if method == "getDefaultCellStatePruningPeriodValueId$ComposeLife_preferences" then some "ppVid" else none
  | _ => none

private def odsLeafHooks (env : OdsEnv := {}) : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    isSubtypeOf := odsIsSubtypeOf
    checkCast := odsCheckCast
    stepInvokeDynamic := fun st bsmKind _bsmArg _desc =>
      if bsmKind == "LambdaMetafactory" then
        let (a, h') := st.jvmHeap.allocFast (.instance "kotlin/jvm/functions/Function1"
          [("target", .str "corruptionHandler$lambda$0")])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: st.stack, jvmHeap := h' })
      else .inr none
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls, st.stack with
        | "androidx/datastore/core/CorruptionException", cause :: .str msg :: .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance "androidx/datastore/core/CorruptionException" _) =>
            let h' := st.jvmHeap.setFast a (.instance odsClsCorrEx [("message", .str msg), ("cause", cause)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "androidx/datastore/core/handlers/ReplaceFileCorruptionHandler", fn :: .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance "androidx/datastore/core/handlers/ReplaceFileCorruptionHandler" _) =>
            let h' := st.jvmHeap.setFast a (.instance odsClsCorrH [("produceNewData", fn)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "androidx/datastore/core/okio/OkioStorage", .null :: .i32 4 :: prodPath :: _coord :: ser :: fs :: .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance "androidx/datastore/core/okio/OkioStorage" _) =>
            let h' := st.jvmHeap.setFast a (.instance odsClsOkioStorage
              [("fileSystem", fs), ("serializer", ser), ("producePath", prodPath)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        | "kotlin/KotlinNothingValueException", .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance "kotlin/KotlinNothingValueException" _) =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _ => .inr none
        | "kotlin/coroutines/jvm/internal/ContinuationImpl", comp :: .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance c fs) =>
            let unitVal := (st.jvmHeap.getStatic? "kotlin/Unit" "INSTANCE").getD .unit
            let fs' := odsUpdFs (odsUpdFs (odsUpdFs fs "completion" comp) "label" (.i32 0)) "result" unitVal
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
          | _ => .inr none
        | "kotlin/coroutines/jvm/internal/SuspendLambda", comp :: .i32 arity :: .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance c fs) =>
            let fs' := odsUpdFs (odsUpdFs (odsUpdFs fs "completion" comp) "arity" (.i32 arity)) "label" (.i32 0)
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
          | _ => .inr none
        | "kotlin/jvm/internal/PropertyReference0Impl",
            .i32 flags :: .str sig :: .str name :: .classRef owner :: recv :: .heapRef a :: rest =>
          match st.jvmHeap.get? a with
          | some (.instance c fs) =>
            let fs' := odsUpdFs (odsUpdFs (odsUpdFs (odsUpdFs (odsUpdFs fs "receiver" recv)
              "owner" (.classRef owner)) "name" (.str name)) "signature" (.str sig)) "flags" (.i32 flags)
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
          | _ => .inr none
        | "com/alexvanyo/composelife/preferences/proto/PreferencesProto",
            .null :: vMask :: vUnknown :: vPruneVal :: vPruneSess :: vPruneP :: vWinClip :: vSyncVal :: vSyncSess ::
            vSyncP :: vSyncMet :: vClip :: vOnb :: vMouse :: vStylus :: vTouch :: vNoKeep :: vDisGl ::
            vDisAgsl :: vQA :: vDark :: vRRVal :: vRRSess :: vRR :: vShape :: vAlg :: .heapRef a :: rest =>
          match st.jvmHeap.get? a, vMask.asI32? with
          | some (.instance "com/alexvanyo/composelife/preferences/proto/PreferencesProto" _), some mask =>
            match applyPrefsCopyDefault ({} : PreferencesProtoModel) vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl
                vDisGl vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal vWinClip
                vPruneP vPruneSess vPruneVal vUnknown mask with
            | some p' =>
              let v : PVal := .ext (.prefsProto p')
              let stack' := rest.map fun x => match x with | .heapRef r => if r == a then v else x | _ => x
              .inl (some { st with pc := st.pc + 1, stack := stack' })
            | none => .inr none
          | _, _ => .inr none
        | _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
      else prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match Jvm.kotlinCoroStdStaticStep st method (.heapRef env.suspAddr) with
      | some res => res
      | none =>
        match method, st.stack with
        | "boxBoolean", v :: rest =>
          if cls == "kotlin/coroutines/jvm/internal/Boxing" && desc == "(Z)Ljava/lang/Boolean;" then
            match v.asI32? with
            | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (x != 0) :: rest })
            | none => .inr none
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "copy$default",
            .null :: vMask :: vUnknown :: vPruneVal :: vPruneSess :: vPruneP :: vWinClip :: vSyncVal :: vSyncSess ::
            vSyncP :: vSyncMet :: vClip :: vOnb :: vMouse :: vStylus :: vTouch :: vNoKeep :: vDisGl ::
            vDisAgsl :: vQA :: vDark :: vRRVal :: vRRSess :: vRR :: vShape :: vAlg :: .ext (.prefsProto p) :: rest =>
          if cls == odsClsProto then
            match vMask.asI32? with
            | some mask =>
              match applyPrefsCopyDefault p vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
                  vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal vWinClip
                  vPruneP vPruneSess vPruneVal vUnknown mask with
              | some p' => .inl (some { st with pc := st.pc + 1, stack := .ext (.prefsProto p') :: rest })
              | none => .inr none
            | none => .inr none
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "toProto", .ext (.uuid s) :: rest =>
          if cls == "com/alexvanyo/composelife/preferences/UUIDExtensionsKt" then
            .inl (some { st with pc := st.pc + 1, stack := .ext (.uuidProto s) :: rest })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "Mutex$default", .null :: .i32 1 :: _locked :: rest =>
          if cls == "kotlinx/coroutines/sync/MutexKt" then
            let (a, h') := st.jvmHeap.allocFast (.instance odsClsMutex [("locked", .bool false)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "CompletableDeferred$default", .null :: .i32 1 :: _parent :: rest =>
          if cls == "kotlinx/coroutines/CompletableDeferredKt" then
            let (a, h') := st.jvmHeap.allocFast (.instance odsClsDeferred [("completed", .bool false), ("value", .null)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "withContext", cont :: fn :: ctx :: rest =>
          if cls == "kotlinx/coroutines/BuildersKt" then
            let (a, h') := st.jvmHeap.allocFast (.instance "kotlinx/coroutines/WithContextCall"
              [("context", ctx), ("block", fn), ("continuation", cont)])
            let h'' := h'.setStatic "kotlinx/coroutines/BuildersKt" "lastWithContext" (.heapRef a)
            .inl (some { st with pc := st.pc + 1, stack := .heapRef env.suspAddr :: rest, jvmHeap := h'' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "coroutineScope", cont :: fn :: rest =>
          if cls == "kotlinx/coroutines/CoroutineScopeKt" then
            let (a, h') := st.jvmHeap.allocFast (.instance "kotlinx/coroutines/CoroutineScopeCall"
              [("block", fn), ("continuation", cont)])
            let h'' := h'.setStatic "kotlinx/coroutines/CoroutineScopeKt" "lastCoroutineScope" (.heapRef a)
            .inl (some { st with pc := st.pc + 1, stack := .heapRef env.suspAddr :: rest, jvmHeap := h'' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | "awaitCancellation", cont :: rest =>
          if cls == "kotlinx/coroutines/DelayKt" then
            let (a, h') := st.jvmHeap.allocFast (.instance "kotlinx/coroutines/AwaitCancellationCall"
              [("continuation", cont)])
            let h'' := h'.setStatic "kotlinx/coroutines/DelayKt" "lastAwaitCancellation" (.heapRef a)
            .inl (some { st with pc := st.pc + 1, stack := .heapRef env.suspAddr :: rest, jvmHeap := h'' })
          else prefBaseHooks.stepInvokeStatic st cls method desc
        | _, _ => prefBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "decode", .heapRef src :: .heapRef ad :: rest =>
        if cls == odsClsAdapter && desc == "(Lokio/BufferedSource;)Ljava/lang/Object;" then
          match st.jvmHeap.get? ad, st.jvmHeap.readField? (.heapRef src) "decoded" with
          | some (.instance "com/squareup/wire/ProtoAdapter" _), some v =>
            .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | _, _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "encode", val :: .heapRef sink :: .heapRef ad :: rest =>
        if cls == odsClsAdapter && desc == "(Lokio/BufferedSink;Ljava/lang/Object;)V" then
          match st.jvmHeap.get? ad, st.jvmHeap.get? sink with
          | some (.instance "com/squareup/wire/ProtoAdapter" _), some (.instance "okio/BufferedSink" fs) =>
            let h' := st.jvmHeap.setFast sink (.instance odsClsSink (odsUpdFs fs "encoded" val))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _, _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | "create", scope :: migs :: corr :: storage :: .heapRef fac :: rest =>
        if cls == odsClsDSFactory then
          match st.jvmHeap.get? fac with
          | some (.instance "androidx/datastore/core/DataStoreFactory" _) =>
            let (a, h') := st.jvmHeap.allocFast (.instance odsClsDataStore
              [("storage", storage), ("corruptionHandler", corr), ("migrations", migs), ("scope", scope)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := h' })
          | _ => .inr none
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | _, .heapRef comp :: rest =>
        if cls == odsClsLoadedComp then
          match odsCompanionGetter? method with
          | some fld =>
            match st.jvmHeap.readField? (.heapRef comp) fld with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | none => prefBaseHooks.stepInvokeVirtual st cls method desc
        else prefBaseHooks.stepInvokeVirtual st cls method desc
      | _, _ => prefBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match method, st.stack with
      | "getValue", .heapRef a :: rest =>
        if cls == odsClsLazy && desc == "()Ljava/lang/Object;" then
          match st.jvmHeap.readField? (.heapRef a) "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "getIO", .heapRef a :: rest =>
        if cls == odsClsDisp && desc == "()Lkotlin/coroutines/CoroutineContext;" then
          match st.jvmHeap.readField? (.heapRef a) "io" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "await", _cont :: .heapRef a :: rest =>
        if cls == odsClsDeferred && desc == "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match st.jvmHeap.readField? (.heapRef a) "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "complete", val :: .heapRef a :: rest =>
        if cls == odsClsDeferred && desc == "(Ljava/lang/Object;)Z" then
          match st.jvmHeap.get? a with
          | some (.instance "kotlinx/coroutines/CompletableDeferred" fs) =>
            match (fs.find? (fun (f, _) => f == "completed")).map Prod.snd with
            | some (.bool false) =>
              let h' := st.jvmHeap.setFast a (.instance odsClsDeferred
                (odsUpdFs (odsUpdFs fs "completed" (.bool true)) "value" val))
              .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest, jvmHeap := h' })
            | some (.bool true) =>
              .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
            | _ => .inr none
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "lock", _cont :: _owner :: .heapRef a :: rest =>
        if cls == odsClsMutex && desc == "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" then
          match st.jvmHeap.get? a with
          | some (.instance "kotlinx/coroutines/sync/Mutex" fs) =>
            if env.mutexSusp then
              .inl (some { st with pc := st.pc + 1, stack := .heapRef env.suspAddr :: rest })
            else
              let unitVal := (st.jvmHeap.getStatic? "kotlin/Unit" "INSTANCE").getD .unit
              let h' := st.jvmHeap.setFast a (.instance odsClsMutex (odsUpdFs fs "locked" (.bool true)))
              .inl (some { st with pc := st.pc + 1, stack := unitVal :: rest, jvmHeap := h' })
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | "unlock", _owner :: .heapRef a :: rest =>
        if cls == odsClsMutex && desc == "(Ljava/lang/Object;)V" then
          match st.jvmHeap.get? a with
          | some (.instance "kotlinx/coroutines/sync/Mutex" fs) =>
            let h' := st.jvmHeap.setFast a (.instance odsClsMutex (odsUpdFs fs "locked" (.bool false)))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | _ => .inr none
        else prefBaseHooks.stepInvokeInterface st cls method desc
      | _, _ => prefBaseHooks.stepInvokeInterface st cls method desc }

private def odsHooks1 (env : OdsEnv := {}) : Jvm.JvmHooks PrefExt Unit :=
  let h0 := odsLeafHooks env
  { h0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls, st.stack with
        | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$serializer$1", sv :: rest =>
          match Jvm.runJvmRes h0 10 PreferencesDataStoreKt_serializer_1_init_prog (initPrefJvmState [(0, sv)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$1", sv :: rest =>
          match Jvm.runJvmRes h0 10 PreferencesDataStoreKt_migrations_1_init_prog (initPrefJvmState [(0, sv)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$2", sv :: rest =>
          match Jvm.runJvmRes h0 10 PreferencesDataStoreKt_migrations_2_init_prog (initPrefJvmState [(0, sv)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$3", sv :: rest =>
          match Jvm.runJvmRes h0 10 PreferencesDataStoreKt_migrations_3_init_prog (initPrefJvmState [(0, sv)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$createDataStore$1", recv :: sv :: rest =>
          match Jvm.runJvmRes h0 15 OkioDiskPreferencesDataStore_createDataStore_1_init_prog
              (initPrefJvmState [(0, sv), (1, recv)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$1", comp :: ds :: sv :: rest =>
          match Jvm.runJvmRes h0 15 OkioDiskPreferencesDataStore_update_1_init_prog
              (initPrefJvmState [(0, sv), (1, ds), (2, comp)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1", comp :: ds :: sv :: rest =>
          match Jvm.runJvmRes h0 15 OkioDiskPreferencesDataStore_update_2_1_init_prog
              (initPrefJvmState [(0, sv), (1, ds), (2, comp)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$update$2$1$1", comp :: ds :: sv :: rest =>
          match Jvm.runJvmRes h0 15 OkioDiskPreferencesDataStore_update_2_1_1_init_prog
              (initPrefJvmState [(0, sv), (1, ds), (2, comp)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _ => h0.stepInvokeSpecial st cls method desc
      else h0.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match method, st.stack with
      | "getSerializer", rest =>
        if cls == odsClsPrefsKt then
          match Jvm.runJvmRes h0 5 PreferencesDataStoreKt_getSerializer_prog (initPrefJvmState [] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h0.stepInvokeStatic st cls method desc
      | "getCorruptionHandler", rest =>
        if cls == odsClsPrefsKt then
          match Jvm.runJvmRes h0 5 PreferencesDataStoreKt_getCorruptionHandler_prog (initPrefJvmState [] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h0.stepInvokeStatic st cls method desc
      | "getMigrations", rest =>
        if cls == odsClsPrefsKt then
          match Jvm.runJvmRes h0 5 PreferencesDataStoreKt_getMigrations_prog (initPrefJvmState [] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h0.stepInvokeStatic st cls method desc
      | "access$getDataStoreCompletable$p", ds :: rest =>
        if cls == odsClsStore then
          match Jvm.runJvmRes h0 5 OkioDiskPreferencesDataStore_access_getDataStoreCompletable_p_prog
              (initPrefJvmState [(0, ds)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h0.stepInvokeStatic st cls method desc
      | _, _ => h0.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "shouldMigrate", cont :: proto :: sv :: rest =>
        let prog? := match cls with
          | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$1" =>
            some PreferencesDataStoreKt_migrations_1_shouldMigrate_prog
          | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$2" =>
            some PreferencesDataStoreKt_migrations_2_shouldMigrate_prog
          | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$3" =>
            some PreferencesDataStoreKt_migrations_3_shouldMigrate_prog
          | _ => none
        match prog? with
        | some prog =>
          match Jvm.runJvmRes h0 15 prog (initPrefJvmState [(0, sv), (1, proto), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | none => h0.stepInvokeVirtual st cls method desc
      | "migrate", cont :: proto :: sv :: rest =>
        let prog? := match cls with
          | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$1" =>
            some PreferencesDataStoreKt_migrations_1_migrate_prog
          | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$2" =>
            some PreferencesDataStoreKt_migrations_2_migrate_prog
          | "com/alexvanyo/composelife/preferences/PreferencesDataStoreKt$migrations$3" =>
            some PreferencesDataStoreKt_migrations_3_migrate_prog
          | _ => none
        match prog? with
        | some prog =>
          match Jvm.runJvmRes h0 50 prog (initPrefJvmState [(0, sv), (1, proto), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | none => h0.stepInvokeVirtual st cls method desc
      | "getDefaultValue", sv :: rest =>
        if cls == odsClsSer1 then
          match Jvm.runJvmRes h0 40 PreferencesDataStoreKt_serializer_1_getDefaultValue_prog
              (initPrefJvmState [(0, sv)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h0.stepInvokeVirtual st cls method desc
      | "writeTo", cont :: sink :: proto :: sv :: rest =>
        if cls == odsClsSer1 then
          match Jvm.runJvmRes h0 15 PreferencesDataStoreKt_serializer_1_writeTo_prog
              (initPrefJvmState [(0, sv), (1, proto), (2, sink), (3, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h0.stepInvokeVirtual st cls method desc
      | _, _ => h0.stepInvokeVirtual st cls method desc }

private def odsHooks2 (env : OdsEnv := {}) : Jvm.JvmHooks PrefExt Unit :=
  let h1 := odsHooks1 env
  { h1 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "createDataStore" && cls == odsClsStore then
        match st.stack with
        | scope :: sv :: rest =>
          match Jvm.runJvmRes h1 40 OkioDiskPreferencesDataStore_createDataStore_prog
              (initPrefJvmState [(0, sv), (1, scope)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h1.stepInvokeSpecial st cls method desc
      else h1.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "update", cont :: sv :: rest =>
        if cls == odsClsStore then
          match Jvm.runJvmResWithHandlers h1 OkioDiskPreferencesDataStore_update_handlers (fun _ _ => none)
              120 OkioDiskPreferencesDataStore_update_prog (initPrefJvmState [(0, sv), (1, cont)] st.jvmHeap) with
          | some (.returned rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | _ => .inr none
        else h1.stepInvokeVirtual st cls method desc
      | "create", cont :: obj :: sv :: rest =>
        if cls == odsClsUpd21 then
          match Jvm.runJvmRes h1 20 OkioDiskPreferencesDataStore_update_2_1_create_prog
              (initPrefJvmState [(0, sv), (1, obj), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else if cls == odsClsUpd211 then
          match Jvm.runJvmRes h1 20 OkioDiskPreferencesDataStore_update_2_1_1_create_prog
              (initPrefJvmState [(0, sv), (1, obj), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h1.stepInvokeVirtual st cls method desc
      | "invokeSuspend", res :: sv :: rest =>
        if cls == odsClsUpd21 then
          match Jvm.runJvmRes h1 40 OkioDiskPreferencesDataStore_update_2_1_invokeSuspend_prog
              (initPrefJvmState [(0, sv), (1, res)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        else h1.stepInvokeVirtual st cls method desc
      | _, _ => h1.stepInvokeVirtual st cls method desc }

private def odsHooks3 (env : OdsEnv := {}) : Jvm.JvmHooks PrefExt Unit :=
  let h2 := odsHooks2 env
  { h2 with
    stepInvokeStatic := fun st cls method desc =>
      if method == "access$createDataStore" && cls == odsClsStore then
        match st.stack with
        | scope :: ds :: rest =>
          match Jvm.runJvmRes h2 15 OkioDiskPreferencesDataStore_access_createDataStore_prog
              (initPrefJvmState [(0, ds), (1, scope)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h2.stepInvokeStatic st cls method desc
      else h2.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invoke" && cls == odsClsUpd21 then
        match st.stack with
        | cont :: scope :: sv :: rest =>
          match Jvm.runJvmRes h2 20 OkioDiskPreferencesDataStore_update_2_1_invoke_prog
              (initPrefJvmState [(0, sv), (1, scope), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h2.stepInvokeVirtual st cls method desc
      else h2.stepInvokeVirtual st cls method desc }

private def odsHooks4 (env : OdsEnv := {}) : Jvm.JvmHooks PrefExt Unit :=
  let h3 := odsHooks3 env
  { h3 with
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invokeSuspend" && cls == odsClsUpd211 then
        match st.stack with
        | res :: sv :: rest =>
          match Jvm.runJvmRes h3 50 OkioDiskPreferencesDataStore_update_2_1_1_invokeSuspend_prog
              (initPrefJvmState [(0, sv), (1, res)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h3.stepInvokeVirtual st cls method desc
      else h3.stepInvokeVirtual st cls method desc }

private def odsHooks5 (env : OdsEnv := {}) : Jvm.JvmHooks PrefExt Unit :=
  let h4 := odsHooks4 env
  { h4 with
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invoke" && cls == odsClsUpd211 then
        match st.stack with
        | cont :: scope :: sv :: rest =>
          match Jvm.runJvmRes h4 20 OkioDiskPreferencesDataStore_update_2_1_1_invoke_prog
              (initPrefJvmState [(0, sv), (1, scope), (2, cont)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _ => h4.stepInvokeVirtual st cls method desc
      else h4.stepInvokeVirtual st cls method desc }

local instance (env : OdsEnv) : Jvm.HasDefaultIsZero (odsLeafHooks env) := ⟨rfl⟩
local instance (env : OdsEnv) : Jvm.HasDefaultIsZero (odsHooks1 env) := ⟨rfl⟩
local instance (env : OdsEnv) : Jvm.HasDefaultIsZero (odsHooks2 env) := ⟨rfl⟩
local instance (env : OdsEnv) : Jvm.HasDefaultIsZero (odsHooks3 env) := ⟨rfl⟩
local instance (env : OdsEnv) : Jvm.HasDefaultIsZero (odsHooks4 env) := ⟨rfl⟩
local instance (env : OdsEnv) : Jvm.HasDefaultIsZero (odsHooks5 env) := ⟨rfl⟩

private def odsDecodeThrowHook (exAddr : Nat) : Jvm.JvmThrowHook PrefExt Unit :=
  fun st instr =>
    match instr with
    | .invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lokio/BufferedSource;)Ljava/lang/Object;" =>
      some (.heapRef exAddr, st.jvmHeap, st.heap)
    | _ => none

private def odsWithContextThrowHook (exAddr : Nat) : Jvm.JvmThrowHook PrefExt Unit :=
  fun st instr =>
    match instr with
    | .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
      some (.heapRef exAddr, st.jvmHeap, st.heap)
    | _ => none

/-! ### `PreferencesDataStoreKt$migrations$1` (6 progs) -/

theorem preferencesDataStoreKt_migrations_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig1 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_migrations_1_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_1_shouldMigrate_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig1 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 PreferencesDataStoreKt_migrations_1_shouldMigrate_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.boxedBool p.roundRectangleSessionId.isNone, endSt) ∧ endSt.jvmHeap = jh0 := by
  cases p with
  | mk alg st rr rrSid rrVid dk qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp spSid spVid b7 pp ppSid ppVid =>
    cases rrSid <;> exact ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_1_migrate_equiv
    (p : PreferencesProtoModel) (rrSid rrVid spSid spVid ppSid ppVid : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig1 [], odsCompanionObj rrSid rrVid spSid spVid ppSid ppVid]
      , statics := [("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "Companion", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 50 PreferencesDataStoreKt_migrations_1_migrate_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.ext (.prefsProto { p with roundRectangleSessionId := some rrSid, roundRectangleValueId := some rrVid }), endSt) := by
  dsimp only; jvm_prove

theorem preferencesDataStoreKt_migrations_1_cleanUp_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig1 [], .instance "kotlin/Unit" []]
      , statics := [("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_migrations_1_cleanUp_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh0) = some (.heapRef 1, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_1_shouldMigrate_1_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig1 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 15 PreferencesDataStoreKt_migrations_1_shouldMigrate_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.boxedBool p.roundRectangleSessionId.isNone, endSt) ∧ endSt.jvmHeap = jh0 := by
  cases p with
  | mk alg st rr rrSid rrVid dk qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp spSid spVid b7 pp ppSid ppVid =>
    cases rrSid <;> exact ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_1_migrate_1_equiv
    (p : PreferencesProtoModel) (rrSid rrVid spSid spVid ppSid ppVid : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig1 [], odsCompanionObj rrSid rrVid spSid spVid ppSid ppVid]
      , statics := [("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "Companion", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 20 PreferencesDataStoreKt_migrations_1_migrate_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.ext (.prefsProto { p with roundRectangleSessionId := some rrSid, roundRectangleValueId := some rrVid }), endSt) := by
  dsimp only; jvm_prove

/-! ### `PreferencesDataStoreKt$migrations$2` (6 progs) -/

theorem preferencesDataStoreKt_migrations_2_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig2 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_migrations_2_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_2_shouldMigrate_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig2 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 PreferencesDataStoreKt_migrations_2_shouldMigrate_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.boxedBool p.syncPeriodSessionId.isNone, endSt) ∧ endSt.jvmHeap = jh0 := by
  cases p with
  | mk alg st rr rrSid rrVid dk qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp spSid spVid b7 pp ppSid ppVid =>
    cases spSid <;> exact ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_2_migrate_equiv
    (p : PreferencesProtoModel) (rrSid rrVid spSid spVid ppSid ppVid : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig2 [], odsCompanionObj rrSid rrVid spSid spVid ppSid ppVid]
      , statics := [("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "Companion", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 50 PreferencesDataStoreKt_migrations_2_migrate_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.ext (.prefsProto { p with syncPeriodSessionId := some spSid, syncPeriodValueId := some spVid }), endSt) := by
  dsimp only; jvm_prove

theorem preferencesDataStoreKt_migrations_2_cleanUp_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig2 [], .instance "kotlin/Unit" []]
      , statics := [("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_migrations_2_cleanUp_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh0) = some (.heapRef 1, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_2_shouldMigrate_1_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig2 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 15 PreferencesDataStoreKt_migrations_2_shouldMigrate_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.boxedBool p.syncPeriodSessionId.isNone, endSt) ∧ endSt.jvmHeap = jh0 := by
  cases p with
  | mk alg st rr rrSid rrVid dk qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp spSid spVid b7 pp ppSid ppVid =>
    cases spSid <;> exact ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_2_migrate_1_equiv
    (p : PreferencesProtoModel) (rrSid rrVid spSid spVid ppSid ppVid : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig2 [], odsCompanionObj rrSid rrVid spSid spVid ppSid ppVid]
      , statics := [("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "Companion", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 20 PreferencesDataStoreKt_migrations_2_migrate_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.ext (.prefsProto { p with syncPeriodSessionId := some spSid, syncPeriodValueId := some spVid }), endSt) := by
  dsimp only; jvm_prove

/-! ### `PreferencesDataStoreKt$migrations$3` (6 progs) -/

theorem preferencesDataStoreKt_migrations_3_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig3 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_migrations_3_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_3_shouldMigrate_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig3 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 PreferencesDataStoreKt_migrations_3_shouldMigrate_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.boxedBool p.pruningPeriodSessionId.isNone, endSt) ∧ endSt.jvmHeap = jh0 := by
  cases p with
  | mk alg st rr rrSid rrVid dk qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp spSid spVid b7 pp ppSid ppVid =>
    cases ppSid <;> exact ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_3_migrate_equiv
    (p : PreferencesProtoModel) (rrSid rrVid spSid spVid ppSid ppVid : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig3 [], odsCompanionObj rrSid rrVid spSid spVid ppSid ppVid]
      , statics := [("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "Companion", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 50 PreferencesDataStoreKt_migrations_3_migrate_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.ext (.prefsProto { p with pruningPeriodSessionId := some ppSid, pruningPeriodValueId := some ppVid }), endSt) := by
  dsimp only; jvm_prove

theorem preferencesDataStoreKt_migrations_3_cleanUp_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig3 [], .instance "kotlin/Unit" []]
      , statics := [("kotlin/Unit", "INSTANCE", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_migrations_3_cleanUp_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh0) = some (.heapRef 1, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_3_shouldMigrate_1_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsMig3 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 15 PreferencesDataStoreKt_migrations_3_shouldMigrate_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.boxedBool p.pruningPeriodSessionId.isNone, endSt) ∧ endSt.jvmHeap = jh0 := by
  cases p with
  | mk alg st rr rrSid rrVid dk qa b1 b2 b3 t1 t2 t3 b4 b5 b6 sp spSid spVid b7 pp ppSid ppVid =>
    cases ppSid <;> exact ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_migrations_3_migrate_1_equiv
    (p : PreferencesProtoModel) (rrSid rrVid spSid spVid ppSid ppVid : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsMig3 [], odsCompanionObj rrSid rrVid spSid spVid ppSid ppVid]
      , statics := [("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "Companion", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 20 PreferencesDataStoreKt_migrations_3_migrate_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .null)] jh0) =
      some (.ext (.prefsProto { p with pruningPeriodSessionId := some ppSid, pruningPeriodValueId := some ppVid }), endSt) := by
  dsimp only; jvm_prove

/-! ### `PreferencesDataStoreKt$serializer$1` (6 progs, `readFrom` with handlers) -/

theorem preferencesDataStoreKt_serializer_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsSer1 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_serializer_1_init_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_serializer_1_getDefaultValue_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsSer1 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 40 PreferencesDataStoreKt_serializer_1_getDefaultValue_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.ext (.prefsProto {}), endSt) := by
  dsimp only; jvm_prove

theorem preferencesDataStoreKt_serializer_1_getDefaultValue_1_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsSer1 []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 15 PreferencesDataStoreKt_serializer_1_getDefaultValue_1_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.ext (.prefsProto {}), endSt) := by
  dsimp only; jvm_prove

theorem preferencesDataStoreKt_serializer_1_readFrom_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsSer1 [], .instance odsClsAdapter [], .instance odsClsSource [("decoded", .ext (.prefsProto p))]]
      , statics := [(odsClsProto, "ADAPTER", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmResWithHandlers (odsLeafHooks) PreferencesDataStoreKt_serializer_1_readFrom_handlers
      (fun _ _ => none) 30 PreferencesDataStoreKt_serializer_1_readFrom_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .null)] jh0) =
      some (.returned (.ext (.prefsProto p)), endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_serializer_1_readFrom_ioException_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsSer1 [], .instance odsClsAdapter [], .instance odsClsSource [], .instance "java/io/IOException" []]
      , statics := [(odsClsProto, "ADAPTER", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmResWithHandlers (odsLeafHooks) PreferencesDataStoreKt_serializer_1_readFrom_handlers
      (odsDecodeThrowHook 3) 30 PreferencesDataStoreKt_serializer_1_readFrom_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .null)] jh0) =
      some (.thrown (.heapRef 4), endSt) ∧
      endSt.jvmHeap.get? 4 = some (.instance odsClsCorrEx [("message", .str "Cannot read proto."), ("cause", .heapRef 3)]) :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_serializer_1_readFrom_otherException_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsSer1 [], .instance odsClsAdapter [], .instance odsClsSource [], .instance "java/lang/RuntimeException" []]
      , statics := [(odsClsProto, "ADAPTER", .heapRef 1)] }
    ∃ endSt, Jvm.runJvmResWithHandlers (odsLeafHooks) PreferencesDataStoreKt_serializer_1_readFrom_handlers
      (odsDecodeThrowHook 3) 30 PreferencesDataStoreKt_serializer_1_readFrom_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .null)] jh0) =
      some (.thrown (.heapRef 3), endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_serializer_1_writeTo_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsSer1 [], .instance odsClsAdapter [], .instance odsClsSink [], .instance "kotlin/Unit" []]
      , statics := [(odsClsProto, "ADAPTER", .heapRef 1), ("kotlin/Unit", "INSTANCE", .heapRef 3)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 PreferencesDataStoreKt_serializer_1_writeTo_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .heapRef 2), (3, .null)] jh0) =
      some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance odsClsSink [("encoded", .ext (.prefsProto p))]) :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_serializer_1_writeTo_1_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsSer1 [], .instance odsClsAdapter [], .instance odsClsSink [], .instance "kotlin/Unit" []]
      , statics := [(odsClsProto, "ADAPTER", .heapRef 1), ("kotlin/Unit", "INSTANCE", .heapRef 3)] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 15 PreferencesDataStoreKt_serializer_1_writeTo_1_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .ext (.prefsProto p)), (2, .heapRef 2), (3, .null)] jh0) =
      some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance odsClsSink [("encoded", .ext (.prefsProto p))]) :=
  ⟨_, rfl, rfl⟩

/-! ### `PreferencesDataStoreKt` Top-Level Accessors, Lambda, and `<clinit>` (6 progs) -/

theorem preferencesDataStoreKt_getDefaultPreferencesProto_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[], statics := [(odsClsPrefsKt, "defaultPreferencesProto", .ext (.prefsProto p))] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_getDefaultPreferencesProto_prog
      (initPrefJvmState [] jh0) = some (.ext (.prefsProto p), endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_getSerializer_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsSer1 []], statics := [(odsClsPrefsKt, "serializer", .heapRef 0)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_getSerializer_prog
      (initPrefJvmState [] jh0) = some (.heapRef 0, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_getCorruptionHandler_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsCorrH []], statics := [(odsClsPrefsKt, "corruptionHandler", .heapRef 0)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_getCorruptionHandler_prog
      (initPrefJvmState [] jh0) = some (.heapRef 0, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_getMigrations_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance "java/util/List" []], statics := [(odsClsPrefsKt, "migrations", .heapRef 0)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_getMigrations_prog
      (initPrefJvmState [] jh0) = some (.heapRef 0, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_corruptionHandler_lambda_0_equiv (p : PreferencesProtoModel) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsCorrEx []], statics := [(odsClsPrefsKt, "defaultPreferencesProto", .ext (.prefsProto p))] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 PreferencesDataStoreKt_corruptionHandler_lambda_0_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.ext (.prefsProto p), endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem preferencesDataStoreKt_clinit_equiv (rrSid rrVid spSid spVid ppSid ppVid : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[odsCompanionObj rrSid rrVid spSid spVid ppSid ppVid]
      , statics := [("com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "Companion", .heapRef 0)] }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 120 PreferencesDataStoreKt_clinit_prog
      (initPrefJvmState [] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? odsClsPrefsKt "defaultPreferencesProto" =
        some (.ext (.prefsProto (odsDefaultProto rrSid rrVid spSid spVid ppSid ppVid))) ∧
      endSt.jvmHeap.getStatic? odsClsPrefsKt "serializer" = some (.heapRef 2) ∧
      endSt.jvmHeap.get? 2 = some (.instance odsClsSer1 []) ∧
      endSt.jvmHeap.getStatic? odsClsPrefsKt "corruptionHandler" = some (.heapRef 3) ∧
      endSt.jvmHeap.get? 3 = some (.instance odsClsCorrH [("produceNewData", .heapRef 4)]) ∧
      endSt.jvmHeap.getStatic? odsClsPrefsKt "migrations" = some (.heapRef 9) ∧
      endSt.jvmHeap.get? 9 = some (.instance "java/util/List" [("arr", .heapRef 5)]) ∧
      endSt.jvmHeap.get? 5 = some (.objArray "androidx/datastore/core/DataMigration" #[.heapRef 6, .heapRef 7, .heapRef 8]) := by
  dsimp only
  jvm_prove

/-! ### `OkioDiskPreferencesDataStore` Core, Accessors, and `createDataStore` (9 progs) -/

theorem okioDiskPreferencesDataStore_clinit_equiv :
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 OkioDiskPreferencesDataStore_clinit_prog
      (initPrefJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? odsClsStore "$stable" = some (.i32 8) :=
  ⟨_, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsStore [], .instance odsClsFileSystem [], .instance odsClsLazy [], .instance odsClsDisp []]
      , statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 40 OkioDiskPreferencesDataStore_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .heapRef 3)] jh0) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "fileSystem" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "path" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mutex" = some (.heapRef 4) ∧
      endSt.jvmHeap.get? 4 = some (.instance odsClsMutex [("locked", .bool false)]) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dataStoreCompletable" = some (.heapRef 5) ∧
      endSt.jvmHeap.get? 5 = some (.instance odsClsDeferred [("completed", .bool false), ("value", .null)]) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_getDataStore_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsStore [("dataStoreCompletable", .heapRef 1)],
          .instance odsClsDeferred [("completed", .bool true), ("value", .heapRef 2)],
          .instance odsClsDataStore [],
          .instance odsClsCont []]
      , statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 25 OkioDiskPreferencesDataStore_getDataStore_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 3)] jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 0 = jh0.get? 0 ∧
      endSt.jvmHeap.get? 1 = jh0.get? 1 ∧
      endSt.jvmHeap.get? 2 = jh0.get? 2 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_access_getDataStoreCompletable_p_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsStore [("dataStoreCompletable", .heapRef 1)], .instance odsClsDeferred []]
      , statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 10 OkioDiskPreferencesDataStore_access_getDataStoreCompletable_p_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_createDataStore_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt := { objects := #[.instance odsClsCreate1 [], .instance odsClsLazy []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 OkioDiskPreferencesDataStore_createDataStore_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.heapRef 1) :=
  ⟨_, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_createDataStore_1_get_equiv (pathStr : String) :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsCreate1 [("receiver", .heapRef 1)], .instance odsClsLazy [("value", .str pathStr)]]
      , statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 OkioDiskPreferencesDataStore_createDataStore_1_get_prog
      (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.str pathStr, endSt) ∧ endSt.jvmHeap = jh0 :=
  ⟨_, rfl, rfl⟩

private def odsCreateDataStoreHeap : Jvm.JvmHeap PrefExt :=
  { objects := #[
      .instance "java/lang/Object" [],
      .instance odsClsStore [("fileSystem", .heapRef 2), ("path", .heapRef 3), ("dispatchers", .heapRef 4),
        ("mutex", .heapRef 5), ("dataStoreCompletable", .heapRef 6)],
      .instance odsClsFileSystem [],
      .instance odsClsLazy [("value", .str "/prefs.pb")],
      .instance odsClsDisp [("io", .heapRef 7)],
      .instance odsClsMutex [("locked", .bool false)],
      .instance odsClsDeferred [("completed", .bool false), ("value", .null)],
      .instance "kotlin/coroutines/CoroutineContext" [],
      .instance odsClsDSFactory [],
      .instance odsClsSer1 [],
      .instance odsClsCorrH [],
      .instance "java/util/List" [],
      .instance odsClsScope [],
      .instance "kotlin/Unit" [],
      .instance odsClsCont []]
  , statics := [
      (odsClsDSFactory, "INSTANCE", .heapRef 8),
      (odsClsPrefsKt, "serializer", .heapRef 9),
      (odsClsPrefsKt, "corruptionHandler", .heapRef 10),
      (odsClsPrefsKt, "migrations", .heapRef 11),
      ("kotlin/Unit", "INSTANCE", .heapRef 13)] }

theorem okioDiskPreferencesDataStore_createDataStore_equiv :
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 40 OkioDiskPreferencesDataStore_createDataStore_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 12)] odsCreateDataStoreHeap) =
      some (.heapRef 17, endSt) ∧
      endSt.jvmHeap.get? 17 = some (.instance odsClsDataStore
        [("storage", .heapRef 15), ("corruptionHandler", .heapRef 10), ("migrations", .heapRef 11), ("scope", .heapRef 12)]) ∧
      endSt.jvmHeap.get? 15 = some (.instance odsClsOkioStorage
        [("fileSystem", .heapRef 2), ("serializer", .heapRef 9), ("producePath", .heapRef 16)]) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "receiver" = some (.heapRef 3) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_access_createDataStore_equiv :
    ∃ endSt, Jvm.runJvmRes (odsHooks2) 15 OkioDiskPreferencesDataStore_access_createDataStore_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 12)] odsCreateDataStoreHeap) =
      some (.heapRef 17, endSt) ∧
      endSt.jvmHeap.get? 17 = some (.instance odsClsDataStore
        [("storage", .heapRef 15), ("corruptionHandler", .heapRef 10), ("migrations", .heapRef 11), ("scope", .heapRef 12)]) :=
  ⟨_, rfl, rfl⟩

/-! ### `OkioDiskPreferencesDataStore.update` and Coroutine State Machines (13 progs, `update` with handlers) -/

theorem okioDiskPreferencesDataStore_update_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsUpd1 [], .instance odsClsStore [], .instance odsClsCont [], .instance "kotlin/Unit" []]
      , statics := [("kotlin/Unit", "INSTANCE", .heapRef 3)] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 OkioDiskPreferencesDataStore_update_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_update_2_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsUpd21 [], .instance odsClsStore [], .instance odsClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 OkioDiskPreferencesDataStore_update_2_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_update_2_1_1_init_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { objects := #[.instance odsClsUpd211 [], .instance odsClsStore [], .instance odsClsCont []], statics := [] }
    ∃ endSt, Jvm.runJvmRes (odsLeafHooks) 15 OkioDiskPreferencesDataStore_update_2_1_1_init_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem okioDiskPreferencesDataStore_update_equiv :
    ∃ endSt, Jvm.runJvmResWithHandlers (odsHooks1 { suspAddr := 0, mutexSusp := false })
      OkioDiskPreferencesDataStore_update_handlers (fun _ _ => none) 120 OkioDiskPreferencesDataStore_update_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 14)] odsCreateDataStoreHeap) =
      some (.returned (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "locked" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "L$0" = some (.heapRef 5) ∧
      endSt.jvmHeap.get? 17 = some (.instance "kotlinx/coroutines/WithContextCall"
        [("context", .heapRef 7), ("block", .heapRef 16), ("continuation", .heapRef 15)]) := by
  jvm_prove

theorem okioDiskPreferencesDataStore_update_mutexSuspends_equiv :
    ∃ endSt, Jvm.runJvmResWithHandlers (odsHooks1 { suspAddr := 0, mutexSusp := true })
      OkioDiskPreferencesDataStore_update_handlers (fun _ _ => none) 120 OkioDiskPreferencesDataStore_update_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 14)] odsCreateDataStoreHeap) =
      some (.returned (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "locked" = some (.bool false) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "L$0" = some (.heapRef 5) := by
  jvm_prove

theorem okioDiskPreferencesDataStore_update_withContextThrows_unlocksMutex_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with objects := odsCreateDataStoreHeap.objects.push (.instance "java/lang/RuntimeException" []) }
    ∃ endSt, Jvm.runJvmResWithHandlers (odsHooks1 { suspAddr := 0, mutexSusp := false })
      OkioDiskPreferencesDataStore_update_handlers (odsWithContextThrowHook 15) 120 OkioDiskPreferencesDataStore_update_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 14)] jh0) =
      some (.thrown (.heapRef 15), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "locked" = some (.bool false) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_resumedLabel2_unlocksMutex_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := (odsCreateDataStoreHeap.setFast 5 (.instance odsClsMutex [("locked", .bool true)])).objects.push
          (.instance odsClsUpd1 [("this$0", .heapRef 1), ("L$0", .heapRef 5), ("label", .i32 2147483650), ("result", .heapRef 13)]) }
    ∃ endSt, Jvm.runJvmResWithHandlers (odsHooks1 { suspAddr := 0, mutexSusp := false })
      OkioDiskPreferencesDataStore_update_handlers (fun _ _ => none) 120 OkioDiskPreferencesDataStore_update_prog
      (initPrefJvmState [(0, .heapRef 1), (1, .heapRef 15)] jh0) =
      some (.thrown (.heapRef 16), endSt) ∧
      endSt.jvmHeap.get? 16 = some (.instance "kotlin/KotlinNothingValueException" []) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "locked" = some (.bool false) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_1_invokeSuspend_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := (odsCreateDataStoreHeap.setFast 5 (.instance odsClsMutex [("locked", .bool true)])).objects.push
          (.instance odsClsUpd1 [("this$0", .heapRef 1), ("L$0", .heapRef 5), ("label", .i32 1), ("result", .null)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks2 { suspAddr := 0, mutexSusp := false }) 30
      OkioDiskPreferencesDataStore_update_1_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 13)] jh0) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "result" = some (.heapRef 13) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_create_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push (.instance odsClsUpd21 [("this$0", .heapRef 1)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 20 OkioDiskPreferencesDataStore_update_2_1_create_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 12), (2, .heapRef 14)] jh0) =
      some (.heapRef 16, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "completion" = some (.heapRef 14) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "label" = some (.i32 0) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_invokeSuspend_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push (.instance odsClsUpd21 [("this$0", .heapRef 1), ("label", .i32 0)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks1 { suspAddr := 0 }) 40 OkioDiskPreferencesDataStore_update_2_1_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 13)] jh0) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 17 = some (.instance "kotlinx/coroutines/CoroutineScopeCall"
        [("block", .heapRef 16), ("continuation", .heapRef 15)]) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_invoke_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push (.instance odsClsUpd21 [("this$0", .heapRef 1)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks2 { suspAddr := 0 }) 20 OkioDiskPreferencesDataStore_update_2_1_invoke_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 12), (2, .heapRef 14)] jh0) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "label" = some (.i32 1) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_invoke_1_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push (.instance odsClsUpd21 [("this$0", .heapRef 1)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks3 { suspAddr := 0 }) 20 OkioDiskPreferencesDataStore_update_2_1_invoke_1_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 12), (2, .heapRef 14)] jh0) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "label" = some (.i32 1) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_1_create_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push (.instance odsClsUpd211 [("this$0", .heapRef 1)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks1) 20 OkioDiskPreferencesDataStore_update_2_1_1_create_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 12), (2, .heapRef 14)] jh0) =
      some (.heapRef 16, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "this$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "L$0" = some (.heapRef 12) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "label" = some (.i32 0) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_1_invokeSuspend_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push
          (.instance odsClsUpd211 [("this$0", .heapRef 1), ("L$0", .heapRef 12), ("label", .i32 0)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks3 { suspAddr := 0 }) 50 OkioDiskPreferencesDataStore_update_2_1_1_invokeSuspend_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 13)] jh0) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "completed" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "value" = some (.heapRef 18) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "L$0" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 15) "label" = some (.i32 1) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_1_invoke_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push (.instance odsClsUpd211 [("this$0", .heapRef 1)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks4 { suspAddr := 0 }) 20 OkioDiskPreferencesDataStore_update_2_1_1_invoke_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 12), (2, .heapRef 14)] jh0) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "completed" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "label" = some (.i32 1) := by
  dsimp only; jvm_prove

theorem okioDiskPreferencesDataStore_update_2_1_1_invoke_1_equiv :
    let jh0 : Jvm.JvmHeap PrefExt :=
      { odsCreateDataStoreHeap with
        objects := odsCreateDataStoreHeap.objects.push (.instance odsClsUpd211 [("this$0", .heapRef 1)]) }
    ∃ endSt, Jvm.runJvmRes (odsHooks5 { suspAddr := 0 }) 20 OkioDiskPreferencesDataStore_update_2_1_1_invoke_1_prog
      (initPrefJvmState [(0, .heapRef 15), (1, .heapRef 12), (2, .heapRef 14)] jh0) =
      some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "completed" = some (.bool true) ∧
      endSt.jvmHeap.readField? (.heapRef 16) "label" = some (.i32 1) := by
  dsimp only; jvm_prove

end Preferences.KotlinJvmVerification
