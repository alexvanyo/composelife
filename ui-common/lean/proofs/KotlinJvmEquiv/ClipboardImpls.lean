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

import Jvm.Semantics
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 24000

/-!
# Direct JVM Bytecode Verification of Desktop Clipboard Implementations & Metro DI Factories (25 Classes, 74 Methods)

Verifies all 74 lifted desktop JVM bytecode methods (plus the exception handler table of
`DesktopClipboardReader.getText`) across the 25 clipboard classes in `:ui-common`:
1. `ClipboardReader`, `ClipboardWriter`, `ClipboardReaderWriter` (interfaces)
2. `ClipboardReaderWriterImpl` (4 methods: faithful delegation to `ClipboardReader` / `ClipboardWriter`)
3. `DesktopClipboardReader` (3 methods + 6-entry exception table: null AWT clipboard, null contents,
   `StringSelection` text extraction with `CloseableKt.closeFinally`, and safe `null` recovery on
   `UnsupportedFlavorException` / `IOException` including `use {}` cleanup on `readText` failure)
4. `DesktopClipboardWriter` (3 methods: `ClipEntry(StringSelection(value))` write + suspend propagation)
5. `NonAndroidFakeClipboardReaderWriter` (6 methods: `MutableState`-backed `setText` → `getText` round-trip)
6. `ClipboardState_nonAndroidKt` (2 methods: `getClipboardStateKey` and top-level `setText` forwarding)
7. Metro DI `$MetroFactory` & `$MetroFactory$Companion` classes (44 methods across all 4 concrete impls)
8. Metro DI `$MetroContribution...`, `$DefaultImpls`, and `metro/hints/...Kt` stubs (12 methods)

All intra-module calls dispatch directly to the real lifted `*_prog` bytecode via a 4-tier acyclic hook
hierarchy (`clipHooks0` → `clipHooks1` → `clipHooks2` → `clipHooks3`).
-/

/-! ### Self-Contained Semantics, Domain Heap, and 4-Tier Hooks -/

private abbrev clipClsReaderWriterImpl : String :=
  "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl"
private abbrev clipClsDesktopReader : String :=
  "com/alexvanyo/composelife/ui/util/DesktopClipboardReader"
private abbrev clipClsDesktopWriter : String :=
  "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter"
private abbrev clipClsFakeReaderWriter : String :=
  "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter"

private abbrev clipClsRwFactory : String :=
  "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory"
private abbrev clipClsRwFactoryCompanion : String :=
  "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory$Companion"
private abbrev clipClsDrFactory : String :=
  "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory"
private abbrev clipClsDrFactoryCompanion : String :=
  "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory$Companion"
private abbrev clipClsDwFactory : String :=
  "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory"
private abbrev clipClsDwFactoryCompanion : String :=
  "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory$Companion"
private abbrev clipClsFakeFactory : String :=
  "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory"
private abbrev clipClsFakeFactoryCompanion : String :=
  "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory$Companion"

private inductive ClipExt where
  | unitObj
  | coroutineSuspended
  | stringFlavor
  | composeClipboard (id : Nat)
  | awtClipboard (id : Nat)
  | textTransferable (text : String)
  | abstractReader (id : Nat)
  | abstractWriter (id : Nat)
  | provider (id : Nat)
  | continuation (id : Nat)
  deriving Inhabited

private abbrev ClipVal := Jvm.JvmVal ClipExt

private structure ClipHeap where
  hasAwtClipboard : Bool := true
  awtClipboardContents : Option ClipVal := none
  setClipEntrySuspends : Bool := false
  setClipEntryCalls : Nat := 0
  closeFinallyCalls : Nat := 0
  lastClosedReader : Option Nat := none
  lastCloseCause : Option ClipVal := none
  abstractReaderResult : ClipVal := .null
  abstractReaderCalls : Nat := 0
  abstractWriterSuspends : Bool := false
  abstractWriterCalls : Nat := 0
  lastAbstractWrite : Option String := none
  providerValues : List (Nat × ClipVal) := []
  deriving Inhabited

private abbrev ClipState := Jvm.JvmState ClipExt ClipHeap

private def clipInitState (slots : List (Nat × ClipVal))
    (hp : ClipHeap := {}) (jh : Jvm.JvmHeap ClipExt := {}) : ClipState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def clipLookupProvider : List (Nat × ClipVal) → Nat → Option ClipVal
  | [], _ => none
  | (k, v) :: rest, id => if k == id then some v else clipLookupProvider rest id

private def clipBeqExt : ClipExt → ClipExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .stringFlavor, .stringFlavor => true
  | .composeClipboard a, .composeClipboard b => a == b
  | .awtClipboard a, .awtClipboard b => a == b
  | .textTransferable a, .textTransferable b => a == b
  | .abstractReader a, .abstractReader b => a == b
  | .abstractWriter a, .abstractWriter b => a == b
  | .provider a, .provider b => a == b
  | .continuation a, .continuation b => a == b
  | _, _ => false

private def clipBeqRefExt : ClipExt → ClipExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def clipExtDisjointFromHeap : ClipExt → Bool
  | .coroutineSuspended => true
  | .unitObj => true
  | _ => false

private def clipIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl",
      "com/alexvanyo/composelife/ui/util/ClipboardReaderWriter"
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl",
      "com/alexvanyo/composelife/ui/util/ClipboardReader"
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl",
      "com/alexvanyo/composelife/ui/util/ClipboardWriter"
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader",
      "com/alexvanyo/composelife/ui/util/ClipboardReader"
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter",
      "com/alexvanyo/composelife/ui/util/ClipboardWriter"
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter",
      "com/alexvanyo/composelife/ui/util/ClipboardReaderWriter"
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter",
      "com/alexvanyo/composelife/ui/util/ClipboardReader"
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter",
      "com/alexvanyo/composelife/ui/util/ClipboardWriter"
  | "androidx/compose/runtime/MutableState",
      "androidx/compose/runtime/State"
  | "java/io/StringReader", "java/io/Reader"
  | "java/io/StringReader", "java/io/Closeable"
  | "java/io/Reader", "java/io/Closeable"
  | "java/awt/datatransfer/StringSelection", "java/awt/datatransfer/Transferable"
  | "java/awt/datatransfer/UnsupportedFlavorException", "java/lang/Exception"
  | "java/awt/datatransfer/UnsupportedFlavorException", "java/lang/Throwable"
  | "java/io/IOException", "java/lang/Exception"
  | "java/io/IOException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def clipCheckCast (cls : String) (v : ClipVal) : Option ClipVal :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/util/ClipboardReader", .ext (.abstractReader _) => some v
  | "com/alexvanyo/composelife/ui/util/ClipboardWriter", .ext (.abstractWriter _) => some v
  | "androidx/compose/ui/platform/Clipboard", .ext (.composeClipboard _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def clipCallVoid (hooks : Jvm.JvmHooks ClipExt ClipHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × ClipVal))
    (st : ClipState) (rest : List ClipVal) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  let subSt := clipInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def clipCallVal (hooks : Jvm.JvmHooks ClipExt ClipHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × ClipVal))
    (st : ClipState) (rest : List ClipVal) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  let subSt := clipInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def clipCallValWithHandlers (hooks : Jvm.JvmHooks ClipExt ClipHeap)
    (handlers : List Jvm.JvmExceptionHandler) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × ClipVal))
    (st : ClipState) (rest : List ClipVal) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  let subSt := clipInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResWithHandlers hooks handlers (fun _ _ => none) fuel prog subSt with
  | some (.returned ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def clipMkHooks
    (runInvokeSpecial : ClipState → String → String → String →
      Option (Option ClipState ⊕ Option ClipVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : ClipState → String → String → String →
      Option (Option ClipState ⊕ Option ClipVal) := fun _ _ _ _ => none)
    (runInvokeInterface : ClipState → String → String → String →
      Option (Option ClipState ⊕ Option ClipVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks ClipExt ClipHeap where
  beqExt := clipBeqExt
  beqRefExt := clipBeqRefExt
  extDisjointFromHeap := clipExtDisjointFromHeap
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := clipIsSubtypeOf
  checkCast := clipCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "java/awt/datatransfer/DataFlavor", "stringFlavor" => some (.ext .stringFlavor)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, st.stack with
        | "<init>", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, st.stack with
        | "<init>", msg :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "message" msg
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _ => .inr none
      | "java/awt/datatransfer/StringSelection" =>
        match method, st.stack with
        | "<init>", data :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "data" data
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _ => .inr none
      | "androidx/compose/ui/platform/ClipEntry" =>
        match method, st.stack with
        | "<init>", nativeObj :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "nativeClipEntry" nativeObj
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match cls with
    | "kotlin/jvm/internal/Intrinsics" =>
      match method, st.stack with
      | "checkNotNullParameter", _ :: v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | "checkNotNull", v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "androidx/compose/ui/platform/PlatformClipboard_desktopKt" =>
      match method, st.stack with
      | "getAwtClipboard", .ext (.composeClipboard cid) :: rest =>
        let res : ClipVal := if st.heap.hasAwtClipboard then .ext (.awtClipboard cid) else .null
        .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | _, _ => .inr none
    | "kotlin/io/TextStreamsKt" =>
      match method, st.stack with
      | "readText", .heapRef rAddr :: rest =>
        match st.jvmHeap.readField? (.heapRef rAddr) "text" with
        | some (.str s) => .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _ => .inr none
      | _, _ => .inr none
    | "kotlin/io/CloseableKt" =>
      match method, st.stack with
      | "closeFinally", cause :: .heapRef rAddr :: rest =>
        let hp' := { st.heap with
          closeFinallyCalls := st.heap.closeFinallyCalls + 1
          lastClosedReader := some rAddr
          lastCloseCause := some cause }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "closeFinally", cause :: .null :: rest =>
        let hp' := { st.heap with
          closeFinallyCalls := st.heap.closeFinallyCalls + 1
          lastCloseCause := some cause }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
      match method, st.stack with
      | "wrapContinuation", cont :: _arr :: .i32 _line :: .str _file :: .str _m :: .str _c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
      | _, _ => .inr none
    | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
      match method, st.stack with
      | "getCOROUTINE_SUSPENDED", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/SnapshotStateKt" =>
      match method, st.stack with
      | "mutableStateOf$default", _obj :: .i32 _mask :: _policy :: initVal :: rest =>
        let (addr, jh') :=
          st.jvmHeap.allocFast (.instance "androidx/compose/runtime/MutableState" [("value", initVal)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/awt/datatransfer/Clipboard" =>
        match method, st.stack with
        | "getContents", _owner :: .ext (.awtClipboard _) :: rest =>
          let res := st.heap.awtClipboardContents.getD .null
          .inl (some { st with pc := st.pc + 1, stack := res :: rest })
        | _, _ => .inr none
      | "java/awt/datatransfer/DataFlavor" =>
        match method, st.stack with
        | "getReaderForText", .heapRef tAddr :: .ext .stringFlavor :: rest =>
          match st.jvmHeap.readField? (.heapRef tAddr) "data" with
          | some (.str s) =>
            let (rAddr, jh') :=
              st.jvmHeap.allocFast (.instance "java/io/StringReader" [("text", .str s)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef rAddr :: rest, jvmHeap := jh' })
          | _ => .inr none
        | "getReaderForText", .ext (.textTransferable s) :: .ext .stringFlavor :: rest =>
          let (rAddr, jh') :=
            st.jvmHeap.allocFast (.instance "java/io/StringReader" [("text", .str s)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef rAddr :: rest, jvmHeap := jh' })
        | _, _ => .inr none
      | "java/lang/Object" =>
        match method, st.stack with
        | "toString", .str s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match runInvokeInterface st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/ui/platform/Clipboard" =>
        match method, st.stack with
        | "setClipEntry", _cont :: .heapRef entryAddr :: .ext (.composeClipboard _) :: rest =>
          match st.jvmHeap.readField? (.heapRef entryAddr) "nativeClipEntry" with
          | some nativeObj =>
            let hp' := { st.heap with
              awtClipboardContents := some nativeObj
              setClipEntryCalls := st.heap.setClipEntryCalls + 1 }
            let ret : ClipVal :=
              if st.heap.setClipEntrySuspends then .ext .coroutineSuspended else .ext .unitObj
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/runtime/State" =>
        match method, st.stack with
        | "getValue", .heapRef addr :: rest =>
          match st.jvmHeap.readField? (.heapRef addr) "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/runtime/MutableState" =>
        match method, st.stack with
        | "setValue", v :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "value" v
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _ => .inr none
      | "dev/zacsweers/metro/Provider" =>
        match method, st.stack with
        | "invoke", .ext (.provider pid) :: rest =>
          match clipLookupProvider st.heap.providerValues pid with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/ClipboardReader" =>
        match method, st.stack with
        | "getText", _cont :: .ext (.abstractReader _) :: rest =>
          let hp' := { st.heap with abstractReaderCalls := st.heap.abstractReaderCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := st.heap.abstractReaderResult :: rest, heap := hp' })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/ClipboardWriter" =>
        match method, st.stack with
        | "setText", _cont :: .str val :: .ext (.abstractWriter _) :: rest =>
          let hp' := { st.heap with
            abstractWriterCalls := st.heap.abstractWriterCalls + 1
            lastAbstractWrite := some val }
          let ret : ClipVal :=
            if st.heap.abstractWriterSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | _, _ => .inr none
      | _ => .inr none

/-- Tier 0 hooks: external/runtime calls only. -/
private def clipHooks0 : Jvm.JvmHooks ClipExt ClipHeap := clipMkHooks

/-- Tier 1 dispatch: leaf constructors and `NonAndroidFakeClipboardReaderWriter.{getState, setState}`. -/
private def clipDispatchTier1Special (st : ClipState) (cls method desc : String) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/ui/util/ClipboardReader;Lcom/alexvanyo/composelife/ui/util/ClipboardWriter;)V",
        writer :: reader :: thisRef :: rest =>
      clipCallVoid clipHooks0 25 ClipboardReaderWriterImpl_init_prog
        [(0, thisRef), (1, reader), (2, writer)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader" =>
    match method, desc, st.stack with
    | "<init>", "(Landroidx/compose/ui/platform/Clipboard;)V", cb :: thisRef :: rest =>
      clipCallVoid clipHooks0 20 DesktopClipboardReader_init_prog
        [(0, thisRef), (1, cb)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter" =>
    match method, desc, st.stack with
    | "<init>", "(Landroidx/compose/ui/platform/Clipboard;)V", cb :: thisRef :: rest =>
      clipCallVoid clipHooks0 20 DesktopClipboardWriter_init_prog
        [(0, thisRef), (1, cb)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      clipCallVoid clipHooks0 20 NonAndroidFakeClipboardReaderWriter_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        wp :: rp :: thisRef :: rest =>
      clipCallVoid clipHooks0 20 ClipboardReaderWriterImpl_MetroFactory_init_prog
        [(0, thisRef), (1, rp), (2, wp)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      clipCallVoid clipHooks0 10 ClipboardReaderWriterImpl_MetroFactory_Companion_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", cp :: thisRef :: rest =>
      clipCallVoid clipHooks0 20 DesktopClipboardReader_MetroFactory_init_prog
        [(0, thisRef), (1, cp)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      clipCallVoid clipHooks0 10 DesktopClipboardReader_MetroFactory_Companion_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", cp :: thisRef :: rest =>
      clipCallVoid clipHooks0 20 DesktopClipboardWriter_MetroFactory_init_prog
        [(0, thisRef), (1, cp)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      clipCallVoid clipHooks0 10 DesktopClipboardWriter_MetroFactory_Companion_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      clipCallVoid clipHooks0 10 NonAndroidFakeClipboardReaderWriter_MetroFactory_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      clipCallVoid clipHooks0 10 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | _ => none

private def clipDispatchTier1Virtual (st : ClipState) (cls method _desc : String) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter" =>
    match method, st.stack with
    | "getState", thisRef :: rest =>
      clipCallVal clipHooks0 25 NonAndroidFakeClipboardReaderWriter_getState_prog
        [(0, thisRef)] st rest
    | "setState", v :: thisRef :: rest =>
      clipCallVoid clipHooks0 25 NonAndroidFakeClipboardReaderWriter_setState_prog
        [(0, thisRef), (1, v)] st rest
    | _, _ => none
  | _ => none

/-- Tier 1 hooks: dispatches leaf constructors and fake state accessors to lifted bytecode. -/
private def clipHooks1 : Jvm.JvmHooks ClipExt ClipHeap :=
  clipMkHooks (runInvokeSpecial := clipDispatchTier1Special)
              (runInvokeVirtual := clipDispatchTier1Virtual)

/-- Tier 2 dispatch: synthetic `DefaultConstructorMarker` constructors, Companion factories,
and concrete `ClipboardReader`/`ClipboardWriter` implementations. -/
private def clipDispatchTier2Special (st : ClipState) (cls method desc : String) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: wp :: rp :: thisRef :: rest =>
      clipCallVoid clipHooks1 20 ClipboardReaderWriterImpl_MetroFactory_init_1_prog
        [(0, thisRef), (1, rp), (2, wp), (3, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      clipCallVoid clipHooks1 15 ClipboardReaderWriterImpl_MetroFactory_Companion_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: cp :: thisRef :: rest =>
      clipCallVoid clipHooks1 20 DesktopClipboardReader_MetroFactory_init_1_prog
        [(0, thisRef), (1, cp), (2, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      clipCallVoid clipHooks1 15 DesktopClipboardReader_MetroFactory_Companion_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: cp :: thisRef :: rest =>
      clipCallVoid clipHooks1 20 DesktopClipboardWriter_MetroFactory_init_1_prog
        [(0, thisRef), (1, cp), (2, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      clipCallVoid clipHooks1 15 DesktopClipboardWriter_MetroFactory_Companion_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      clipCallVoid clipHooks1 15 NonAndroidFakeClipboardReaderWriter_MetroFactory_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      clipCallVoid clipHooks1 15 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => clipDispatchTier1Special st cls method desc
  | _ => clipDispatchTier1Special st cls method desc

private def clipHooks1b : Jvm.JvmHooks ClipExt ClipHeap :=
  clipMkHooks (runInvokeSpecial := clipDispatchTier2Special)
              (runInvokeVirtual := clipDispatchTier1Virtual)

private def clipDispatchTier2Virtual (st : ClipState) (cls method _desc : String) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory$Companion" =>
    match method, st.stack with
    | "create", wp :: rp :: compRef :: rest =>
      clipCallVal clipHooks1b 30 ClipboardReaderWriterImpl_MetroFactory_Companion_create_prog
        [(0, compRef), (1, rp), (2, wp)] st rest
    | "newInstance", w :: r :: compRef :: rest =>
      clipCallVal clipHooks1b 30 ClipboardReaderWriterImpl_MetroFactory_Companion_newInstance_prog
        [(0, compRef), (1, r), (2, w)] st rest
    | _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory$Companion" =>
    match method, st.stack with
    | "create", cp :: compRef :: rest =>
      clipCallVal clipHooks1b 30 DesktopClipboardReader_MetroFactory_Companion_create_prog
        [(0, compRef), (1, cp)] st rest
    | "newInstance", cb :: compRef :: rest =>
      clipCallVal clipHooks1b 30 DesktopClipboardReader_MetroFactory_Companion_newInstance_prog
        [(0, compRef), (1, cb)] st rest
    | _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory$Companion" =>
    match method, st.stack with
    | "create", cp :: compRef :: rest =>
      clipCallVal clipHooks1b 30 DesktopClipboardWriter_MetroFactory_Companion_create_prog
        [(0, compRef), (1, cp)] st rest
    | "newInstance", cb :: compRef :: rest =>
      clipCallVal clipHooks1b 30 DesktopClipboardWriter_MetroFactory_Companion_newInstance_prog
        [(0, compRef), (1, cb)] st rest
    | _, _ => none
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory$Companion" =>
    match method, st.stack with
    | "create", compRef :: rest =>
      clipCallVal clipHooks1b 25 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_create_prog
        [(0, compRef)] st rest
    | "newInstance", compRef :: rest =>
      clipCallVal clipHooks1b 25 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_newInstance_prog
        [(0, compRef)] st rest
    | _, _ => none
  | _ => clipDispatchTier1Virtual st cls method _desc

private def clipDispatchTier2Interface (st : ClipState) (cls method _desc : String) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/ClipboardReader" =>
    match method, st.stack with
    | "getText", cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/DesktopClipboardReader" _) =>
        clipCallValWithHandlers clipHooks0 DesktopClipboardReader_getText_handlers 80
          DesktopClipboardReader_getText_prog [(0, .heapRef addr), (1, cont)] st rest
      | some (.instance "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter" _) =>
        clipCallVal clipHooks1 20 NonAndroidFakeClipboardReaderWriter_getText_prog
          [(0, .heapRef addr), (1, cont)] st rest
      | _ => none
    | _, _ => none
  | "com/alexvanyo/composelife/ui/util/ClipboardWriter" =>
    match method, st.stack with
    | "setText", cont :: val :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter" _) =>
        clipCallVal clipHooks0 60 DesktopClipboardWriter_setText_prog
          [(0, .heapRef addr), (1, val), (2, cont)] st rest
      | some (.instance "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter" _) =>
        clipCallVal clipHooks1 20 NonAndroidFakeClipboardReaderWriter_setText_prog
          [(0, .heapRef addr), (1, val), (2, cont)] st rest
      | _ => none
    | _, _ => none
  | _ => none

/-- Tier 2 hooks: dispatches Companion methods and concrete `ClipboardReader`/`ClipboardWriter` impls. -/
private def clipHooks2 : Jvm.JvmHooks ClipExt ClipHeap :=
  clipMkHooks (runInvokeSpecial := clipDispatchTier2Special)
              (runInvokeVirtual := clipDispatchTier2Virtual)
              (runInvokeInterface := clipDispatchTier2Interface)

/-- Tier 3 dispatch: typed `MetroFactory.invoke()` for bridge `invoke()Ljava/lang/Object;`. -/
private def clipDispatchTier3Virtual (st : ClipState) (cls method _desc : String) :
    Option (Option ClipState ⊕ Option ClipVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory" =>
    match method, st.stack with
    | "invoke", thisRef :: rest =>
      clipCallVal clipHooks2 35 ClipboardReaderWriterImpl_MetroFactory_invoke_prog
        [(0, thisRef)] st rest
    | _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory" =>
    match method, st.stack with
    | "invoke", thisRef :: rest =>
      clipCallVal clipHooks2 30 DesktopClipboardReader_MetroFactory_invoke_prog
        [(0, thisRef)] st rest
    | _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory" =>
    match method, st.stack with
    | "invoke", thisRef :: rest =>
      clipCallVal clipHooks2 30 DesktopClipboardWriter_MetroFactory_invoke_prog
        [(0, thisRef)] st rest
    | _, _ => none
  | "com/alexvanyo/composelife/ui/util/NonAndroidFakeClipboardReaderWriter$MetroFactory" =>
    match method, st.stack with
    | "invoke", thisRef :: rest =>
      clipCallVal clipHooks2 30 NonAndroidFakeClipboardReaderWriter_MetroFactory_invoke_prog
        [(0, thisRef)] st rest
    | _, _ => none
  | _ => clipDispatchTier2Virtual st cls method _desc

/-- Tier 3 hooks: dispatches synthetic `MetroFactory.invoke()Object` bridges to real typed `invoke()`. -/
private def clipHooks3 : Jvm.JvmHooks ClipExt ClipHeap :=
  clipMkHooks (runInvokeSpecial := clipDispatchTier2Special)
              (runInvokeVirtual := clipDispatchTier3Virtual)
              (runInvokeInterface := clipDispatchTier2Interface)

local instance : Jvm.HasDefaultIsZero clipHooks0 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero clipHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero clipHooks1b := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero clipHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero clipHooks3 := ⟨rfl⟩

/-- Forwarding hooks for Kotlin `$jd` / `DefaultImpls` interface-default bridge methods
(`access$bindsAs*$jd` and `DefaultImpls.bindsAs*`) when the target binding returns the contributed instance.
`clipBridgeHooks1` dispatches `DefaultImpls.bindsAs*`'s `invokestatic access$bindsAs*$jd` directly to the
real lifted `access_bindsAs*_jd_prog` bytecode executed under `clipBridgeHooks0`. -/
private def clipBridgeHooks0 : Jvm.JvmHooks ClipExt ClipHeap :=
  { clipHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, st.stack with
        | "bindsAsClipboardReaderWriter", inst :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := inst :: rest })
        | _, _ => clipHooks0.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, st.stack with
        | "bindsAsClipboardReader", inst :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := inst :: rest })
        | _, _ => clipHooks0.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, st.stack with
        | "bindsAsClipboardWriter", inst :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := inst :: rest })
        | _, _ => clipHooks0.stepInvokeSpecial st cls method desc
      | _ => clipHooks0.stepInvokeSpecial st cls method desc }

private def clipBridgeHooks : Jvm.JvmHooks ClipExt ClipHeap :=
  { clipBridgeHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, st.stack with
        | "access$bindsAsClipboardReaderWriter$jd", inst :: recv :: rest =>
          (clipCallVal clipBridgeHooks0 10
            ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReaderWriter_jd_prog
            [(0, recv), (1, inst)] st rest).getD (.inr none)
        | _, _ => clipBridgeHooks0.stepInvokeStatic st cls method desc
      | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, st.stack with
        | "access$bindsAsClipboardReader$jd", inst :: recv :: rest =>
          (clipCallVal clipBridgeHooks0 10
            DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReader_jd_prog
            [(0, recv), (1, inst)] st rest).getD (.inr none)
        | _, _ => clipBridgeHooks0.stepInvokeStatic st cls method desc
      | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, st.stack with
        | "access$bindsAsClipboardWriter$jd", inst :: recv :: rest =>
          (clipCallVal clipBridgeHooks0 10
            DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardWriter_jd_prog
            [(0, recv), (1, inst)] st rest).getD (.inr none)
        | _, _ => clipBridgeHooks0.stepInvokeStatic st cls method desc
      | _ => clipBridgeHooks0.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero clipBridgeHooks0 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero clipBridgeHooks := ⟨rfl⟩

/-! ### Throw Hooks for Exception-Table & Metro Contribution Verification -/

private def clipThrowOnGetReaderForText (exAddr : Nat) : Jvm.JvmThrowHook ClipExt ClipHeap :=
  fun st instr =>
    match instr with
    | .invokevirtual "java/awt/datatransfer/DataFlavor" "getReaderForText"
        "(Ljava/awt/datatransfer/Transferable;)Ljava/io/Reader;" =>
      some (.heapRef exAddr, st.jvmHeap, st.heap)
    | _ => none

private def clipThrowOnReadText (exAddr : Nat) : Jvm.JvmThrowHook ClipExt ClipHeap :=
  fun st instr =>
    match instr with
    | .invokestatic "kotlin/io/TextStreamsKt" "readText" "(Ljava/io/Reader;)Ljava/lang/String;" =>
      some (.heapRef exAddr, st.jvmHeap, st.heap)
    | _ => none

/-- Executes the lifted `MetroContribution.bindsAs*` bytecode when invoked via `invokespecial`
from `access$bindsAs*$jd`, propagating the exact thrown `IllegalStateException("Never called")`. -/
private def clipThrowOnBindsAsSpecial : Jvm.JvmThrowHook ClipExt ClipHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokespecial
        "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "bindsAsClipboardReaderWriter" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
          ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsClipboardReaderWriter_prog
          (clipInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | .invokespecial
        "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "bindsAsClipboardReader" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
          DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsClipboardReader_prog
          (clipInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | .invokespecial
        "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "bindsAsClipboardWriter" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
          DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsClipboardWriter_prog
          (clipInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-- Executes the lifted `access$bindsAs*$jd` bytecode when invoked via `invokestatic`
from `DefaultImpls.bindsAs*`, propagating the exact thrown `IllegalStateException("Never called")`. -/
private def clipThrowOnBindsAsAccessStatic : Jvm.JvmThrowHook ClipExt ClipHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokestatic
        "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "access$bindsAsClipboardReaderWriter$jd" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsSpecial 15
          ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReaderWriter_jd_prog
          (clipInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | .invokestatic
        "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "access$bindsAsClipboardReader$jd" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsSpecial 15
          DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReader_jd_prog
          (clipInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | .invokestatic
        "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "access$bindsAsClipboardWriter$jd" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsSpecial 15
          DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardWriter_jd_prog
          (clipInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-! ### Section 1: `ClipboardReaderWriterImpl` (4 methods) -/

theorem clipboardReaderWriterImpl_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 5 ClipboardReaderWriterImpl_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) := by
  jvm_prove

theorem clipboardReaderWriterImpl_init_equiv (rid wid : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsReaderWriterImpl []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 25 ClipboardReaderWriterImpl_init_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.abstractReader rid)), (2, .ext (.abstractWriter wid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$$delegate_0" = some (.ext (.abstractReader rid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$$delegate_1" = some (.ext (.abstractWriter wid)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_getText_delegates_equiv (rid wid contId : Nat) (res : ClipVal) (hp : ClipHeap) :
    let hp' := { hp with abstractReaderResult := res }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsReaderWriterImpl
        [("$$delegate_0", .ext (.abstractReader rid)), ("$$delegate_1", .ext (.abstractWriter wid))]] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 15 ClipboardReaderWriterImpl_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jh0) =
        some (res, endSt) ∧
      endSt.heap.abstractReaderCalls = hp.abstractReaderCalls + 1 := by
  jvm_prove

theorem clipboardReaderWriterImpl_setText_delegates_equiv
    (rid wid contId : Nat) (text : String) (suspends : Bool) (hp : ClipHeap) :
    let hp' := { hp with abstractWriterSuspends := suspends }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsReaderWriterImpl
        [("$$delegate_0", .ext (.abstractReader rid)), ("$$delegate_1", .ext (.abstractWriter wid))]] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 15 ClipboardReaderWriterImpl_setText_prog
        (clipInitState [(0, .heapRef 0), (1, .str text), (2, .ext (.continuation contId))] hp' jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.lastAbstractWrite = some text ∧
      endSt.heap.abstractWriterCalls = hp.abstractWriterCalls + 1 := by
  cases suspends <;> jvm_prove

/-! ### Section 2: `DesktopClipboardReader` (3 methods + 6-entry exception table) -/

theorem desktopClipboardReader_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 5 DesktopClipboardReader_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) := by
  jvm_prove

theorem desktopClipboardReader_init_equiv (cbId : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDesktopReader []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 20 DesktopClipboardReader_init_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.composeClipboard cbId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardReader_getText_nullAwt_returns_null (cbId contId : Nat) (hp : ClipHeap) :
    let hp' := { hp with hasAwtClipboard := false }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))]] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers clipHooks0 DesktopClipboardReader_getText_handlers (fun _ _ => none) 40
        DesktopClipboardReader_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jh0) =
        some (.returned .null, endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls := by
  jvm_prove

theorem desktopClipboardReader_getText_nullContents_returns_null (cbId contId : Nat) (hp : ClipHeap) :
    let hp' := { hp with hasAwtClipboard := true, awtClipboardContents := none }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))]] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers clipHooks0 DesktopClipboardReader_getText_handlers (fun _ _ => none) 40
        DesktopClipboardReader_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jh0) =
        some (.returned .null, endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls := by
  jvm_prove

theorem desktopClipboardReader_getText_stringTransferable_returns_text
    (cbId contId : Nat) (text : String) (hp : ClipHeap) :
    let hp' := { hp with hasAwtClipboard := true, awtClipboardContents := some (.ext (.textTransferable text)) }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))]] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers clipHooks0 DesktopClipboardReader_getText_handlers (fun _ _ => none) 80
        DesktopClipboardReader_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jh0) =
        some (.returned (.str text), endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls + 1 ∧
      endSt.heap.lastCloseCause = some .null := by
  jvm_prove

theorem desktopClipboardReader_getText_unsupportedFlavor_returns_null
    (cbId contId : Nat) (text : String) (hp : ClipHeap) :
    let hp' := { hp with hasAwtClipboard := true, awtClipboardContents := some (.ext (.textTransferable text)) }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))],
      .instance "java/awt/datatransfer/UnsupportedFlavorException" []] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers clipHooks0 DesktopClipboardReader_getText_handlers
        (clipThrowOnGetReaderForText 1) 80
        DesktopClipboardReader_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jh0) =
        some (.returned .null, endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls := by
  jvm_prove

theorem desktopClipboardReader_getText_ioExceptionOnGetReader_returns_null
    (cbId contId : Nat) (text : String) (hp : ClipHeap) :
    let hp' := { hp with hasAwtClipboard := true, awtClipboardContents := some (.ext (.textTransferable text)) }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))],
      .instance "java/io/IOException" []] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers clipHooks0 DesktopClipboardReader_getText_handlers
        (clipThrowOnGetReaderForText 1) 80
        DesktopClipboardReader_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jh0) =
        some (.returned .null, endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls := by
  jvm_prove

/-- Verifies Kotlin's `Reader.use {}` exception-table cleanup: when `readText` throws `IOException`,
`closeFinally(reader, ioEx)` is invoked before the outer `catch (_: IOException)` returns `null`. -/
theorem desktopClipboardReader_getText_ioExceptionOnReadText_closes_and_returns_null
    (cbId contId : Nat) (text : String) (hp : ClipHeap) :
    let hp' := { hp with hasAwtClipboard := true, awtClipboardContents := some (.ext (.textTransferable text)) }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))],
      .instance "java/io/IOException" []] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers clipHooks0 DesktopClipboardReader_getText_handlers
        (clipThrowOnReadText 1) 80
        DesktopClipboardReader_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jh0) =
        some (.returned .null, endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls + 1 ∧
      endSt.heap.lastCloseCause = some (.heapRef 1) := by
  jvm_prove

/-! ### Section 3: `DesktopClipboardWriter` (3 methods) + Desktop Write → Read Round-Trip -/

theorem desktopClipboardWriter_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 5 DesktopClipboardWriter_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) := by
  jvm_prove

theorem desktopClipboardWriter_init_equiv (cbId : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDesktopWriter []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 20 DesktopClipboardWriter_init_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.composeClipboard cbId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardWriter_setText_equiv
    (cbId contId : Nat) (text : String) (suspends : Bool) (hp : ClipHeap) :
    let hp' := { hp with setClipEntrySuspends := suspends }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopWriter [("clipboard", .ext (.composeClipboard cbId))]] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 60 DesktopClipboardWriter_setText_prog
        (clipInitState [(0, .heapRef 0), (1, .str text), (2, .ext (.continuation contId))] hp' jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.setClipEntryCalls = hp.setClipEntryCalls + 1 ∧
      endSt.heap.awtClipboardContents = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "data" = some (.str text) := by
  cases suspends <;> jvm_prove

/-- End-to-end desktop round-trip through real lifted `ClipboardReaderWriterImpl` delegating to real
lifted `DesktopClipboardWriter` (`ClipEntry(StringSelection(text))`) and `DesktopClipboardReader`
(`DataFlavor.stringFlavor.getReaderForText` + `TextStreamsKt.readText` + `CloseableKt.closeFinally`). -/
theorem desktopClipboard_write_then_read_roundtrip
    (cbId cont1 cont2 : Nat) (text : String) (hp : ClipHeap) :
    let hp0 := { hp with hasAwtClipboard := true, setClipEntrySuspends := false }
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))],
      .instance clipClsDesktopWriter [("clipboard", .ext (.composeClipboard cbId))],
      .instance clipClsReaderWriterImpl [("$$delegate_0", .heapRef 0), ("$$delegate_1", .heapRef 1)]] }
    ∃ midSt endSt,
      Jvm.runJvmRes clipHooks2 20 ClipboardReaderWriterImpl_setText_prog
        (clipInitState [(0, .heapRef 2), (1, .str text), (2, .ext (.continuation cont1))] hp0 jh0) =
        some (.ext .unitObj, midSt) ∧
      Jvm.runJvmRes clipHooks2 20 ClipboardReaderWriterImpl_getText_prog
        (clipInitState [(0, .heapRef 2), (1, .ext (.continuation cont2))] midSt.heap midSt.jvmHeap) =
        some (.str text, endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls + 1 := by
  intro hp0 jh0
  let midHp : ClipHeap :=
    { hp0 with awtClipboardContents := some (.heapRef 4), setClipEntryCalls := hp.setClipEntryCalls + 1 }
  let midJh : Jvm.JvmHeap ClipExt := { objects := #[
    .instance clipClsDesktopReader [("clipboard", .ext (.composeClipboard cbId))],
    .instance clipClsDesktopWriter [("clipboard", .ext (.composeClipboard cbId))],
    .instance clipClsReaderWriterImpl [("$$delegate_0", .heapRef 0), ("$$delegate_1", .heapRef 1)],
    .instance "androidx/compose/ui/platform/ClipEntry" [("nativeClipEntry", .heapRef 4)],
    .instance "java/awt/datatransfer/StringSelection" [("data", .str text)],
    .objArray "java/lang/Object" #[.str "this", .heapRef 1, .str "value", .str text]] }
  have h1 : ∃ midSt,
      Jvm.runJvmRes clipHooks2 20 ClipboardReaderWriterImpl_setText_prog
        (clipInitState [(0, .heapRef 2), (1, .str text), (2, .ext (.continuation cont1))] hp0 jh0) =
        some (.ext .unitObj, midSt) ∧
      midSt.heap = midHp ∧ midSt.jvmHeap = midJh := by
    jvm_prove
  obtain ⟨midSt, hRun1, hHp1, hJh1⟩ := h1
  have h2 : ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 ClipboardReaderWriterImpl_getText_prog
        (clipInitState [(0, .heapRef 2), (1, .ext (.continuation cont2))] midHp midJh) =
        some (.str text, endSt) ∧
      endSt.heap.closeFinallyCalls = hp.closeFinallyCalls + 1 := by
    jvm_prove
  obtain ⟨endSt, hRun2, hClose⟩ := h2
  exact ⟨midSt, endSt, hRun1, by rw [hHp1, hJh1]; exact hRun2, hClose⟩

/-! ### Section 4: `NonAndroidFakeClipboardReaderWriter` (6 methods + round-trip) -/

theorem nonAndroidFakeClipboardReaderWriter_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 5 NonAndroidFakeClipboardReaderWriter_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_init_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeReaderWriter []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 20 NonAndroidFakeClipboardReaderWriter_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "state$delegate" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some .null := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_getState_equiv (cur : Option String) (hp : ClipHeap) :
    let curVal : ClipVal := match cur with | some s => .str s | none => .null
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
      .instance "androidx/compose/runtime/MutableState" [("value", curVal)]] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 25 NonAndroidFakeClipboardReaderWriter_getState_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (curVal, endSt) := by
  cases cur <;> jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_setState_equiv (v : Option String) (hp : ClipHeap) :
    let nextVal : ClipVal := match v with | some s => .str s | none => .null
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 25 NonAndroidFakeClipboardReaderWriter_setState_prog
        (clipInitState [(0, .heapRef 0), (1, nextVal)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some nextVal := by
  cases v <;> jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_getText_equiv (cur : Option String) (contId : Nat) (hp : ClipHeap) :
    let curVal : ClipVal := match cur with | some s => .str s | none => .null
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
      .instance "androidx/compose/runtime/MutableState" [("value", curVal)]] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) = some (curVal, endSt) := by
  cases cur <;> jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_setText_equiv (text : String) (contId : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_setText_prog
        (clipInitState [(0, .heapRef 0), (1, .str text), (2, .ext (.continuation contId))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.str text) := by
  jvm_prove

/-- Exact `NonAndroidFakeClipboardReaderWriter` lifecycle: fresh init yields `null`,
`setText(text)` → `getText()` returns `text` identically. -/
theorem nonAndroidFakeClipboardReaderWriter_setText_getText_roundtrip
    (text : String) (c1 c2 c3 : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeReaderWriter []] }
    ∃ st1 st2 st3 st4,
      Jvm.runJvmRes clipHooks1 20 NonAndroidFakeClipboardReaderWriter_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, st1) ∧
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation c1))] st1.heap st1.jvmHeap) =
        some (.null, st2) ∧
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_setText_prog
        (clipInitState [(0, .heapRef 0), (1, .str text), (2, .ext (.continuation c2))] st2.heap st2.jvmHeap) =
        some (.ext .unitObj, st3) ∧
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation c3))] st3.heap st3.jvmHeap) =
        some (.str text, st4) := by
  intro jh0
  let jh1 : Jvm.JvmHeap ClipExt := { objects := #[
    .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
    .instance "androidx/compose/runtime/MutableState" [("value", .null)]] }
  let jh3 : Jvm.JvmHeap ClipExt := { objects := #[
    .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
    .instance "androidx/compose/runtime/MutableState" [("value", .str text)]] }
  have h1 : ∃ st1,
      Jvm.runJvmRes clipHooks1 20 NonAndroidFakeClipboardReaderWriter_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, st1) ∧
      st1.heap = hp ∧ st1.jvmHeap = jh1 := by
    jvm_prove
  obtain ⟨st1, hRun1, hHp1, hJh1⟩ := h1
  have h2 : ∃ st2,
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation c1))] hp jh1) = some (.null, st2) ∧
      st2.heap = hp ∧ st2.jvmHeap = jh1 := by
    jvm_prove
  obtain ⟨st2, hRun2, hHp2, hJh2⟩ := h2
  have h3 : ∃ st3,
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_setText_prog
        (clipInitState [(0, .heapRef 0), (1, .str text), (2, .ext (.continuation c2))] hp jh1) =
        some (.ext .unitObj, st3) ∧
      st3.heap = hp ∧ st3.jvmHeap = jh3 := by
    jvm_prove
  obtain ⟨st3, hRun3, hHp3, hJh3⟩ := h3
  have h4 : ∃ st4,
      Jvm.runJvmRes clipHooks1 15 NonAndroidFakeClipboardReaderWriter_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation c3))] hp jh3) = some (.str text, st4) := by
    jvm_prove
  obtain ⟨st4, hRun4⟩ := h4
  exact ⟨st1, st2, st3, st4, hRun1,
    by rw [hHp1, hJh1]; exact hRun2,
    by rw [hHp2, hJh2]; exact hRun3,
    by rw [hHp3, hJh3]; exact hRun4⟩

/-! ### Section 5: `ClipboardState_nonAndroidKt` (2 methods) -/

theorem clipboardState_nonAndroidKt_getClipboardStateKey_equiv (rid : Nat) (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 15 ClipboardState_nonAndroidKt_getClipboardStateKey_prog
        (clipInitState [(0, .ext (.abstractReader rid))] hp {}) = some (.ext .unitObj, endSt) := by
  jvm_prove

theorem clipboardState_nonAndroidKt_setText_equiv
    (wid contId : Nat) (text : String) (suspends : Bool) (hp : ClipHeap) :
    let hp' := { hp with abstractWriterSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 50 ClipboardState_nonAndroidKt_setText_prog
        (clipInitState [(0, .ext (.abstractWriter wid)), (1, .str text), (2, .ext (.continuation contId))] hp' {}) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.lastAbstractWrite = some text ∧
      endSt.heap.abstractWriterCalls = hp.abstractWriterCalls + 1 := by
  cases suspends <;> jvm_prove

/-- Top-level `ClipboardWriter.setText` extension forwards directly into concrete `NonAndroidFakeClipboardReaderWriter`. -/
theorem clipboardState_nonAndroidKt_setText_concrete_fake_roundtrip
    (text : String) (c1 c2 : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[
      .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
      .instance "androidx/compose/runtime/MutableState" [("value", .null)]] }
    ∃ midSt endSt,
      Jvm.runJvmRes clipHooks2 50 ClipboardState_nonAndroidKt_setText_prog
        (clipInitState [(0, .heapRef 0), (1, .str text), (2, .ext (.continuation c1))] hp jh0) =
        some (.ext .unitObj, midSt) ∧
      Jvm.runJvmRes clipHooks2 15 NonAndroidFakeClipboardReaderWriter_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation c2))] midSt.heap midSt.jvmHeap) =
        some (.str text, endSt) := by
  intro jh0
  let jh1 : Jvm.JvmHeap ClipExt := { objects := #[
    .instance clipClsFakeReaderWriter [("state$delegate", .heapRef 1)],
    .instance "androidx/compose/runtime/MutableState" [("value", .str text)],
    .objArray "java/lang/Object" #[.str "$this$setText", .heapRef 0, .str "value", .str text]] }
  have h1 : ∃ midSt,
      Jvm.runJvmRes clipHooks2 50 ClipboardState_nonAndroidKt_setText_prog
        (clipInitState [(0, .heapRef 0), (1, .str text), (2, .ext (.continuation c1))] hp jh0) =
        some (.ext .unitObj, midSt) ∧
      midSt.heap = hp ∧ midSt.jvmHeap = jh1 := by
    jvm_prove
  obtain ⟨midSt, hRun1, hHp1, hJh1⟩ := h1
  have h2 : ∃ endSt,
      Jvm.runJvmRes clipHooks2 15 NonAndroidFakeClipboardReaderWriter_getText_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.continuation c2))] hp jh1) =
        some (.str text, endSt) := by
    jvm_prove
  obtain ⟨endSt, hRun2⟩ := h2
  exact ⟨midSt, endSt, hRun1, by rw [hHp1, hJh1]; exact hRun2⟩

/-! ### Section 6: `ClipboardReaderWriterImpl$MetroFactory` & `$Companion` (11 methods) -/

theorem clipboardReaderWriterImpl_metroFactory_companion_init_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsRwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 10 ClipboardReaderWriterImpl_MetroFactory_Companion_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_companion_init_1_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsRwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 10 ClipboardReaderWriterImpl_MetroFactory_Companion_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_init_equiv (rp wp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsRwFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 20 ClipboardReaderWriterImpl_MetroFactory_init_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider rp)), (2, .ext (.provider wp))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboardReader" = some (.ext (.provider rp)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboardWriter" = some (.ext (.provider wp)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_init_1_equiv (rp wp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsRwFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 20 ClipboardReaderWriterImpl_MetroFactory_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider rp)), (2, .ext (.provider wp)), (3, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboardReader" = some (.ext (.provider rp)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboardWriter" = some (.ext (.provider wp)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 15 ClipboardReaderWriterImpl_MetroFactory_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clipClsRwFactory "Companion" = some (.heapRef 0) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_companion_create_equiv (rp wp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsRwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 25 ClipboardReaderWriterImpl_MetroFactory_Companion_create_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider rp)), (2, .ext (.provider wp))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboardReader" = some (.ext (.provider rp)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboardWriter" = some (.ext (.provider wp)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_companion_newInstance_equiv (rid wid : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsRwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 25 ClipboardReaderWriterImpl_MetroFactory_Companion_newInstance_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.abstractReader rid)), (2, .ext (.abstractWriter wid))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$$delegate_0" = some (.ext (.abstractReader rid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$$delegate_1" = some (.ext (.abstractWriter wid)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_create_equiv (rp wp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsRwFactoryCompanion []]
        statics := [(clipClsRwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 ClipboardReaderWriterImpl_MetroFactory_create_prog
        (clipInitState [(0, .ext (.provider rp)), (1, .ext (.provider wp))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboardReader" = some (.ext (.provider rp)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboardWriter" = some (.ext (.provider wp)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_newInstance_equiv (rid wid : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsRwFactoryCompanion []]
        statics := [(clipClsRwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 ClipboardReaderWriterImpl_MetroFactory_newInstance_prog
        (clipInitState [(0, .ext (.abstractReader rid)), (1, .ext (.abstractWriter wid))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$$delegate_0" = some (.ext (.abstractReader rid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$$delegate_1" = some (.ext (.abstractWriter wid)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_invoke_equiv (rid wid : Nat) (hp : ClipHeap) :
    let hp' := { hp with providerValues := [(0, .ext (.abstractReader rid)), (1, .ext (.abstractWriter wid))] }
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[
          .instance clipClsRwFactoryCompanion [],
          .instance clipClsRwFactory [("clipboardReader", .ext (.provider 0)), ("clipboardWriter", .ext (.provider 1))]]
        statics := [(clipClsRwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 30 ClipboardReaderWriterImpl_MetroFactory_invoke_prog
        (clipInitState [(0, .heapRef 1)] hp' jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$$delegate_0" = some (.ext (.abstractReader rid)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$$delegate_1" = some (.ext (.abstractWriter wid)) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroFactory_invoke_1_equiv (rid wid : Nat) (hp : ClipHeap) :
    let hp' := { hp with providerValues := [(0, .ext (.abstractReader rid)), (1, .ext (.abstractWriter wid))] }
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[
          .instance clipClsRwFactoryCompanion [],
          .instance clipClsRwFactory [("clipboardReader", .ext (.provider 0)), ("clipboardWriter", .ext (.provider 1))]]
        statics := [(clipClsRwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks3 20 ClipboardReaderWriterImpl_MetroFactory_invoke_1_prog
        (clipInitState [(0, .heapRef 1)] hp' jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$$delegate_0" = some (.ext (.abstractReader rid)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$$delegate_1" = some (.ext (.abstractWriter wid)) := by
  jvm_prove

/-! ### Section 7: `DesktopClipboardReader$MetroFactory` & `$Companion` (11 methods) -/

theorem desktopClipboardReader_metroFactory_companion_init_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDrFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 10 DesktopClipboardReader_MetroFactory_Companion_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_companion_init_1_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDrFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 10 DesktopClipboardReader_MetroFactory_Companion_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_init_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDrFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 20 DesktopClipboardReader_MetroFactory_init_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider cp))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_init_1_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDrFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 20 DesktopClipboardReader_MetroFactory_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider cp)), (2, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 DesktopClipboardReader_MetroFactory_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clipClsDrFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clipClsDrFactory "$stable" = some (.i32 8) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_companion_create_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDrFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 25 DesktopClipboardReader_MetroFactory_Companion_create_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider cp))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_companion_newInstance_equiv (cbId : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDrFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 25 DesktopClipboardReader_MetroFactory_Companion_newInstance_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.composeClipboard cbId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_create_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDrFactoryCompanion []]
        statics := [(clipClsDrFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 DesktopClipboardReader_MetroFactory_create_prog
        (clipInitState [(0, .ext (.provider cp))] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_newInstance_equiv (cbId : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDrFactoryCompanion []]
        statics := [(clipClsDrFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 DesktopClipboardReader_MetroFactory_newInstance_prog
        (clipInitState [(0, .ext (.composeClipboard cbId))] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_invoke_equiv (cbId : Nat) (hp : ClipHeap) :
    let hp' := { hp with providerValues := [(0, .ext (.composeClipboard cbId))] }
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[
          .instance clipClsDrFactoryCompanion [],
          .instance clipClsDrFactory [("clipboard", .ext (.provider 0))]]
        statics := [(clipClsDrFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 25 DesktopClipboardReader_MetroFactory_invoke_prog
        (clipInitState [(0, .heapRef 1)] hp' jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardReader_metroFactory_invoke_1_equiv (cbId : Nat) (hp : ClipHeap) :
    let hp' := { hp with providerValues := [(0, .ext (.composeClipboard cbId))] }
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[
          .instance clipClsDrFactoryCompanion [],
          .instance clipClsDrFactory [("clipboard", .ext (.provider 0))]]
        statics := [(clipClsDrFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks3 20 DesktopClipboardReader_MetroFactory_invoke_1_prog
        (clipInitState [(0, .heapRef 1)] hp' jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

/-! ### Section 8: `DesktopClipboardWriter$MetroFactory` & `$Companion` (11 methods) -/

theorem desktopClipboardWriter_metroFactory_companion_init_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 10 DesktopClipboardWriter_MetroFactory_Companion_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_companion_init_1_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 10 DesktopClipboardWriter_MetroFactory_Companion_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_init_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDwFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 20 DesktopClipboardWriter_MetroFactory_init_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider cp))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_init_1_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDwFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 20 DesktopClipboardWriter_MetroFactory_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider cp)), (2, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 DesktopClipboardWriter_MetroFactory_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clipClsDwFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clipClsDwFactory "$stable" = some (.i32 8) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_companion_create_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 25 DesktopClipboardWriter_MetroFactory_Companion_create_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.provider cp))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_companion_newInstance_equiv (cbId : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDwFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 25 DesktopClipboardWriter_MetroFactory_Companion_newInstance_prog
        (clipInitState [(0, .heapRef 0), (1, .ext (.composeClipboard cbId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_create_equiv (cp : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDwFactoryCompanion []]
        statics := [(clipClsDwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 DesktopClipboardWriter_MetroFactory_create_prog
        (clipInitState [(0, .ext (.provider cp))] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.provider cp)) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_newInstance_equiv (cbId : Nat) (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDwFactoryCompanion []]
        statics := [(clipClsDwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 DesktopClipboardWriter_MetroFactory_newInstance_prog
        (clipInitState [(0, .ext (.composeClipboard cbId))] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_invoke_equiv (cbId : Nat) (hp : ClipHeap) :
    let hp' := { hp with providerValues := [(0, .ext (.composeClipboard cbId))] }
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[
          .instance clipClsDwFactoryCompanion [],
          .instance clipClsDwFactory [("clipboard", .ext (.provider 0))]]
        statics := [(clipClsDwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 25 DesktopClipboardWriter_MetroFactory_invoke_prog
        (clipInitState [(0, .heapRef 1)] hp' jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

theorem desktopClipboardWriter_metroFactory_invoke_1_equiv (cbId : Nat) (hp : ClipHeap) :
    let hp' := { hp with providerValues := [(0, .ext (.composeClipboard cbId))] }
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[
          .instance clipClsDwFactoryCompanion [],
          .instance clipClsDwFactory [("clipboard", .ext (.provider 0))]]
        statics := [(clipClsDwFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks3 20 DesktopClipboardWriter_MetroFactory_invoke_1_prog
        (clipInitState [(0, .heapRef 1)] hp' jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "clipboard" = some (.ext (.composeClipboard cbId)) := by
  jvm_prove

/-! ### Section 9: `NonAndroidFakeClipboardReaderWriter$MetroFactory` & `$Companion` (11 methods) -/

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_companion_init_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 10 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_companion_init_1_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 10 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_init_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks0 10 NonAndroidFakeClipboardReaderWriter_MetroFactory_init_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_init_1_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeFactory []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1 10 NonAndroidFakeClipboardReaderWriter_MetroFactory_init_1_prog
        (clipInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_clinit_equiv (hp : ClipHeap) :
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 15 NonAndroidFakeClipboardReaderWriter_MetroFactory_clinit_prog
        (clipInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clipClsFakeFactory "Companion" = some (.heapRef 0) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_companion_create_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 20 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_create_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clipClsFakeFactory []) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_companion_newInstance_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsFakeFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks1b 25 NonAndroidFakeClipboardReaderWriter_MetroFactory_Companion_newInstance_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "state$delegate" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "value" = some .null := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_create_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsFakeFactoryCompanion []]
        statics := [(clipClsFakeFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 NonAndroidFakeClipboardReaderWriter_MetroFactory_create_prog
        (clipInitState [] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clipClsFakeFactory []) := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_newInstance_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsFakeFactoryCompanion []]
        statics := [(clipClsFakeFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 20 NonAndroidFakeClipboardReaderWriter_MetroFactory_newInstance_prog
        (clipInitState [] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "state$delegate" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "value" = some .null := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_invoke_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsFakeFactoryCompanion [], .instance clipClsFakeFactory []]
        statics := [(clipClsFakeFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks2 25 NonAndroidFakeClipboardReaderWriter_MetroFactory_invoke_prog
        (clipInitState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "state$delegate" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some .null := by
  jvm_prove

theorem nonAndroidFakeClipboardReaderWriter_metroFactory_invoke_1_equiv (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsFakeFactoryCompanion [], .instance clipClsFakeFactory []]
        statics := [(clipClsFakeFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes clipHooks3 20 NonAndroidFakeClipboardReaderWriter_MetroFactory_invoke_1_prog
        (clipInitState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "state$delegate" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some .null := by
  jvm_prove

/-! ### Section 10: Metro Contribution Binding Stubs & Hint Stubs (12 methods) -/

theorem clipboardReaderWriterImpl_metroContribution_bindsAs_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsReaderWriterImpl [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
        ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsClipboardReaderWriter_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem clipboardReaderWriterImpl_metroContribution_access_bindsAs_jd_forwards (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsReaderWriterImpl [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes clipBridgeHooks 10
        ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReaderWriter_jd_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroContribution_access_bindsAs_jd_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsReaderWriterImpl [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsSpecial 15
        ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReaderWriter_jd_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem clipboardReaderWriterImpl_metroContribution_defaultImpls_bindsAs_forwards (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsReaderWriterImpl [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes clipBridgeHooks 15
        ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsClipboardReaderWriter_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem clipboardReaderWriterImpl_metroContribution_defaultImpls_bindsAs_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsReaderWriterImpl [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsAccessStatic 20
        ClipboardReaderWriterImpl_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsClipboardReaderWriter_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopClipboardReader_metroContribution_bindsAs_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopReader [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
        DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsClipboardReader_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopClipboardReader_metroContribution_access_bindsAs_jd_forwards (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopReader [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes clipBridgeHooks 10
        DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReader_jd_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopClipboardReader_metroContribution_access_bindsAs_jd_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopReader [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsSpecial 15
        DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardReader_jd_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopClipboardReader_metroContribution_defaultImpls_bindsAs_forwards (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopReader [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes clipBridgeHooks 15
        DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsClipboardReader_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopClipboardReader_metroContribution_defaultImpls_bindsAs_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopReader [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsAccessStatic 20
        DesktopClipboardReader_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsClipboardReader_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopClipboardWriter_metroContribution_bindsAs_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopWriter [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
        DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsClipboardWriter_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopClipboardWriter_metroContribution_access_bindsAs_jd_forwards (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopWriter [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes clipBridgeHooks 10
        DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardWriter_jd_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopClipboardWriter_metroContribution_access_bindsAs_jd_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopWriter [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsSpecial 15
        DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsClipboardWriter_jd_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopClipboardWriter_metroContribution_defaultImpls_bindsAs_forwards (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopWriter [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes clipBridgeHooks 15
        DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsClipboardWriter_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopClipboardWriter_metroContribution_defaultImpls_bindsAs_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt :=
      { objects := #[.instance clipClsDesktopWriter [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] clipThrowOnBindsAsAccessStatic 20
        DesktopClipboardWriter_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsClipboardWriter_prog
        (clipInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem metroHint_clipboardReaderWriterImpl_uiScope_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsReaderWriterImpl []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUiUtilClipboardReaderWriterImplCom_alexvanyo_composelife_scopes_UiScopeKt_com_alexvanyo_composelife_scopes_UiScope_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨1, ?_⟩
  jvm_prove

theorem metroHint_desktopClipboardReader_uiScope_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDesktopReader []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUiUtilDesktopClipboardReaderCom_alexvanyo_composelife_scopes_UiScopeKt_com_alexvanyo_composelife_scopes_UiScope_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨1, ?_⟩
  jvm_prove

theorem metroHint_desktopClipboardWriter_uiScope_throws (hp : ClipHeap) :
    let jh0 : Jvm.JvmHeap ClipExt := { objects := #[.instance clipClsDesktopWriter []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers clipHooks0 [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUiUtilDesktopClipboardWriterCom_alexvanyo_composelife_scopes_UiScopeKt_com_alexvanyo_composelife_scopes_UiScope_prog
        (clipInitState [(0, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨1, ?_⟩
  jvm_prove

end UiCommon.KotlinJvmVerification
