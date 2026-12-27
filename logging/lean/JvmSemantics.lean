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
import models.LoggingModel

namespace Logging.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:logging`. -/
inductive LoggingExt where
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

abbrev LoggingVal := Jvm.JvmVal LoggingExt

/-- Auxiliary heap state for `:logging` JVM verification:
- `debugProp`: value returned by `System.getProperty("debug")`.
- `lastLoggerInterfaceCall`: records `(method, isLazy, arg1, arg2, arg3)` dispatched via
  `invokeinterface com/alexvanyo/composelife/logging/Logger`. -/
structure LoggingHeap where
  debugProp : Option String := none
  lastLoggerInterfaceCall :
    Option (String × Bool × LoggingVal × LoggingVal × LoggingVal) := none
  deriving Inhabited

abbrev LoggingState := Jvm.JvmState LoggingExt LoggingHeap

def clsLogger : String := "com/alexvanyo/composelife/logging/Logger"
def clsLoggerCompanion : String := "com/alexvanyo/composelife/logging/Logger$Companion"
def clsLoggerDefaultImpls : String := "com/alexvanyo/composelife/logging/Logger$DefaultImpls"
def clsLoggerKt : String := "com/alexvanyo/composelife/logging/LoggerKt"
def clsNoOpLoggerKt : String := "com/alexvanyo/composelife/logging/NoOpLoggerKt"
def clsSystemLogger : String := "com/alexvanyo/composelife/logging/SystemLogger"
def clsSystemLoggerKt : String := "com/alexvanyo/composelife/logging/SystemLoggerKt"
def clsLoggerBindings : String := "com/alexvanyo/composelife/logging/di/LoggerBindings"
def clsLoggerBindingsCompanion : String :=
  "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion"
def clsProvidesLoggerFactory : String :=
  "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion$ProvidesLoggerMetroFactory"
def clsKermitLogger : String := "co/touchlab/kermit/Logger"
def clsBaseLogger : String := "co/touchlab/kermit/BaseLogger"
def clsLoggerConfig : String := "co/touchlab/kermit/LoggerConfig"
def clsStaticConfig : String := "co/touchlab/kermit/StaticConfig"
def clsSeverity : String := "co/touchlab/kermit/Severity"
def clsLogWriter : String := "co/touchlab/kermit/LogWriter"
def clsFn0 : String := "kotlin/jvm/functions/Function0"

def initLoggingJvmState (slots : List (Nat × LoggingVal))
    (hp : LoggingHeap := {}) (jh : Jvm.JvmHeap LoggingExt := {}) : LoggingState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def severityObjs : List (Jvm.HeapObj LoggingExt) :=
  [ .instance clsSeverity [("ordinal", .i32 0)]
  , .instance clsSeverity [("ordinal", .i32 1)]
  , .instance clsSeverity [("ordinal", .i32 2)]
  , .instance clsSeverity [("ordinal", .i32 3)]
  , .instance clsSeverity [("ordinal", .i32 4)]
  , .instance clsSeverity [("ordinal", .i32 5)] ]

def severityStatics : List (String × String × LoggingVal) :=
  [ (clsSeverity, "Verbose", .heapRef 0)
  , (clsSeverity, "Debug", .heapRef 1)
  , (clsSeverity, "Info", .heapRef 2)
  , (clsSeverity, "Warn", .heapRef 3)
  , (clsSeverity, "Error", .heapRef 4)
  , (clsSeverity, "Assert", .heapRef 5) ]

def loggingIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/logging/SystemLogger", "com/alexvanyo/composelife/logging/Logger"
  | "co/touchlab/kermit/StaticConfig", "co/touchlab/kermit/LoggerConfig"
  | "co/touchlab/kermit/Logger", "co/touchlab/kermit/BaseLogger"
  | "co/touchlab/kermit/Severity", "java/lang/Enum"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "java/lang/UnsupportedOperationException", "java/lang/RuntimeException"
  | "java/lang/UnsupportedOperationException", "java/lang/Exception"
  | "java/lang/UnsupportedOperationException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def loggingCheckInstanceOf (cls : String) (v : LoggingVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c _ => c == "java/lang/Object") cls v

def loggingCheckCast (cls : String) (v : LoggingVal) : Option LoggingVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c with
    | "java/lang/Object" => some (.ext ext)
    | _ => none) cls v

/-- 2-level `invokespecial` dispatcher for `:logging` base hooks. -/
def loggingStepInvokeSpecial (st : LoggingState) (cls method desc : String) :
    Sum (Option LoggingState) (Option LoggingVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/UnsupportedOperationException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/UnsupportedOperationException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "co/touchlab/kermit/Logger" =>
    match method, desc, st.stack with
    | "<init>", "(Lco/touchlab/kermit/LoggerConfig;Ljava/lang/String;)V",
        tagVal :: cfgVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "co/touchlab/kermit/Logger" _) =>
        let obj := .instance clsKermitLogger
          [("config", cfgVal), ("tag", tagVal), ("logged", .bool false)]
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast addr obj })
      | _ => .inr none
    | _, _, _ => .inr none
  | "co/touchlab/kermit/StaticConfig" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lco/touchlab/kermit/Severity;Ljava/util/List;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: .i32 mask :: writers :: sev :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "co/touchlab/kermit/StaticConfig" _) =>
        let minSev :=
          if (mask &&& 1) == 0 then sev
          else (st.jvmHeap.getStatic? clsSeverity "Verbose").getD .null
        let obj := .instance clsStaticConfig [("minSeverity", minSev), ("logWriterList", writers)]
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast addr obj })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:logging` base hooks. -/
def loggingStepInvokeStatic (st : LoggingState) (cls method desc : String) :
    Sum (Option LoggingState) (Option LoggingVal) :=
  match cls with
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V",
        .str _ :: .null :: _ => .inl none
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V",
        .str _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", .str b :: .str a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", .null :: .null :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", .str _ :: .null :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", .null :: .str _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | _, _, _ => .inr none
  | "java/lang/System" =>
    match method, desc, st.stack with
    | "getProperty", "(Ljava/lang/String;)Ljava/lang/String;", .str "debug" :: rest =>
      let propVal : LoggingVal := match st.heap.debugProp with | some s => .str s | none => .null
      .inl (some { st with pc := st.pc + 1, stack := propVal :: rest })
    | _, _, _ => .inr none
  | "co/touchlab/kermit/PlatformLogWriterKt" =>
    match method, desc, st.stack with
    | "platformLogWriter$default",
        "(Lco/touchlab/kermit/MessageStringFormatter;ILjava/lang/Object;)Lco/touchlab/kermit/LogWriter;",
        .null :: .i32 1 :: .null :: rest =>
      let (addr, h') := st.jvmHeap.allocFast (.instance clsLogWriter [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlin/collections/CollectionsKt" =>
    match method, desc, st.stack with
    | "listOf", "(Ljava/lang/Object;)Ljava/util/List;", elem :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance "java/util/List" [("size", .i32 1), ("head", elem)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "emptyList", "()Ljava/util/List;", rest =>
      let (addr, h') := st.jvmHeap.allocFast (.instance "java/util/List" [("size", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:logging` base hooks. -/
def loggingStepInvokeVirtual (st : LoggingState) (cls method desc : String) :
    Sum (Option LoggingState) (Option LoggingVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _ => .inr none
  | "co/touchlab/kermit/BaseLogger" =>
    match method, desc, st.stack with
    | "getConfig", "()Lco/touchlab/kermit/LoggerConfig;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "config" with
      | some cfg => .inl (some { st with pc := st.pc + 1, stack := cfg :: rest })
      | none => .inr none
    | "processLog",
        "(Lco/touchlab/kermit/Severity;Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;)V",
        msg :: thr :: tag :: sev :: .heapRef addr :: rest =>
      let jh1 := st.jvmHeap.writeField addr "logged" (.bool true)
      let jh2 := jh1.writeField addr "lastSeverity" sev
      let jh3 := jh2.writeField addr "lastTag" tag
      let jh4 := jh3.writeField addr "lastThrowable" thr
      let jh5 := jh4.writeField addr "lastMessage" msg
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh5 })
    | _, _, _ => .inr none
  | "co/touchlab/kermit/Severity" =>
    match method, desc, st.stack with
    | "compareTo", "(Ljava/lang/Enum;)I", .heapRef b :: .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "ordinal",
            st.jvmHeap.readField? (.heapRef b) "ordinal" with
      | some (.i32 oa), some (.i32 ob) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (oa - ob) :: rest })
      | _, _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:logging` base hooks. -/
def loggingStepInvokeInterface (st : LoggingState) (cls method desc : String) :
    Sum (Option LoggingState) (Option LoggingVal) :=
  match cls with
  | "co/touchlab/kermit/LoggerConfig" =>
    match method, desc, st.stack with
    | "getMinSeverity", "()Lco/touchlab/kermit/Severity;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "minSeverity" with
      | some sev => .inl (some { st with pc := st.pc + 1, stack := sev :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function0" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "result" with
      | some r =>
        let jh' := st.jvmHeap.writeField addr "invoked" (.bool true)
        .inl (some { st with pc := st.pc + 1, stack := r :: rest, jvmHeap := jh' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/logging/Logger" =>
    match method, desc, st.stack with
    | "getTag", "()Ljava/lang/String;", recv :: rest =>
      match st.jvmHeap.readField? recv "tag" with
      | some tagVal => .inl (some { st with pc := st.pc + 1, stack := tagVal :: rest })
      | none => .inr none
    | m, "(Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;)V",
        msgFn :: tag :: thr :: _recv :: rest =>
      let hp' := { st.heap with lastLoggerInterfaceCall := some (m, true, thr, tag, msgFn) }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | m, "(Ljava/lang/String;Ljava/lang/Throwable;Ljava/lang/String;)V",
        tag :: thr :: msgStr :: _recv :: rest =>
      let hp' := { st.heap with lastLoggerInterfaceCall := some (m, false, msgStr, thr, tag) }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:logging` leaf operations. -/
def loggingBaseHooks : Jvm.JvmHooks LoggingExt LoggingHeap where
  isSubtypeOf := loggingIsSubtypeOf
  checkInstanceOf := loggingCheckInstanceOf
  checkCast := loggingCheckCast
  resolveStatic st cls field _desc := st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := loggingStepInvokeSpecial
  stepInvokeStatic := loggingStepInvokeStatic
  stepInvokeVirtual := loggingStepInvokeVirtual
  stepInvokeInterface := loggingStepInvokeInterface

end Logging.JvmVerification
