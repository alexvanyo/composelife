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

namespace SessionValue.JvmVerification

export Jvm (JvmInstr setLocal)

inductive SvExt where
  | uuid (u : Uuid)
  | obj (v : Nat)
  | sv (v : SessionValue Nat)
  | info (i : LocalSessionInfo)
  | st (s : State Nat)
  | fn (f : Nat → Nat)
  deriving Inhabited

abbrev JvmVal := Jvm.JvmVal SvExt
abbrev JvmState := Jvm.JvmState SvExt Unit

namespace JvmVal
export Jvm.JvmVal (i32 i64 f64 bool null unit uninit str allocRef pair ext isNull asI32? asI64? asF32? asF64?)

def asBool? : JvmVal → Option Bool
  | .bool b => some b
  | .i32 v => some (v != 0)
  | _ => none

def isActive : JvmVal → Bool
  | .ext (.info (.active ..)) => true
  | _ => false

def isInactive : JvmVal → Bool
  | .ext (.info (.inactive ..)) => true
  | _ => false

def beqExt : SvExt → SvExt → Bool
  | .uuid a, .uuid b => a == b
  | .obj a, .obj b => a == b
  | _, _ => false

def beqVal (a b : JvmVal) : Bool :=
  Jvm.JvmVal.beqVal beqExt a b

@[simp] theorem beqVal_uuid (a b : Uuid) :
    Jvm.JvmVal.beqVal beqExt (.ext (.uuid a)) (.ext (.uuid b)) = (a == b) := rfl

@[simp] theorem beqVal_obj (a b : Nat) :
    Jvm.JvmVal.beqVal beqExt (.ext (.obj a)) (.ext (.obj b)) = (a == b) := rfl

@[simp] theorem beqVal_bool (a b : Bool) :
    Jvm.JvmVal.beqVal beqExt (.bool a) (.bool b) = (a == b) := rfl

def ite (c : Bool) (t e : Option JvmVal) : Option JvmVal :=
  if c then t else e

end JvmVal

def initJvmState (slots : List (Nat × JvmVal)) : JvmState :=
  Jvm.initJvmState slots .null ()

def optSvToVal : Option (SessionValue Nat) → JvmVal
  | none => .null
  | some s => .ext (.sv s)

def valToOptSv : JvmVal → Option (SessionValue Nat)
  | .ext (.sv s) => some s
  | _ => none

def checkOptSv : JvmVal → Option (Option (SessionValue Nat))
  | .null => some none
  | .ext (.sv s) => some (some s)
  | _ => none

def svHooks : Jvm.JvmHooks SvExt Unit where
  beqExt := JvmVal.beqExt
  iteVal := JvmVal.ite
  isZero? := fun v => match v with
    | .bool b => some (!b)
    | .i32 x => some (x == 0)
    | _ => none
  iteZero? := fun v jump fall => match v with
    | .bool b => JvmVal.ite (!b) jump fall
    | .i32 x => JvmVal.ite (x == 0) jump fall
    | _ => none
  iteNonZero? := fun v jump fall => match v with
    | .bool b => JvmVal.ite b jump fall
    | .i32 x => JvmVal.ite (!(x == 0)) jump fall
    | _ => none
  ireturnVal := fun v => match v with
    | .bool b => .bool b
    | .i32 x => .bool (x != 0)
    | other => other
  stepNewClass := fun st cls =>
    match cls with
    | "com/alexvanyo/composelife/sessionvalue/SessionValue"
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive"
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active"
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState"
    | "kotlin/Pair"
    | "kotlin/NoWhenBranchMatchedException" =>
      .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
    | _ => .inr none
  checkInstanceOf :=
    let base := Jvm.defaultCheckInstanceOf fun cls ext =>
      match cls, ext with
      | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo", .info _ => true
      | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", .info (.active ..) => true
      | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", .info (.inactive ..) => true
      | "com/alexvanyo/composelife/sessionvalue/SessionValue", .sv _ => true
      | "com/alexvanyo/composelife/sessionvalue/SessionValueState", .st _ => true
      | _, _ => false
    fun cls v =>
      match v with
      | .null => false
      | .uninit => false
      | _ => base cls v
  checkCast := Jvm.defaultCheckCast fun cls ext =>
    match cls, ext with
    | "java/lang/Object", _ => some (.ext ext)
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo", .info _ => some (.ext ext)
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", .info (.active ..) => some (.ext ext)
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", .info (.inactive ..) => some (.ext ext)
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .sv _ => some (.ext ext)
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", .st _ => some (.ext ext)
    | _, _ => none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getSessionId", "()Lkotlin/uuid/Uuid;",
        .ext (.sv v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid v.sessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValueId", "()Lkotlin/uuid/Uuid;",
        .ext (.sv v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid v.valueId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValue", "()Ljava/lang/Object;",
        .ext (.sv v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.obj v.value) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", "getCurrentLocalSessionId",
        "()Lkotlin/uuid/Uuid;", .ext (.info (.active cur _ _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid cur) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", "getPreviousUpstreamSessionId",
        "()Lkotlin/uuid/Uuid;", .ext (.info (.active _ _ prev)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid prev) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", "getNextLocalSessionId",
        "()Lkotlin/uuid/Uuid;", .ext (.info (.inactive _ nxt)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid nxt) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", "getCurrentUpstreamSessionId",
        "()Lkotlin/uuid/Uuid;", .ext (.info (.inactive cur _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid cur) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getUpstreamSessionIdBeforeLocalSession",
        "()Lkotlin/uuid/Uuid;", .ext (.st s) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.uuid s.upstreamSessionIdBeforeLocalSession) :: rest
      })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getUpstreamSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv s.upstreamSessionValue) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getLocalSessionId",
        "()Lkotlin/uuid/Uuid;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid s.localSessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "getLocalSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optSvToVal s.localSessionValue :: rest })
    | _, _, _, _ => .inr none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "<init>",
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
        .ext (.obj v) :: .ext (.uuid vid) :: .ext (.uuid sid) ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValue" ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValue" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv ⟨sid, vid, v⟩) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", "<init>",
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)V",
        .ext (.uuid nxt) :: .ext (.uuid cur) ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.info (.inactive cur nxt)) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", "<init>",
        "(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)V",
        .ext (.uuid prev) :: upVal :: .ext (.uuid cur) ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" :: rest =>
      match JvmVal.asBool? upVal with
      | some b =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.info (.active cur b prev)) :: rest
        })
      | none => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValueState", "<init>",
        "(Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        lv :: .ext (.uuid lid) :: .ext (.sv uv) :: .ext (.uuid ub) ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValueState" ::
          .allocRef "com/alexvanyo/composelife/sessionvalue/SessionValueState" :: rest =>
      match checkOptSv lv with
      | some optLv =>
        let constructed : State Nat := ⟨ub, uv, lid, optLv⟩
        .inl (some { st with pc := st.pc + 1, stack := .ext (.st constructed) :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt",
        "f_SessionValue_State_sessionValue___redArg",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;)Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .ext (.st s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sv s.sessionValue) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt",
        "f_SessionValue_stepSetValue___redArg",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;Ljava/lang/Object;Lkotlin/uuid/Uuid;)Lkotlin/Pair;",
        .ext (.uuid vid) :: .ext (.obj v) :: .ext (.st s) :: rest =>
      let res := SessionValue.stepSetValue s v vid
      let out := Jvm.JvmVal.pair (.ext (.st res.1)) (.pair (.ext (.sv res.2.1)) (.ext (.sv res.2.2)))
      .inl (some { st with pc := st.pc + 1, stack := out :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt",
        "f_SessionValue_stepSetValueFromUpstream___redArg",
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueState;",
        .ext (.uuid fresh) :: .ext (.sv newUpstream) :: .ext (.st s) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.st (SessionValue.stepSetValueFromUpstream s newUpstream fresh)) :: rest
      })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueStateLeanKt",
        "f_SessionValue_LocalSessionInfo_isCurrentSessionUpdate___redArg",
        "(Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Z",
        .ext (.sv newVal) :: .ext (.info i) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .bool (LocalSessionInfo.isCurrentSessionUpdate i newVal) :: rest
      })
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.obj x) :: .ext (.fn f) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.obj (f x)) :: rest })
    | _, _, _, _ => .inr none

def stepInstr := Jvm.stepInstr svHooks
def runJvm := Jvm.runJvm svHooks

@[simp] theorem svHooks_beqExt_uuid (a b : Uuid) :
    Jvm.JvmVal.beqVal svHooks.beqExt (.ext (.uuid a)) (.ext (.uuid b)) = (a == b) := rfl

@[simp] theorem svHooks_beqExt_obj (a b : Nat) :
    Jvm.JvmVal.beqVal svHooks.beqExt (.ext (.obj a)) (.ext (.obj b)) = (a == b) := rfl

@[simp] theorem svHooks_beqExt_bool (a b : Bool) :
    Jvm.JvmVal.beqVal svHooks.beqExt (.bool a) (.bool b) = (a == b) := rfl

end SessionValue.JvmVerification
