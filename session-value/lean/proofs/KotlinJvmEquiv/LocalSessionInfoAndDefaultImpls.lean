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
import Jvm.Tactics
import KotlinJvmSemantics
import KotlinJvmBytecode

namespace SessionValue.KotlinJvmVerification

open SessionValue.KotlinJvmSemantics
open SessionValue.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Helper models & local hooks for `LocalSessionInfo` and `SessionValueHolder$DefaultImpls` -/

/-- JVM `Z` (boolean) representation as a 32-bit integer (`1` for `true`, `0` for `false`),
matching `Jvm.narrowForFieldDesc "Z"`. -/
def boolToI32 (b : Bool) : UInt32 :=
  if b then 1 else 0

/-- JDK `java.lang.Boolean.hashCode(boolean)`: `1231` for `true`, `1237` for `false`. -/
def boolHashCode (b : Bool) : UInt32 :=
  if b then 1231 else 1237

/-- Kotlin `kotlin.uuid.Uuid.hashCode()`: `Long.hashCode(mostSignificantBits xor leastSignificantBits)`. -/
def uuidHashCode (u : Uuid) : UInt32 :=
  let x := u.mostSignificantBits ^^^ u.leastSignificantBits
  (x ^^^ (x >>> 32)).toUInt32

private def hexDigit (n : UInt64) : Char :=
  match (n &&& 0xF).toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def formatHexNibbles (v : UInt64) : Nat → List Char
  | 0 => []
  | n + 1 => hexDigit (v >>> UInt64.ofNat (n * 4)) :: formatHexNibbles v n

/-- RFC 4122 / Kotlin `kotlin.uuid.Uuid.toString()` lowercase hex format (`8-4-4-4-12`). -/
def uuidToString (u : Uuid) : String :=
  String.ofList (
    formatHexNibbles (u.mostSignificantBits >>> 32) 8 ++ ['-'] ++
    formatHexNibbles (u.mostSignificantBits >>> 16) 4 ++ ['-'] ++
    formatHexNibbles u.mostSignificantBits 4 ++ ['-'] ++
    formatHexNibbles (u.leastSignificantBits >>> 48) 4 ++ ['-'] ++
    formatHexNibbles u.leastSignificantBits 12
  )

/-- Expected `LocalSessionInfo$Active.toString()` output string. -/
def activeToString (cur : Uuid) (upToDate : Bool) (prev : Uuid) : String :=
  "Active(currentLocalSessionId=" ++ uuidToString cur ++
    ", isUpstreamSessionValueUpToDate=" ++ (if upToDate then "true" else "false") ++
    ", previousUpstreamSessionId=" ++ uuidToString prev ++ ")"

/-- Expected `LocalSessionInfo$Inactive.toString()` output string. -/
def inactiveToString (cur nxt : Uuid) : String :=
  "Inactive(currentUpstreamSessionId=" ++ uuidToString cur ++
    ", nextLocalSessionId=" ++ uuidToString nxt ++ ")"

/-- Expected `LocalSessionInfo$Active.hashCode()` result. -/
def activeHashCode (cur : Uuid) (upToDate : Bool) (prev : Uuid) : UInt32 :=
  (uuidHashCode cur * 31 + boolHashCode upToDate) * 31 + uuidHashCode prev

/-- Expected `LocalSessionInfo$Inactive.hashCode()` result. -/
def inactiveHashCode (cur nxt : Uuid) : UInt32 :=
  uuidHashCode cur * 31 + uuidHashCode nxt

/-- Heap instance representation of `LocalSessionInfo$Active`. -/
def mkActiveObj (cur : Uuid) (upToDate : Bool) (prev : Uuid) : Jvm.HeapObj HolderExt :=
  .instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" [
    ("currentLocalSessionId", .ext (.uuid cur)),
    ("isUpstreamSessionValueUpToDate", .i32 (boolToI32 upToDate)),
    ("previousUpstreamSessionId", .ext (.uuid prev))
  ]

/-- Heap instance representation of `LocalSessionInfo$Inactive`. -/
def mkInactiveObj (cur nxt : Uuid) : Jvm.HeapObj HolderExt :=
  .instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" [
    ("currentUpstreamSessionId", .ext (.uuid cur)),
    ("nextLocalSessionId", .ext (.uuid nxt))
  ]

def localSessionInfoResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active.<init>:(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)V" =>
    some LocalSessionInfo_Active_init_prog
  | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active.copy:(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active;" =>
    some LocalSessionInfo_Active_copy_prog
  | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive.<init>:(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)V" =>
    some LocalSessionInfo_Inactive_init_prog
  | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive.copy:(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive;" =>
    some LocalSessionInfo_Inactive_copy_prog
  | _ => none

/-- Formats `HolderExt.uuid` for `invokedynamic makeConcatWithConstants`. -/
def formatUuidExt : HVal → Option String
  | .ext (.uuid u) => some (uuidToString u)
  | _ => none

/-- Base hooks extending `holderBaseHooks` with `Uuid.hashCode`, `Boolean.hashCode`,
`Uuid` string formatting for `makeConcatWithConstants`, and `SessionValueHolder.setValue$default`. -/
def localSessionInfoBaseHooks : Jvm.JvmHooks HolderExt HolderHeap :=
  { holderBaseHooks with
    formatConcatArgExt := fun _ _ => formatUuidExt
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/uuid/Uuid", "hashCode", "()I", .ext (.uuid u) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (uuidHashCode u) :: rest })
      | _, _, _, _ => holderBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "java/lang/Boolean", "hashCode", "(Z)I", v :: rest =>
        match v.asI32? with
        | some x =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if x != 0 then 1231 else 1237) :: rest })
        | none => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", "setValue$default",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Ljava/lang/Object;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V",
          superObj :: maskVal :: vidVal :: .ext (.obj v) :: .ext (.holderRef hid) :: rest =>
        if !superObj.isNull then
          -- Models `throw UnsupportedOperationException("Super calls with default arguments not supported ...")`
          .inr none
        else
          match maskVal.asI32? with
          | some mask =>
            if (mask &&& 2) != 0 then
              let vid := st.heap.nextRandomUuid
              .inl (some {
                st with
                pc := st.pc + 1
                stack := rest
                heap := {
                  st.heap with
                  nextRandomUuid := advanceUuid vid
                  lastHolderSetValue := some (hid, v, vid)
                }
              })
            else
              match vidVal with
              | .ext (.uuid vid) =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := { st.heap with lastHolderSetValue := some (hid, v, vid) }
                })
              | _ => .inr none
          | none => .inr none
      | _, _, _, _ => holderBaseHooks.stepInvokeStatic st cls method desc }

/-- Depth-bounded recursive hooks dispatching `LocalSessionInfo$Active`/`Inactive` `copy` and `<init>`
to their lifted JVM bytecode programs. -/
def mkLocalSessionInfoHooks (depth subFuel : Nat) : Jvm.JvmHooks HolderExt HolderHeap :=
  match depth with
  | 0 => localSessionInfoBaseHooks
  | d + 1 =>
    { localSessionInfoBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        let call? : Option (String × List (Nat × HVal) × List HVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", "<init>",
              "(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)V",
              prev :: upToDate :: cur :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, cur), (2, upToDate), (3, prev)], rest, false)
          | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", "<init>",
              "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)V",
              nxt :: cur :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, cur), (2, nxt)], rest, false)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runResolvedSub (mkLocalSessionInfoHooks d subFuel) subFuel localSessionInfoResolveProg key args st rest pushRet
        | none => localSessionInfoBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        let call? : Option (String × List (Nat × HVal) × List HVal × Bool) :=
          match cls, method, desc, st.stack with
          | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active", "copy",
              "(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active;",
              prev :: upToDate :: cur :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, cur), (2, upToDate), (3, prev)], rest, true)
          | "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive", "copy",
              "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive;",
              nxt :: cur :: recv :: rest =>
            some (cls ++ "." ++ method ++ ":" ++ desc,
              [(0, recv), (1, cur), (2, nxt)], rest, true)
          | _, _, _, _ => none
        match call? with
        | some (key, args, rest, pushRet) =>
          runResolvedSub (mkLocalSessionInfoHooks d subFuel) subFuel localSessionInfoResolveProg key args st rest pushRet
        | none => localSessionInfoBaseHooks.stepInvokeVirtual st cls method desc }

def localSessionInfoHooks : Jvm.JvmHooks HolderExt HolderHeap :=
  mkLocalSessionInfoHooks 1 40

def localSessionInfoHooks2 : Jvm.JvmHooks HolderExt HolderHeap :=
  mkLocalSessionInfoHooks 2 40

private theorem runJvm_step_areEqual_uuid (fuel : Nat) (prog : List JvmInstr) (st : HState)
    (a b : Uuid) (rest : List HVal)
    (hinstr : prog[st.pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"))
    (hstack : st.stack = .ext (.uuid b) :: .ext (.uuid a) :: rest) :
    Jvm.runJvm localSessionInfoBaseHooks (fuel + 1) prog st =
    Jvm.runJvm localSessionInfoBaseHooks fuel prog
      { st with pc := st.pc + 1, stack := .bool (decide (a = b)) :: rest } := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  simp only at hinstr hstack
  subst hstack
  have h1 : (Jvm.JvmVal.ext (.uuid a)).equalsModeled jh (fun e => localSessionInfoBaseHooks.beqExt e e) = true := by
    change decide (a = a) = true
    exact decide_eq_true rfl
  have h2 : (Jvm.JvmVal.ext (.uuid b)).equalsModeled jh (fun e => localSessionInfoBaseHooks.beqExt e e) = true := by
    change decide (b = b) = true
    exact decide_eq_true rfl
  have hStep := Jvm.stepInstr_areEqual localSessionInfoBaseHooks (pc := pc)
    (a := .ext (.uuid a)) (b := .ext (.uuid b)) (stkRest := rest) (locs := locs) (jh := jh) (hp := hp) h1 h2
  rw [Jvm.runJvm, hinstr]
  dsimp only
  rw [hStep]
  rfl

private theorem runJvmRes_step_ifeq (hooks : Jvm.JvmHooks HolderExt HolderHeap)
    (fuel : Nat) (prog : List JvmInstr) (pc target : Nat) (x : UInt32) (rest : List HVal)
    (locs : Nat → HVal) (jh : Jvm.JvmHeap HolderExt) (hp : HolderHeap)
    (hinstr : prog[pc]? = some (.ifeq target))
    (hisZero : hooks.isZero? (.i32 x) = some (x == 0)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 x :: rest, locs, jh, hp⟩ =
    if (x == 0) then
      Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, hp⟩
    else
      Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hinstr]
  dsimp only
  rw [hisZero]
  cases hx : (x == 0) <;> rfl

private theorem runJvm_step_ifne_taken (fuel : Nat) (prog : List JvmInstr)
    (pc target : Nat) (v : HVal) (x : UInt32) (rest : List HVal)
    (locs : Nat → HVal) (jh : Jvm.JvmHeap HolderExt) (hp : HolderHeap)
    (hinstr : prog[pc]? = some (.ifne target))
    (has : v.asI32? = some x)
    (hnonzero : (!(x == 0)) = true) :
    Jvm.runJvm localSessionInfoBaseHooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvm localSessionInfoBaseHooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvm, hinstr]
  dsimp only [localSessionInfoBaseHooks, holderBaseHooks]
  rw [has]
  dsimp only
  rw [Jvm.defaultIteVal_eq_if, hnonzero]
  rfl

private theorem runJvm_step_ifne_notTaken (fuel : Nat) (prog : List JvmInstr)
    (pc target : Nat) (v : HVal) (x : UInt32) (rest : List HVal)
    (locs : Nat → HVal) (jh : Jvm.JvmHeap HolderExt) (hp : HolderHeap)
    (hinstr : prog[pc]? = some (.ifne target))
    (has : v.asI32? = some x)
    (hzero : (x == 0) = true) :
    Jvm.runJvm localSessionInfoBaseHooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvm localSessionInfoBaseHooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvm, hinstr]
  dsimp only [localSessionInfoBaseHooks, holderBaseHooks]
  rw [has]
  dsimp only
  rw [Jvm.defaultIteVal_eq_if, hzero]
  rfl

/-! ### `LocalSessionInfo$Active` (13 methods) -/

theorem localSessionInfo_Active_init_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" []] }
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 25 LocalSessionInfo_Active_init_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .ext (.uuid cur)), (2, .bool upToDate), (3, .ext (.uuid prev))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "currentLocalSessionId" = some (.ext (.uuid cur)) ∧
      getField? endSt.jvmHeap 0 "isUpstreamSessionValueUpToDate" = some (.i32 (boolToI32 upToDate)) ∧
      getField? endSt.jvmHeap 0 "previousUpstreamSessionId" = some (.ext (.uuid prev)) := by
  cases upToDate <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem localSessionInfo_Active_init_null_cur_traps
    (upToDate : Bool) (prev : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" []] }
    Jvm.runJvmRes localSessionInfoBaseHooks 25 LocalSessionInfo_Active_init_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .null), (2, .bool upToDate), (3, .ext (.uuid prev))] hp jh) =
      none := by
  rfl

theorem localSessionInfo_Active_init_null_prev_traps
    (cur : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" []] }
    Jvm.runJvmRes localSessionInfoBaseHooks 25 LocalSessionInfo_Active_init_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext (.uuid cur)), (2, .bool upToDate), (3, .null)] hp jh) =
      none := by
  rfl

theorem localSessionInfo_Active_getCurrentLocalSessionId_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Active_getCurrentLocalSessionId_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid cur)) := by
  rfl

theorem localSessionInfo_Active_isUpstreamSessionValueUpToDate_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Active_isUpstreamSessionValueUpToDate_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (boolToI32 upToDate)) := by
  rfl

theorem localSessionInfo_Active_getPreviousUpstreamSessionId_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Active_getPreviousUpstreamSessionId_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid prev)) := by
  rfl

theorem localSessionInfo_Active_component1_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Active_component1_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid cur)) := by
  rfl

theorem localSessionInfo_Active_component2_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Active_component2_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (boolToI32 upToDate)) := by
  rfl

theorem localSessionInfo_Active_component3_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Active_component3_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid prev)) := by
  rfl

theorem localSessionInfo_Active_copy_equiv
    (selfCur selfPrev newCur newPrev : Uuid) (selfUp newUp : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj selfCur selfUp selfPrev] }
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoHooks 40 LocalSessionInfo_Active_copy_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .ext (.uuid newCur)), (2, .i32 (boolToI32 newUp)), (3, .ext (.uuid newPrev))] hp jh) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "currentLocalSessionId" = some (.ext (.uuid newCur)) ∧
      getField? endSt.jvmHeap 1 "isUpstreamSessionValueUpToDate" = some (.i32 (boolToI32 newUp)) ∧
      getField? endSt.jvmHeap 1 "previousUpstreamSessionId" = some (.ext (.uuid newPrev)) := by
  cases newUp <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem localSessionInfo_Active_copy_default_equiv
    (selfCur selfPrev newCur newPrev : Uuid) (selfUp newUp : Bool) (mask : UInt32) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj selfCur selfUp selfPrev] }
    let resCur := if (mask &&& 1) == 0 then newCur else selfCur
    let resUp := if (mask &&& 2) == 0 then newUp else selfUp
    let resPrev := if (mask &&& 4) == 0 then newPrev else selfPrev
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoHooks2 40 LocalSessionInfo_Active_copy_default_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .ext (.uuid newCur)), (2, .i32 (boolToI32 newUp)),
           (3, .ext (.uuid newPrev)), (4, .i32 mask), (5, .null)] hp jh) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "currentLocalSessionId" = some (.ext (.uuid resCur)) ∧
      getField? endSt.jvmHeap 1 "isUpstreamSessionValueUpToDate" = some (.i32 (boolToI32 resUp)) ∧
      getField? endSt.jvmHeap 1 "previousUpstreamSessionId" = some (.ext (.uuid resPrev)) := by
  intro jh resCur resUp resPrev
  let st0 : HState := initHolderJvmState
    [(0, .heapRef 0), (1, .ext (.uuid newCur)), (2, .i32 (boolToI32 newUp)),
     (3, .ext (.uuid newPrev)), (4, .i32 mask), (5, .null)] hp jh
  have hTail : ∀ (fuel : Nat) (locs : Nat → HVal),
      locs 0 = .heapRef 0 →
      locs 1 = .ext (.uuid resCur) →
      locs 2 = .i32 (boolToI32 resUp) →
      locs 3 = .ext (.uuid resPrev) →
      ∃ endSt,
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 10) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 21, locals := locs } = some (.heapRef 1, endSt) ∧
        getField? endSt.jvmHeap 1 "currentLocalSessionId" = some (.ext (.uuid resCur)) ∧
        getField? endSt.jvmHeap 1 "isUpstreamSessionValueUpToDate" = some (.i32 (boolToI32 resUp)) ∧
        getField? endSt.jvmHeap 1 "previousUpstreamSessionId" = some (.ext (.uuid resPrev)) := by
    intro fuel locs h0 h1 h2 h3
    let st25 : HState :=
      { st0 with pc := 25, locals := locs, stack := [.ext (.uuid resPrev), .i32 (boolToI32 resUp), .ext (.uuid resCur), .heapRef 0] }
    have hstep :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 10) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 21, locals := locs } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 6) LocalSessionInfo_Active_copy_default_prog st25 := by
      have h21_25 :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 10) LocalSessionInfo_Active_copy_default_prog
            { st0 with pc := 21, locals := locs } =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 6) LocalSessionInfo_Active_copy_default_prog
            { st0 with pc := 25, locals := locs, stack := [locs 3, locs 2, locs 1, locs 0] } := rfl
      rw [h21_25, h0, h1, h2, h3]
    obtain ⟨subEnd, hSubRun, hF1, hF2, hF3⟩ :=
      localSessionInfo_Active_copy_equiv selfCur selfPrev resCur resPrev selfUp resUp hp
    have hcall :
        Jvm.stepInstr localSessionInfoHooks2
          (.invokevirtual "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" "copy"
            "(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active;")
          st25 =
        .inl (some { st25 with pc := 26, stack := [.heapRef 1], heap := subEnd.heap, jvmHeap := subEnd.jvmHeap }) := by
      change runResolvedSub localSessionInfoHooks 40 localSessionInfoResolveProg
        "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active.copy:(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active;"
        [(0, .heapRef 0), (1, .ext (.uuid resCur)), (2, .i32 (boolToI32 resUp)), (3, .ext (.uuid resPrev))]
        st25 [] true = _
      exact runResolvedSub_some rfl hSubRun
    have h25_26 :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 6) LocalSessionInfo_Active_copy_default_prog st25 =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 5) LocalSessionInfo_Active_copy_default_prog
          { st25 with pc := 26, stack := [.heapRef 1], heap := subEnd.heap, jvmHeap := subEnd.jvmHeap } := by
      rw [Jvm.runJvmRes_nonbranch localSessionInfoHooks2 (fuel + 5) LocalSessionInfo_Active_copy_default_prog st25 _ rfl rfl,
        hcall]
    rw [hstep, h25_26]
    exact ⟨{ st25 with pc := 26, stack := [.heapRef 1], heap := subEnd.heap, jvmHeap := subEnd.jvmHeap },
      rfl, hF1, hF2, hF3⟩
  have hStage3 : ∀ (fuel : Nat) (locs : Nat → HVal),
      locs 0 = .heapRef 0 →
      locs 1 = .ext (.uuid resCur) →
      locs 2 = .i32 (boolToI32 resUp) →
      locs 3 = .ext (.uuid newPrev) →
      locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 18) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 14, locals := locs } = some (.heapRef 1, endSt) ∧
        getField? endSt.jvmHeap 1 "currentLocalSessionId" = some (.ext (.uuid resCur)) ∧
        getField? endSt.jvmHeap 1 "isUpstreamSessionValueUpToDate" = some (.i32 (boolToI32 resUp)) ∧
        getField? endSt.jvmHeap 1 "previousUpstreamSessionId" = some (.ext (.uuid resPrev)) := by
    intro fuel locs h0 h1 h2 h3 h4
    have hpre :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 18) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 14, locals := locs } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 17) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 15, locals := locs, stack := [locs 4] } := rfl
    rw [hpre, h4]
    have hpre2 :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 17) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 15, locals := locs, stack := [.i32 mask] } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 15) LocalSessionInfo_Active_copy_default_prog
          ⟨17, [.i32 (mask &&& 4)], locs, st0.jvmHeap, st0.heap⟩ := rfl
    rw [hpre2, runJvmRes_step_ifeq localSessionInfoHooks2 (fuel + 14) _ 17 21 (mask &&& 4) [] locs st0.jvmHeap st0.heap rfl rfl]
    cases hbit4 : (mask &&& 4 == 0) with
    | true =>
      simp only [↓reduceIte]
      have hresPrev : resPrev = newPrev := by simp [resPrev, hbit4]
      exact hTail (fuel + 4) locs h0 h1 h2 (by rw [h3, hresPrev])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hld :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 14) LocalSessionInfo_Active_copy_default_prog
            ⟨18, [], locs, st0.jvmHeap, st0.heap⟩ =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 13) LocalSessionInfo_Active_copy_default_prog
            ⟨19, [locs 0], locs, st0.jvmHeap, st0.heap⟩ := rfl
      rw [hld, h0]
      have hget :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 13) LocalSessionInfo_Active_copy_default_prog
            ⟨19, [.heapRef 0], locs, st0.jvmHeap, st0.heap⟩ =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 11) LocalSessionInfo_Active_copy_default_prog
            { st0 with pc := 21, locals := setLocal locs 3 (.ext (.uuid selfPrev)) } := rfl
      rw [hget]
      have hresPrev : resPrev = selfPrev := by simp [resPrev, hbit4]
      exact hTail (fuel + 1) (setLocal locs 3 (.ext (.uuid selfPrev)))
        (by simp [setLocal, h0]) (by simp [setLocal, h1]) (by simp [setLocal, h2])
        (by simp [setLocal, hresPrev])
  have hStage2 : ∀ (fuel : Nat) (locs : Nat → HVal),
      locs 0 = .heapRef 0 →
      locs 1 = .ext (.uuid resCur) →
      locs 2 = .i32 (boolToI32 newUp) →
      locs 3 = .ext (.uuid newPrev) →
      locs 4 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 26) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 7, locals := locs } = some (.heapRef 1, endSt) ∧
        getField? endSt.jvmHeap 1 "currentLocalSessionId" = some (.ext (.uuid resCur)) ∧
        getField? endSt.jvmHeap 1 "isUpstreamSessionValueUpToDate" = some (.i32 (boolToI32 resUp)) ∧
        getField? endSt.jvmHeap 1 "previousUpstreamSessionId" = some (.ext (.uuid resPrev)) := by
    intro fuel locs h0 h1 h2 h3 h4
    have hpre :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 26) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 7, locals := locs } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 25) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 8, locals := locs, stack := [locs 4] } := rfl
    rw [hpre, h4]
    have hpre2 :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 25) LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 8, locals := locs, stack := [.i32 mask] } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 23) LocalSessionInfo_Active_copy_default_prog
          ⟨10, [.i32 (mask &&& 2)], locs, st0.jvmHeap, st0.heap⟩ := rfl
    rw [hpre2, runJvmRes_step_ifeq localSessionInfoHooks2 (fuel + 22) _ 10 14 (mask &&& 2) [] locs st0.jvmHeap st0.heap rfl rfl]
    cases hbit2 : (mask &&& 2 == 0) with
    | true =>
      simp only [↓reduceIte]
      have hresUp : resUp = newUp := by simp [resUp, hbit2]
      exact hStage3 (fuel + 4) locs h0 h1 (by rw [h2, hresUp]) h3 h4
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hld :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 22) LocalSessionInfo_Active_copy_default_prog
            ⟨11, [], locs, st0.jvmHeap, st0.heap⟩ =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 21) LocalSessionInfo_Active_copy_default_prog
            ⟨12, [locs 0], locs, st0.jvmHeap, st0.heap⟩ := rfl
      rw [hld, h0]
      have hget :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 21) LocalSessionInfo_Active_copy_default_prog
            ⟨12, [.heapRef 0], locs, st0.jvmHeap, st0.heap⟩ =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 19) LocalSessionInfo_Active_copy_default_prog
            { st0 with pc := 14, locals := setLocal locs 2 (.i32 (boolToI32 selfUp)) } := rfl
      rw [hget]
      have hresUp : resUp = selfUp := by simp [resUp, hbit2]
      exact hStage3 (fuel + 1) (setLocal locs 2 (.i32 (boolToI32 selfUp)))
        (by simp [setLocal, h0]) (by simp [setLocal, h1])
        (by simp [setLocal, hresUp]) (by simp [setLocal, h3]) (by simp [setLocal, h4])
  have hStage1 :
      Jvm.runJvmRes localSessionInfoHooks2 40 LocalSessionInfo_Active_copy_default_prog st0 =
      Jvm.runJvmRes localSessionInfoHooks2 37 LocalSessionInfo_Active_copy_default_prog
        ⟨3, [.i32 (mask &&& 1)], st0.locals, st0.jvmHeap, st0.heap⟩ := rfl
  rw [hStage1, runJvmRes_step_ifeq localSessionInfoHooks2 36 _ 3 7 (mask &&& 1) [] st0.locals st0.jvmHeap st0.heap rfl rfl]
  cases hbit1 : (mask &&& 1 == 0) with
  | true =>
    simp only [↓reduceIte]
    have hresCur : resCur = newCur := by simp [resCur, hbit1]
    exact hStage2 10 st0.locals rfl (by rw [hresCur]; rfl) rfl rfl rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hget :
        Jvm.runJvmRes localSessionInfoHooks2 36 LocalSessionInfo_Active_copy_default_prog
          ⟨4, [], st0.locals, st0.jvmHeap, st0.heap⟩ =
        Jvm.runJvmRes localSessionInfoHooks2 33 LocalSessionInfo_Active_copy_default_prog
          { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.uuid selfCur)) } := rfl
    rw [hget]
    have hresCur : resCur = selfCur := by simp [resCur, hbit1]
    exact hStage2 7 (setLocal st0.locals 1 (.ext (.uuid selfCur)))
      rfl (by simp [setLocal, hresCur]) rfl rfl rfl

theorem localSessionInfo_Active_copy_default_allDefaults_equiv
    (selfCur selfPrev : Uuid) (selfUp : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj selfCur selfUp selfPrev] }
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoHooks2 40 LocalSessionInfo_Active_copy_default_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .null), (2, .i32 0), (3, .null), (4, .i32 7), (5, .null)] hp jh) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "currentLocalSessionId" = some (.ext (.uuid selfCur)) ∧
      getField? endSt.jvmHeap 1 "isUpstreamSessionValueUpToDate" = some (.i32 (boolToI32 selfUp)) ∧
      getField? endSt.jvmHeap 1 "previousUpstreamSessionId" = some (.ext (.uuid selfPrev)) := by
  cases selfUp <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem active_toString_concat (cur prev : Uuid) (upToDate : Bool) :
    Jvm.evalMakeConcatWithConstants
      "Active(currentLocalSessionId=\x01, isUpstreamSessionValueUpToDate=\x01, previousUpstreamSessionId=\x01)"
      "(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)Ljava/lang/String;"
      ([.ext (.uuid prev), .i32 (boolToI32 upToDate), .ext (.uuid cur)] : List HVal)
      formatUuidExt =
      some (activeToString cur upToDate prev, []) := by
  cases upToDate <;>
    simp only [Jvm.evalMakeConcatWithConstants, Jvm.parseMethodParamTags,
      boolToI32, activeToString, String.append_assoc] <;>
    rfl

theorem localSessionInfo_Active_toString_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Active_toString_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.str (activeToString cur upToDate prev)) := by
  intro jh
  let st0 := initHolderJvmState [(0, .heapRef 0)] hp jh
  let st6 : HState := { st0 with pc := 6, stack := [.ext (.uuid prev), .i32 (boolToI32 upToDate), .ext (.uuid cur)] }
  have h0to6 :
      Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Active_toString_prog st0 =
      Jvm.runJvm localSessionInfoBaseHooks 9 LocalSessionInfo_Active_toString_prog st6 := rfl
  have hstep6 :
      Jvm.stepInstr localSessionInfoBaseHooks
        (.invokedynamic "makeConcatWithConstants"
          "Active(currentLocalSessionId=\x01, isUpstreamSessionValueUpToDate=\x01, previousUpstreamSessionId=\x01)"
          "(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)Ljava/lang/String;")
        st6 =
      .inl (some { st0 with pc := 7, stack := [.str (activeToString cur upToDate prev)] }) := by
    dsimp only [Jvm.stepInstr, localSessionInfoBaseHooks, st6]
    rw [active_toString_concat]
    rfl
  have h6to7 :
      Jvm.runJvm localSessionInfoBaseHooks 9 LocalSessionInfo_Active_toString_prog st6 =
      Jvm.runJvm localSessionInfoBaseHooks 8 LocalSessionInfo_Active_toString_prog
        { st0 with pc := 7, stack := [.str (activeToString cur upToDate prev)] } := by
    rw [Jvm.runJvm]
    change (match Jvm.stepInstr localSessionInfoBaseHooks
        (.invokedynamic "makeConcatWithConstants"
          "Active(currentLocalSessionId=\x01, isUpstreamSessionValueUpToDate=\x01, previousUpstreamSessionId=\x01)"
          "(Lkotlin/uuid/Uuid;ZLkotlin/uuid/Uuid;)Ljava/lang/String;")
        st6 with
      | .inl (some st') => Jvm.runJvm localSessionInfoBaseHooks 8 LocalSessionInfo_Active_toString_prog st'
      | .inl none => none
      | .inr res => res) = _
    rw [hstep6]
  rw [h0to6, h6to7]
  rfl

theorem localSessionInfo_Active_hashCode_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 30 LocalSessionInfo_Active_hashCode_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (activeHashCode cur upToDate prev)) := by
  cases upToDate <;> rfl

theorem localSessionInfo_Active_equals_sameRef_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Active_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) =
      some (.i32 1) := by
  rfl

theorem localSessionInfo_Active_equals_null_equiv
    (cur prev : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkActiveObj cur upToDate prev] }
    Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Active_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
      some (.i32 0) := by
  rfl

theorem localSessionInfo_Active_equals_inactive_equiv
    (cur prev inCur inNxt : Uuid) (upToDate : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[mkActiveObj cur upToDate prev, mkInactiveObj inCur inNxt] }
    Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Active_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      some (.i32 0) := by
  rfl

theorem localSessionInfo_Active_equals_active_equiv
    (cur1 prev1 cur2 prev2 : Uuid) (up1 up2 : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[mkActiveObj cur1 up1 prev1, mkActiveObj cur2 up2 prev2] }
    Jvm.runJvm localSessionInfoBaseHooks 50 LocalSessionInfo_Active_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      some (.i32 (boolToI32 (decide (LocalSessionInfo.active cur1 up1 prev1 =
        LocalSessionInfo.active cur2 up2 prev2)))) := by
  intro jh
  let st0 := initHolderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  let loc2 := setLocal st0.locals 2 (.heapRef 1)
  have h0to7 :
      Jvm.runJvm localSessionInfoBaseHooks 50 LocalSessionInfo_Active_equals_prog st0 =
      Jvm.runJvm localSessionInfoBaseHooks 45 LocalSessionInfo_Active_equals_prog
        ⟨7, [.i32 1], st0.locals, st0.jvmHeap, st0.heap⟩ := rfl
  have h10to17 :
      Jvm.runJvm localSessionInfoBaseHooks 44 LocalSessionInfo_Active_equals_prog
        ⟨10, [], st0.locals, st0.jvmHeap, st0.heap⟩ =
      Jvm.runJvm localSessionInfoBaseHooks 37 LocalSessionInfo_Active_equals_prog
        { st0 with pc := 17, locals := loc2, stack := [.ext (.uuid cur2), .ext (.uuid cur1)] } := rfl
  rw [h0to7, runJvm_step_ifne_taken 44 _ 7 10 (.i32 1) 1 [] st0.locals st0.jvmHeap st0.heap rfl rfl rfl,
    h10to17, runJvm_step_areEqual_uuid 36 _ _ cur1 cur2 [] rfl rfl]
  by_cases hcur : cur1 = cur2
  · subst hcur
    have h18 :
        Jvm.runJvm localSessionInfoBaseHooks 36 LocalSessionInfo_Active_equals_prog
          { st0 with pc := 18, locals := loc2, stack := [.bool (decide (cur1 = cur1))] } =
        Jvm.runJvm localSessionInfoBaseHooks 35 LocalSessionInfo_Active_equals_prog
          ⟨21, [], loc2, st0.jvmHeap, st0.heap⟩ := by
      rw [decide_eq_true rfl]
      exact runJvm_step_ifne_taken 35 _ 18 21 (.bool true) 1 [] loc2 st0.jvmHeap st0.heap rfl rfl rfl
    have h21to25 :
        Jvm.runJvm localSessionInfoBaseHooks 35 LocalSessionInfo_Active_equals_prog
          ⟨21, [], loc2, st0.jvmHeap, st0.heap⟩ =
        Jvm.runJvm localSessionInfoBaseHooks 31 LocalSessionInfo_Active_equals_prog
          { st0 with pc := 25, locals := loc2, stack := [.i32 (boolToI32 up2), .i32 (boolToI32 up1)] } := rfl
    rw [h18, h21to25]
    cases up1 <;> cases up2
    · have h25to32 :
          Jvm.runJvm localSessionInfoBaseHooks 31 LocalSessionInfo_Active_equals_prog
            { st0 with pc := 25, locals := loc2, stack := [.i32 (boolToI32 false), .i32 (boolToI32 false)] } =
          Jvm.runJvm localSessionInfoBaseHooks 26 LocalSessionInfo_Active_equals_prog
            { st0 with pc := 32, locals := loc2, stack := [.ext (.uuid prev2), .ext (.uuid prev1)] } := rfl
      rw [h25to32, runJvm_step_areEqual_uuid 25 _ _ prev1 prev2 [] rfl rfl]
      by_cases hprev : prev1 = prev2
      · subst hprev; simp [boolToI32]; rfl
      · simp [hprev, boolToI32]; rfl
    · simp [boolToI32]; rfl
    · simp [boolToI32]; rfl
    · have h25to32 :
          Jvm.runJvm localSessionInfoBaseHooks 31 LocalSessionInfo_Active_equals_prog
            { st0 with pc := 25, locals := loc2, stack := [.i32 (boolToI32 true), .i32 (boolToI32 true)] } =
          Jvm.runJvm localSessionInfoBaseHooks 26 LocalSessionInfo_Active_equals_prog
            { st0 with pc := 32, locals := loc2, stack := [.ext (.uuid prev2), .ext (.uuid prev1)] } := rfl
      rw [h25to32, runJvm_step_areEqual_uuid 25 _ _ prev1 prev2 [] rfl rfl]
      by_cases hprev : prev1 = prev2
      · subst hprev; simp [boolToI32]; rfl
      · simp [hprev, boolToI32]; rfl
  · simp [hcur, boolToI32]
    rw [runJvm_step_ifne_notTaken 35 _ 18 21 (.bool false) 0 [] loc2 st0.jvmHeap st0.heap rfl rfl rfl]
    rfl

theorem localSessionInfo_Active_clinit_equiv (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 10 LocalSessionInfo_Active_clinit_prog
        (initHolderJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Active" "$stable" =
        some (.i32 8) := by
  exact ⟨_, rfl, rfl⟩

/-! ### `LocalSessionInfo$Inactive` (11 methods) -/

theorem localSessionInfo_Inactive_init_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" []] }
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 20 LocalSessionInfo_Inactive_init_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.uuid cur)), (2, .ext (.uuid nxt))] hp jh) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "currentUpstreamSessionId" = some (.ext (.uuid cur)) ∧
      getField? endSt.jvmHeap 0 "nextLocalSessionId" = some (.ext (.uuid nxt)) := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem localSessionInfo_Inactive_init_null_cur_traps (nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" []] }
    Jvm.runJvmRes localSessionInfoBaseHooks 20 LocalSessionInfo_Inactive_init_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .null), (2, .ext (.uuid nxt))] hp jh) = none := by
  rfl

theorem localSessionInfo_Inactive_init_null_nxt_traps (cur : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[.instance "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" []] }
    Jvm.runJvmRes localSessionInfoBaseHooks 20 LocalSessionInfo_Inactive_init_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext (.uuid cur)), (2, .null)] hp jh) = none := by
  rfl

theorem localSessionInfo_Inactive_getCurrentUpstreamSessionId_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Inactive_getCurrentUpstreamSessionId_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid cur)) := by
  rfl

theorem localSessionInfo_Inactive_getNextLocalSessionId_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Inactive_getNextLocalSessionId_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid nxt)) := by
  rfl

theorem localSessionInfo_Inactive_component1_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Inactive_component1_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid cur)) := by
  rfl

theorem localSessionInfo_Inactive_component2_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 10 LocalSessionInfo_Inactive_component2_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.uuid nxt)) := by
  rfl

theorem localSessionInfo_Inactive_copy_equiv
    (selfCur selfNxt newCur newNxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj selfCur selfNxt] }
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoHooks 40 LocalSessionInfo_Inactive_copy_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext (.uuid newCur)), (2, .ext (.uuid newNxt))] hp jh) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "currentUpstreamSessionId" = some (.ext (.uuid newCur)) ∧
      getField? endSt.jvmHeap 1 "nextLocalSessionId" = some (.ext (.uuid newNxt)) := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem localSessionInfo_Inactive_copy_default_equiv
    (selfCur selfNxt newCur newNxt : Uuid) (mask : UInt32) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj selfCur selfNxt] }
    let resCur := if (mask &&& 1) == 0 then newCur else selfCur
    let resNxt := if (mask &&& 2) == 0 then newNxt else selfNxt
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoHooks2 35 LocalSessionInfo_Inactive_copy_default_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .ext (.uuid newCur)), (2, .ext (.uuid newNxt)),
           (3, .i32 mask), (4, .null)] hp jh) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "currentUpstreamSessionId" = some (.ext (.uuid resCur)) ∧
      getField? endSt.jvmHeap 1 "nextLocalSessionId" = some (.ext (.uuid resNxt)) := by
  intro jh resCur resNxt
  let st0 : HState := initHolderJvmState
    [(0, .heapRef 0), (1, .ext (.uuid newCur)), (2, .ext (.uuid newNxt)),
     (3, .i32 mask), (4, .null)] hp jh
  have hTail : ∀ (fuel : Nat) (locs : Nat → HVal),
      locs 0 = .heapRef 0 →
      locs 1 = .ext (.uuid resCur) →
      locs 2 = .ext (.uuid resNxt) →
      ∃ endSt,
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 10) LocalSessionInfo_Inactive_copy_default_prog
          { st0 with pc := 14, locals := locs } = some (.heapRef 1, endSt) ∧
        getField? endSt.jvmHeap 1 "currentUpstreamSessionId" = some (.ext (.uuid resCur)) ∧
        getField? endSt.jvmHeap 1 "nextLocalSessionId" = some (.ext (.uuid resNxt)) := by
    intro fuel locs h0 h1 h2
    let st17 : HState :=
      { st0 with pc := 17, locals := locs, stack := [.ext (.uuid resNxt), .ext (.uuid resCur), .heapRef 0] }
    have hstep :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 10) LocalSessionInfo_Inactive_copy_default_prog
          { st0 with pc := 14, locals := locs } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 7) LocalSessionInfo_Inactive_copy_default_prog st17 := by
      have h14_17 :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 10) LocalSessionInfo_Inactive_copy_default_prog
            { st0 with pc := 14, locals := locs } =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 7) LocalSessionInfo_Inactive_copy_default_prog
            { st0 with pc := 17, locals := locs, stack := [locs 2, locs 1, locs 0] } := rfl
      rw [h14_17, h0, h1, h2]
    obtain ⟨subEnd, hSubRun, hF1, hF2⟩ :=
      localSessionInfo_Inactive_copy_equiv selfCur selfNxt resCur resNxt hp
    have hcall :
        Jvm.stepInstr localSessionInfoHooks2
          (.invokevirtual "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" "copy"
            "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive;")
          st17 =
        .inl (some { st17 with pc := 18, stack := [.heapRef 1], heap := subEnd.heap, jvmHeap := subEnd.jvmHeap }) := by
      change runResolvedSub localSessionInfoHooks 40 localSessionInfoResolveProg
        "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive.copy:(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive;"
        [(0, .heapRef 0), (1, .ext (.uuid resCur)), (2, .ext (.uuid resNxt))]
        st17 [] true = _
      exact runResolvedSub_some rfl hSubRun
    have h17_18 :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 7) LocalSessionInfo_Inactive_copy_default_prog st17 =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 6) LocalSessionInfo_Inactive_copy_default_prog
          { st17 with pc := 18, stack := [.heapRef 1], heap := subEnd.heap, jvmHeap := subEnd.jvmHeap } := by
      rw [Jvm.runJvmRes_nonbranch localSessionInfoHooks2 (fuel + 6) LocalSessionInfo_Inactive_copy_default_prog st17 _ rfl rfl,
        hcall]
    rw [hstep, h17_18]
    exact ⟨{ st17 with pc := 18, stack := [.heapRef 1], heap := subEnd.heap, jvmHeap := subEnd.jvmHeap },
      rfl, hF1, hF2⟩
  have hStage2 : ∀ (fuel : Nat) (locs : Nat → HVal),
      locs 0 = .heapRef 0 →
      locs 1 = .ext (.uuid resCur) →
      locs 2 = .ext (.uuid newNxt) →
      locs 3 = .i32 mask →
      ∃ endSt,
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 18) LocalSessionInfo_Inactive_copy_default_prog
          { st0 with pc := 7, locals := locs } = some (.heapRef 1, endSt) ∧
        getField? endSt.jvmHeap 1 "currentUpstreamSessionId" = some (.ext (.uuid resCur)) ∧
        getField? endSt.jvmHeap 1 "nextLocalSessionId" = some (.ext (.uuid resNxt)) := by
    intro fuel locs h0 h1 h2 h3
    have hpre :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 18) LocalSessionInfo_Inactive_copy_default_prog
          { st0 with pc := 7, locals := locs } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 17) LocalSessionInfo_Inactive_copy_default_prog
          { st0 with pc := 8, locals := locs, stack := [locs 3] } := rfl
    rw [hpre, h3]
    have hpre2 :
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 17) LocalSessionInfo_Inactive_copy_default_prog
          { st0 with pc := 8, locals := locs, stack := [.i32 mask] } =
        Jvm.runJvmRes localSessionInfoHooks2 (fuel + 15) LocalSessionInfo_Inactive_copy_default_prog
          ⟨10, [.i32 (mask &&& 2)], locs, st0.jvmHeap, st0.heap⟩ := rfl
    rw [hpre2, runJvmRes_step_ifeq localSessionInfoHooks2 (fuel + 14) _ 10 14 (mask &&& 2) [] locs st0.jvmHeap st0.heap rfl rfl]
    cases hbit2 : (mask &&& 2 == 0) with
    | true =>
      simp only [↓reduceIte]
      have hresNxt : resNxt = newNxt := by simp [resNxt, hbit2]
      exact hTail (fuel + 4) locs h0 h1 (by rw [h2, hresNxt])
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hld :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 14) LocalSessionInfo_Inactive_copy_default_prog
            ⟨11, [], locs, st0.jvmHeap, st0.heap⟩ =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 13) LocalSessionInfo_Inactive_copy_default_prog
            ⟨12, [locs 0], locs, st0.jvmHeap, st0.heap⟩ := rfl
      rw [hld, h0]
      have hget :
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 13) LocalSessionInfo_Inactive_copy_default_prog
            ⟨12, [.heapRef 0], locs, st0.jvmHeap, st0.heap⟩ =
          Jvm.runJvmRes localSessionInfoHooks2 (fuel + 11) LocalSessionInfo_Inactive_copy_default_prog
            { st0 with pc := 14, locals := setLocal locs 2 (.ext (.uuid selfNxt)) } := rfl
      rw [hget]
      have hresNxt : resNxt = selfNxt := by simp [resNxt, hbit2]
      exact hTail (fuel + 1) (setLocal locs 2 (.ext (.uuid selfNxt)))
        (by simp [setLocal, h0]) (by simp [setLocal, h1]) (by simp [setLocal, hresNxt])
  have hStage1 :
      Jvm.runJvmRes localSessionInfoHooks2 35 LocalSessionInfo_Inactive_copy_default_prog st0 =
      Jvm.runJvmRes localSessionInfoHooks2 32 LocalSessionInfo_Inactive_copy_default_prog
        ⟨3, [.i32 (mask &&& 1)], st0.locals, st0.jvmHeap, st0.heap⟩ := rfl
  rw [hStage1, runJvmRes_step_ifeq localSessionInfoHooks2 31 _ 3 7 (mask &&& 1) [] st0.locals st0.jvmHeap st0.heap rfl rfl]
  cases hbit1 : (mask &&& 1 == 0) with
  | true =>
    simp only [↓reduceIte]
    have hresCur : resCur = newCur := by simp [resCur, hbit1]
    exact hStage2 13 st0.locals rfl (by rw [hresCur]; rfl) rfl rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hget :
        Jvm.runJvmRes localSessionInfoHooks2 31 LocalSessionInfo_Inactive_copy_default_prog
          ⟨4, [], st0.locals, st0.jvmHeap, st0.heap⟩ =
        Jvm.runJvmRes localSessionInfoHooks2 28 LocalSessionInfo_Inactive_copy_default_prog
          { st0 with pc := 7, locals := setLocal st0.locals 1 (.ext (.uuid selfCur)) } := rfl
    rw [hget]
    have hresCur : resCur = selfCur := by simp [resCur, hbit1]
    exact hStage2 10 (setLocal st0.locals 1 (.ext (.uuid selfCur)))
      rfl (by simp [setLocal, hresCur]) rfl rfl

theorem localSessionInfo_Inactive_copy_default_allDefaults_equiv
    (selfCur selfNxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj selfCur selfNxt] }
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoHooks2 35 LocalSessionInfo_Inactive_copy_default_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .null), (2, .null), (3, .i32 3), (4, .null)] hp jh) =
        some (.heapRef 1, endSt) ∧
      getField? endSt.jvmHeap 1 "currentUpstreamSessionId" = some (.ext (.uuid selfCur)) ∧
      getField? endSt.jvmHeap 1 "nextLocalSessionId" = some (.ext (.uuid selfNxt)) := by
  exact ⟨_, rfl, rfl, rfl⟩

private theorem inactive_toString_concat (cur nxt : Uuid) :
    Jvm.evalMakeConcatWithConstants
      "Inactive(currentUpstreamSessionId=\x01, nextLocalSessionId=\x01)"
      "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)Ljava/lang/String;"
      ([.ext (.uuid nxt), .ext (.uuid cur)] : List HVal)
      formatUuidExt =
      some (inactiveToString cur nxt, []) := by
  simp only [Jvm.evalMakeConcatWithConstants, Jvm.parseMethodParamTags,
    inactiveToString, String.append_assoc]
  rfl

theorem localSessionInfo_Inactive_toString_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 12 LocalSessionInfo_Inactive_toString_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.str (inactiveToString cur nxt)) := by
  intro jh
  let st0 := initHolderJvmState [(0, .heapRef 0)] hp jh
  let st4 : HState := { st0 with pc := 4, stack := [.ext (.uuid nxt), .ext (.uuid cur)] }
  have h0to4 :
      Jvm.runJvm localSessionInfoBaseHooks 12 LocalSessionInfo_Inactive_toString_prog st0 =
      Jvm.runJvm localSessionInfoBaseHooks 8 LocalSessionInfo_Inactive_toString_prog st4 := rfl
  have hstep4 :
      Jvm.stepInstr localSessionInfoBaseHooks
        (.invokedynamic "makeConcatWithConstants"
          "Inactive(currentUpstreamSessionId=\x01, nextLocalSessionId=\x01)"
          "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)Ljava/lang/String;")
        st4 =
      .inl (some { st0 with pc := 5, stack := [.str (inactiveToString cur nxt)] }) := by
    dsimp only [Jvm.stepInstr, localSessionInfoBaseHooks, st4]
    rw [inactive_toString_concat]
    rfl
  have h4to5 :
      Jvm.runJvm localSessionInfoBaseHooks 8 LocalSessionInfo_Inactive_toString_prog st4 =
      Jvm.runJvm localSessionInfoBaseHooks 7 LocalSessionInfo_Inactive_toString_prog
        { st0 with pc := 5, stack := [.str (inactiveToString cur nxt)] } := by
    rw [Jvm.runJvm]
    change (match Jvm.stepInstr localSessionInfoBaseHooks
        (.invokedynamic "makeConcatWithConstants"
          "Inactive(currentUpstreamSessionId=\x01, nextLocalSessionId=\x01)"
          "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;)Ljava/lang/String;")
        st4 with
      | .inl (some st') => Jvm.runJvm localSessionInfoBaseHooks 7 LocalSessionInfo_Inactive_toString_prog st'
      | .inl none => none
      | .inr res => res) = _
    rw [hstep4]
  rw [h0to4, h4to5]
  rfl

theorem localSessionInfo_Inactive_hashCode_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 20 LocalSessionInfo_Inactive_hashCode_prog
      (initHolderJvmState [(0, .heapRef 0)] hp jh) =
      some (.i32 (inactiveHashCode cur nxt)) := by
  rfl

theorem localSessionInfo_Inactive_equals_sameRef_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Inactive_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp jh) =
      some (.i32 1) := by
  rfl

theorem localSessionInfo_Inactive_equals_null_equiv
    (cur nxt : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt := { objects := #[mkInactiveObj cur nxt] }
    Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Inactive_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .null)] hp jh) =
      some (.i32 0) := by
  rfl

theorem localSessionInfo_Inactive_equals_active_equiv
    (cur nxt actCur actPrev : Uuid) (actUp : Bool) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[mkInactiveObj cur nxt, mkActiveObj actCur actUp actPrev] }
    Jvm.runJvm localSessionInfoBaseHooks 15 LocalSessionInfo_Inactive_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      some (.i32 0) := by
  rfl

theorem localSessionInfo_Inactive_equals_inactive_equiv
    (cur1 nxt1 cur2 nxt2 : Uuid) (hp : HolderHeap) :
    let jh : Jvm.JvmHeap HolderExt :=
      { objects := #[mkInactiveObj cur1 nxt1, mkInactiveObj cur2 nxt2] }
    Jvm.runJvm localSessionInfoBaseHooks 40 LocalSessionInfo_Inactive_equals_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh) =
      some (.i32 (boolToI32 (decide (LocalSessionInfo.inactive cur1 nxt1 =
        LocalSessionInfo.inactive cur2 nxt2)))) := by
  intro jh
  let st0 := initHolderJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh
  let loc2 := setLocal st0.locals 2 (.heapRef 1)
  have h0to7 :
      Jvm.runJvm localSessionInfoBaseHooks 40 LocalSessionInfo_Inactive_equals_prog st0 =
      Jvm.runJvm localSessionInfoBaseHooks 35 LocalSessionInfo_Inactive_equals_prog
        ⟨7, [.i32 1], st0.locals, st0.jvmHeap, st0.heap⟩ := rfl
  have h10to17 :
      Jvm.runJvm localSessionInfoBaseHooks 34 LocalSessionInfo_Inactive_equals_prog
        ⟨10, [], st0.locals, st0.jvmHeap, st0.heap⟩ =
      Jvm.runJvm localSessionInfoBaseHooks 27 LocalSessionInfo_Inactive_equals_prog
        { st0 with pc := 17, locals := loc2, stack := [.ext (.uuid cur2), .ext (.uuid cur1)] } := rfl
  rw [h0to7, runJvm_step_ifne_taken 34 _ 7 10 (.i32 1) 1 [] st0.locals st0.jvmHeap st0.heap rfl rfl rfl,
    h10to17, runJvm_step_areEqual_uuid 26 _ _ cur1 cur2 [] rfl rfl]
  by_cases hcur : cur1 = cur2
  · subst hcur
    have h18 :
        Jvm.runJvm localSessionInfoBaseHooks 26 LocalSessionInfo_Inactive_equals_prog
          { st0 with pc := 18, locals := loc2, stack := [.bool (decide (cur1 = cur1))] } =
        Jvm.runJvm localSessionInfoBaseHooks 25 LocalSessionInfo_Inactive_equals_prog
          ⟨21, [], loc2, st0.jvmHeap, st0.heap⟩ := by
      rw [decide_eq_true rfl]
      exact runJvm_step_ifne_taken 25 _ 18 21 (.bool true) 1 [] loc2 st0.jvmHeap st0.heap rfl rfl rfl
    have h21to25 :
        Jvm.runJvm localSessionInfoBaseHooks 25 LocalSessionInfo_Inactive_equals_prog
          ⟨21, [], loc2, st0.jvmHeap, st0.heap⟩ =
        Jvm.runJvm localSessionInfoBaseHooks 21 LocalSessionInfo_Inactive_equals_prog
          { st0 with pc := 25, locals := loc2, stack := [.ext (.uuid nxt2), .ext (.uuid nxt1)] } := rfl
    rw [h18, h21to25, runJvm_step_areEqual_uuid 20 _ _ nxt1 nxt2 [] rfl rfl]
    by_cases hnxt : nxt1 = nxt2
    · subst hnxt; simp [boolToI32]; rfl
    · simp [hnxt, boolToI32]; rfl
  · simp [hcur, boolToI32]
    rw [runJvm_step_ifne_notTaken 25 _ 18 21 (.bool false) 0 [] loc2 st0.jvmHeap st0.heap rfl rfl rfl]
    rfl

theorem localSessionInfo_Inactive_clinit_equiv (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 10 LocalSessionInfo_Inactive_clinit_prog
        (initHolderJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/sessionvalue/LocalSessionInfo$Inactive" "$stable" =
        some (.i32 8) := by
  exact ⟨_, rfl, rfl⟩

/-! ### `SessionValueHolder$DefaultImpls` (1 method) -/

theorem sessionValueHolder_DefaultImpls_setValue_default_equiv
    (hid v : Nat) (vid : Uuid) (mask : UInt32) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 15 SessionValueHolder_DefaultImpls_setValue_default_prog
        (initHolderJvmState
          [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .ext (.uuid vid)),
           (3, .i32 mask), (4, .null)] hp {}) =
        some (.unit, endSt) ∧
      endSt.heap.lastHolderSetValue =
        some (hid, v, if (mask &&& 2) != 0 then hp.nextRandomUuid else vid) ∧
      endSt.heap.nextRandomUuid =
        if (mask &&& 2) != 0 then advanceUuid hp.nextRandomUuid else hp.nextRandomUuid := by
  let st0 : HState := initHolderJvmState
    [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .ext (.uuid vid)),
     (3, .i32 mask), (4, .null)] hp {}
  let st5 : HState :=
    { st0 with pc := 5, stack := [.null, .i32 mask, .ext (.uuid vid), .ext (.obj v), .ext (.holderRef hid)] }
  have h0to5 :
      Jvm.runJvmRes localSessionInfoBaseHooks 15 SessionValueHolder_DefaultImpls_setValue_default_prog st0 =
      Jvm.runJvmRes localSessionInfoBaseHooks 10 SessionValueHolder_DefaultImpls_setValue_default_prog st5 := rfl
  rw [h0to5]
  by_cases hmask : ((mask &&& 2) != 0) = true
  · let hp' : HolderHeap :=
      { hp with nextRandomUuid := advanceUuid hp.nextRandomUuid, lastHolderSetValue := some (hid, v, hp.nextRandomUuid) }
    have hstep5 :
        Jvm.stepInstr localSessionInfoBaseHooks
          (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" "setValue$default"
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Ljava/lang/Object;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V")
          st5 =
        .inl (some { st0 with pc := 6, stack := [], heap := hp' }) := by
      dsimp only [Jvm.stepInstr, Jvm.stepInvokeStaticGeneric, Jvm.stepInvokeStaticKotlin25,
        localSessionInfoBaseHooks, st5, st0,
        initHolderJvmState, Jvm.initJvmState, Jvm.JvmVal.isNull, Jvm.JvmVal.asI32?]
      simp [hmask, hp']
    have h5to6 :
        Jvm.runJvmRes localSessionInfoBaseHooks 10 SessionValueHolder_DefaultImpls_setValue_default_prog st5 =
        Jvm.runJvmRes localSessionInfoBaseHooks 9 SessionValueHolder_DefaultImpls_setValue_default_prog
          { st0 with pc := 6, stack := [], heap := hp' } := by
      rw [Jvm.runJvmRes_nonbranch localSessionInfoBaseHooks 9 SessionValueHolder_DefaultImpls_setValue_default_prog st5 _ rfl rfl,
        hstep5]
    rw [h5to6]
    refine ⟨{ st0 with pc := 6, stack := [], heap := hp' }, rfl, ?_, ?_⟩
    · simp [hp', hmask]
    · simp [hp', hmask]
  · have hmaskF : ((mask &&& 2) != 0) = false := Bool.eq_false_iff.mpr hmask
    let hp' : HolderHeap := { hp with lastHolderSetValue := some (hid, v, vid) }
    have hstep5 :
        Jvm.stepInstr localSessionInfoBaseHooks
          (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" "setValue$default"
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Ljava/lang/Object;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V")
          st5 =
        .inl (some { st0 with pc := 6, stack := [], heap := hp' }) := by
      dsimp only [Jvm.stepInstr, Jvm.stepInvokeStaticGeneric, Jvm.stepInvokeStaticKotlin25,
        localSessionInfoBaseHooks, st5, st0,
        initHolderJvmState, Jvm.initJvmState, Jvm.JvmVal.isNull, Jvm.JvmVal.asI32?]
      simp [hmaskF, hp']
    have h5to6 :
        Jvm.runJvmRes localSessionInfoBaseHooks 10 SessionValueHolder_DefaultImpls_setValue_default_prog st5 =
        Jvm.runJvmRes localSessionInfoBaseHooks 9 SessionValueHolder_DefaultImpls_setValue_default_prog
          { st0 with pc := 6, stack := [], heap := hp' } := by
      rw [Jvm.runJvmRes_nonbranch localSessionInfoBaseHooks 9 SessionValueHolder_DefaultImpls_setValue_default_prog st5 _ rfl rfl,
        hstep5]
    rw [h5to6]
    refine ⟨{ st0 with pc := 6, stack := [], heap := hp' }, rfl, ?_, ?_⟩
    · simp [hp', hmaskF]
    · simp [hp', hmaskF]

theorem sessionValueHolder_DefaultImpls_setValue_default_randomDefault_equiv
    (hid v : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 15 SessionValueHolder_DefaultImpls_setValue_default_prog
        (initHolderJvmState
          [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .null), (3, .i32 2), (4, .null)] hp {}) =
        some (.unit, endSt) ∧
      endSt.heap.lastHolderSetValue = some (hid, v, hp.nextRandomUuid) ∧
      endSt.heap.nextRandomUuid = advanceUuid hp.nextRandomUuid := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem sessionValueHolder_DefaultImpls_setValue_default_superCall_traps
    (hid v : Nat) (vid : Uuid) (mask : UInt32) (superTag : String) (hp : HolderHeap) :
    Jvm.runJvmRes localSessionInfoBaseHooks 15 SessionValueHolder_DefaultImpls_setValue_default_prog
      (initHolderJvmState
        [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .ext (.uuid vid)),
         (3, .i32 mask), (4, .str superTag)] hp {}) = none := by
  rfl

/-! ### `SessionValueHolder` (1 method: `setValue$default`) -/

theorem sessionValueHolder_setValue_default_equiv
    (hid v : Nat) (vid : Uuid) (mask : UInt32) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 25 SessionValueHolder_setValue_default_prog
        (initHolderJvmState
          [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .ext (.uuid vid)),
           (3, .i32 mask), (4, .null)] hp {}) =
        some (.unit, endSt) ∧
      endSt.heap.lastHolderSetValue =
        some (hid, v, if (mask &&& 2) == 0 then vid else hp.nextRandomUuid) ∧
      endSt.heap.nextRandomUuid =
        if (mask &&& 2) == 0 then hp.nextRandomUuid else advanceUuid hp.nextRandomUuid := by
  let st0 : HState := initHolderJvmState
    [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .ext (.uuid vid)),
     (3, .i32 mask), (4, .null)] hp {}
  have h0to10 :
      Jvm.runJvmRes localSessionInfoBaseHooks 25 SessionValueHolder_setValue_default_prog st0 =
      Jvm.runJvmRes localSessionInfoBaseHooks 20 SessionValueHolder_setValue_default_prog
        ⟨10, [.i32 (mask &&& 2)], st0.locals, st0.jvmHeap, st0.heap⟩ := rfl
  rw [h0to10, runJvmRes_step_ifeq localSessionInfoBaseHooks 19 _ 10 14 (mask &&& 2) [] st0.locals st0.jvmHeap st0.heap rfl rfl]
  cases hbit : (mask &&& 2 == 0) with
  | true =>
    simp only [↓reduceIte]
    exact ⟨_, rfl, rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl⟩

theorem sessionValueHolder_setValue_default_randomDefault_equiv
    (hid v : Nat) (hp : HolderHeap) :
    ∃ endSt,
      Jvm.runJvmRes localSessionInfoBaseHooks 25 SessionValueHolder_setValue_default_prog
        (initHolderJvmState
          [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .null), (3, .i32 2), (4, .null)] hp {}) =
        some (.unit, endSt) ∧
      endSt.heap.lastHolderSetValue = some (hid, v, hp.nextRandomUuid) ∧
      endSt.heap.nextRandomUuid = advanceUuid hp.nextRandomUuid := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem sessionValueHolder_setValue_default_superCall_traps
    (hid v : Nat) (vid : Uuid) (mask : UInt32) (superTag : String) (hp : HolderHeap) :
    Jvm.runJvmRes localSessionInfoBaseHooks 25 SessionValueHolder_setValue_default_prog
      (initHolderJvmState
        [(0, .ext (.holderRef hid)), (1, .ext (.obj v)), (2, .ext (.uuid vid)),
         (3, .i32 mask), (4, .str superTag)] hp {}) = none := by
  rfl

end SessionValue.KotlinJvmVerification
