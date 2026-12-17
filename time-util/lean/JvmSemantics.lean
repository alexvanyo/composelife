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
import models.PeriodUntilModel

namespace TimeUtil.JvmVerification

export Jvm (JvmInstr setLocal initJvmState)

/-- Time-util + Compose domain-specific extension values on the JVM stack and locals. -/
inductive TimeExt where
  | period (p : Model.DateTimePeriodModel)
  | timeUnit (u : Model.DateTimeUnit)
  | instant (epochNs : Int64)
  | timeZone (tzId : String)
  | clock (id : Nat)
  | durationUnit (u : Model.DurationUnit)
  | composerEmpty
  | composer
  | joinedKey (left right : TimeExt)
  | keyList (elems : List TimeExt)
  | keyI32 (v : UInt32)
  | keyI64 (v : UInt64)
  | keyBool (b : Bool)
  | keyStr (s : String)
  | keyNull
  | keyPair (fst snd : TimeExt)
  | stateRef (stateId : Nat)
  | closureRef (closureId : Nat)
  | companion (cls : String)
  | unit
  deriving Repr, Inhabited

/-- Structural boolean equality on `TimeExt` values (including recursive `keyList`, `joinedKey`, `keyPair`). -/
def beqTimeExt : TimeExt → TimeExt → Bool
  | .period p1, .period p2 => decide (p1 = p2)
  | .timeUnit u1, .timeUnit u2 => decide (u1 = u2)
  | .instant e1, .instant e2 => decide (e1 = e2)
  | .timeZone tz1, .timeZone tz2 => decide (tz1 = tz2)
  | .clock c1, .clock c2 => decide (c1 = c2)
  | .durationUnit u1, .durationUnit u2 => decide (u1 = u2)
  | .composerEmpty, .composerEmpty => true
  | .composer, .composer => true
  | .joinedKey l1 r1, .joinedKey l2 r2 => beqTimeExt l1 l2 && beqTimeExt r1 r2
  | .keyList xs, .keyList ys => beqTimeExtList xs ys
  | .keyI32 v1, .keyI32 v2 => decide (v1 = v2)
  | .keyI64 v1, .keyI64 v2 => decide (v1 = v2)
  | .keyBool b1, .keyBool b2 => decide (b1 = b2)
  | .keyStr s1, .keyStr s2 => decide (s1 = s2)
  | .keyNull, .keyNull => true
  | .keyPair a1 b1, .keyPair a2 b2 => beqTimeExt a1 a2 && beqTimeExt b1 b2
  | .stateRef id1, .stateRef id2 => decide (id1 = id2)
  | .closureRef id1, .closureRef id2 => decide (id1 = id2)
  | .companion c1, .companion c2 => decide (c1 = c2)
  | .unit, .unit => true
  | _, _ => false
where
  beqTimeExtList : List TimeExt → List TimeExt → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqTimeExt x y && beqTimeExtList xs ys
    | _, _ => false

theorem beqTimeExt_refl : ∀ x : TimeExt, beqTimeExt x x = true
  | .period _ | .timeUnit _ | .instant _ | .timeZone _ | .clock _ | .durationUnit _
  | .composerEmpty | .composer | .keyI32 _ | .keyI64 _ | .keyBool _ | .keyStr _
  | .keyNull | .stateRef _ | .closureRef _ | .companion _ | .unit => by simp [beqTimeExt]
  | .joinedKey l r => by simp [beqTimeExt, beqTimeExt_refl l, beqTimeExt_refl r]
  | .keyPair a b => by simp [beqTimeExt, beqTimeExt_refl a, beqTimeExt_refl b]
  | .keyList xs => by
    simp only [beqTimeExt]
    exact beqTimeExtList_refl xs
where
  beqTimeExtList_refl : ∀ xs : List TimeExt, beqTimeExt.beqTimeExtList xs xs = true
    | [] => rfl
    | x :: xs => by simp [beqTimeExt.beqTimeExtList, beqTimeExt_refl x, beqTimeExtList_refl xs]

theorem eq_of_beqTimeExt : ∀ {x y : TimeExt}, beqTimeExt x y = true → x = y
  | .period p1, .period p2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .timeUnit u1, .timeUnit u2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .instant e1, .instant e2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .timeZone tz1, .timeZone tz2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .clock c1, .clock c2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .durationUnit u1, .durationUnit u2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .composerEmpty, .composerEmpty, _ => rfl
  | .composer, .composer, _ => rfl
  | .joinedKey l1 r1, .joinedKey l2 r2, h => by
    simp [beqTimeExt] at h
    rw [eq_of_beqTimeExt h.1, eq_of_beqTimeExt h.2]
  | .keyList xs, .keyList ys, h => by
    simp only [beqTimeExt] at h
    exact congrArg _ (eq_of_beqTimeExtList h)
  | .keyI32 v1, .keyI32 v2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .keyI64 v1, .keyI64 v2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .keyBool b1, .keyBool b2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .keyStr s1, .keyStr s2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .keyNull, .keyNull, _ => rfl
  | .keyPair a1 b1, .keyPair a2 b2, h => by
    simp [beqTimeExt] at h
    rw [eq_of_beqTimeExt h.1, eq_of_beqTimeExt h.2]
  | .stateRef id1, .stateRef id2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .closureRef id1, .closureRef id2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .companion c1, .companion c2, h => by simp [beqTimeExt] at h; exact congrArg _ h
  | .unit, .unit, _ => rfl
where
  eq_of_beqTimeExtList : ∀ {xs ys : List TimeExt}, beqTimeExt.beqTimeExtList xs ys = true → xs = ys
    | [], [], _ => rfl
    | x :: xs, y :: ys, h => by
      simp [beqTimeExt.beqTimeExtList] at h
      rw [eq_of_beqTimeExt h.1, eq_of_beqTimeExtList h.2]

instance : DecidableEq TimeExt := fun a b =>
  if h : beqTimeExt a b = true then isTrue (eq_of_beqTimeExt h)
  else isFalse (fun heq => h (heq ▸ beqTimeExt_refl a))

abbrev JvmVal := Jvm.JvmVal TimeExt

/-- Project a JVM value into a structural `TimeExt` key tree node for `Composer.joinKey`
(extracting `ArrayList` contents structurally rather than comparing heap addresses);
fails closed (`none`) on unmodeled values. -/
def valToKeyExtAux (jh : Jvm.JvmHeap TimeExt) : Nat → JvmVal → Option TimeExt
  | 0, _ => none
  | _, .ext e => some e
  | fuel + 1, .heapRef addr =>
    match jh.get? addr with
    | some (.instance "java/util/ArrayList" fields) =>
      match fields.lookup "arr" with
      | some (.heapRef arrAddr) =>
        match jh.get? arrAddr with
        | some (.objArray _ elems) =>
          (elems.toList.mapM (valToKeyExtAux jh fuel)).map TimeExt.keyList
        | _ => none
      | _ => none
    | _ => none
  | _, .i32 v => some (.keyI32 v)
  | _, .i64 v => some (.keyI64 v)
  | _, .bool b => some (.keyBool b)
  | _, .str s => some (.keyStr s)
  | _, .null => some .keyNull
  | fuel + 1, .pair a b =>
    match valToKeyExtAux jh fuel a, valToKeyExtAux jh fuel b with
    | some ka, some kb => some (.keyPair ka kb)
    | _, _ => none
  | _, _ => none

def valToKeyExt? (jh : Jvm.JvmHeap TimeExt) (v : JvmVal) : Option TimeExt :=
  valToKeyExtAux jh 8 v

/-! ### Lightweight Compose Slot-Table Model for Movable Groups & Remember -/

namespace Compose

structure GroupEntry (Val : Type) where
  key : Int32
  dataKey : Val
  slots : List Val := []
  deriving Repr, Inhabited

structure ActiveGroupFrame (Val : Type) where
  key : Int32
  dataKey : Val
  cursor : Nat := 0
  lastReadIdx? : Option Nat := none
  deriving Repr, Inhabited

structure ComposerModel (Val : Type) where
  inserting : Bool := true
  groups : List (GroupEntry Val) := []
  groupStack : List (ActiveGroupFrame Val) := []
  stateCells : List (Nat × Val) := []
  nextStateId : Nat := 0
  traceEnabled : Bool := false
  deriving Repr, Inhabited

def listSetAt {α : Type} : List α → Nat → α → List α
  | [], 0, v => [v]
  | [], n + 1, v => v :: listSetAt [] n v
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSetAt xs n v

/-- Upsert or reset a movable group keyed by `(intKey, dataKey)`:
if a group with the same `intKey` exists and `beqVal g.dataKey dk`, preserve its remembered slots;
if its `dataKey` changed, reset its slots to empty under the new `dataKey`. -/
def upsertGroup {Val : Type} (beqVal : Val → Val → Bool) (k : Int32) (dk : Val) :
    List (GroupEntry Val) → List (GroupEntry Val)
  | [] => [{ key := k, dataKey := dk }]
  | g :: gs =>
    if g.key == k then
      if beqVal g.dataKey dk then g :: gs
      else { key := k, dataKey := dk, slots := [] } :: gs
    else g :: upsertGroup beqVal k dk gs

def updateGroup {Val : Type} (beqVal : Val → Val → Bool) (k : Int32) (dk : Val)
    (f : GroupEntry Val → GroupEntry Val) : List (GroupEntry Val) → List (GroupEntry Val)
  | [] => []
  | g :: gs =>
    if g.key == k && beqVal g.dataKey dk then f g :: gs
    else g :: updateGroup beqVal k dk f gs

def findGroup? {Val : Type} (beqVal : Val → Val → Bool) (k : Int32) (dk : Val) :
    List (GroupEntry Val) → Option (GroupEntry Val)
  | [] => none
  | g :: gs => if g.key == k && beqVal g.dataKey dk then some g else findGroup? beqVal k dk gs

def startMovableGroup {Val : Type} (beqVal : Val → Val → Bool)
    (m : ComposerModel Val) (key : Int32) (dataKey : Val) : ComposerModel Val :=
  let groups' := upsertGroup beqVal key dataKey m.groups
  let frame : ActiveGroupFrame Val := { key := key, dataKey := dataKey, cursor := 0 }
  { m with groups := groups', groupStack := frame :: m.groupStack }

def endMovableGroup {Val : Type} (m : ComposerModel Val) : ComposerModel Val :=
  match m.groupStack with
  | _ :: rest => { m with groupStack := rest }
  | [] => m

def checkChangedSlot {Val : Type} [Inhabited Val] (beqGroup beqSlot : Val → Val → Bool)
    (m : ComposerModel Val) (newVal : Val) : Bool × ComposerModel Val :=
  match m.groupStack with
  | f :: rest =>
    match findGroup? beqGroup f.key f.dataKey m.groups with
    | some g =>
      match g.slots[f.cursor]? with
      | some oldVal =>
        let changed := !(beqSlot oldVal newVal)
        let slots' := listSetAt g.slots f.cursor newVal
        let groups' := updateGroup beqGroup f.key f.dataKey (fun g0 => { g0 with slots := slots' }) m.groups
        (changed, { m with groups := groups', groupStack := { f with cursor := f.cursor + 1 } :: rest })
      | none =>
        let slots' := g.slots ++ [newVal]
        let groups' := updateGroup beqGroup f.key f.dataKey (fun g0 => { g0 with slots := slots' }) m.groups
        (true, { m with groups := groups', groupStack := { f with cursor := f.cursor + 1 } :: rest })
    | none => (true, m)
  | [] => (true, m)

def readRememberSlot {Val : Type} (beqVal : Val → Val → Bool) (m : ComposerModel Val) :
    Option Val × ComposerModel Val :=
  match m.groupStack with
  | f :: rest =>
    match findGroup? beqVal f.key f.dataKey m.groups with
    | some g =>
      let idx := f.cursor
      let val? := g.slots[idx]?
      (val?, { m with groupStack := { f with cursor := idx + 1, lastReadIdx? := some idx } :: rest })
    | none => (none, m)
  | [] => (none, m)

def writeRememberSlot {Val : Type} (beqVal : Val → Val → Bool) (m : ComposerModel Val) (val : Val) :
    ComposerModel Val :=
  match m.groupStack with
  | f :: rest =>
    match f.lastReadIdx?, findGroup? beqVal f.key f.dataKey m.groups with
    | some idx, some g =>
      let slots' :=
        if idx < g.slots.length then listSetAt g.slots idx val
        else g.slots ++ [val]
      let groups' := updateGroup beqVal f.key f.dataKey (fun g0 => { g0 with slots := slots' }) m.groups
      { m with groups := groups', groupStack := { f with lastReadIdx? := none } :: rest }
    | _, _ => m
  | [] => m

def allocState {Val : Type} (m : ComposerModel Val) (initial : Val) : Nat × ComposerModel Val :=
  let sid := m.nextStateId
  (sid, { m with stateCells := (sid, initial) :: m.stateCells, nextStateId := sid + 1 })

def readState {Val : Type} (m : ComposerModel Val) (sid : Nat) : Option Val :=
  (m.stateCells.find? (fun (id, _) => id == sid)).map Prod.snd

end Compose

/-- Default UTC `Instant.until` oracle for `TimeBased` units. -/
def defaultUntilTime (start other : Int64) (u : Model.TimeBasedUnit) : Int64 :=
  if u.nanoseconds == 0 then 0
  else Model.jvmI64Div (other - start) u.nanoseconds

/-- Default UTC `Instant.until` oracle for general `DateTimeUnit`. -/
def defaultUntilTz (start other : Int64) (u : Model.DateTimeUnit) (_tz : String) : Int64 :=
  match u with
  | .timeBased tb => defaultUntilTime start other tb
  | .dateBased (.dayBased d) =>
    if d == 0 then 0
    else Model.jvmI64Div (other - start) (Int64.ofInt (d.toInt * 86400000000000))
  | .dateBased (.monthBased _) => 0

/-- Combined Compose slot-table + closure table + clock/until oracle heap state. -/
structure TimeHeap where
  composer : Compose.ComposerModel JvmVal := {}
  closures : Array (String × List JvmVal) := #[]
  clockReads : Nat := 0
  clockNow : Nat → Int64 := fun _ => 0
  untilTz : Int64 → Int64 → Model.DateTimeUnit → String → Int64 := defaultUntilTz
  untilTime : Int64 → Int64 → Model.TimeBasedUnit → Int64 := defaultUntilTime
  /-- Caller-supplied JVM reference-identity witness for value-like `TimeExt` objects (`Instant`,
  `DateTimeUnit`, `TimeZone`) when the same JVM object reference is reused across recomposition;
  defaults to `false` (conservative: `changedInstance` treats value objects as changed). -/
  sameInstance : TimeExt → Bool := fun _ => false
  deriving Inhabited

abbrev JvmState := Jvm.JvmState TimeExt TimeHeap

/-- Strip the timeutil package prefix consistently for kernel reduction. -/
def normalizeTimeClass : String → String
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt" => "PeriodUntilKt"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$2$1" => "PeriodUntilKt$periodUntil$2$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$periodUntil$4$1" => "PeriodUntilKt$periodUntil$4$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$2$1" =>
    "PeriodUntilKt$progressivePeriodUntil$2$1"
  | "com/alexvanyo/composelife/timeutil/PeriodUntilKt$progressivePeriodUntil$4$1" =>
    "PeriodUntilKt$progressivePeriodUntil$4$1"
  | cls => cls

/-- Reference identity on `TimeExt` used by `if_acmpeq` / `if_acmpne`. -/
def beqRefTimeExt : TimeExt → TimeExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, .period _ => some false
  | .period _, .composerEmpty => some false
  | .composerEmpty, .timeUnit _ => some false
  | .timeUnit _, .composerEmpty => some false
  | .composerEmpty, .instant _ => some false
  | .instant _, .composerEmpty => some false
  | .composerEmpty, .timeZone _ => some false
  | .timeZone _, .composerEmpty => some false
  | .composerEmpty, .clock _ => some false
  | .clock _, .composerEmpty => some false
  | .composerEmpty, .stateRef _ => some false
  | .stateRef _, .composerEmpty => some false
  | .composerEmpty, .closureRef _ => some false
  | .closureRef _, .composerEmpty => some false
  | .composerEmpty, .composer => some false
  | .composer, .composerEmpty => some false
  | .clock a, .clock b => some (a == b)
  | .stateRef a, .stateRef b => some (a == b)
  | .closureRef a, .closureRef b => some (a == b)
  | .unit, .unit => some true
  | _, _ => none

/-- Reference-identity comparison for `Composer.changedInstance` (`===` on JVM references;
returns `false` / changed when reference identity is not established). -/
def beqTimeRef (refEqExt : TimeExt → TimeExt → Option Bool) (a b : JvmVal) : Bool :=
  (Jvm.JvmVal.refEq? refEqExt a b).getD false

/-- Extend `beqRefTimeExt` with an explicit caller-supplied reference-identity witness
for value-like `TimeExt` objects (such as `Instant`, `DateTimeUnit`, `TimeZone`) when the same
JVM object reference is reused across recomposition. -/
def refEqWith (sameInstance : TimeExt → Bool) (a b : TimeExt) : Option Bool :=
  match beqRefTimeExt a b with
  | some r => some r
  | none => if beqTimeExt a b && sameInstance a then some true else none

/-- Initial JVM execution state for `time-util` verification. -/
def initTimeJvmState (slots : List (Nat × JvmVal))
    (heap : TimeHeap := {}) (jvmHeap : Jvm.JvmHeap TimeExt := {}) : JvmState :=
  Jvm.initJvmState slots (.i32 0) heap jvmHeap

/-- Allocate a closure `(fnTag, captures)` in `TimeHeap` and return `(closureId, updatedHeap)`. -/
def allocClosure (h : TimeHeap) (fnTag : String) (captures : List JvmVal) : Nat × TimeHeap :=
  let id := h.closures.size
  (id, { h with closures := h.closures.push (fnTag, captures) })

def assignParamLocalsAux (idx : Nat) : List Char → List JvmVal → List (Nat × JvmVal)
  | 'J' :: tags, v :: vs | 'D' :: tags, v :: vs => (idx, v) :: assignParamLocalsAux (idx + 2) tags vs
  | _ :: tags, v :: vs => (idx, v) :: assignParamLocalsAux (idx + 1) tags vs
  | _, _ => []

private def resolveTimeStatic (_st : JvmState) (cls field _desc : String) : Option JvmVal :=
  match normalizeTimeClass cls, field with
  | "kotlin/time/Duration", "Companion" => some (.ext (.companion "kotlin/time/Duration$Companion"))
  | "kotlin/time/DurationUnit", "NANOSECONDS" => some (.ext (.durationUnit .nanoseconds))
  | "kotlin/time/DurationUnit", "MICROSECONDS" => some (.ext (.durationUnit .microseconds))
  | "kotlin/time/DurationUnit", "MILLISECONDS" => some (.ext (.durationUnit .milliseconds))
  | "kotlin/time/DurationUnit", "SECONDS" => some (.ext (.durationUnit .seconds))
  | "kotlin/time/DurationUnit", "MINUTES" => some (.ext (.durationUnit .minutes))
  | "kotlin/time/DurationUnit", "HOURS" => some (.ext (.durationUnit .hours))
  | "kotlin/time/DurationUnit", "DAYS" => some (.ext (.durationUnit .days))
  | "androidx/compose/runtime/Composer", "Companion" =>
    some (.ext (.companion "androidx/compose/runtime/Composer$Companion"))
  | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
  | _, _ => none

def checkTimeInstanceOf (cls : String) (v : JvmVal) : Bool :=
  match normalizeTimeClass cls, v with
  | "kotlinx/datetime/DateTimeUnit$TimeBased", .ext (.timeUnit (.timeBased _)) => true
  | "kotlinx/datetime/DateTimeUnit$DateBased", .ext (.timeUnit (.dateBased _)) => true
  | "kotlinx/datetime/DateTimeUnit$DayBased", .ext (.timeUnit (.dateBased (.dayBased _))) => true
  | "kotlinx/datetime/DateTimeUnit$MonthBased", .ext (.timeUnit (.dateBased (.monthBased _))) => true
  | "kotlinx/datetime/DateTimeUnit", .ext (.timeUnit _) => true
  | "kotlinx/datetime/DateTimePeriod", .ext (.period _) => true
  | "java/lang/Object", .ext _ => true
  | _, _ => false

def checkTimeCast (cls : String) (v : JvmVal) : Option JvmVal :=
  match normalizeTimeClass cls, v with
  | "kotlinx/datetime/DateTimeUnit$TimeBased", .ext (.timeUnit (.timeBased _)) => some v
  | "kotlinx/datetime/DateTimeUnit$DateBased", .ext (.timeUnit (.dateBased _)) => some v
  | "kotlinx/datetime/DateTimeUnit$DayBased", .ext (.timeUnit (.dateBased (.dayBased _))) => some v
  | "kotlinx/datetime/DateTimeUnit$MonthBased", .ext (.timeUnit (.dateBased (.monthBased _))) => some v
  | "kotlinx/datetime/DateTimeUnit", .ext (.timeUnit _) => some v
  | "kotlinx/datetime/DateTimePeriod", .ext (.period _) => some v
  | "androidx/compose/runtime/State", .ext (.stateRef _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.closureRef _) => some v
  | "java/lang/Object", .ext _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

def fitsInt32 (x : Int) : Bool :=
  (-2147483648 : Int) ≤ x && x ≤ 2147483647

def fitsInt64 (x : Int) : Bool :=
  (-9223372036854775808 : Int) ≤ x && x ≤ 9223372036854775807

def applyDateTimePeriodDefault (mask : UInt32) (yr mon day hr min sec : UInt32)
    (ns : UInt64) : Option Model.DateTimePeriodModel :=
  if mask == 63 then
    some (Model.DateTimePeriodModel.ofNanoseconds ns.toInt64)
  else if mask == 123 then
    some (Model.DateTimePeriodModel.ofDays day.toInt32)
  else if mask == 125 then
    some (Model.DateTimePeriodModel.ofMonths mon.toInt32)
  else
    let y : Int := if (mask &&& 1) != 0 then 0 else yr.toInt32.toInt
    let mo : Int := if (mask &&& 2) != 0 then 0 else mon.toInt32.toInt
    let d : Int := if (mask &&& 4) != 0 then 0 else day.toInt32.toInt
    let h : Int := if (mask &&& 8) != 0 then 0 else hr.toInt32.toInt
    let mi : Int := if (mask &&& 16) != 0 then 0 else min.toInt32.toInt
    let s : Int := if (mask &&& 32) != 0 then 0 else sec.toInt32.toInt
    let n : Int := if (mask &&& 64) != 0 then 0 else ns.toInt64.toInt
    let totalMonths := y * 12 + mo
    let totalNs := n + 1000000000 * (s + 60 * mi + 3600 * h)
    let yrs := totalMonths.tdiv 12
    let mons := totalMonths.tmod 12
    let hrs := totalNs.tdiv 3600000000000
    let mins := (totalNs.tmod 3600000000000).tdiv 60000000000
    let secs := (totalNs.tmod 60000000000).tdiv 1000000000
    let nanos := totalNs.tmod 1000000000
    if fitsInt32 totalMonths && fitsInt64 totalNs && fitsInt32 yrs && fitsInt32 mons &&
        fitsInt32 d && fitsInt32 hrs && fitsInt32 mins && fitsInt32 secs && fitsInt32 nanos then
      some {
        years := Int32.ofInt yrs
        months := Int32.ofInt mons
        days := Int32.ofInt d
        hours := Int32.ofInt hrs
        minutes := Int32.ofInt mins
        seconds := Int32.ofInt secs
        nanoseconds := Int32.ofInt nanos
      }
    else
      none

def stepComposerInterface (st : JvmState) (method _desc : String) :
    Option JvmState ⊕ Option JvmVal :=
  let beqV := Jvm.JvmVal.beqVal beqTimeExt
  let beqRef := beqTimeRef (refEqWith st.heap.sameInstance)
  match method, st.stack with
  | "joinKey", right :: left :: .ext .composer :: rest =>
    match valToKeyExt? st.jvmHeap left, valToKeyExt? st.jvmHeap right with
    | some kl, some kr =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.joinedKey kl kr) :: rest })
    | _, _ => .inr none
  | "startMovableGroup", dataKey :: keyVal :: .ext .composer :: rest =>
    match keyVal.asI32? with
    | some k =>
      let comp' := Compose.startMovableGroup beqV st.heap.composer k.toInt32 dataKey
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with composer := comp' } })
    | none => .inr none
  | "endMovableGroup", .ext .composer :: rest =>
    let comp' := Compose.endMovableGroup st.heap.composer
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with composer := comp' } })
  | "changedInstance", v :: .ext .composer :: rest =>
    let (changed, comp') := Compose.checkChangedSlot beqV beqRef st.heap.composer v
    .inl (some { st with
      pc := st.pc + 1
      stack := .i32 (if changed then 1 else 0) :: rest
      heap := { st.heap with composer := comp' }
    })
  | "rememberedValue", .ext .composer :: rest =>
    let (v?, comp') := Compose.readRememberSlot beqV st.heap.composer
    let outVal := v?.getD (.ext .composerEmpty)
    .inl (some { st with pc := st.pc + 1, stack := outVal :: rest, heap := { st.heap with composer := comp' } })
  | "updateRememberedValue", v :: .ext .composer :: rest =>
    let comp' := Compose.writeRememberSlot beqV st.heap.composer v
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with composer := comp' } })
  | _, _ => .inr none

/-- Structural `Object.equals` hook on `TimeExt` for `Intrinsics.areEqual`: fails closed (`false`) on
interfaces and opaque runtime handles (`.composer`, `.clock`, `.stateRef`, `.closureRef`). -/
def hooksBeqTimeExt : TimeExt → TimeExt → Bool
  | .period p1, .period p2 => decide (p1 = p2)
  | .timeUnit u1, .timeUnit u2 => decide (u1 = u2)
  | .instant e1, .instant e2 => decide (e1 = e2)
  | .timeZone tz1, .timeZone tz2 => decide (tz1 = tz2)
  | .durationUnit u1, .durationUnit u2 => decide (u1 = u2)
  | .composerEmpty, .composerEmpty => true
  | .joinedKey l1 r1, .joinedKey l2 r2 => hooksBeqTimeExt l1 l2 && hooksBeqTimeExt r1 r2
  | .keyList xs, .keyList ys => hooksBeqTimeExtList xs ys
  | .keyI32 v1, .keyI32 v2 => decide (v1 = v2)
  | .keyI64 v1, .keyI64 v2 => decide (v1 = v2)
  | .keyBool b1, .keyBool b2 => decide (b1 = b2)
  | .keyStr s1, .keyStr s2 => decide (s1 = s2)
  | .keyNull, .keyNull => true
  | .keyPair a1 b1, .keyPair a2 b2 => hooksBeqTimeExt a1 a2 && hooksBeqTimeExt b1 b2
  | .companion c1, .companion c2 => decide (c1 = c2)
  | .unit, .unit => true
  | _, _ => false
where
  hooksBeqTimeExtList : List TimeExt → List TimeExt → Bool
    | [], [] => true
    | x :: xs, y :: ys => hooksBeqTimeExt x y && hooksBeqTimeExtList xs ys
    | _, _ => false

/-- Hook builder parameterized by bytecode lookup (`resolveProg`) and bounded recursion depth/fuel. -/
def mkTimeHooks (resolveProg : String → Option (List JvmInstr)) (depth fuel : Nat) :
    Jvm.JvmHooks TimeExt TimeHeap :=
  match depth with
  | 0 => {
      beqExt := hooksBeqTimeExt
      beqRefExt := beqRefTimeExt
      checkInstanceOf := checkTimeInstanceOf
      checkCast := checkTimeCast
      resolveStatic := resolveTimeStatic
    }
  | d + 1 =>
    let invokeProg : JvmState → String → String → List JvmVal → Option (JvmVal × JvmState) :=
      fun st fnTag desc args =>
        match resolveProg fnTag with
        | some prog =>
          let hooks := mkTimeHooks resolveProg d fuel
          let tags := Jvm.parseMethodParamTags desc
          let subSt : JvmState := {
            pc := 0
            stack := []
            locals := (assignParamLocalsAux 0 tags args).foldl
              (fun loc (i, v) => setLocal loc i v) (fun _ => .i32 0)
            jvmHeap := st.jvmHeap
            heap := st.heap
          }
          match Jvm.runJvmRes hooks fuel prog subSt with
          | some (res, endSt) => some (res, { st with jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => none
        | none => none
    {
      beqExt := hooksBeqTimeExt
      beqRefExt := beqRefTimeExt
      checkInstanceOf := checkTimeInstanceOf
      checkCast := checkTimeCast
      resolveStatic := resolveTimeStatic
      stepInvokeSpecial := fun st cls method desc =>
        match normalizeTimeClass cls, method, desc, st.stack with
        | "PeriodUntilKt$periodUntil$2$1", "<init>",
            "(Lkotlinx/datetime/DateTimeUnit;Lkotlin/time/Instant;Lkotlinx/datetime/TimeZone;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V",
            _cont :: clockV :: tzV :: thisV :: unitV :: .allocRef c1 :: .allocRef c2 :: rest =>
          if c1 == cls && c2 == cls then
            let (cid, hp') := allocClosure st.heap "PeriodUntilKt$periodUntil$2$1" [unitV, thisV, tzV, clockV]
            .inl (some { st with pc := st.pc + 1, stack := .ext (.closureRef cid) :: rest, heap := hp' })
          else .inr none
        | "PeriodUntilKt$periodUntil$4$1", "<init>",
            "(Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V",
            _cont :: clockV :: unitV :: thisV :: .allocRef c1 :: .allocRef c2 :: rest =>
          if c1 == cls && c2 == cls then
            let (cid, hp') := allocClosure st.heap "PeriodUntilKt$periodUntil$4$1" [thisV, unitV, clockV]
            .inl (some { st with pc := st.pc + 1, stack := .ext (.closureRef cid) :: rest, heap := hp' })
          else .inr none
        | "PeriodUntilKt$progressivePeriodUntil$2$1", "<init>",
            "(Ljava/util/List;Lkotlin/time/Clock;Lkotlin/time/Instant;Lkotlinx/datetime/TimeZone;Lkotlin/coroutines/Continuation;)V",
            _cont :: tzV :: thisV :: clockV :: listV :: .allocRef c1 :: .allocRef c2 :: rest =>
          if c1 == cls && c2 == cls then
            let (cid, hp') :=
              allocClosure st.heap "PeriodUntilKt$progressivePeriodUntil$2$1" [listV, clockV, thisV, tzV]
            .inl (some { st with pc := st.pc + 1, stack := .ext (.closureRef cid) :: rest, heap := hp' })
          else .inr none
        | "PeriodUntilKt$progressivePeriodUntil$4$1", "<init>",
            "(Ljava/util/List;Lkotlin/time/Clock;Lkotlin/time/Instant;Lkotlin/coroutines/Continuation;)V",
            _cont :: thisV :: clockV :: listV :: .allocRef c1 :: .allocRef c2 :: rest =>
          if c1 == cls && c2 == cls then
            let (cid, hp') :=
              allocClosure st.heap "PeriodUntilKt$progressivePeriodUntil$4$1" [listV, clockV, thisV]
            .inl (some { st with pc := st.pc + 1, stack := .ext (.closureRef cid) :: rest, heap := hp' })
          else .inr none
        | _, _, _, _ => .inr none
      stepInvokeVirtual := fun st cls method desc =>
        match normalizeTimeClass cls, method, desc, st.stack with
        | "kotlinx/datetime/DateTimePeriod", "getYears", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.years.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimePeriod", "getMonths", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.months.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimePeriod", "getDays", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.days.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimePeriod", "getHours", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.hours.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimePeriod", "getMinutes", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.minutes.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimePeriod", "getSeconds", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.seconds.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimePeriod", "getNanoseconds", "()I", .ext (.period p) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 p.nanoseconds.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimeUnit$TimeBased", "getNanoseconds", "()J",
            .ext (.timeUnit (.timeBased u)) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 u.nanoseconds.toUInt64 :: rest })
        | "kotlinx/datetime/DateTimeUnit$DayBased", "getDays", "()I",
            .ext (.timeUnit (.dateBased (.dayBased d))) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 d.toUInt32 :: rest })
        | "kotlinx/datetime/DateTimeUnit$MonthBased", "getMonths", "()I",
            .ext (.timeUnit (.dateBased (.monthBased m))) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 m.toUInt32 :: rest })
        | "kotlin/Pair", "component1", _, .pair a _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := a :: rest })
        | "kotlin/Pair", "component2", _, .pair _ b :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := b :: rest })
        | "androidx/compose/runtime/Composer$Companion", "getEmpty", _,
            .ext (.companion "androidx/compose/runtime/Composer$Companion") :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _, _, _ => .inr none
      stepInvokeStatic := fun st cls method desc =>
        let nCls := normalizeTimeClass cls
        if nCls == "PeriodUntilKt" then
          let nArgs := (Jvm.parseMethodParamTags desc).length
          if st.stack.length < nArgs then .inr none
          else
            let popped := st.stack.take nArgs
            let rest := st.stack.drop nArgs
            let fnTag := nCls ++ "." ++ method ++ ":" ++ desc
            match invokeProg st fnTag desc popped.reverse with
            | some (res, st') => .inl (some { st' with pc := st.pc + 1, stack := res :: rest })
            | none => .inr none
        else
        match nCls, method, desc, st.stack with
        | "kotlin/time/DurationKt", "toDuration", "(ILkotlin/time/DurationUnit;)J",
            .ext (.durationUnit u) :: v :: rest =>
          match v.asI32? with
          | some iv =>
            let dur := Model.Duration.ofIntUnit iv.toInt32 u
            .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
          | none => .inr none
        | "kotlin/time/DurationKt", "toDuration", "(JLkotlin/time/DurationUnit;)J",
            .ext (.durationUnit u) :: v :: rest =>
          match v.asI64? with
          | some lv =>
            let dur := Model.Duration.ofLongUnit lv.toInt64 u
            .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
          | none => .inr none
        | "kotlin/time/DurationKt", "toDuration", "(DLkotlin/time/DurationUnit;)J",
            .ext (.durationUnit .days) :: v :: rest =>
          match v.asF64? with
          | some dv =>
            match Model.Duration.ofDaysFloat? dv with
            | some dur => .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
            | none => .inr none
          | none => .inr none
        | "kotlin/time/Duration", "getInWholeNanoseconds-impl", "(J)J", v :: rest =>
          match v.asI64? with
          | some lv =>
            let ns := (Model.Duration.mk lv.toInt64).inWholeNanoseconds
            .inl (some { st with pc := st.pc + 1, stack := .i64 ns.toUInt64 :: rest })
          | none => .inr none
        | "kotlin/time/Duration", "plus-LRDsOJo", "(JJ)J", b :: a :: rest =>
          match a.asI64?, b.asI64? with
          | some la, some lb =>
            match Model.Duration.plus? ⟨la.toInt64⟩ ⟨lb.toInt64⟩ with
            | some dur => .inl (some { st with pc := st.pc + 1, stack := .i64 dur.rawValue.toUInt64 :: rest })
            | none => .inr none
          | _, _ => .inr none
        | "kotlinx/datetime/InstantKt", "until",
            "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit;Lkotlinx/datetime/TimeZone;)J",
            .ext (.timeZone tz) :: .ext (.timeUnit u) :: .ext (.instant other) :: .ext (.instant start) :: rest =>
          let v := st.heap.untilTz start other u tz
          .inl (some { st with pc := st.pc + 1, stack := .i64 v.toUInt64 :: rest })
        | "kotlinx/datetime/InstantKt", "until",
            "(Lkotlin/time/Instant;Lkotlin/time/Instant;Lkotlinx/datetime/DateTimeUnit$TimeBased;)J",
            .ext (.timeUnit (.timeBased tu)) :: .ext (.instant other) :: .ext (.instant start) :: rest =>
          let v := st.heap.untilTime start other tu
          .inl (some { st with pc := st.pc + 1, stack := .i64 v.toUInt64 :: rest })
        | "kotlinx/datetime/DateTimePeriodKt", "DateTimePeriod$default", _,
            _marker :: maskV :: nsV :: secV :: minV :: hrV :: dayV :: monV :: yrV :: rest =>
          match maskV.asI32?, nsV.asI64?, secV.asI32?, minV.asI32?,
              hrV.asI32?, dayV.asI32?, monV.asI32?, yrV.asI32? with
          | some mask, some ns, some sec, some min, some hr, some day, some mon, some yr =>
            match applyDateTimePeriodDefault mask yr mon day hr min sec ns with
            | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.period p) :: rest })
            | none => .inr none
          | _, _, _, _, _, _, _, _ => .inr none
        | "kotlin/TuplesKt", "to", _, b :: a :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
        | "kotlin/collections/CollectionsKt", "last", _, .heapRef colAddr :: rest =>
          match Jvm.extractListArray? st.jvmHeap colAddr with
          | some elems =>
            if h : 0 < elems.size then
              .inl (some { st with pc := st.pc + 1, stack := elems[elems.size - 1] :: rest })
            else .inr none
          | none => .inr none
        | "androidx/compose/runtime/ComposerKt", "sourceInformation", _, _info :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart", _,
            _info :: _key :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd", _, .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
          let v : UInt32 := if st.heap.composer.traceEnabled then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | "androidx/compose/runtime/ComposerKt", "traceEventStart", _, _s :: _d :: _c :: _k :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "androidx/compose/runtime/SnapshotStateKt", "produceState", _,
            _changed :: .ext .composer :: .ext (.closureRef _) :: initialVal :: rest =>
          let beqV := Jvm.JvmVal.beqVal beqTimeExt
          let (v?, comp1) := Compose.readRememberSlot beqV st.heap.composer
          match v? with
          | some (.ext (.stateRef sid)) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := .ext (.stateRef sid) :: rest
              heap := { st.heap with composer := comp1 }
            })
          | _ =>
            let (sid, comp2) := Compose.allocState comp1 initialVal
            let comp3 := Compose.writeRememberSlot beqV comp2 (.ext (.stateRef sid))
            .inl (some { st with
              pc := st.pc + 1
              stack := .ext (.stateRef sid) :: rest
              heap := { st.heap with composer := comp3 }
            })
        | nCls, method, desc, stackNow =>
          let nArgs := (Jvm.parseMethodParamTags desc).length
          if stackNow.length < nArgs then .inr none
          else
            let popped := stackNow.take nArgs
            let rest := stackNow.drop nArgs
            let fnTag := nCls ++ "." ++ method ++ ":" ++ desc
            match invokeProg st fnTag desc popped.reverse with
            | some (res, st') => .inl (some { st' with pc := st.pc + 1, stack := res :: rest })
            | none => .inr none
      stepInvokeInterface := fun st cls method desc =>
        match stepComposerInterface st method desc with
        | .inl (some st') => .inl (some st')
        | .inl none => .inr none
        | .inr (some res) => .inr (some res)
        | .inr none =>
          match cls, method, st.stack with
          | "kotlin/time/Clock", "now", .ext (.clock _) :: rest =>
            let ns := st.heap.clockNow st.heap.clockReads
            let hp' := { st.heap with clockReads := st.heap.clockReads + 1 }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.instant ns) :: rest, heap := hp' })
          | "androidx/compose/runtime/State", "getValue", .ext (.stateRef sid) :: rest =>
            match Compose.readState st.heap.composer sid with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | _, _, _ => .inr none
    }

/-- Default leaf hooks for methods without nested `PeriodUntilKt` calls. -/
def timeHooks : Jvm.JvmHooks TimeExt TimeHeap :=
  mkTimeHooks (fun _ => none) 4 64

abbrev runJvm (fuel : Nat) (prog : List JvmInstr) (st : JvmState) : Option JvmVal :=
  Jvm.runJvm timeHooks fuel prog st

abbrev runJvmRes (fuel : Nat) (prog : List JvmInstr) (st : JvmState) : Option (JvmVal × JvmState) :=
  Jvm.runJvmRes timeHooks fuel prog st

end TimeUtil.JvmVerification
