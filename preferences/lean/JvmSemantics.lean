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
import models.PreferencesModel

namespace Preferences.JvmVerification

export Jvm (JvmInstr setLocal)

open Preferences.Model

/-- Pure model of a `SessionValue<T>` in `:preferences`. -/
structure PrefSessionValue (α : Type) where
  sessionId : String
  valueId : String
  value : α
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `PreferencesProto`. -/
structure PreferencesProtoModel where
  algorithm : AlgorithmProtoModel := .unknown
  currentShapeType : CurrentShapeTypeProtoModel := .unknown
  roundRectangle : Option RoundRectangleModel := none
  roundRectangleSessionId : Option String := none
  roundRectangleValueId : Option String := none
  darkThemeConfig : DarkThemeConfigProtoModel := .unknown
  quickAccessSettings : List QuickAccessSettingProtoModel := []
  disableAGSL : Bool := false
  disableOpenGL : Bool := false
  doNotKeepProcess : Bool := false
  touchToolConfig : ToolConfigProtoModel := .unknown
  stylusToolConfig : ToolConfigProtoModel := .unknown
  mouseToolConfig : ToolConfigProtoModel := .unknown
  completedClipboardWatchingOnboarding : Bool := false
  enableClipboardWatching : Bool := false
  synchronizePatternCollectionsOnMeteredNetwork : Bool := false
  syncPeriod : Option String := none
  syncPeriodSessionId : Option String := none
  syncPeriodValueId : Option String := none
  enableWindowShapeClipping : Bool := false
  pruningPeriod : Option String := none
  pruningPeriodSessionId : Option String := none
  pruningPeriodValueId : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `LoadedComposeLifePreferences`. -/
structure LoadedPrefsModel where
  quickAccessSettings : List QuickAccessSettingModel
  algorithmChoice : AlgorithmTypeModel
  currentShapeType : CurrentShapeTypeModel
  roundRectangleSessionValue : PrefSessionValue RoundRectangleModel
  darkThemeConfig : DarkThemeConfigModel
  disableAGSL : Bool
  disableOpenGL : Bool
  doNotKeepProcess : Bool
  touchToolConfig : ToolConfigModel
  stylusToolConfig : ToolConfigModel
  mouseToolConfig : ToolConfigModel
  completedClipboardWatchingOnboarding : Bool
  enableClipboardWatching : Bool
  synchronizePatternCollectionsOnMeteredNetwork : Bool
  syncPeriodSessionValue : PrefSessionValue String
  enableWindowShapeClipping : Bool
  pruningPeriodSessionValue : PrefSessionValue String
  deriving DecidableEq, Repr, Inhabited

/-- Domain-specific JVM extension values for `:preferences`. -/
inductive PrefExt where
  | rr (r : RoundRectangleModel)
  | rrProto (r : RoundRectangleModel)
  | tool (t : ToolConfigModel)
  | toolProto (t : ToolConfigProtoModel)
  | alg (a : AlgorithmTypeModel)
  | algProto (a : AlgorithmProtoModel)
  | shapeType (c : CurrentShapeTypeModel)
  | shapeTypeProto (c : CurrentShapeTypeProtoModel)
  | dark (d : DarkThemeConfigModel)
  | darkProto (d : DarkThemeConfigProtoModel)
  | qa (q : QuickAccessSettingModel)
  | qaProto (q : QuickAccessSettingProtoModel)
  | qaList (xs : List QuickAccessSettingProtoModel)
  | qaSet (xs : List QuickAccessSettingProtoModel)
  | qaModelSet (xs : List QuickAccessSettingModel)
  | qaProtoIter (xs : List QuickAccessSettingProtoModel)
  | period (s : String)
  | periodProto (s : String)
  | periodCompanion
  | uuid (s : String)
  | uuidProto (s : String)
  | uuidCompanion
  | svRR (sv : PrefSessionValue RoundRectangleModel)
  | svPeriod (sv : PrefSessionValue String)
  | prefsProto (p : PreferencesProtoModel)
  | loadedPrefs (l : LoadedPrefsModel)
  deriving DecidableEq, Repr, Inhabited

abbrev PVal := Jvm.JvmVal PrefExt
abbrev PState := Jvm.JvmState PrefExt Unit

def initPrefJvmState (slots : List (Nat × PVal)) (jh : Jvm.JvmHeap PrefExt := {}) : PState :=
  Jvm.initJvmState slots (.i32 0) () jh

/-- Exact JVM `Float.compare(a, b) == 0` equality used by Kotlin `data class` `equals` on `Float` fields:
collapses all NaN bit-patterns to equal and distinguishes `-0.0f` from `+0.0f`. -/
def float32JavaEq (a b : Float32) : Bool :=
  (a.isNaN && b.isNaN) || a.toBits == b.toBits

/-- Exact Kotlin `data class CurrentShape.RoundRectangle.equals` semantics. -/
def rrJavaEq (a b : RoundRectangleModel) : Bool :=
  float32JavaEq a.sizeFraction b.sizeFraction && float32JavaEq a.cornerFraction b.cornerFraction

/-- Exact Kotlin `data class SessionValue<CurrentShape.RoundRectangle>.equals` semantics. -/
def svRRJavaEq (a b : PrefSessionValue RoundRectangleModel) : Bool :=
  a.sessionId == b.sessionId && a.valueId == b.valueId && rrJavaEq a.value b.value

@[simp] theorem float32JavaEq_refl (a : Float32) : float32JavaEq a a = true := by
  simp [float32JavaEq]

@[simp] theorem rrJavaEq_refl (a : RoundRectangleModel) : rrJavaEq a a = true := by
  simp [rrJavaEq]

@[simp] theorem svRRJavaEq_refl (a : PrefSessionValue RoundRectangleModel) : svRRJavaEq a a = true := by
  simp [svRRJavaEq]

/-- Structural `Object.equals` on `PrefExt` for `Intrinsics.areEqual`: whitelists exact Kotlin `data class`
/ value types, enums, and singletons (using `Float.compare` semantics for `RoundRectangle` / `svRR`);
fails closed (`false`) on `Iterator` (`.qaProtoIter`), order-sensitive `Set` wrappers (`.qaSet`, `.qaModelSet`),
and Wire proto / `LoadedComposeLifePreferences` structs (`.rrProto`, `.periodProto`, `.uuidProto`, `.prefsProto`, `.loadedPrefs`). -/
def prefBeqExt : PrefExt → PrefExt → Bool
  | .rr a, .rr b => rrJavaEq a b
  | .tool a, .tool b => a == b
  | .toolProto a, .toolProto b => a == b
  | .alg a, .alg b => a == b
  | .algProto a, .algProto b => a == b
  | .shapeType a, .shapeType b => a == b
  | .shapeTypeProto a, .shapeTypeProto b => a == b
  | .dark a, .dark b => a == b
  | .darkProto a, .darkProto b => a == b
  | .qa a, .qa b => a == b
  | .qaProto a, .qaProto b => a == b
  | .qaList a, .qaList b => a == b
  | .period a, .period b => a == b
  | .periodCompanion, .periodCompanion => true
  | .uuid a, .uuid b => a == b
  | .uuidCompanion, .uuidCompanion => true
  | .svRR a, .svRR b => svRRJavaEq a b
  | .svPeriod a, .svPeriod b => a == b
  | _, _ => false

def prefIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "java/util/ArrayList", "java/util/List" => true
  | "java/util/ArrayList", "java/util/Collection" => true
  | "java/util/ArrayList", "java/lang/Iterable" => true
  | "java/util/ArrayList", "java/lang/Object" => true
  | "com/alexvanyo/composelife/preferences/PreferencesProtoTransform", "java/lang/Object" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

/-- ASCII decimal digit predicate (`'0'`..`'9'`). -/
def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

/-- Positive ASCII decimal digit predicate (`'1'`..`'9'`). -/
def isPosAsciiDigit (c : Char) : Bool :=
  '1' ≤ c && c ≤ '9'

/-- Consume leading ASCII decimal digits, accumulating a `Nat`. -/
def takeDigitsAux (acc : Nat) : List Char → Nat × List Char
  | c :: rest =>
    if isAsciiDigit c then
      takeDigitsAux (acc * 10 + (c.toNat - '0'.toNat)) rest
    else
      (acc, c :: rest)
  | [] => (acc, [])

/-- Parse a positive integer with no leading zero, bounded above by `maxVal`. -/
def parseCanonicalPosNat (maxVal : Nat) : List Char → Option (Nat × List Char)
  | c :: rest =>
    if isPosAsciiDigit c then
      let (n, rem) := takeDigitsAux (c.toNat - '0'.toNat) rest
      if n ≤ maxVal then some (n, rem) else none
    else none
  | [] => none

/-- Parse an optional `<1..maxVal><designator>` component. -/
def parseOptComp (maxVal : Nat) (desig : Char) (cs : List Char) : Bool × List Char :=
  match parseCanonicalPosNat maxVal cs with
  | some (_, d :: rem) => if d == desig then (true, rem) else (false, cs)
  | _ => (false, cs)

/-- Parse a 9-digit fractional-second sequence containing at least one non-zero digit
(matching `kotlinx.datetime.DateTimePeriod.toString`'s `padStart(9, '0')` formatting). -/
def isValidNanoFrac9 (cs : List Char) : Bool :=
  cs.length == 9 && cs.all isAsciiDigit && cs.any (fun c => c != '0')

/-- Parse canonical seconds (`<1..59>S`, `0.<9-digit non-zero>S`, or `<1..59>.<9-digit non-zero>S`). -/
def parseCanonicalSeconds (cs : List Char) : Bool × List Char :=
  match cs with
  | '0' :: '.' :: rest =>
    let frac := rest.take 9
    match rest.drop 9 with
    | 'S' :: rem => if isValidNanoFrac9 frac then (true, rem) else (false, cs)
    | _ => (false, cs)
  | _ =>
    match parseCanonicalPosNat 59 cs with
    | some (_, 'S' :: rem) => (true, rem)
    | some (_, '.' :: rest) =>
      let frac := rest.take 9
      match rest.drop 9 with
      | 'S' :: rem => if isValidNanoFrac9 frac then (true, rem) else (false, cs)
      | _ => (false, cs)
    | _ => (false, cs)

/-- Canonical ISO-8601 duration/period predicate matching `kotlinx.datetime.DateTimePeriod`:
every accepted string `s` is accepted by `DateTimePeriod.parse(s)` without overflow and round-trips
identically through `DateTimePeriod.toString()` (`DateTimePeriod.parse(s).toString() == s`). -/
def isCanonicalIsoPeriod (s : String) : Bool :=
  if s == "P0D" then
    true
  else
    let body := match s.toList with
      | '-' :: 'P' :: rest => some rest
      | 'P' :: rest => some rest
      | _ => none
    match body with
    | none => false
    | some cs0 =>
      let (hasY, cs1) := parseOptComp 100000000 'Y' cs0
      let (hasMo, cs2) := parseOptComp 11 'M' cs1
      let (hasD, cs3) := parseOptComp 1000000000 'D' cs2
      let hasDate := hasY || hasMo || hasD
      match cs3 with
      | [] => hasDate
      | 'T' :: cs4 =>
        let (hasH, cs5) := parseOptComp 1000000 'H' cs4
        let (hasMi, cs6) := parseOptComp 59 'M' cs5
        let (hasS, cs7) := parseCanonicalSeconds cs6
        (hasH || hasMi || hasS) && cs7.isEmpty
      | _ => false

private def parseSignedNatPart : List Char → Option (Int × Nat × List Char)
  | '+' :: c :: rest =>
    if isAsciiDigit c then
      let (n, rem) := takeDigitsAux (c.toNat - '0'.toNat) rest
      some (1, n, rem)
    else none
  | '-' :: c :: rest =>
    if isAsciiDigit c then
      let (n, rem) := takeDigitsAux (c.toNat - '0'.toNat) rest
      some (-1, n, rem)
    else none
  | c :: rest =>
    if isAsciiDigit c then
      let (n, rem) := takeDigitsAux (c.toNat - '0'.toNat) rest
      some (1, n, rem)
    else none
  | [] => none

private def takeFracDigits (count : Nat) (acc : Nat) : List Char → Option (Nat × List Char)
  | c :: rest =>
    if isAsciiDigit c then
      if count < 9 then
        takeFracDigits (count + 1) (acc * 10 + (c.toNat - '0'.toNat)) rest
      else
        none
    else if count == 0 then
      none
    else
      some (acc * (10 ^ (9 - count)), c :: rest)
  | [] =>
    if count == 0 then none
    else some (acc * (10 ^ (9 - count)), [])

private def inInt32Bounds (v : Int) : Bool :=
  decide (-2147483648 ≤ v ∧ v ≤ 2147483647)

private def inInt64Bounds (v : Int) : Bool :=
  decide (-9223372036854775808 ≤ v ∧ v ≤ 9223372036854775807)

private def pad9Nat (n : Nat) : String :=
  let s := toString n
  String.ofList (List.replicate (9 - s.length) '0') ++ s

private def formatNormalizedIsoPeriod (totalMonths days totalNanos : Int) : String :=
  if totalMonths == 0 && days == 0 && totalNanos == 0 then
    "P0D"
  else
    let allNonPos := decide (totalMonths ≤ 0 ∧ days ≤ 0 ∧ totalNanos ≤ 0)
    let (pref, tm, d, tn) :=
      if allNonPos then ("-", -totalMonths, -days, -totalNanos)
      else ("", totalMonths, days, totalNanos)
    let years := tm.tdiv 12
    let months := tm.tmod 12
    let hours := tn.tdiv 3600000000000
    let rem1 := tn.tmod 3600000000000
    let minutes := rem1.tdiv 60000000000
    let rem2 := rem1.tmod 60000000000
    let seconds := rem2.tdiv 1000000000
    let nanos := rem2.tmod 1000000000
    let datePart :=
      (if years != 0 then s!"{years}Y" else "") ++
      (if months != 0 then s!"{months}M" else "") ++
      (if d != 0 then s!"{d}D" else "")
    let secPart :=
      if seconds == 0 && nanos == 0 then ""
      else if nanos == 0 then s!"{seconds}S"
      else if seconds == 0 && nanos < 0 then s!"-0.{pad9Nat nanos.natAbs}S"
      else s!"{seconds}.{pad9Nat nanos.natAbs}S"
    let timePart :=
      (if hours != 0 then s!"{hours}H" else "") ++
      (if minutes != 0 then s!"{minutes}M" else "") ++
      secPart
    pref ++ "P" ++ datePart ++ (if timePart.isEmpty then "" else "T" ++ timePart)

private def parseIsoCompsAux :
    Nat → Int → Bool → Nat → Bool → Bool → Int → Int → Int → List Char → Option String
  | 0, _, _, _, _, _, _, _, _, _ => none
  | _ + 1, _, inTime, _, hasAny, hasTimeAny, tm, d, tn, [] =>
    if hasAny && (!inTime || hasTimeAny) then
      some (formatNormalizedIsoPeriod tm d tn)
    else
      none
  | fuel + 1, overallSgn, inTime, _, hasAny, _, tm, d, tn, 'T' :: rest =>
    if !inTime then
      parseIsoCompsAux fuel overallSgn true 4 hasAny false tm d tn rest
    else
      none
  | fuel + 1, overallSgn, inTime, minRank, _, _, tm, d, tn, cs =>
    match parseSignedNatPart cs with
    | none => none
    | some (compSgn, intVal, rem) =>
      if intVal > 9223372036854775807 then none
      else
        let sgn : Int := overallSgn * compSgn
        let iv : Int := Int.ofNat intVal
        if !inTime then
          match rem with
          | 'Y' :: rest =>
            let tm' := tm + sgn * (iv * 12)
            if minRank ≤ 0 && inInt32Bounds tm' then
              parseIsoCompsAux fuel overallSgn false 1 true false tm' d tn rest
            else none
          | 'M' :: rest =>
            let tm' := tm + sgn * iv
            if minRank ≤ 1 && inInt32Bounds tm' then
              parseIsoCompsAux fuel overallSgn false 2 true false tm' d tn rest
            else none
          | 'W' :: rest =>
            let d' := d + sgn * (iv * 7)
            if minRank ≤ 2 && inInt32Bounds d' then
              parseIsoCompsAux fuel overallSgn false 3 true false tm d' tn rest
            else none
          | 'D' :: rest =>
            let d' := d + sgn * iv
            if minRank ≤ 3 && inInt32Bounds d' then
              parseIsoCompsAux fuel overallSgn false 4 true false tm d' tn rest
            else none
          | _ => none
        else
          match rem with
          | 'H' :: rest =>
            let tn' := tn + sgn * (iv * 3600000000000)
            if minRank ≤ 4 && inInt64Bounds tn' then
              parseIsoCompsAux fuel overallSgn true 5 true true tm d tn' rest
            else none
          | 'M' :: rest =>
            let tn' := tn + sgn * (iv * 60000000000)
            if minRank ≤ 5 && inInt64Bounds tn' then
              parseIsoCompsAux fuel overallSgn true 6 true true tm d tn' rest
            else none
          | 'S' :: rest =>
            let tn' := tn + sgn * (iv * 1000000000)
            if minRank ≤ 6 && inInt64Bounds tn' then
              parseIsoCompsAux fuel overallSgn true 7 true true tm d tn' rest
            else none
          | '.' :: fracRest | ',' :: fracRest =>
            if minRank ≤ 6 then
              match takeFracDigits 0 0 fracRest with
              | some (fracNanos, 'S' :: rest) =>
                let tn' := tn + sgn * (iv * 1000000000 + Int.ofNat fracNanos)
                if inInt64Bounds tn' then
                  parseIsoCompsAux fuel overallSgn true 7 true true tm d tn' rest
                else none
              | _ => none
            else none
          | _ => none

/-- Faithful ISO-8601 parser for `kotlinx.datetime.DateTimePeriod.parse(s)` covering both
canonical and non-canonical durations (weeks `W`, carrying `P12M`/`PT60S`, fractional seconds
`PT0.5S`, zero periods `P0D`, explicit `+` signs, etc.), returning the normalized `toString()` form. -/
def parseNonCanonicalIsoPeriod? (s : String) : Option String :=
  match s.toList with
  | '+' :: 'P' :: rest => parseIsoCompsAux (rest.length + 1) 1 false 0 false false 0 0 0 rest
  | '-' :: 'P' :: rest => parseIsoCompsAux (rest.length + 1) (-1) false 0 false false 0 0 0 rest
  | 'P' :: rest => parseIsoCompsAux (rest.length + 1) 1 false 0 false false 0 0 0 rest
  | _ => none

/-- Full parser for `kotlinx.datetime.DateTimePeriod.parse(s)`: canonical inputs round-trip
identically; non-canonical valid ISO-8601 inputs normalize to `toString()`; invalid inputs return `none`. -/
def parseIsoPeriod? (s : String) : Option String :=
  if isCanonicalIsoPeriod s then some s
  else parseNonCanonicalIsoPeriod? s

/-- Sound validity predicate for `kotlinx.datetime.DateTimePeriod.parse(s)`. -/
def isValidIsoPeriod (s : String) : Bool :=
  (parseIsoPeriod? s).isSome

theorem parseIsoPeriod?_of_isCanonicalIsoPeriod (s : String) (h : isCanonicalIsoPeriod s = true) :
    parseIsoPeriod? s = some s := by
  simp [parseIsoPeriod?, h]

theorem parseIsoPeriod?_eq_none_of_invalid {s : String} (h : isValidIsoPeriod s = false) :
    parseIsoPeriod? s = none := by
  unfold isValidIsoPeriod at h
  cases hp : parseIsoPeriod? s with
  | none => rfl
  | some _ => simp [hp] at h

/-- Canonical lowercase hexadecimal digit predicate (`'0'`..`'9'`, `'a'`..`'f'`). -/
def isLowerHexDigitChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Case-insensitive hexadecimal digit predicate (`'0'`..`'9'`, `'a'`..`'f'`, `'A'`..`'F'`). -/
def isHexDigitChar (c : Char) : Bool :=
  isLowerHexDigitChar c || ('A' ≤ c && c ≤ 'F')

def toLowerHexChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'F' then Char.ofNat (c.toNat + 32) else c

def isValidUuidChars : Nat → List Char → Bool
  | _, [] => true
  | i, c :: rest =>
    (if i == 8 || i == 13 || i == 18 || i == 23 then c == '-' else isLowerHexDigitChar c) &&
    isValidUuidChars (i + 1) rest

def isValidHyphenatedUuidChars : Nat → List Char → Bool
  | _, [] => true
  | i, c :: rest =>
    (if i == 8 || i == 13 || i == 18 || i == 23 then c == '-' else isHexDigitChar c) &&
    isValidHyphenatedUuidChars (i + 1) rest

/-- Canonical lowercase 36-char hyphenated UUID predicate (`8-4-4-4-12` lowercase hex),
so `kotlin.uuid.Uuid.parse(s).toString() == s` holds on the real JVM for every accepted string. -/
def isCanonicalUuid (s : String) : Bool :=
  let cs := s.toList
  cs.length == 36 && isValidUuidChars 0 cs

/-- Faithful parser for `kotlin.uuid.Uuid.parse(s)`: accepts BOTH 36-char hex-and-dash
(case-insensitive) and 32-char hex (case-insensitive), normalizing to canonical lowercase
`8-4-4-4-12`, and returning `none` iff `Uuid.parse(s)` throws `IllegalArgumentException`. -/
def parseUuid? (s : String) : Option String :=
  let cs := s.toList
  if cs.length == 36 && isValidHyphenatedUuidChars 0 cs then
    some (String.ofList (cs.map toLowerHexChar))
  else if cs.length == 32 && cs.all isHexDigitChar then
    let lower := cs.map toLowerHexChar
    let p1 := lower.take 8
    let p2 := (lower.drop 8).take 4
    let p3 := (lower.drop 12).take 4
    let p4 := (lower.drop 16).take 4
    let p5 := lower.drop 20
    some (String.ofList (p1 ++ ['-'] ++ p2 ++ ['-'] ++ p3 ++ ['-'] ++ p4 ++ ['-'] ++ p5))
  else
    none

/-- Sound validity predicate for `kotlin.uuid.Uuid.parse(s)`. -/
def isValidUuid (s : String) : Bool :=
  (parseUuid? s).isSome

private theorem isValidHyphenatedUuidChars_of_canonical :
    ∀ (i : Nat) (cs : List Char), isValidUuidChars i cs = true →
      isValidHyphenatedUuidChars i cs = true ∧ cs.map toLowerHexChar = cs
  | _, [], _ => ⟨rfl, rfl⟩
  | i, c :: rest, h => by
    simp only [isValidUuidChars, Bool.and_eq_true] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hrest1, hrest2⟩ := isValidHyphenatedUuidChars_of_canonical (i + 1) rest hrest
    have hpair : (if i == 8 || i == 13 || i == 18 || i == 23 then c == '-' else isHexDigitChar c) = true ∧
        toLowerHexChar c = c := by
      split at hc
      · rename_i hdash
        simp only [hdash, ↓reduceIte]
        have hceq : c = '-' := beq_iff_eq.mp hc
        subst hceq
        exact ⟨rfl, rfl⟩
      · rename_i hnd
        simp only [hnd, Bool.false_eq_true, ↓reduceIte]
        refine ⟨by simp [isHexDigitChar, hc], ?_⟩
        unfold toLowerHexChar
        unfold isLowerHexDigitChar at hc
        have hnotUpper : ¬ ('A' ≤ c ∧ c ≤ 'F') := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
          intro ⟨h1, h2⟩
          have h9 : '9'.val.toNat = 57 := rfl
          have hA : 'A'.val.toNat = 65 := rfl
          have hF : 'F'.val.toNat = 70 := rfl
          have ha0 : 'a'.val.toNat = 97 := rfl
          rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp only [Char.le_def, UInt32.le_iff_toNat_le] at ha hb h1 h2 <;>
            omega
        simp [hnotUpper]
    exact ⟨by unfold isValidHyphenatedUuidChars; rw [hpair.1, hrest1]; rfl, by simp [hpair.2, hrest2]⟩

theorem parseUuid?_of_isCanonicalUuid (s : String) (h : isCanonicalUuid s = true) :
    parseUuid? s = some s := by
  unfold isCanonicalUuid at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hlen, hchars⟩ := h
  obtain ⟨hhyp, hmap⟩ := isValidHyphenatedUuidChars_of_canonical 0 s.toList hchars
  unfold parseUuid?
  simp [hlen, hhyp, hmap, String.ofList_toList]

theorem parseUuid?_eq_none_of_invalid {s : String} (h : isValidUuid s = false) :
    parseUuid? s = none := by
  unfold isValidUuid at h
  cases hp : parseUuid? s with
  | none => rfl
  | some _ => simp [hp] at h

theorem isValidIsoPeriod_examples :
    parseIsoPeriod? "PT0S" = some "P0D" ∧
    parseIsoPeriod? "PT24H" = some "PT24H" ∧
    parseIsoPeriod? "P1Y2M3DT4H5M6S" = some "P1Y2M3DT4H5M6S" ∧
    parseIsoPeriod? "-PT1H30M0.000000005S" = some "-PT1H30M0.000000005S" ∧
    parseIsoPeriod? "P1W" = some "P7D" ∧
    parseIsoPeriod? "P12M" = some "P1Y" ∧
    parseIsoPeriod? "PT60M" = some "PT1H" ∧
    parseIsoPeriod? "PT60S" = some "PT1M" ∧
    parseIsoPeriod? "PT0.5S" = some "PT0.500000000S" ∧
    parseIsoPeriod? "P0D" = some "P0D" ∧
    parseIsoPeriod? "+PT1H" = some "PT1H" ∧
    isValidIsoPeriod "" = false ∧
    isValidIsoPeriod "P+++" = false ∧
    isValidIsoPeriod "P123" = false ∧
    isValidIsoPeriod "PTT" = false ∧
    isValidIsoPeriod "P" = false ∧
    isValidIsoPeriod "PT" = false := by
  decide

theorem isValidUuid_examples :
    parseUuid? "01234567-89ab-cdef-0123-456789abcdef" = some "01234567-89ab-cdef-0123-456789abcdef" ∧
    parseUuid? "01234567-89AB-CDEF-0123-456789ABCDEF" = some "01234567-89ab-cdef-0123-456789abcdef" ∧
    parseUuid? "0123456789abcdef0123456789abcdef" = some "01234567-89ab-cdef-0123-456789abcdef" ∧
    parseUuid? "0123456789ABCDEF0123456789ABCDEF" = some "01234567-89ab-cdef-0123-456789abcdef" ∧
    isValidUuid "" = false ∧
    isValidUuid "not-a-uuid" = false := by
  decide

/-- Signed 32-bit two's-complement conversion matching JVM `int`. -/
private def signedInt32 (x : UInt32) : Int :=
  if x.toNat < 2147483648 then Int.ofNat x.toNat
  else Int.ofNat x.toNat - 4294967296

/-- Signed 64-bit two's-complement conversion matching JVM `long`. -/
private def signedInt64 (x : UInt64) : Int :=
  if x.toNat < 9223372036854775808 then Int.ofNat x.toNat
  else Int.ofNat x.toNat - 18446744073709551616

/-- Format a 7-field `DateTimePeriod(years, months, days, hours, minutes, seconds, nanoseconds)` as a
normalized ISO-8601 period string matching `kotlinx.datetime.DateTimePeriod` (`totalMonths` / `days` /
`totalNanos` bounds checks, carry normalization, and 9-digit zero-padded fractional seconds). -/
def formatIsoDateTimePeriod (y mo d h mi s : UInt32) (ns : UInt64) : Option String :=
  let totalMonths : Int := signedInt32 y * 12 + signedInt32 mo
  let daysInt : Int := signedInt32 d
  let totalNanos : Int :=
    signedInt32 h * 3600000000000 +
    signedInt32 mi * 60000000000 +
    signedInt32 s * 1000000000 +
    signedInt64 ns
  if inInt32Bounds totalMonths && inInt32Bounds daysInt && inInt64Bounds totalNanos then
    some (formatNormalizedIsoPeriod totalMonths daysInt totalNanos)
  else
    none

def optRRToVal : Option RoundRectangleModel → PVal
  | none => .null
  | some r => .ext (.rrProto r)

def optPeriodToVal : Option String → PVal
  | none => .null
  | some s => .ext (.periodProto s)

def optUuidToVal : Option String → PVal
  | none => .null
  | some s => .ext (.uuidProto s)

def optSvRRToVal : Option (PrefSessionValue RoundRectangleModel) → PVal
  | none => .null
  | some sv => .ext (.svRR sv)

def optSvPeriodToVal : Option (PrefSessionValue String) → PVal
  | none => .null
  | some sv => .ext (.svPeriod sv)

def qaProtoOrdinal : QuickAccessSettingProtoModel → UInt32
  | .unknown => 0
  | .algorithmImplementation => 1
  | .darkThemeConfig => 2
  | .cellShapeConfig => 3
  | .disableAGSL => 4
  | .disableOpenGL => 5
  | .doNotKeepProcess => 6
  | .enableClipboardWatching => 7
  | .clipboardWatchingOnboardingCompleted => 8
  | .synchronizePatternCollectionsOnMeteredNetwork => 9
  | .patternCollectionsSynchronizationPeriod => 10
  | .enableWindowShapeClipping => 11
  | .cellStatePruningPeriod => 12

def algProtoOrdinal : AlgorithmProtoModel → UInt32
  | .unknown => 0
  | .default => 1
  | .naive => 2
  | .hashLife => 3
  | .leanHashLife => 4
  | .flatLeanHashLife => 5

def shapeTypeProtoOrdinal : CurrentShapeTypeProtoModel → UInt32
  | .unknown => 0
  | .roundRectangle => 1

def darkProtoOrdinal : DarkThemeConfigProtoModel → UInt32
  | .unknown => 0
  | .system => 1
  | .light => 2
  | .dark => 3

def toolProtoOrdinal : ToolConfigProtoModel → UInt32
  | .unknown => 0
  | .pan => 1
  | .draw => 2
  | .erase => 3
  | .select => 4
  | .none => 5

/-- Static `$WhenMappings` switch arrays for `DefaultComposeLifePreferencesKt`.
    `DefaultComposeLifePreferencesKt$WhenMappings.<clinit>` uses JVM `try`/`catch NoSuchFieldError`
    exception handlers (outside `jvm-lean`'s exception-free subset), so these arrays are modeled here
    and asserted against the live JVM class via reflection in `PreferencesVerificationTests`. -/
def prefWhenMappingsHeap : Jvm.JvmHeap PrefExt :=
  { objects := #[
      .intArray #[13, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
      .intArray #[1, 2, 6, 3, 4, 5],
      .intArray #[1, 2],
      .intArray #[1, 2, 4, 3],
      .intArray #[1, 2, 3, 4, 5, 6]
    ],
    statics := [
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$0", .heapRef 0),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$1", .heapRef 1),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$2", .heapRef 2),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$3", .heapRef 3),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$4", .heapRef 4)
    ] }

def bitClear (mask : UInt32) (bit : UInt32) : Bool :=
  (mask &&& ((1 : UInt32) <<< bit)) == 0

/-- Fail-closed model of `PreferencesProto.copy$default`: returns `none` on any null non-nullable
parameter, type mismatch when `bitClear mask i = true`, or unmodeled `unknownFields` (bit 23). -/
def applyPrefsCopyDefault (p : PreferencesProtoModel)
    (vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl vNoKeep
     vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
     vWinClip vPruneP vPruneSess vPruneVal _vUnknown : PVal) (mask : UInt32) :
    Option PreferencesProtoModel :=
  let m0 := mask.toNat
  let b0 := m0 % 2 == 0; let m1 := m0 / 2
  let b1 := m1 % 2 == 0; let m2 := m1 / 2
  let b2 := m2 % 2 == 0; let m3 := m2 / 2
  let b3 := m3 % 2 == 0; let m4 := m3 / 2
  let b4 := m4 % 2 == 0; let m5 := m4 / 2
  let b5 := m5 % 2 == 0; let m6 := m5 / 2
  let b6 := m6 % 2 == 0; let m7 := m6 / 2
  let b7 := m7 % 2 == 0; let m8 := m7 / 2
  let b8 := m8 % 2 == 0; let m9 := m8 / 2
  let b9 := m9 % 2 == 0; let m10 := m9 / 2
  let b10 := m10 % 2 == 0; let m11 := m10 / 2
  let b11 := m11 % 2 == 0; let m12 := m11 / 2
  let b12 := m12 % 2 == 0; let m13 := m12 / 2
  let b13 := m13 % 2 == 0; let m14 := m13 / 2
  let b14 := m14 % 2 == 0; let m15 := m14 / 2
  let b15 := m15 % 2 == 0; let m16 := m15 / 2
  let b16 := m16 % 2 == 0; let m17 := m16 / 2
  let b17 := m17 % 2 == 0; let m18 := m17 / 2
  let b18 := m18 % 2 == 0; let m19 := m18 / 2
  let b19 := m19 % 2 == 0; let m20 := m19 / 2
  let b20 := m20 % 2 == 0; let m21 := m20 / 2
  let b21 := m21 % 2 == 0; let m22 := m21 / 2
  let b22 := m22 % 2 == 0; let m23 := m22 / 2
  let b23 := m23 % 2 == 0
  let ok : Bool :=
    (!b0 || match vAlg with | .ext (.algProto _) => true | _ => false) &&
    (!b1 || match vShape with | .ext (.shapeTypeProto _) => true | _ => false) &&
    (!b2 || match vRR with | .null | .ext (.rrProto _) => true | _ => false) &&
    (!b3 || match vRRSess with | .null | .ext (.uuidProto _) => true | _ => false) &&
    (!b4 || match vRRVal with | .null | .ext (.uuidProto _) => true | _ => false) &&
    (!b5 || match vDark with | .ext (.darkProto _) => true | _ => false) &&
    (!b6 || match vQA with | .ext (.qaList _) => true | _ => false) &&
    (!b7 || vDisAgsl.asI32?.isSome) &&
    (!b8 || vDisGl.asI32?.isSome) &&
    (!b9 || vNoKeep.asI32?.isSome) &&
    (!b10 || match vTouch with | .ext (.toolProto _) => true | _ => false) &&
    (!b11 || match vStylus with | .ext (.toolProto _) => true | _ => false) &&
    (!b12 || match vMouse with | .ext (.toolProto _) => true | _ => false) &&
    (!b13 || vOnb.asI32?.isSome) &&
    (!b14 || vClip.asI32?.isSome) &&
    (!b15 || vSyncMet.asI32?.isSome) &&
    (!b16 || match vSyncP with | .null | .ext (.periodProto _) => true | _ => false) &&
    (!b17 || match vSyncSess with | .null | .ext (.uuidProto _) => true | _ => false) &&
    (!b18 || match vSyncVal with | .null | .ext (.uuidProto _) => true | _ => false) &&
    (!b19 || vWinClip.asI32?.isSome) &&
    (!b20 || match vPruneP with | .null | .ext (.periodProto _) => true | _ => false) &&
    (!b21 || match vPruneSess with | .null | .ext (.uuidProto _) => true | _ => false) &&
    (!b22 || match vPruneVal with | .null | .ext (.uuidProto _) => true | _ => false) &&
    (!b23)
  if !ok then
    none
  else
    some {
      algorithm := if b0 then match vAlg with | .ext (.algProto a) => a | _ => p.algorithm else p.algorithm
      currentShapeType := if b1 then match vShape with | .ext (.shapeTypeProto c) => c | _ => p.currentShapeType else p.currentShapeType
      roundRectangle := if b2 then match vRR with | .ext (.rrProto r) => some r | _ => none else p.roundRectangle
      roundRectangleSessionId := if b3 then match vRRSess with | .ext (.uuidProto s) => some s | _ => none else p.roundRectangleSessionId
      roundRectangleValueId := if b4 then match vRRVal with | .ext (.uuidProto s) => some s | _ => none else p.roundRectangleValueId
      darkThemeConfig := if b5 then match vDark with | .ext (.darkProto d) => d | _ => p.darkThemeConfig else p.darkThemeConfig
      quickAccessSettings := if b6 then match vQA with | .ext (.qaList xs) => xs | _ => p.quickAccessSettings else p.quickAccessSettings
      disableAGSL := if b7 then match vDisAgsl.asI32? with | some b => b != 0 | none => p.disableAGSL else p.disableAGSL
      disableOpenGL := if b8 then match vDisGl.asI32? with | some b => b != 0 | none => p.disableOpenGL else p.disableOpenGL
      doNotKeepProcess := if b9 then match vNoKeep.asI32? with | some b => b != 0 | none => p.doNotKeepProcess else p.doNotKeepProcess
      touchToolConfig := if b10 then match vTouch with | .ext (.toolProto t) => t | _ => p.touchToolConfig else p.touchToolConfig
      stylusToolConfig := if b11 then match vStylus with | .ext (.toolProto t) => t | _ => p.stylusToolConfig else p.stylusToolConfig
      mouseToolConfig := if b12 then match vMouse with | .ext (.toolProto t) => t | _ => p.mouseToolConfig else p.mouseToolConfig
      completedClipboardWatchingOnboarding := if b13 then match vOnb.asI32? with | some b => b != 0 | none => p.completedClipboardWatchingOnboarding else p.completedClipboardWatchingOnboarding
      enableClipboardWatching := if b14 then match vClip.asI32? with | some b => b != 0 | none => p.enableClipboardWatching else p.enableClipboardWatching
      synchronizePatternCollectionsOnMeteredNetwork := if b15 then match vSyncMet.asI32? with | some b => b != 0 | none => p.synchronizePatternCollectionsOnMeteredNetwork else p.synchronizePatternCollectionsOnMeteredNetwork
      syncPeriod := if b16 then match vSyncP with | .ext (.periodProto s) => some s | _ => none else p.syncPeriod
      syncPeriodSessionId := if b17 then match vSyncSess with | .ext (.uuidProto s) => some s | _ => none else p.syncPeriodSessionId
      syncPeriodValueId := if b18 then match vSyncVal with | .ext (.uuidProto s) => some s | _ => none else p.syncPeriodValueId
      enableWindowShapeClipping := if b19 then match vWinClip.asI32? with | some b => b != 0 | none => p.enableWindowShapeClipping else p.enableWindowShapeClipping
      pruningPeriod := if b20 then match vPruneP with | .ext (.periodProto s) => some s | _ => none else p.pruningPeriod
      pruningPeriodSessionId := if b21 then match vPruneSess with | .ext (.uuidProto s) => some s | _ => none else p.pruningPeriodSessionId
      pruningPeriodValueId := if b22 then match vPruneVal with | .ext (.uuidProto s) => some s | _ => none else p.pruningPeriodValueId
    }

def getField? (jh : Jvm.JvmHeap PrefExt) (addr : Nat) (field : String) : Option PVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def loadedPrefsInitDesc : String :=
  "(Ljava/util/Set;Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lcom/alexvanyo/composelife/preferences/CurrentShapeType;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;ZZZLcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;ZZZLcom/alexvanyo/composelife/sessionvalue/SessionValue;ZLcom/alexvanyo/composelife/sessionvalue/SessionValue;)V"

def prefsCopyDefaultDesc : String :=
  "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;Ljava/util/List;ZZZLcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;ZZZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;ZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lokio/ByteString;ILjava/lang/Object;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;"

def prefBaseHooks : Jvm.JvmHooks PrefExt Unit where
  beqExt := prefBeqExt
  isSubtypeOf := prefIsSubtypeOf
  checkInstanceOf cls v :=
    match cls, v with
    | "com/alexvanyo/composelife/preferences/CurrentShape", .ext (.rr _) => true
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", .ext (.rr _) => true
    | "com/alexvanyo/composelife/preferences/CurrentShapeType", .ext (.shapeType _) => true
    | "com/alexvanyo/composelife/preferences/AlgorithmType", .ext (.alg _) => true
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig", .ext (.dark _) => true
    | "com/alexvanyo/composelife/preferences/ToolConfig", .ext (.tool _) => true
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting", .ext (.qa _) => true
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", .ext (.qaProto _) => true
    | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", .ext (.rrProto _) => true
    | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto", .ext (.periodProto _) => true
    | "com/alexvanyo/composelife/preferences/proto/UUIDProto", .ext (.uuidProto _) => true
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", .ext (.prefsProto _) => true
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", .ext (.loadedPrefs _) => true
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.svRR _) => true
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.svPeriod _) => true
    | "kotlinx/datetime/DateTimePeriod", .ext (.period _) => true
    | "kotlin/uuid/Uuid", .ext (.uuid _) => true
    | "java/util/List", .ext (.qaList _) => true
    | "java/util/Set", .ext (.qaSet _) => true
    | "java/util/Set", .ext (.qaModelSet _) => true
    | "java/util/Collection", .ext (.qaList _) => true
    | "java/util/Collection", .ext (.qaSet _) => true
    | "java/util/Collection", .ext (.qaModelSet _) => true
    | "java/lang/Iterable", .ext (.qaList _) => true
    | "java/lang/Iterable", .ext (.qaSet _) => true
    | "java/lang/Iterable", .ext (.qaModelSet _) => true
    | "java/util/Iterator", .ext (.qaProtoIter _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "com/alexvanyo/composelife/preferences/CurrentShape", .ext (.rr _) => some v
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", .ext (.rr _) => some v
    | "com/alexvanyo/composelife/preferences/CurrentShapeType", .ext (.shapeType _) => some v
    | "com/alexvanyo/composelife/preferences/AlgorithmType", .ext (.alg _) => some v
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig", .ext (.dark _) => some v
    | "com/alexvanyo/composelife/preferences/ToolConfig", .ext (.tool _) => some v
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting", .ext (.qa _) => some v
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", .ext (.qaProto _) => some v
    | "kotlinx/datetime/DateTimePeriod", .ext (.period _) => some v
    | "java/lang/Iterable", .ext (.qaList _) => some v
    | "java/lang/Iterable", .ext (.qaSet _) => some v
    | "java/lang/Iterable", .ext (.qaModelSet _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/preferences/ToolConfig$Pan", "INSTANCE" => some (.ext (.tool .pan))
    | "com/alexvanyo/composelife/preferences/ToolConfig$Draw", "INSTANCE" => some (.ext (.tool .draw))
    | "com/alexvanyo/composelife/preferences/ToolConfig$Erase", "INSTANCE" => some (.ext (.tool .erase))
    | "com/alexvanyo/composelife/preferences/ToolConfig$Select", "INSTANCE" => some (.ext (.tool .select))
    | "com/alexvanyo/composelife/preferences/ToolConfig$None", "INSTANCE" => some (.ext (.tool .none))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "PAN" => some (.ext (.toolProto .pan))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "DRAW" => some (.ext (.toolProto .draw))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "ERASE" => some (.ext (.toolProto .erase))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "SELECT" => some (.ext (.toolProto .select))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "NONE" => some (.ext (.toolProto .none))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm", "INSTANCE" => some (.ext (.alg .hashLife))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm", "INSTANCE" => some (.ext (.alg .leanHashLife))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm", "INSTANCE" => some (.ext (.alg .flatLeanHashLife))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm", "INSTANCE" => some (.ext (.alg .naive))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "HASHLIFE" => some (.ext (.algProto .hashLife))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "LEAN_HASHLIFE" => some (.ext (.algProto .leanHashLife))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "FLAT_LEAN_HASHLIFE" => some (.ext (.algProto .flatLeanHashLife))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "NAIVE" => some (.ext (.algProto .naive))
    | "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle", "INSTANCE" => some (.ext (.shapeType .roundRectangle))
    | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto", "ROUND_RECTANGLE" => some (.ext (.shapeTypeProto .roundRectangle))
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem", "INSTANCE" => some (.ext (.dark .followSystem))
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark", "INSTANCE" => some (.ext (.dark .dark))
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light", "INSTANCE" => some (.ext (.dark .light))
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "SYSTEM" => some (.ext (.darkProto .system))
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "DARK" => some (.ext (.darkProto .dark))
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "LIGHT" => some (.ext (.darkProto .light))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$AlgorithmImplementation", "INSTANCE" => some (.ext (.qa .algorithmImplementation))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellShapeConfig", "INSTANCE" => some (.ext (.qa .cellShapeConfig))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DarkThemeConfig", "INSTANCE" => some (.ext (.qa .darkThemeConfig))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableAGSL", "INSTANCE" => some (.ext (.qa .disableAGSL))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL", "INSTANCE" => some (.ext (.qa .disableOpenGL))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess", "INSTANCE" => some (.ext (.qa .doNotKeepProcess))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching", "INSTANCE" => some (.ext (.qa .enableClipboardWatching))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$ClipboardWatchingOnboardingCompleted", "INSTANCE" => some (.ext (.qa .clipboardWatchingOnboardingCompleted))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork", "INSTANCE" => some (.ext (.qa .synchronizePatternCollectionsOnMeteredNetwork))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod", "INSTANCE" => some (.ext (.qa .patternCollectionsSynchronizationPeriod))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping", "INSTANCE" => some (.ext (.qa .enableWindowShapeClipping))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellStatePruningPeriod", "INSTANCE" => some (.ext (.qa .cellStatePruningPeriod))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ALGORITHM_IMPLEMENTATION" => some (.ext (.qaProto .algorithmImplementation))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "CELL_SHAPE_CONFIG" => some (.ext (.qaProto .cellShapeConfig))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DARK_THEME_CONFIG" => some (.ext (.qaProto .darkThemeConfig))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DISABLE_AGSL" => some (.ext (.qaProto .disableAGSL))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DISABLE_OPENGL" => some (.ext (.qaProto .disableOpenGL))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DO_NOT_KEEP_PROCESS" => some (.ext (.qaProto .doNotKeepProcess))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ENABLE_CLIPBOARD_WATCHING" => some (.ext (.qaProto .enableClipboardWatching))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "CLIPBOARD_WATCHING_ONBOARDING_COMPLETED" => some (.ext (.qaProto .clipboardWatchingOnboardingCompleted))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "SYNCHRONIZE_PATTERN_COLLECTION_ON_METERED_NETWORK" => some (.ext (.qaProto .synchronizePatternCollectionsOnMeteredNetwork))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "PATTERN_COLLECTIONS_SYNCHRONIZATION_PERIOD" => some (.ext (.qaProto .patternCollectionsSynchronizationPeriod))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ENABLE_WINDOW_SHAPE_CLIPPING" => some (.ext (.qaProto .enableWindowShapeClipping))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "CELL_STATE_PRUNING_PERIOD" => some (.ext (.qaProto .cellStatePruningPeriod))
    | "kotlinx/datetime/DateTimePeriod", "Companion" => some (.ext .periodCompanion)
    | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    let isHeapInst (addr : Nat) (expected : String) : Bool :=
      match st.jvmHeap.get? addr with
      | some (.instance c _) => c == expected
      | _ => false
    let isAnyHeapInst (addr : Nat) : Bool :=
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => true
      | _ => false
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      if isAnyHeapInst addr then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V", .str _ :: .heapRef addr :: rest =>
      if isHeapInst addr "java/lang/IllegalStateException" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/util/ArrayList", "<init>", "()V", .heapRef addr :: rest =>
      if isHeapInst addr "java/util/ArrayList" then
        let h' := { st.jvmHeap with objects := Array.mk (st.jvmHeap.objects.toList.set addr
          (.instance "java/util/ArrayList" [("elems", .ext (.qaModelSet []))])) }
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "<init>", "(FF)V",
        cf :: sf :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" then
        match sf.asF32?, cf.asF32? with
        | some vsf, some vcf =>
          let v : PVal := .ext (.rr { sizeFraction := vsf, cornerFraction := vcf })
          let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
          .inl (some { st with pc := st.pc + 1, stack := stack' })
        | _, _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", "<init>",
        "(FFLokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: vMask :: vUnknown :: cf :: sf :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" then
        match vMask.asI32? with
        | some mask =>
          -- Bit 2 is `unknownFields : ByteString`; fail closed if bit 2 is clear.
          if bitClear mask 2 then
            let _ := vUnknown
            .inr none
          else
            let osf := if bitClear mask 0 then sf.asF32? else some (Float32.ofBits 0)
            let ocf := if bitClear mask 1 then cf.asF32? else some (Float32.ofBits 0)
            match osf, ocf with
            | some vsf, some vcf =>
              let v : PVal := .ext (.rrProto { sizeFraction := vsf, cornerFraction := vcf })
              let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
              .inl (some { st with pc := st.pc + 1, stack := stack' })
            | _, _ => .inr none
        | none => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto", "<init>",
        "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: vMask :: vUnknown :: vStr :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" then
        match vMask.asI32? with
        | some mask =>
          -- Bit 1 is `unknownFields : ByteString`; fail closed if bit 1 is clear.
          if bitClear mask 1 then
            let _ := vUnknown
            .inr none
          else
            let os := if bitClear mask 0 then
              match vStr with | .str s => some s | _ => none
            else some ""
            match os with
            | some s =>
              let v : PVal := .ext (.periodProto s)
              let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
              .inl (some { st with pc := st.pc + 1, stack := stack' })
            | none => .inr none
        | none => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/proto/UUIDProto", "<init>",
        "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: vMask :: vUnknown :: vStr :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/preferences/proto/UUIDProto" then
        match vMask.asI32? with
        | some mask =>
          -- Bit 1 is `unknownFields : ByteString`; fail closed if bit 1 is clear.
          if bitClear mask 1 then
            let _ := vUnknown
            .inr none
          else
            let os := if bitClear mask 0 then
              match vStr with | .str s => some s | _ => none
            else some ""
            match os with
            | some s =>
              let v : PVal := .ext (.uuidProto s)
              let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
              .inl (some { st with pc := st.pc + 1, stack := stack' })
            | none => .inr none
        | none => .inr none
      else .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "<init>",
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
        val :: .ext (.uuid vid) :: .ext (.uuid sid) :: .heapRef addr :: rest =>
      if isHeapInst addr "com/alexvanyo/composelife/sessionvalue/SessionValue" then
        match val with
        | .ext (.rr r) =>
          let v : PVal := .ext (.svRR ⟨sid, vid, r⟩)
          let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
          .inl (some { st with pc := st.pc + 1, stack := stack' })
        | .ext (.period s) =>
          let v : PVal := .ext (.svPeriod ⟨sid, vid, s⟩)
          let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
          .inl (some { st with pc := st.pc + 1, stack := stack' })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "<init>", desc,
        .ext (.svPeriod pruneSv) :: vWinClip :: .ext (.svPeriod syncSv) :: vSyncMet :: vClip :: vOnb ::
        .ext (.tool mouse) :: .ext (.tool stylus) :: .ext (.tool touch) ::
        vNoKeep :: vDisGl :: vDisAgsl :: .ext (.dark darkCfg) :: .ext (.svRR rrSv) ::
        .ext (.shapeType stype) :: .ext (.alg alg) :: .ext (.qaModelSet qaSet) :: .heapRef addr :: rest =>
      if desc == loadedPrefsInitDesc &&
          isHeapInst addr "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" then
        match vDisAgsl.asI32?, vDisGl.asI32?, vNoKeep.asI32?, vOnb.asI32?, vClip.asI32?, vSyncMet.asI32?, vWinClip.asI32? with
        | some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
          let lp : LoadedPrefsModel := {
            quickAccessSettings := qaSet, algorithmChoice := alg, currentShapeType := stype,
            roundRectangleSessionValue := rrSv, darkThemeConfig := darkCfg,
            disableAGSL := b1 != 0, disableOpenGL := b2 != 0, doNotKeepProcess := b3 != 0,
            touchToolConfig := touch, stylusToolConfig := stylus, mouseToolConfig := mouse,
            completedClipboardWatchingOnboarding := b4 != 0, enableClipboardWatching := b5 != 0,
            synchronizePatternCollectionsOnMeteredNetwork := b6 != 0,
            syncPeriodSessionValue := syncSv, enableWindowShapeClipping := b7 != 0,
            pruningPeriodSessionValue := pruneSv
          }
          let v : PVal := .ext (.loadedPrefs lp)
          let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
          .inl (some { st with pc := st.pc + 1, stack := stack' })
        | _, _, _, _, _, _, _ => .inr none
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/datetime/DateTimePeriodKt", "DateTimePeriod$default",
        "(IIIIIIJILjava/lang/Object;)Lkotlinx/datetime/DateTimePeriod;",
        .null :: vMask :: vNanos :: vSecs :: vMins :: vHours :: vDays :: vMonths :: vYears :: rest =>
      match vMask.asI32? with
      | some mask =>
        let oy := if bitClear mask 0 then vYears.asI32? else some 0
        let omo := if bitClear mask 1 then vMonths.asI32? else some 0
        let od := if bitClear mask 2 then vDays.asI32? else some 0
        let oh := if bitClear mask 3 then vHours.asI32? else some 0
        let omi := if bitClear mask 4 then vMins.asI32? else some 0
        let os := if bitClear mask 5 then vSecs.asI32? else some 0
        let ons := if bitClear mask 6 then vNanos.asI64? else some 0
        match oy, omo, od, oh, omi, os, ons with
        | some y, some mo, some d, some h, some mi, some s, some ns =>
          match formatIsoDateTimePeriod y mo d h mi s ns with
          | some iso =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.period iso) :: rest })
          | none => .inr none
        | _, _, _, _, _, _, _ => .inr none
      | none => .inr none
    | "kotlin/collections/CollectionsKt", "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;",
        .ext (.qaList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaSet xs.eraseDups) :: rest })
    | "kotlin/collections/CollectionsKt", "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;",
        .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "elems" with
      | some (.ext (.qaModelSet qas)) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.qaModelSet qas.eraseDups) :: rest })
      | _ => .inr none
    | "kotlin/collections/SetsKt", "plus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        .ext (.qaProto p) :: .ext (.qaSet xs) :: rest =>
      let xs' := if xs.contains p then xs else xs ++ [p]
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaSet xs') :: rest })
    | "kotlin/collections/SetsKt", "minus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        .ext (.qaProto p) :: .ext (.qaSet xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaSet (xs.filter (· != p))) :: rest })
    | "kotlin/collections/CollectionsKt", "toList", "(Ljava/lang/Iterable;)Ljava/util/List;",
        .ext (.qaSet xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaList xs) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "copy$default", desc,
        .null :: vMask :: vUnknown :: vPruneVal :: vPruneSess :: vPruneP :: vWinClip :: vSyncVal :: vSyncSess ::
        vSyncP :: vSyncMet :: vClip :: vOnb :: vMouse :: vStylus :: vTouch :: vNoKeep :: vDisGl ::
        vDisAgsl :: vQA :: vDark :: vRRVal :: vRRSess :: vRR :: vShape :: vAlg :: .ext (.prefsProto p) :: rest =>
      if desc == prefsCopyDefaultDesc then
        match vMask.asI32? with
        | some mask =>
          match applyPrefsCopyDefault p vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
            vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal vWinClip
            vPruneP vPruneSess vPruneVal vUnknown mask with
          | some p' =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.prefsProto p') :: rest })
          | none => .inr none
        | none => .inr none
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", "getSize_fraction", "()F",
        .ext (.rrProto r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.sizeFraction :: rest })
    | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", "getCorner_fraction", "()F",
        .ext (.rrProto r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.cornerFraction :: rest })
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction", "()F",
        .ext (.rr r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.sizeFraction :: rest })
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction", "()F",
        .ext (.rr r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.cornerFraction :: rest })
    | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto", "getValue_", "()Ljava/lang/String;",
        .ext (.periodProto s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "kotlinx/datetime/DateTimePeriod$Companion", "parse", "(Ljava/lang/String;)Lkotlinx/datetime/DateTimePeriod;",
        .str s :: .ext .periodCompanion :: rest =>
      match parseIsoPeriod? s with
      | some canon => .inl (some { st with pc := st.pc + 1, stack := .ext (.period canon) :: rest })
      | none => .inr none
    | "kotlinx/datetime/DateTimePeriod", "toString", "()Ljava/lang/String;", .ext (.period s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "com/alexvanyo/composelife/preferences/proto/UUIDProto", "getValue_", "()Ljava/lang/String;",
        .ext (.uuidProto s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "kotlin/uuid/Uuid$Companion", "parse", "(Ljava/lang/String;)Lkotlin/uuid/Uuid;",
        .str s :: .ext .uuidCompanion :: rest =>
      match parseUuid? s with
      | some canon => .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid canon) :: rest })
      | none => .inr none
    | "kotlin/uuid/Uuid", "toString", "()Ljava/lang/String;", .ext (.uuid s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getCurrentShapeType",
        "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;", .ext (.loadedPrefs lp) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.shapeType lp.currentShapeType) :: rest })
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getRoundRectangleSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.loadedPrefs lp) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.svRR lp.roundRectangleSessionValue) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValue", "()Ljava/lang/Object;",
        .ext (.svRR sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rr sv.value) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getSessionId", "()Lkotlin/uuid/Uuid;",
        .ext (.svRR sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.sessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValueId", "()Lkotlin/uuid/Uuid;",
        .ext (.svRR sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.valueId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValue", "()Ljava/lang/Object;",
        .ext (.svPeriod sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.period sv.value) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getSessionId", "()Lkotlin/uuid/Uuid;",
        .ext (.svPeriod sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.sessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValueId", "()Lkotlin/uuid/Uuid;",
        .ext (.svPeriod sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.valueId) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getQuick_access_settings",
        "()Ljava/util/List;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaList p.quickAccessSettings) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getAlgorithm",
        "()Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.algProto p.algorithm) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCurrent_shape_type",
        "()Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.shapeTypeProto p.currentShapeType) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDark_theme_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.darkProto p.darkThemeConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDisable_agsl",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.disableAGSL :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDisable_opengl",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.disableOpenGL :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDo_not_keep_process",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.doNotKeepProcess :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getTouch_tool_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.toolProto p.touchToolConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getStylus_tool_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.toolProto p.stylusToolConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getMouse_tool_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.toolProto p.mouseToolConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCompleted_clipboard_watching_onboarding",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.completedClipboardWatchingOnboarding :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getEnable_clipboard_watching",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.enableClipboardWatching :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getSynchronize_pattern_collections_on_metered_network",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.synchronizePatternCollectionsOnMeteredNetwork :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getEnable_window_shape_clipping",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.enableWindowShapeClipping :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getRound_rectangle",
        "()Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optRRToVal p.roundRectangle :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getRound_rectangle_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.roundRectangleSessionId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getRound_rectangle_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.roundRectangleValueId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getPattern_collections_synchronization_period",
        "()Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optPeriodToVal p.syncPeriod :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getPattern_collections_synchronization_period_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.syncPeriodSessionId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getPattern_collections_synchronization_period_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.syncPeriodValueId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCell_state_pruning_period",
        "()Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optPeriodToVal p.pruningPeriod :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCell_state_pruning_period_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.pruningPeriodSessionId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCell_state_pruning_period_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.pruningPeriodValueId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ordinal", "()I",
        .ext (.qaProto q) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (qaProtoOrdinal q) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "ordinal", "()I",
        .ext (.algProto a) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (algProtoOrdinal a) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto", "ordinal", "()I",
        .ext (.shapeTypeProto c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (shapeTypeProtoOrdinal c) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "ordinal", "()I",
        .ext (.darkProto d) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (darkProtoOrdinal d) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "ordinal", "()I",
        .ext (.toolProto t) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (toolProtoOrdinal t) :: rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.qaList xs) :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance "Iter" [("rem", .ext (.qaProtoIter xs))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "java/util/Iterator", "hasNext", "()Z", .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "rem" with
      | some (.ext (.qaProtoIter xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (!xs.isEmpty) :: rest })
      | _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "rem" with
      | some (.ext (.qaProtoIter (x :: xs))) =>
        let h' := { st.jvmHeap with
          objects := Array.mk (st.jvmHeap.objects.toList.set addr
            (.instance "Iter" [("rem", .ext (.qaProtoIter xs))])) }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.qaProto x) :: rest, jvmHeap := h' })
      | _ => .inr none
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", .ext (.qa q) :: .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "elems" with
      | some (.ext (.qaModelSet qas)) =>
        let h' := { st.jvmHeap with
          objects := Array.mk (st.jvmHeap.objects.toList.set addr
            (.instance "java/util/ArrayList" [("elems", .ext (.qaModelSet (qas ++ [q])))])) }
        .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _, _ => .inr none

/-- 1-level dispatch hooks for cross-method calls within `:preferences`. -/
def mkPrefHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/PreferencesProtoTransform", "updateQuickAccessSetting",
          "(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V", q :: inc :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes prefBaseHooks subFuel prog
            (initPrefJvmState [(0, recv), (1, inc), (2, q)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/CurrentShapeKt", "toResolved", _, a :: rest
      | "com/alexvanyo/composelife/preferences/CurrentShapeKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/ToolConfigKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt", "toResolved", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/UUIDExtensionsKt", "toResolved", _, a :: rest
      | "com/alexvanyo/composelife/preferences/UUIDExtensionsKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getCellStatePruningPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getCellStatePruningPeriodSessionValue", _, a :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes prefBaseHooks subFuel prog (initPrefJvmState [(0, a)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc }

/-- 2-level dispatch hooks (e.g. `setRoundRectangleConfig → access$getRoundRectangleSessionValue → getRoundRectangleSessionValue → toResolved`). -/
def mkPrefHooks2 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks PrefExt Unit :=
  let h1 := mkPrefHooks resolveProg subFuel
  { h1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getCellStatePruningPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getCellStatePruningPeriodSessionValue", _, a :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog (initPrefJvmState [(0, a)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeStatic st cls method desc }

/-- 3-level dispatch hooks (e.g. `init → access$toLoaded → toLoaded → getRoundRectangleSessionValue → toResolved`,
and `setRoundRectangleConfig → access$getRoundRectangleSessionValue → getRoundRectangleSessionValue → toResolved`). -/
def mkPrefHooks3 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat)
    (innerFuel : Nat := subFuel) :
    Jvm.JvmHooks PrefExt Unit :=
  let h2 := mkPrefHooks2 resolveProg innerFuel
  { h2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getCellStatePruningPeriodSessionValue", _, a :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h2 subFuel prog (initPrefJvmState [(0, a)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h2.stepInvokeStatic st cls method desc }

end Preferences.JvmVerification
