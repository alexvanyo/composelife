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

namespace ParameterizedString.Model

/-- JVM `java.lang.Float.compare(a, b)` semantics (canonicalizes NaN and distinguishes `-0.0f` from `+0.0f`). -/
def jvmFloatCompare (a b : Float32) : UInt32 :=
  if a.isNaN && b.isNaN then 0
  else if a.isNaN then 1
  else if b.isNaN then 4294967295
  else if a.toBits == b.toBits then 0
  else if a == b then if a.toBits == 0 then 1 else 4294967295
  else if a < b then 4294967295
  else 1

/-- JVM `java.lang.Double.compare(a, b)` semantics (canonicalizes NaN and distinguishes `-0.0` from `+0.0`). -/
def jvmDoubleCompare (a b : Float) : UInt32 :=
  if a.isNaN && b.isNaN then 0
  else if a.isNaN then 1
  else if b.isNaN then 4294967295
  else if a.toBits == b.toBits then 0
  else if a == b then if a.toBits == 0 then 1 else 4294967295
  else if a < b then 4294967295
  else 1

/-- Exact `Float.compare(a, b) == 0` predicate matching Kotlin data class `Float` equality. -/
def float32DataEq (a b : Float32) : Bool :=
  (a.isNaN && b.isNaN) || a.toBits == b.toBits

/-- Exact `Double.compare(a, b) == 0` predicate matching Kotlin data class `Double` equality. -/
def float64DataEq (a b : Float) : Bool :=
  (a.isNaN && b.isNaN) || a.toBits == b.toBits

/-- Resolved primitive or string argument passed to `java.lang.String.format(Locale, String, Object...)`. -/
inductive ResolvedArg where
  | str (v : String)
  | int (v : Int32)
  | float (v : Float32)
  | double (v : Float)
  | char (v : UInt16)
  deriving Repr, Inhabited

/-- Abstract formatter oracle representing `java.lang.String.format(Locale.forLanguageTag(tag), pattern, *args)`. -/
abbrev FormatFn := String → String → List ResolvedArg → String

mutual
  /-- Pure inductive model of `ParameterizedString` (`ParameterizedString.BasicString`). -/
  inductive ParameterizedStringModel where
    | basicString (value : String) (args : List ParameterizedStringArgModel)
    deriving Repr, Inhabited

  /-- Pure inductive model of `ParameterizedStringArgument` subtypes. -/
  inductive ParameterizedStringArgModel where
    | paramStrArg (value : ParameterizedStringModel)
    | stringArg (value : String)
    | intArg (value : Int32)
    | floatArg (value : Float32)
    | doubleArg (value : Float)
    | charArg (value : UInt16)
    deriving Repr, Inhabited
end

/-- Constructor wrapper mirroring `ParameterizedString(value, *args)`. -/
def mkBasicString (value : String) (args : List ParameterizedStringArgModel) :
    ParameterizedStringModel :=
  .basicString value args

/-- Constructor wrappers mirroring `ParameterizedStringArgument(...)` factory overloads. -/
def mkParamStrArg (value : ParameterizedStringModel) : ParameterizedStringArgModel := .paramStrArg value
def mkStringArg (value : String) : ParameterizedStringArgModel := .stringArg value
def mkIntArg (value : Int32) : ParameterizedStringArgModel := .intArg value
def mkFloatArg (value : Float32) : ParameterizedStringArgModel := .floatArg value
def mkDoubleArg (value : Float) : ParameterizedStringArgModel := .doubleArg value
def mkCharArg (value : UInt16) : ParameterizedStringArgModel := .charArg value

mutual
  /-- Recursively resolves a `ParameterizedStringModel` to a formatted `String`. -/
  def resolveParameterizedString (fmt : FormatFn) (localeTag : String) :
      ParameterizedStringModel → String
    | .basicString value args => fmt localeTag value (resolveArgs fmt localeTag args)

  /-- Resolves a single `ParameterizedStringArgModel`, recursing into nested `paramStrArg`. -/
  def resolveArg (fmt : FormatFn) (localeTag : String) :
      ParameterizedStringArgModel → ResolvedArg
    | .paramStrArg ps => .str (resolveParameterizedString fmt localeTag ps)
    | .stringArg s => .str s
    | .intArg i => .int i
    | .floatArg f => .float f
    | .doubleArg d => .double d
    | .charArg c => .char c

  /-- Resolves a list of `ParameterizedStringArgModel` values in order. -/
  def resolveArgs (fmt : FormatFn) (localeTag : String) :
      List ParameterizedStringArgModel → List ResolvedArg
    | [] => []
    | a :: rest => resolveArg fmt localeTag a :: resolveArgs fmt localeTag rest
end

mutual
  /-- Structural equality for `ParameterizedStringModel` matching Kotlin `BasicString.equals`. -/
  def basicStringEq : ParameterizedStringModel → ParameterizedStringModel → Bool
    | .basicString v1 a1, .basicString v2 a2 => v1 == v2 && argListEq a1 a2

  /-- Structural equality for `ParameterizedStringArgModel` matching Kotlin data-class `equals`. -/
  def argEq : ParameterizedStringArgModel → ParameterizedStringArgModel → Bool
    | .paramStrArg p1, .paramStrArg p2 => basicStringEq p1 p2
    | .stringArg s1, .stringArg s2 => s1 == s2
    | .intArg i1, .intArg i2 => i1 == i2
    | .floatArg f1, .floatArg f2 => float32DataEq f1 f2
    | .doubleArg d1, .doubleArg d2 => float64DataEq d1 d2
    | .charArg c1, .charArg c2 => c1 == c2
    | _, _ => false

  /-- Elementwise structural equality for argument lists. -/
  def argListEq : List ParameterizedStringArgModel → List ParameterizedStringArgModel → Bool
    | [], [] => true
    | a :: as, b :: bs => argEq a b && argListEq as bs
    | _, _ => false
end

mutual
  /-- Nesting depth of a `ParameterizedStringModel` (0 for a leaf with no nested `paramStrArg`). -/
  def psDepth : ParameterizedStringModel → Nat
    | .basicString _ args => argsDepth args

  /-- Nesting depth contribution of a single argument. -/
  def argDepth : ParameterizedStringArgModel → Nat
    | .paramStrArg ps => psDepth ps + 1
    | _ => 0

  /-- Maximum nesting depth across an argument list. -/
  def argsDepth : List ParameterizedStringArgModel → Nat
    | [] => 0
    | a :: rest => max (argDepth a) (argsDepth rest)
end

mutual
  /-- Maximum argument list length across all nodes in a `ParameterizedStringModel`. -/
  def psMaxArgsLen : ParameterizedStringModel → Nat
    | .basicString _ args => max args.length (argsMaxArgsLen args)

  def argMaxArgsLen : ParameterizedStringArgModel → Nat
    | .paramStrArg ps => psMaxArgsLen ps
    | _ => 0

  def argsMaxArgsLen : List ParameterizedStringArgModel → Nat
    | [] => 0
    | a :: rest => max (argMaxArgsLen a) (argsMaxArgsLen rest)
end

/-- Pure model of `@Composable fun parameterizedStringResolver(): (ParameterizedString) -> String`. -/
def parameterizedStringResolverModel (fmt : FormatFn) (localeTag : String) :
    ParameterizedStringModel → String :=
  fun ps => resolveParameterizedString fmt localeTag ps

/-- Pure model of `@Composable @ReadOnlyComposable fun parameterizedStringResource(ps): String`. -/
def parameterizedStringResourceModel (fmt : FormatFn) (localeTag : String)
    (ps : ParameterizedStringModel) : String :=
  resolveParameterizedString fmt localeTag ps

end ParameterizedString.Model
