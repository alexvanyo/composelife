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

import models.ParameterizedStringModel

namespace ParameterizedString.Mutations

open ParameterizedString.Model

/-- Concrete formatter oracle for non-vacuity and mutant-killing witnesses. -/
private def sampleFmt (localeTag pattern : String) (args : List ResolvedArg) : String :=
  let rendered := args.map fun
    | .str s => s
    | .int i => toString i
    | .float f => toString f
    | .double d => toString d
    | .char c => toString c.toNat
  localeTag ++ ":" ++ pattern ++ "[" ++ String.intercalate "," rendered ++ "]"

/-- Non-vacuity witness: nested `ParameterizedStringModel` resolves recursively with concrete formatter. -/
theorem resolve_nested_nonvacuous :
    let inner := mkBasicString "inner" [mkIntArg 42]
    let outer := mkBasicString "outer" [mkStringArg "hi", mkParamStrArg inner]
    resolveParameterizedString sampleFmt "en-US" outer =
      "en-US:outer[hi,en-US:inner[42]]" := by
  decide +kernel

/-- Mutant 1: dropping nested recursive resolution on `paramStrArg` violates nested resolution semantics. -/
def mutantResolveNoRecursion (fmt : FormatFn) (localeTag : String) :
    ParameterizedStringModel → String
  | .basicString value args =>
    let flat := args.map fun
      | .paramStrArg _ => .str ""
      | .stringArg s => .str s
      | .intArg i => .int i
      | .floatArg f => .float f
      | .doubleArg d => .double d
      | .charArg c => .char c
    fmt localeTag value flat

theorem mutantResolveNoRecursion_violates_nested_resolution :
    let inner := mkBasicString "inner" [mkIntArg 7]
    let outer := mkBasicString "outer" [mkParamStrArg inner]
    mutantResolveNoRecursion sampleFmt "en-US" outer ≠
      resolveParameterizedString sampleFmt "en-US" outer := by
  decide +kernel

/-- Mutant 2: ignoring `args` altogether violates argument formatting. -/
def mutantResolveIgnoreArgs (fmt : FormatFn) (localeTag : String) :
    ParameterizedStringModel → String
  | .basicString value _ => fmt localeTag value []

theorem mutantResolveIgnoreArgs_violates_resolution :
    let ps := mkBasicString "count" [mkIntArg 3]
    mutantResolveIgnoreArgs sampleFmt "en-US" ps ≠
      resolveParameterizedString sampleFmt "en-US" ps := by
  decide +kernel

/-- Mutant 3: mistagging `intArg` as `char` violates `resolveArg_preserves_primitive_tags`. -/
def mutantResolveArgWrongTag (fmt : FormatFn) (localeTag : String) :
    ParameterizedStringArgModel → ResolvedArg
  | .intArg i => .char i.toUInt32.toUInt16
  | a => resolveArg fmt localeTag a

theorem mutantResolveArgWrongTag_violates_primitive_tags :
    mutantResolveArgWrongTag sampleFmt "en-US" (.intArg 65) ≠
      resolveArg sampleFmt "en-US" (.intArg 65) := by
  intro h
  cases h

end ParameterizedString.Mutations
