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
import proofs.ParameterizedStringModelProofs

namespace ParameterizedString.Model

theorem resolveParameterizedString_no_args_returns_formatted
    (fmt : FormatFn) (localeTag value : String) :
    resolveParameterizedString fmt localeTag (.basicString value []) =
      fmt localeTag value [] :=
  resolveParameterizedString_no_args_returns_formatted_Impl fmt localeTag value

theorem resolveParameterizedString_nested_arg_resolves_recursively
    (fmt : FormatFn) (localeTag outer : String)
    (inner : ParameterizedStringModel)
    (before after : List ParameterizedStringArgModel) :
    resolveParameterizedString fmt localeTag
        (.basicString outer (before ++ .paramStrArg inner :: after)) =
      fmt localeTag outer
        (resolveArgs fmt localeTag before ++
          .str (resolveParameterizedString fmt localeTag inner) ::
          resolveArgs fmt localeTag after) :=
  resolveParameterizedString_nested_arg_resolves_recursively_Impl fmt localeTag outer inner before after

theorem resolveArgs_map_eq (fmt : FormatFn) (localeTag : String)
    (args : List ParameterizedStringArgModel) :
    resolveArgs fmt localeTag args = args.map (resolveArg fmt localeTag) :=
  resolveArgs_map_eq_Impl fmt localeTag args

theorem resolveArg_preserves_primitive_tags (fmt : FormatFn) (localeTag : String)
    (s : String) (i : Int32) (f : Float32) (d : Float) (c : UInt16) :
    resolveArg fmt localeTag (.stringArg s) = .str s ∧
    resolveArg fmt localeTag (.intArg i) = .int i ∧
    resolveArg fmt localeTag (.floatArg f) = .float f ∧
    resolveArg fmt localeTag (.doubleArg d) = .double d ∧
    resolveArg fmt localeTag (.charArg c) = .char c :=
  resolveArg_preserves_primitive_tags_Impl fmt localeTag s i f d c

theorem parameterizedString_constructors_preserve_payload
    (v : String) (args : List ParameterizedStringArgModel)
    (ps : ParameterizedStringModel) (s : String) (i : Int32) (f : Float32) (d : Float) (c : UInt16) :
    mkBasicString v args = .basicString v args ∧
    mkParamStrArg ps = .paramStrArg ps ∧
    mkStringArg s = .stringArg s ∧
    mkIntArg i = .intArg i ∧
    mkFloatArg f = .floatArg f ∧
    mkDoubleArg d = .doubleArg d ∧
    mkCharArg c = .charArg c :=
  parameterizedString_constructors_preserve_payload_Impl v args ps s i f d c

theorem basicString_equals_refl (ps : ParameterizedStringModel) :
    basicStringEq ps ps = true :=
  basicString_equals_refl_Impl ps

theorem basicString_equals_symm (a b : ParameterizedStringModel) :
    basicStringEq a b = basicStringEq b a :=
  basicString_equals_symm_Impl a b

theorem parameterizedStringResource_equals_resolver
    (fmt : FormatFn) (localeTag : String) (ps : ParameterizedStringModel) :
    parameterizedStringResourceModel fmt localeTag ps =
      parameterizedStringResolverModel fmt localeTag ps :=
  parameterizedStringResource_equals_resolver_Impl fmt localeTag ps

end ParameterizedString.Model
