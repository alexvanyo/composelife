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

namespace ParameterizedString.Model

private theorem beq_symm {α : Type} [BEq α] [LawfulBEq α] (x y : α) :
    (x == y) = (y == x) := by
  by_cases h : x = y
  · subst h; simp
  · have h1 : (x == y) = false := beq_false_of_ne h
    have h2 : (y == x) = false := beq_false_of_ne (Ne.symm h)
    rw [h1, h2]

private theorem float32_eq_of_toBits_eq {a b : Float32} (h : a.toBits = b.toBits) : a = b := by
  cases a with
  | ofModel m1 =>
    cases b with
    | ofModel m2 =>
      cases m1
      cases m2
      simp only [Float32.toBits] at h
      subst h
      rfl

private theorem float64_eq_of_toBits_eq {a b : Float} (h : a.toBits = b.toBits) : a = b := by
  cases a with
  | ofModel m1 =>
    cases b with
    | ofModel m2 =>
      cases m1
      cases m2
      simp only [Float.toBits] at h
      subst h
      rfl

private theorem float32_toBits_ne_of_isNaN_ne {a b : Float32}
    (h : a.isNaN ≠ b.isNaN) : a.toBits ≠ b.toBits :=
  fun hbits => h (congrArg Float32.isNaN (float32_eq_of_toBits_eq hbits))

private theorem float64_toBits_ne_of_isNaN_ne {a b : Float}
    (h : a.isNaN ≠ b.isNaN) : a.toBits ≠ b.toBits :=
  fun hbits => h (congrArg Float.isNaN (float64_eq_of_toBits_eq hbits))

theorem jvmFloatCompare_eq_zero_iff (a b : Float32) :
    (jvmFloatCompare a b == 0) = float32DataEq a b := by
  unfold jvmFloatCompare float32DataEq
  by_cases ha : a.isNaN <;> by_cases hb : b.isNaN
  · simp [ha, hb]
  · have hne : a.toBits ≠ b.toBits := float32_toBits_ne_of_isNaN_ne (by rw [ha, Bool.eq_false_iff.mpr hb]; decide)
    simp [ha, hb, hne]
  · have hne : a.toBits ≠ b.toBits := float32_toBits_ne_of_isNaN_ne (by rw [Bool.eq_false_iff.mpr ha, hb]; decide)
    simp [ha, hb, hne]
  · by_cases hbits : a.toBits == b.toBits
    · simp [ha, hb, hbits]
    · by_cases heq : a == b
      · by_cases hz : a.toBits == 0 <;> simp [ha, hb, hbits, heq, hz]
      · by_cases hlt : a < b <;> simp [ha, hb, hbits, heq, hlt]

theorem jvmDoubleCompare_eq_zero_iff (a b : Float) :
    (jvmDoubleCompare a b == 0) = float64DataEq a b := by
  unfold jvmDoubleCompare float64DataEq
  by_cases ha : a.isNaN <;> by_cases hb : b.isNaN
  · simp [ha, hb]
  · have hne : a.toBits ≠ b.toBits := float64_toBits_ne_of_isNaN_ne (by rw [ha, Bool.eq_false_iff.mpr hb]; decide)
    simp [ha, hb, hne]
  · have hne : a.toBits ≠ b.toBits := float64_toBits_ne_of_isNaN_ne (by rw [Bool.eq_false_iff.mpr ha, hb]; decide)
    simp [ha, hb, hne]
  · by_cases hbits : a.toBits == b.toBits
    · simp [ha, hb, hbits]
    · by_cases heq : a == b
      · by_cases hz : a.toBits == 0 <;> simp [ha, hb, hbits, heq, hz]
      · by_cases hlt : a < b <;> simp [ha, hb, hbits, heq, hlt]

theorem resolveArgs_append (fmt : FormatFn) (localeTag : String)
    (xs ys : List ParameterizedStringArgModel) :
    resolveArgs fmt localeTag (xs ++ ys) =
      resolveArgs fmt localeTag xs ++ resolveArgs fmt localeTag ys := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [resolveArgs, ih]

theorem resolveParameterizedString_no_args_returns_formatted_Impl
    (fmt : FormatFn) (localeTag value : String) :
    resolveParameterizedString fmt localeTag (.basicString value []) =
      fmt localeTag value [] := rfl

theorem resolveParameterizedString_nested_arg_resolves_recursively_Impl
    (fmt : FormatFn) (localeTag outer : String)
    (inner : ParameterizedStringModel)
    (before after : List ParameterizedStringArgModel) :
    resolveParameterizedString fmt localeTag
        (.basicString outer (before ++ .paramStrArg inner :: after)) =
      fmt localeTag outer
        (resolveArgs fmt localeTag before ++
          .str (resolveParameterizedString fmt localeTag inner) ::
          resolveArgs fmt localeTag after) := by
  simp [resolveParameterizedString, resolveArgs_append, resolveArgs, resolveArg]

theorem resolveArgs_map_eq_Impl (fmt : FormatFn) (localeTag : String)
    (args : List ParameterizedStringArgModel) :
    resolveArgs fmt localeTag args = args.map (resolveArg fmt localeTag) := by
  induction args with
  | nil => rfl
  | cons a rest ih => simp [resolveArgs, ih]

theorem resolveArg_preserves_primitive_tags_Impl (fmt : FormatFn) (localeTag : String)
    (s : String) (i : Int32) (f : Float32) (d : Float) (c : UInt16) :
    resolveArg fmt localeTag (.stringArg s) = .str s ∧
    resolveArg fmt localeTag (.intArg i) = .int i ∧
    resolveArg fmt localeTag (.floatArg f) = .float f ∧
    resolveArg fmt localeTag (.doubleArg d) = .double d ∧
    resolveArg fmt localeTag (.charArg c) = .char c :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem parameterizedString_constructors_preserve_payload_Impl
    (v : String) (args : List ParameterizedStringArgModel)
    (ps : ParameterizedStringModel) (s : String) (i : Int32) (f : Float32) (d : Float) (c : UInt16) :
    mkBasicString v args = .basicString v args ∧
    mkParamStrArg ps = .paramStrArg ps ∧
    mkStringArg s = .stringArg s ∧
    mkIntArg i = .intArg i ∧
    mkFloatArg f = .floatArg f ∧
    mkDoubleArg d = .doubleArg d ∧
    mkCharArg c = .charArg c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem float32DataEq_refl (f : Float32) : float32DataEq f f = true := by
  simp [float32DataEq]

private theorem float64DataEq_refl (d : Float) : float64DataEq d d = true := by
  simp [float64DataEq]

private theorem float32DataEq_symm (a b : Float32) : float32DataEq a b = float32DataEq b a := by
  unfold float32DataEq
  rw [Bool.and_comm, beq_symm]

private theorem float64DataEq_symm (a b : Float) : float64DataEq a b = float64DataEq b a := by
  unfold float64DataEq
  rw [Bool.and_comm, beq_symm]

mutual
  private theorem basicStringEq_refl_aux : ∀ ps : ParameterizedStringModel, basicStringEq ps ps = true
    | .basicString v args => by
      simp [basicStringEq, argListEq_refl_aux args]

  private theorem argEq_refl_aux : ∀ a : ParameterizedStringArgModel, argEq a a = true
    | .paramStrArg ps => basicStringEq_refl_aux ps
    | .stringArg s => by simp [argEq]
    | .intArg i => by simp [argEq]
    | .floatArg f => float32DataEq_refl f
    | .doubleArg d => float64DataEq_refl d
    | .charArg c => by simp [argEq]

  private theorem argListEq_refl_aux : ∀ xs : List ParameterizedStringArgModel, argListEq xs xs = true
    | [] => rfl
    | a :: rest => by simp [argListEq, argEq_refl_aux a, argListEq_refl_aux rest]
end

theorem basicString_equals_refl_Impl (ps : ParameterizedStringModel) :
    basicStringEq ps ps = true :=
  basicStringEq_refl_aux ps

mutual
  private theorem basicStringEq_symm_aux :
      ∀ a b : ParameterizedStringModel, basicStringEq a b = basicStringEq b a
    | .basicString v1 a1, .basicString v2 a2 => by
      simp only [basicStringEq, beq_symm v1 v2, argListEq_symm_aux a1 a2]

  private theorem argEq_symm_aux :
      ∀ a b : ParameterizedStringArgModel, argEq a b = argEq b a
    | .paramStrArg p1, .paramStrArg p2 => basicStringEq_symm_aux p1 p2
    | .stringArg s1, .stringArg s2 => beq_symm s1 s2
    | .intArg i1, .intArg i2 => beq_symm i1 i2
    | .floatArg f1, .floatArg f2 => float32DataEq_symm f1 f2
    | .doubleArg d1, .doubleArg d2 => float64DataEq_symm d1 d2
    | .charArg c1, .charArg c2 => beq_symm c1 c2
    | .paramStrArg _, .stringArg _ | .paramStrArg _, .intArg _ | .paramStrArg _, .floatArg _
    | .paramStrArg _, .doubleArg _ | .paramStrArg _, .charArg _
    | .stringArg _, .paramStrArg _ | .stringArg _, .intArg _ | .stringArg _, .floatArg _
    | .stringArg _, .doubleArg _ | .stringArg _, .charArg _
    | .intArg _, .paramStrArg _ | .intArg _, .stringArg _ | .intArg _, .floatArg _
    | .intArg _, .doubleArg _ | .intArg _, .charArg _
    | .floatArg _, .paramStrArg _ | .floatArg _, .stringArg _ | .floatArg _, .intArg _
    | .floatArg _, .doubleArg _ | .floatArg _, .charArg _
    | .doubleArg _, .paramStrArg _ | .doubleArg _, .stringArg _ | .doubleArg _, .intArg _
    | .doubleArg _, .floatArg _ | .doubleArg _, .charArg _
    | .charArg _, .paramStrArg _ | .charArg _, .stringArg _ | .charArg _, .intArg _
    | .charArg _, .floatArg _ | .charArg _, .doubleArg _ => rfl

  private theorem argListEq_symm_aux :
      ∀ xs ys : List ParameterizedStringArgModel, argListEq xs ys = argListEq ys xs
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | a :: as, b :: bs => by
      simp only [argListEq, argEq_symm_aux a b, argListEq_symm_aux as bs]
end

theorem basicString_equals_symm_Impl (a b : ParameterizedStringModel) :
    basicStringEq a b = basicStringEq b a :=
  basicStringEq_symm_aux a b

theorem parameterizedStringResource_equals_resolver_Impl
    (fmt : FormatFn) (localeTag : String) (ps : ParameterizedStringModel) :
    parameterizedStringResourceModel fmt localeTag ps =
      parameterizedStringResolverModel fmt localeTag ps := rfl

end ParameterizedString.Model
