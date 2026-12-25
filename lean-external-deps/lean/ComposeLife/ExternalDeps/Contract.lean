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
import ComposeLife.ExternalDeps.Model

/-!
Shared cross-module JVM hook dispatchers and assume-guarantee contracts backed by the lifted
third-party dependency JAR bytecode proofs in `:lean-external-deps`.
-/

namespace ComposeLife.ExternalDeps.Contract

open ComposeLife.ExternalDeps.Model

/-- Shared verified static-call dispatcher for pure value-class operations in
`androidx/compose/ui/unit/{IntOffset,IntSize,Dp,DpOffset}` and `kotlin/TuplesKt`,
backed by the lifted JAR bytecode proofs in `:lean-external-deps`.
Returns `none` for methods not handled here so callers can chain module-specific hooks. -/
def stepVerifiedComposeUnitStatic {Ext Heap : Type}
    (st : Jvm.JvmState Ext Heap) (cls method desc : String) :
    Option (Option (Jvm.JvmState Ext Heap) ⊕ Option (Jvm.JvmVal Ext)) :=
  match cls with
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", v :: _ =>
      if v.asI64?.isSome then some (.inl (some { st with pc := st.pc + 1 })) else some (.inr none)
    | "getX-impl", "(J)I", v :: rest
    | "component1-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => some (.inl (some { st with pc := st.pc + 1, stack := .i32 (unpackHighI32 p) :: rest }))
      | none => some (.inr none)
    | "getY-impl", "(J)I", v :: rest
    | "component2-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => some (.inl (some { st with pc := st.pc + 1, stack := .i32 (unpackLowI32 p) :: rest }))
      | none => some (.inr none)
    | "plus-qkQi6aY", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i64 (intOffsetPlus pa pb) :: rest }))
      | _, _ => some (.inr none)
    | "minus-qkQi6aY", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i64 (intOffsetMinus pa pb) :: rest }))
      | _, _ => some (.inr none)
    | "unaryMinus-nOcc-ac", "(J)J", a :: rest =>
      match a.asI64? with
      | some pa =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i64 (intOffsetUnaryMinus pa) :: rest }))
      | none => some (.inr none)
    | "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i32 (if pa == pb then 1 else 0) :: rest }))
      | _, _ => some (.inr none)
    | "hashCode-impl", "(J)I", a :: rest =>
      match a.asI64? with
      | some pa =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i32 (pa ^^^ (pa >>> 32)).toUInt32 :: rest }))
      | none => some (.inr none)
    | _, _, _ => none
  | "androidx/compose/ui/unit/IntSize" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", v :: _ =>
      if v.asI64?.isSome then some (.inl (some { st with pc := st.pc + 1 })) else some (.inr none)
    | "getWidth-impl", "(J)I", v :: rest
    | "component1-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => some (.inl (some { st with pc := st.pc + 1, stack := .i32 (unpackHighI32 p) :: rest }))
      | none => some (.inr none)
    | "getHeight-impl", "(J)I", v :: rest
    | "component2-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => some (.inl (some { st with pc := st.pc + 1, stack := .i32 (unpackLowI32 p) :: rest }))
      | none => some (.inr none)
    | "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i32 (if pa == pb then 1 else 0) :: rest }))
      | _, _ => some (.inr none)
    | "hashCode-impl", "(J)I", a :: rest =>
      match a.asI64? with
      | some pa =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i32 (pa ^^^ (pa >>> 32)).toUInt32 :: rest }))
      | none => some (.inr none)
    | _, _, _ => none
  | "androidx/compose/ui/unit/Dp" =>
    match method, desc, st.stack with
    | "constructor-impl", "(F)F", v :: _ =>
      if v.asF32?.isSome then some (.inl (some { st with pc := st.pc + 1 })) else some (.inr none)
    | "plus-5rwHm24", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (va + vb) :: rest }))
      | _, _ => some (.inr none)
    | "minus-5rwHm24", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (va - vb) :: rest }))
      | _, _ => some (.inr none)
    | "unaryMinus-D9Ej5fM", "(F)F", a :: rest =>
      match a.asF32? with
      | some va => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (-va) :: rest }))
      | none => some (.inr none)
    | "times-u2uoSUM", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (va * vb) :: rest }))
      | _, _ => some (.inr none)
    | "div-u2uoSUM", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (va / vb) :: rest }))
      | _, _ => some (.inr none)
    | "div-0680j_4", "(FF)F", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (va / vb) :: rest }))
      | _, _ => some (.inr none)
    | _, _, _ => none
  | "androidx/compose/ui/unit/DpOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", v :: _ =>
      if v.asI64?.isSome then some (.inl (some { st with pc := st.pc + 1 })) else some (.inr none)
    | "getX-D9Ej5fM", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (unpackHighF32 p) :: rest }))
      | none => some (.inr none)
    | "getY-D9Ej5fM", "(J)F", v :: rest =>
      match v.asI64? with
      | some p => some (.inl (some { st with pc := st.pc + 1, stack := .f32 (unpackLowF32 p) :: rest }))
      | none => some (.inr none)
    | "equals-impl0", "(JJ)Z", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb =>
        some (.inl (some { st with pc := st.pc + 1, stack := .i32 (if pa == pb then 1 else 0) :: rest }))
      | _, _ => some (.inr none)
    | _, _, _ => none
  | "kotlin/TuplesKt" =>
    match method, desc, st.stack with
    | "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;", b :: a :: rest =>
      some (.inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest }))
    | _, _, _ => none
  | _ => none

end ComposeLife.ExternalDeps.Contract
