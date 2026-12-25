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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace Geometry.KotlinJvmVerification
open Geometry.JvmVerification
open Geometry.KotlinJvmBytecode

/-- Pack two IEEE-754 `Float32` coordinates into Compose's 64-bit `Offset` payload. -/
def packOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

private theorem signExtend_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64).toBitVec =
      BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := by rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem signExtend_u32_and_low32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295 = a.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 : (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295).toBitVec =
      BitVec.signExtend 64 a.toBitVec &&& BitVec.setWidth 64 (BitVec.allOnes 32) := by rfl
  have h2 : a.toUInt64.toBitVec = BitVec.setWidth 64 a.toBitVec := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_eq_getElem hlt, BitVec.getElem_allOnes, hlt, ↓reduceDIte, Bool.and_true]
  · have hge : 32 ≤ i := Nat.le_of_not_lt hlt
    simp only [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth,
      BitVec.getLsbD_allOnes, hlt, ↓reduceDIte, decide_false, Bool.and_false]
    exact (BitVec.getLsbD_of_ge a.toBitVec i hge).symm

/-- Hooks extending `geomHooks` with `OffsetKt.lerp-Wko1d7g` and `LayoutDirection` enum metadata
for `Offset_jbKt` and `RectExtensionsKt$WhenMappings`. -/
def mkFactoryHooks (lerpOffset : UInt64 → UInt64 → Float32 → UInt64 := fun a _ _ => a) :
    Jvm.JvmHooks GeomExt Unit :=
  { geomHooks with
    isSubtypeOf := fun subCls supCls =>
      match subCls, supCls with
      | "java/lang/NoSuchFieldError", "java/lang/IncompatibleClassChangeError"
      | "java/lang/NoSuchFieldError", "java/lang/LinkageError"
      | "java/lang/NoSuchFieldError", "java/lang/Error"
      | "java/lang/NoSuchFieldError", "java/lang/Throwable" => true
      | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
    resolveStatic := fun st cls field desc =>
      match cls, field with
      | "androidx/compose/ui/unit/LayoutDirection", "Ltr" =>
        some (.allocRef "androidx/compose/ui/unit/LayoutDirection.Ltr")
      | "androidx/compose/ui/unit/LayoutDirection", "Rtl" =>
        some (.allocRef "androidx/compose/ui/unit/LayoutDirection.Rtl")
      | _, _ => geomHooks.resolveStatic st cls field desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/unit/LayoutDirection", "ordinal", "()I",
          .allocRef "androidx/compose/ui/unit/LayoutDirection.Ltr" :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "androidx/compose/ui/unit/LayoutDirection", "ordinal", "()I",
          .allocRef "androidx/compose/ui/unit/LayoutDirection.Rtl" :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | _, _, _, _ => geomHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/ui/geometry/OffsetKt", "lerp-Wko1d7g", "(JJF)J",
          f :: stop :: start :: rest =>
        match start.asI64?, stop.asI64?, f.asF32? with
        | some pa, some pb, some vf =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 (lerpOffset pa pb vf) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/LayoutDirection", "values",
          "()[Landroidx/compose/ui/unit/LayoutDirection;", rest =>
        let (addr, h') := st.jvmHeap.alloc (.objArray "androidx/compose/ui/unit/LayoutDirection"
          #[.allocRef "androidx/compose/ui/unit/LayoutDirection.Ltr",
            .allocRef "androidx/compose/ui/unit/LayoutDirection.Rtl"])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _, _, _ => geomHooks.stepInvokeStatic st cls method desc }

theorem intOffset_jbKt_IntOffset_equiv (x y : Int32) :
    ∃ endSt,
      Jvm.runJvmRes geomHooks 30 IntOffset_jbKt_IntOffset_prog
        (initJvmState [(0, .i32 x.toUInt32), (1, .i32 y.toUInt32)]) =
        some (.i64 (packIntOffset x y), endSt) := by
  have hpack :
      (UInt64.ofBitVec (BitVec.signExtend 64 x.toUInt32.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        y.toUInt32.toUInt64 =
      packIntOffset x y := by
    rw [signExtend_u32_shl32]; rfl
  rw [← hpack]
  jvm_to_fast
  dsimp only [initJvmState, Jvm.initJvmState]
  jvm_auto_step

theorem offset_jbKt_Offset_equiv (x y : Float32) :
    ∃ endSt,
      Jvm.runJvmRes geomHooks 35 Offset_jbKt_Offset_prog
        (initJvmState [(0, .f32 x), (1, .f32 y)]) =
        some (.i64 (packOffset x y), endSt) := by
  have hpack :
      (UInt64.ofBitVec (BitVec.signExtend 64 x.toBits.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
        (UInt64.ofBitVec (BitVec.signExtend 64 y.toBits.toBitVec) &&& 4294967295) =
      packOffset x y := by
    rw [signExtend_u32_shl32, signExtend_u32_and_low32]; rfl
  rw [← hpack]
  jvm_to_fast
  dsimp only [initJvmState, Jvm.initJvmState]
  jvm_auto_step

theorem offset_jbKt_lerp_equiv
    (lerpOffset : UInt64 → UInt64 → Float32 → UInt64)
    (start stop : UInt64) (fraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (mkFactoryHooks lerpOffset) 10 Offset_jbKt_lerp_prog
        (initJvmState [(0, .i64 start), (2, .i64 stop), (4, .f32 fraction)]) =
        some (.i64 (lerpOffset start stop fraction), endSt) := by
  jvm_to_fast
  dsimp only [initJvmState, Jvm.initJvmState]
  jvm_auto_step

/-- Normal `<clinit>` execution of `RectExtensionsKt$WhenMappings`: builds `$EnumSwitchMapping$0 = [1, 2]`. -/
theorem rectWhenMappings_clinit_normal :
    ∃ endSt,
      Jvm.runJvmResWithHandlers (mkFactoryHooks) RectExtensionsKt_WhenMappings_clinit_handlers
        (fun _ _ => none) 30 RectExtensionsKt_WhenMappings_clinit_prog
        (initJvmState []) = some (.returned .unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/geometry/RectExtensionsKt$WhenMappings"
        "$EnumSwitchMapping$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 = some (.intArray #[1, 2]) := by
  jvm_to_fast
  · dsimp only [initJvmState, Jvm.initJvmState]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- Exception-handler `<clinit>` execution when `LayoutDirection.Ltr` throws `NoSuchFieldError`:
handler catches the error and still initializes `Rtl -> 2`, yielding `[0, 2]`. -/
theorem rectWhenMappings_clinit_catch_ltr :
    let throwOnLtr : Jvm.JvmThrowHook GeomExt Unit := fun st instr =>
      match instr with
      | .getstatic "androidx/compose/ui/unit/LayoutDirection" "Ltr" _ =>
        let (addr, h') := st.jvmHeap.alloc (.instance "java/lang/NoSuchFieldError" [])
        some (.heapRef addr, h', st.heap)
      | _ => none
    ∃ endSt,
      Jvm.runJvmResWithHandlers (mkFactoryHooks) RectExtensionsKt_WhenMappings_clinit_handlers
        throwOnLtr 30 RectExtensionsKt_WhenMappings_clinit_prog
        (initJvmState []) = some (.returned .unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/geometry/RectExtensionsKt$WhenMappings"
        "$EnumSwitchMapping$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 = some (.intArray #[0, 2]) := by
  intro throwOnLtr
  jvm_to_fast
  · dsimp only [initJvmState, Jvm.initJvmState]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- Exception-handler `<clinit>` execution when `LayoutDirection.Rtl` throws `NoSuchFieldError`:
handler catches the error after setting `Ltr -> 1`, yielding `[1, 0]`. -/
theorem rectWhenMappings_clinit_catch_rtl :
    let throwOnRtl : Jvm.JvmThrowHook GeomExt Unit := fun st instr =>
      match instr with
      | .getstatic "androidx/compose/ui/unit/LayoutDirection" "Rtl" _ =>
        let (addr, h') := st.jvmHeap.alloc (.instance "java/lang/NoSuchFieldError" [])
        some (.heapRef addr, h', st.heap)
      | _ => none
    ∃ endSt,
      Jvm.runJvmResWithHandlers (mkFactoryHooks) RectExtensionsKt_WhenMappings_clinit_handlers
        throwOnRtl 30 RectExtensionsKt_WhenMappings_clinit_prog
        (initJvmState []) = some (.returned .unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/geometry/RectExtensionsKt$WhenMappings"
        "$EnumSwitchMapping$0" = some (.heapRef 1) ∧
      endSt.jvmHeap.get? 1 = some (.intArray #[1, 0]) := by
  intro throwOnRtl
  jvm_to_fast
  · dsimp only [initJvmState, Jvm.initJvmState]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

end Geometry.KotlinJvmVerification
