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

namespace Preferences.KotlinJvmVerification
open Preferences.JvmVerification
open Preferences.KotlinJvmBytecode

private def domainObjStepInvokeSpecial (st : PState) (cls method desc : String) :
    Sum (Option PState) (Option PVal) :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/ToolConfig$Draw", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/ToolConfig$Erase", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/ToolConfig$None", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/ToolConfig$Pan", "<init>", "()V",
      .heapRef addr :: rest
  | "com/alexvanyo/composelife/preferences/ToolConfig$Select", "<init>", "()V",
      .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | _, _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc

private def domainObjHooks : Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with stepInvokeSpecial := domainObjStepInvokeSpecial }

local instance : Jvm.HasDefaultIsZero domainObjHooks := ⟨rfl⟩

/-! ### `AlgorithmType` data objects (20 methods) -/

theorem algorithmType_flatLeanHashLife_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_FlatLeanHashLifeAlgorithm_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_flatLeanHashLife_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_FlatLeanHashLifeAlgorithm_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "FlatLeanHashLifeAlgorithm", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_flatLeanHashLife_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_FlatLeanHashLifeAlgorithm_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 3562266795, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_flatLeanHashLife_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_FlatLeanHashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_FlatLeanHashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_FlatLeanHashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem algorithmType_flatLeanHashLife_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_FlatLeanHashLifeAlgorithm_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem algorithmType_hashLife_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_HashLifeAlgorithm_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_hashLife_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_HashLifeAlgorithm_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "HashLifeAlgorithm", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_hashLife_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_HashLifeAlgorithm_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 2119054954, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_hashLife_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_HashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_HashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_HashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem algorithmType_hashLife_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_HashLifeAlgorithm_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem algorithmType_leanHashLife_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_LeanHashLifeAlgorithm_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_leanHashLife_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_LeanHashLifeAlgorithm_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "LeanHashLifeAlgorithm", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_leanHashLife_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_LeanHashLifeAlgorithm_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 3204990244, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_leanHashLife_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_LeanHashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_LeanHashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_LeanHashLifeAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem algorithmType_leanHashLife_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_LeanHashLifeAlgorithm_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem algorithmType_naive_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_NaiveAlgorithm_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_naive_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_NaiveAlgorithm_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "NaiveAlgorithm", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_naive_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 AlgorithmType_NaiveAlgorithm_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 2340056517, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem algorithmType_naive_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_NaiveAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_NaiveAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 AlgorithmType_NaiveAlgorithm_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem algorithmType_naive_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 AlgorithmType_NaiveAlgorithm_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### `DarkThemeConfig` data objects (15 methods) -/

theorem darkThemeConfig_dark_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 DarkThemeConfig_Dark_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_dark_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 DarkThemeConfig_Dark_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "Dark", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_dark_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 DarkThemeConfig_Dark_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 3192832133, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_dark_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_Dark_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_Dark_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_Dark_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem darkThemeConfig_dark_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 DarkThemeConfig_Dark_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem darkThemeConfig_followSystem_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 DarkThemeConfig_FollowSystem_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_followSystem_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 DarkThemeConfig_FollowSystem_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "FollowSystem", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_followSystem_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 DarkThemeConfig_FollowSystem_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 800498511, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_followSystem_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_FollowSystem_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_FollowSystem_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_FollowSystem_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem darkThemeConfig_followSystem_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 DarkThemeConfig_FollowSystem_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem darkThemeConfig_light_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 DarkThemeConfig_Light_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_light_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 DarkThemeConfig_Light_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "Light", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_light_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 DarkThemeConfig_Light_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 201164263, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem darkThemeConfig_light_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_Light_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_Light_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 DarkThemeConfig_Light_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem darkThemeConfig_light_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 DarkThemeConfig_Light_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### `ToolConfig` data objects (25 methods) -/

theorem toolConfig_draw_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Draw" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Draw_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_draw_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Draw_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "Draw", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_draw_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Draw_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 495151714, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_draw_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Draw" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Draw" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Draw_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Draw_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Draw_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem toolConfig_draw_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Draw_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/ToolConfig$Draw"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem toolConfig_erase_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Erase" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Erase_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_erase_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Erase_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "Erase", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_erase_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Erase_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 2465724744, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_erase_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Erase" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Erase" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Erase_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Erase_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Erase_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem toolConfig_erase_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Erase_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/ToolConfig$Erase"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem toolConfig_none_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$None" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_None_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_none_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_None_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "None", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_none_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_None_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 495447126, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_none_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$None" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$None" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_None_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_None_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_None_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem toolConfig_none_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_None_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/ToolConfig$None"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem toolConfig_pan_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Pan" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Pan_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_pan_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Pan_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "Pan", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_pan_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Pan_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 985814975, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_pan_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Pan" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Pan" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Pan_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Pan_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Pan_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem toolConfig_pan_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Pan_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/ToolConfig$Pan"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem toolConfig_select_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Select" [])).2
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Select_init_prog
        (initPrefJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  dsimp only; jvm_to_fast
  dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_select_toString_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Select_toString_prog
        (initPrefJvmState [(0, self)]) = some (.str "Select", endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_select_hashCode_equiv (self : PVal) :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 5 ToolConfig_Select_hashCode_prog
        (initPrefJvmState [(0, self)]) = some (.i32 3812139674, endSt) := by
  jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem toolConfig_select_equals_equiv :
    let jh0 := (({} : Jvm.JvmHeap PrefExt).alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Select" [])).2
    let jh1 := (jh0.alloc
      (.instance "com/alexvanyo/composelife/preferences/ToolConfig$Select" [])).2
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Select_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 0)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Select_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .heapRef 1)] jh1) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes domainObjHooks 20 ToolConfig_Select_equals_prog
      (initPrefJvmState [(0, .heapRef 0), (1, .null)] jh1) = some (.i32 0, endSt)) := by
  dsimp only; refine ⟨?_, ?_, ?_⟩ <;> (jvm_to_fast; dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem toolConfig_select_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes domainObjHooks 10 ToolConfig_Select_clinit_prog
        (initPrefJvmState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/preferences/ToolConfig$Select"
        "INSTANCE" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initPrefJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

end Preferences.KotlinJvmVerification
