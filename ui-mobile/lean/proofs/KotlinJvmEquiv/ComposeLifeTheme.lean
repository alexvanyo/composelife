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

import Jvm.Proofs
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `ComposeLifeTheme` and `Theme_nonAndroidKt`. -/
inductive CltUserExt where
  | themeSingleton
  | lightColorSchemeObj
  | darkColorSchemeObj
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap providing symbolic Material3 `ColorScheme` channels (`onSurface`, `surface`). -/
structure CltUserHeap where
  onSurfaceColor : UInt64 := 0xFF1C1B1F00000000
  surfaceColor : UInt64 := 0xFFFFFBFE00000000
  deriving DecidableEq, Repr, Inhabited

abbrev CltExt := ComposeExt CltUserExt
abbrev CltHeap := ComposeHeap CltUserExt CltUserHeap
abbrev CltVal := Jvm.JvmVal CltExt

/-- Active composer heap (inside a parent restart group) for `ComposeLifeTheme.colorScheme`. -/
def cltActiveInitHeap (traceEnabled : Bool := false) (u : CltUserHeap := default) : CltHeap :=
  { composer := Compose.startRestartGroup { traceEnabled := traceEnabled } 0, user := u }

/-- Pure sRGB `Color.copy(alpha = alphaByte)` specification preserving RGB channels of `color`. -/
def cltExpectedCopyAlpha (color : UInt64) (alphaByte : UInt64) : UInt64 :=
  (alphaByte <<< 56) |||
  (((color >>> 48) &&& 0xFF) <<< 48) |||
  (((color >>> 40) &&& 0xFF) <<< 40) |||
  (((color >>> 32) &&& 0xFF) <<< 32)

/-- Local descriptor-arity table for `ComposeLifeTheme` and `Theme_nonAndroidKt` so kernel reduction
    does not scan descriptors or module-wide tables on every invoke instruction. -/
private def cltDescArity (cls method _desc : String) : Option Nat :=
  match method with
  | "endReplaceGroup" | "isTraceInProgress" | "traceEventEnd"
  | "getOnSurface-0d7_KjU" | "getSurface-0d7_KjU" => some 0
  | "startReplaceGroup" | "sourceInformationMarkerEnd" => some 1
  | "sourceInformation" | "getColorScheme" | "checkNotNullParameter" => some 2
  | "sourceInformationMarkerStart" | "getDarkColorScheme" | "getLightColorScheme" => some 3
  | "traceEventStart" => some 4
  | "copy-wmQWz5c$default" => some 7
  | "lightColorScheme-_VG5OTI$default" | "darkColorScheme-_VG5OTI$default" => some 51
  | "<init>" =>
    match cls with
    | "java/lang/Object" | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme" => some 0
    | _ => none
  | _ => none

/-- Single-pass validator for the exact 51-argument `$default` convention of Material3
    `lightColorScheme`/`darkColorScheme`: 48 `Color` (`J`) slots, `mask1 = 0xFFFFFFFF`,
    `mask2 = 0xFFFF` (all 48 defaulted), and `handler = null`. -/
private def cltCheckDefaultColorSchemeArgs : Nat → List CltVal → Bool
  | 0, [.i32 4294967295, .i32 65535, .null] => true
  | n + 1, .i64 _ :: rest => cltCheckDefaultColorSchemeArgs n rest
  | _, _ => false

private def cltMkHooks
    (runThemeInit : List CltVal → Jvm.JvmHeap CltExt → CltHeap →
      Option (Option CltVal × Jvm.JvmHeap CltExt × CltHeap) := fun _ _ _ => none)
    (runGetDarkColorScheme : List CltVal → Jvm.JvmHeap CltExt → CltHeap →
      Option (Option CltVal × Jvm.JvmHeap CltExt × CltHeap) := fun _ _ _ => none)
    (runGetLightColorScheme : List CltVal → Jvm.JvmHeap CltExt → CltHeap →
      Option (Option CltVal × Jvm.JvmHeap CltExt × CltHeap) := fun _ _ _ => none) :
    Jvm.JvmHooks CltExt CltHeap :=
  mkComposeHooks
    (descArity := cltDescArity)
    (userEqualsModeled := fun
      | .themeSingleton | .lightColorSchemeObj | .darkColorSchemeObj => true)
    (userRefEq? := fun a b =>
      match a, b with
      | .themeSingleton, .themeSingleton => some true
      | _, _ => none)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .themeSingleton, "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme" => some (.ext (.user u))
      | .lightColorSchemeObj, "androidx/compose/material3/ColorScheme" => some (.ext (.user u))
      | .darkColorSchemeObj, "androidx/compose/material3/ColorScheme" => some (.ext (.user u))
      | _, _ => none)
    (userInvokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "androidx/compose/material3/ColorScheme", "getOnSurface-0d7_KjU", "()J", [.ext .colorScheme] =>
        some (some (.i64 st.heap.user.onSurfaceColor), st.jvmHeap, st.heap)
      | "androidx/compose/material3/ColorScheme", "getSurface-0d7_KjU", "()J", [.ext .colorScheme] =>
        some (some (.i64 st.heap.user.surfaceColor), st.jvmHeap, st.heap)
      | _, _, _, _ => none)
    (userInvokeSpecial := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme", "<init>", "()V",
          [recv@(.allocRef "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme")] =>
        runThemeInit [recv] st.jvmHeap st.heap
      | _, _, _, _ => none)
    (userInvokeStatic := fun st cls method desc args =>
      match cls, method, desc, args with
      | "androidx/compose/material3/ColorSchemeKt", "lightColorScheme-_VG5OTI$default",
          "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
          args =>
        if cltCheckDefaultColorSchemeArgs 48 args then
          some (some (.ext (.user .lightColorSchemeObj)), st.jvmHeap, st.heap)
        else none
      | "androidx/compose/material3/ColorSchemeKt", "darkColorScheme-_VG5OTI$default",
          "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
          args =>
        if cltCheckDefaultColorSchemeArgs 48 args then
          some (some (.ext (.user .darkColorSchemeObj)), st.jvmHeap, st.heap)
        else none
      | "com/alexvanyo/composelife/ui/mobile/Theme_nonAndroidKt", "getDarkColorScheme",
          "(Lcom/alexvanyo/composelife/ui/mobile/ComposeLifeTheme;Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;",
          [recv, c, ch] =>
        runGetDarkColorScheme [recv, c, ch] st.jvmHeap st.heap
      | "com/alexvanyo/composelife/ui/mobile/Theme_nonAndroidKt", "getLightColorScheme",
          "(Lcom/alexvanyo/composelife/ui/mobile/ComposeLifeTheme;Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;",
          [recv, c, ch] =>
        runGetLightColorScheme [recv, c, ch] st.jvmHeap st.heap
      | _, _, _, _ => none)

/-- Base hooks for leaf methods (`<init>`, `getLightColorScheme`, `getDarkColorScheme`, and cell color getters). -/
def cltBaseHooks : Jvm.JvmHooks CltExt CltHeap :=
  cltMkHooks

/-- Compositional hooks executing lifted `ComposeLifeTheme.<init>`, `Theme_nonAndroidKt.getDarkColorScheme`,
    and `Theme_nonAndroidKt.getLightColorScheme` bytecode end-to-end. -/
def cltHooks : Jvm.JvmHooks CltExt CltHeap :=
  cltMkHooks
    (runThemeInit := fun args jh hp =>
      match args with
      | [recv] =>
        match Jvm.runJvmResFast cltBaseHooks 10 ComposeLifeTheme_init_prog 0 ComposeLifeTheme_init_prog
            (initComposeState [(0, recv)] hp jh) with
        | some (.unit, endSt) => some (some (.ext (.user .themeSingleton)), endSt.jvmHeap, endSt.heap)
        | _ => none
      | _ => none)
    (runGetDarkColorScheme := evalLiftedStatic cltBaseHooks 100 Theme_nonAndroidKt_getDarkColorScheme_prog)
    (runGetLightColorScheme := evalLiftedStatic cltBaseHooks 100 Theme_nonAndroidKt_getLightColorScheme_prog)

/-! ### `ComposeLifeTheme.<init>` and `<clinit>` -/

/-- `ComposeLifeTheme.<init>()V` delegates cleanly to `java.lang.Object.<init>()V` and preserves all state. -/
theorem composeLifeTheme_init_equiv (hp : CltHeap) (jh : Jvm.JvmHeap CltExt) :
    ∃ endSt,
      Jvm.runJvmRes cltBaseHooks 10 ComposeLifeTheme_init_prog
        (initComposeState [(0, .allocRef "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme")] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- `ComposeLifeTheme.<clinit>()V` allocates the singleton, runs lifted `ComposeLifeTheme.<init>()V`,
    and publishes `ComposeLifeTheme.INSTANCE` on the JVM static heap. -/
theorem composeLifeTheme_clinit_equiv (hp : CltHeap) (jh : Jvm.JvmHeap CltExt) :
    ∃ endSt,
      Jvm.runJvmRes cltHooks 20 ComposeLifeTheme_clinit_prog
        (initComposeState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/mobile/ComposeLifeTheme" "INSTANCE" =
        some (.ext (.user .themeSingleton)) ∧
      endSt.heap = hp :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-! ### `Theme_nonAndroidKt.getLightColorScheme` and `getDarkColorScheme` -/

/-- `Theme_nonAndroidKt.getLightColorScheme` validates `<this>` non-null and delegates to
    `ColorSchemeKt.lightColorScheme$default` with all 48 parameters defaulted, for all `changed` and user heaps. -/
theorem themeNonAndroid_getLightColorScheme_equiv (changed : UInt32) (u : CltUserHeap) :
    ∃ endSt,
      Jvm.runJvmRes cltBaseHooks 100 Theme_nonAndroidKt_getLightColorScheme_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.ext (.user .lightColorSchemeObj), endSt) ∧
      endSt.heap.user = u :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- `Theme_nonAndroidKt.getDarkColorScheme` validates `<this>` non-null and delegates to
    `ColorSchemeKt.darkColorScheme$default` with all 48 parameters defaulted, for all `changed` and user heaps. -/
theorem themeNonAndroid_getDarkColorScheme_equiv (changed : UInt32) (u : CltUserHeap) :
    ∃ endSt,
      Jvm.runJvmRes cltBaseHooks 100 Theme_nonAndroidKt_getDarkColorScheme_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := u }) =
        some (.ext (.user .darkColorSchemeObj), endSt) ∧
      endSt.heap.user = u :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-! ### `ComposeLifeTheme.colorScheme` -/

/-- `ComposeLifeTheme.colorScheme(darkTheme)` executes lifted `Theme_nonAndroidKt.getDarkColorScheme`
    when `darkTheme = true` and `Theme_nonAndroidKt.getLightColorScheme` when `darkTheme = false`
    inside a balanced replace group, for all `darkTheme`, `changed`, and user heaps. -/
theorem composeLifeTheme_colorScheme_equiv (darkTheme : Bool) (changed : UInt32) (u : CltUserHeap) :
    ∃ endSt,
      Jvm.runJvmRes cltHooks 100 ComposeLifeTheme_colorScheme_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)),
           (1, .i32 (if darkTheme then 1 else 0)),
           (2, .ext .composer),
           (3, .i32 changed)]
          (cltActiveInitHeap false u)) =
        some (.ext (.user (if darkTheme then .darkColorSchemeObj else .lightColorSchemeObj)), endSt) ∧
      endSt.heap.user = u ∧
      endSt.heap.composer.groupStack.length = 1 := by
  cases darkTheme <;>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-! ### `ComposeLifeTheme` Cell Color Getters -/

/-- `ComposeLifeTheme.aliveCellColor` returns `MaterialTheme.colorScheme.onSurface` for any `onSurface` color. -/
theorem composeLifeTheme_getAliveCellColor_equiv (onSurfaceColor surfaceColor : UInt64)
    (changed : UInt32) (traceEnabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled },
            user := { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } }) =
        some (.i64 onSurfaceColor, endSt) ∧
      endSt.heap.user = { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } := by
  cases traceEnabled <;>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- `ComposeLifeTheme.deadCellColor` returns `MaterialTheme.colorScheme.surface` for any `surface` color. -/
theorem composeLifeTheme_getDeadCellColor_equiv (onSurfaceColor surfaceColor : UInt64)
    (changed : UInt32) (traceEnabled : Bool) :
    ∃ endSt,
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { composer := { traceEnabled := traceEnabled },
            user := { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } }) =
        some (.i64 surfaceColor, endSt) ∧
      endSt.heap.user = { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } := by
  cases traceEnabled <;>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- Minimal fast stepper for splitting `Jvm.runJvmResFast` at a target `pc` (handling `.ifeq` and straight-line steps). -/
private def cltStepFastUntil (hooks : Jvm.JvmHooks CltExt CltHeap) (stopPc : Nat) :
    Nat → List Jvm.JvmInstr → Nat → List Jvm.JvmInstr →
    Jvm.JvmState CltExt CltHeap →
    Option (Nat × List Jvm.JvmInstr × Jvm.JvmState CltExt CltHeap)
  | 0, _, _, _, _ => none
  | fuel + 1, prog, pc, instrs, st =>
    if pc == stopPc then some (fuel + 1, instrs, st)
    else match instrs with
    | [] => none
    | .ifeq target :: rest =>
      match st.stack with
      | v :: srest =>
        match hooks.isZero? v with
        | some true =>
          cltStepFastUntil hooks stopPc fuel prog target (prog.drop target) { st with pc := target, stack := srest }
        | some false =>
          cltStepFastUntil hooks stopPc fuel prog (pc + 1) rest { st with pc := pc + 1, stack := srest }
        | none => none
      | _ => none
    | instr :: rest =>
      if Jvm.isBranchInstr instr then none
      else match instr with
      | .i2l => none
      | _ =>
        match Jvm.stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc == pc + 1 then cltStepFastUntil hooks stopPc fuel prog (pc + 1) rest st'
          else none
        | _ => none

private theorem cltRunJvmResFast_of_stepFastUntil
    (hooks : Jvm.JvmHooks CltExt CltHeap) (stopPc : Nat) :
    ∀ (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat) (instrs : List Jvm.JvmInstr)
      (st : Jvm.JvmState CltExt CltHeap)
      (rem : Nat) (instrs' : List Jvm.JvmInstr) (st' : Jvm.JvmState CltExt CltHeap),
      cltStepFastUntil hooks stopPc fuel prog pc instrs st = some (rem, instrs', st') →
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog stopPc instrs' st'
  | 0, _, _, _, _, _, _, _, h => by simp [cltStepFastUntil] at h
  | fuel + 1, prog, pc, instrs, st, rem, instrs', st', h => by
    unfold cltStepFastUntil at h
    split at h
    · rename_i heq
      have hpc : pc = stopPc := by simpa using heq
      injection h with h1
      rcases h1 with ⟨rfl, rfl, rfl⟩
      subst hpc
      rfl
    · split at h
      · simp at h
      · rename_i target rest
        simp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, ↓reduceIte]
        cases hstk : st.stack with
        | nil => simp [hstk] at h
        | cons v srest =>
          simp only [hstk] at h ⊢
          cases hz : hooks.isZero? v with
          | none => simp [hz] at h
          | some b =>
            simp only [hz] at h ⊢
            cases b with
            | true =>
              exact cltRunJvmResFast_of_stepFastUntil hooks stopPc fuel prog target (prog.drop target) _ rem instrs' st' h
            | false =>
              exact cltRunJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest _ rem instrs' st' h
      · rename_i instr rest _
        split at h
        · simp at h
        · rename_i hnb
          have hbr : Jvm.isBranchInstr instr = false := Bool.eq_false_iff.mpr hnb
          split at h
          · simp at h
          · rename_i hni2l
            cases hs : Jvm.stepInstr hooks instr { st with pc := pc } with
            | inr _ => simp [hs] at h
            | inl o =>
              cases o with
              | none => simp [hs] at h
              | some st1 =>
                simp only [hs] at h
                split at h
                · rename_i hpc1
                  have hpc1' : st1.pc = pc + 1 := by simpa using hpc1
                  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) hbr (fun h2 => hni2l h2.1) hs hpc1']
                  exact cltRunJvmResFast_of_stepFastUntil hooks stopPc fuel prog (pc + 1) rest st1 rem instrs' st' h
                · simp at h

/-- Single-step symbolic reduction of `Color.copy-wmQWz5c$default(color, 0.4f, 0, 0, 0, 14, null)` for any sRGB `color`. -/
private theorem cltStep_copyColorAlpha04
    (color : UInt64) (hSrgb : (color &&& 0x3F) = 0)
    (pc : Nat) (stkRest : List CltVal) (locs : Nat → CltVal)
    (jh : Jvm.JvmHeap CltExt) (hp : CltHeap) :
    Jvm.stepInstr cltBaseHooks
      (.invokestatic "androidx/compose/ui/graphics/Color" "copy-wmQWz5c$default" "(JFFFFILjava/lang/Object;)J")
      { pc := pc,
        stack := .null :: .i32 14 :: .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 0) ::
          .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 1053609165) :: .i64 color :: stkRest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some
        { pc := pc + 1,
          stack := .i64 (cltExpectedCopyAlpha color 0x66) :: stkRest,
          locals := locs, jvmHeap := jh, heap := hp }) := by
  have hSrgbBool : ((color &&& 0x3F) == 0) = true := beq_iff_eq.mpr hSrgb
  have hpop :
      popArgs 7
        (.null :: .i32 14 :: .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 0) ::
          .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 1053609165) :: .i64 color :: stkRest) =
        some ([.i64 color, .f32 (Float32.ofBits 1053609165), .f32 (Float32.ofBits 0),
          .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .i32 14, .null], stkRest) := rfl
  have h7 :
      (cltDescArity "androidx/compose/ui/graphics/Color" "copy-wmQWz5c$default"
        "(JFFFFILjava/lang/Object;)J").getD (countDescArgs "(JFFFFILjava/lang/Object;)J") = 7 := rfl
  change cltBaseHooks.stepInvokeStatic _ _ _ _ = _
  unfold cltBaseHooks cltMkHooks mkComposeHooks
  dsimp only [Jvm.JvmHooks.stepInvokeStatic]
  rw [h7, hpop]
  dsimp only
  conv =>
    lhs
    arg @4
    change (if (color &&& 0x3F) == 0 then
      some (some (Jvm.JvmVal.i64 (cltExpectedCopyAlpha color 0x66)), jh, hp)
    else none)
    rw [hSrgbBool]
  rfl

/-- Single-step symbolic reduction of `Color.copy-wmQWz5c$default(color, 0.6f, 0, 0, 0, 14, null)` for any sRGB `color`. -/
private theorem cltStep_copyColorAlpha06
    (color : UInt64) (hSrgb : (color &&& 0x3F) = 0)
    (pc : Nat) (stkRest : List CltVal) (locs : Nat → CltVal)
    (jh : Jvm.JvmHeap CltExt) (hp : CltHeap) :
    Jvm.stepInstr cltBaseHooks
      (.invokestatic "androidx/compose/ui/graphics/Color" "copy-wmQWz5c$default" "(JFFFFILjava/lang/Object;)J")
      { pc := pc,
        stack := .null :: .i32 14 :: .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 0) ::
          .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 1058642330) :: .i64 color :: stkRest,
        locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some
        { pc := pc + 1,
          stack := .i64 (cltExpectedCopyAlpha color 0x99) :: stkRest,
          locals := locs, jvmHeap := jh, heap := hp }) := by
  have hSrgbBool : ((color &&& 0x3F) == 0) = true := beq_iff_eq.mpr hSrgb
  have hpop :
      popArgs 7
        (.null :: .i32 14 :: .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 0) ::
          .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 1058642330) :: .i64 color :: stkRest) =
        some ([.i64 color, .f32 (Float32.ofBits 1058642330), .f32 (Float32.ofBits 0),
          .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .i32 14, .null], stkRest) := rfl
  have h7 :
      (cltDescArity "androidx/compose/ui/graphics/Color" "copy-wmQWz5c$default"
        "(JFFFFILjava/lang/Object;)J").getD (countDescArgs "(JFFFFILjava/lang/Object;)J") = 7 := rfl
  change cltBaseHooks.stepInvokeStatic _ _ _ _ = _
  unfold cltBaseHooks cltMkHooks mkComposeHooks
  dsimp only [Jvm.JvmHooks.stepInvokeStatic]
  rw [h7, hpop]
  dsimp only
  conv =>
    lhs
    arg @4
    change (if (color &&& 0x3F) == 0 then
      some (some (Jvm.JvmVal.i64 (cltExpectedCopyAlpha color 0x99)), jh, hp)
    else none)
    rw [hSrgbBool]
  rfl

/-- `ComposeLifeTheme.pendingAliveCellColor` returns `MaterialTheme.colorScheme.onSurface.copy(alpha = 0.4f)`
    (`alphaByte = 0x66 = 102`, preserving RGB channels) for any sRGB `onSurface` color. -/
theorem composeLifeTheme_getPendingAliveCellColor_equiv (onSurfaceColor surfaceColor : UInt64)
    (hSrgb : (onSurfaceColor &&& 0x3F) = 0)
    (changed : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingAliveCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } }) =
        some (.i64 (cltExpectedCopyAlpha onSurfaceColor 0x66), endSt) ∧
      endSt.heap.user = { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } := by
  let st0 : Jvm.JvmState CltExt CltHeap := initComposeState
    [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
    { user := { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } }
  let st22 : Jvm.JvmState CltExt CltHeap :=
    { pc := 22,
      stack := [.null, .i32 14, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
        .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 1053609165), .i64 onSurfaceColor],
      locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap }
  have hpre := cltRunJvmResFast_of_stepFastUntil cltBaseHooks 22 50
    ComposeLifeTheme_getPendingAliveCellColor_prog 0 ComposeLifeTheme_getPendingAliveCellColor_prog
    st0 33 (ComposeLifeTheme_getPendingAliveCellColor_prog.drop 22) st22 rfl
  have hstep := cltStep_copyColorAlpha04 onSurfaceColor hSrgb 22 [] st0.locals st0.jvmHeap st0.heap
  have hfast :
      Jvm.runJvmResFast cltBaseHooks 50 ComposeLifeTheme_getPendingAliveCellColor_prog 0
        ComposeLifeTheme_getPendingAliveCellColor_prog st0 =
        some (.i64 (cltExpectedCopyAlpha onSurfaceColor 0x66),
          { pc := 30,
            stack := [.i64 (cltExpectedCopyAlpha onSurfaceColor 0x66)],
            locals := Jvm.setLocal st0.locals 3 (.i64 (cltExpectedCopyAlpha onSurfaceColor 0x66)),
            jvmHeap := st0.jvmHeap,
            heap := st0.heap }) := by
    rw [hpre]
    dsimp only [ComposeLifeTheme_getPendingAliveCellColor_prog, List.drop, st22]
    rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := cltBaseHooks) rfl (by simp) hstep rfl]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, rfl⟩

/-- `ComposeLifeTheme.pendingDeadCellColor` returns `MaterialTheme.colorScheme.onSurface.copy(alpha = 0.6f)`
    (`alphaByte = 0x99 = 153`, preserving RGB channels) for any sRGB `onSurface` color. -/
theorem composeLifeTheme_getPendingDeadCellColor_equiv (onSurfaceColor surfaceColor : UInt64)
    (hSrgb : (onSurfaceColor &&& 0x3F) = 0)
    (changed : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cltBaseHooks 50 ComposeLifeTheme_getPendingDeadCellColor_prog
        (initComposeState
          [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
          { user := { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } }) =
        some (.i64 (cltExpectedCopyAlpha onSurfaceColor 0x99), endSt) ∧
      endSt.heap.user = { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } := by
  let st0 : Jvm.JvmState CltExt CltHeap := initComposeState
    [(0, .ext (.user .themeSingleton)), (1, .ext .composer), (2, .i32 changed)]
    { user := { onSurfaceColor := onSurfaceColor, surfaceColor := surfaceColor } }
  let st22 : Jvm.JvmState CltExt CltHeap :=
    { pc := 22,
      stack := [.null, .i32 14, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
        .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 1058642330), .i64 onSurfaceColor],
      locals := st0.locals, jvmHeap := st0.jvmHeap, heap := st0.heap }
  have hpre := cltRunJvmResFast_of_stepFastUntil cltBaseHooks 22 50
    ComposeLifeTheme_getPendingDeadCellColor_prog 0 ComposeLifeTheme_getPendingDeadCellColor_prog
    st0 33 (ComposeLifeTheme_getPendingDeadCellColor_prog.drop 22) st22 rfl
  have hstep := cltStep_copyColorAlpha06 onSurfaceColor hSrgb 22 [] st0.locals st0.jvmHeap st0.heap
  have hfast :
      Jvm.runJvmResFast cltBaseHooks 50 ComposeLifeTheme_getPendingDeadCellColor_prog 0
        ComposeLifeTheme_getPendingDeadCellColor_prog st0 =
        some (.i64 (cltExpectedCopyAlpha onSurfaceColor 0x99),
          { pc := 30,
            stack := [.i64 (cltExpectedCopyAlpha onSurfaceColor 0x99)],
            locals := Jvm.setLocal st0.locals 3 (.i64 (cltExpectedCopyAlpha onSurfaceColor 0x99)),
            jvmHeap := st0.jvmHeap,
            heap := st0.heap }) := by
    rw [hpre]
    dsimp only [ComposeLifeTheme_getPendingDeadCellColor_prog, List.drop, st22]
    rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := cltBaseHooks) rfl (by simp) hstep rfl]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, rfl⟩

end UiMobile.KotlinJvmVerification
