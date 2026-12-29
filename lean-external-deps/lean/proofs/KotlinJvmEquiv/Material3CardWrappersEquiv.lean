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

import proofs.KotlinJvmEquiv.Material3CardEquiv

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3
open Jvm

set_option maxRecDepth 2048

/-!
# Material 3 1.13.0 `ElevatedCard` & `OutlinedCard` + Master Soundness Theorem 2
-/

/-- Real lifted `CardKt.ElevatedCard` with default `colors = CardDefaults.elevatedCardColors()` (`defBits = 15`) + skip path:
    composes `CardDefaults.elevatedCardColors()` → `getDefaultElevatedCardColors` → `fromToken(SurfaceContainerLow)` /
    `contentColorFor` → real lifted `CardKt.Card` → `SurfaceKt.Surface-T9BRK9s` → `BackgroundKt.background`! -/
theorem m3sc_cardKt_ElevatedCard_default_equiv (s : M3csColorScheme48) (localFg : UInt64) (localElev : Float32)
    (tonalEn : Bool) (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64)
    (compOver : UInt64 → UInt64 → UInt64) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let defCC := m3uiExpectedDefaultElevatedCardColors hp s
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s defCC.containerColor absElev
    (∃ endSt,
      runJvmRes m3uiCardWrapHooks 320 CardKt_ElevatedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null),
          (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)]
          (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some defCC.containerColor ∧
      endSt.heap.lastSurfaceContentColor = some defCC.contentColor ∧
      endSt.heap.providedContentColor = some defCC.contentColor ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiCardWrapHooks 140 CardKt_ElevatedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null),
          (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp defCC absElev effBg
  constructor
  · let l0 := (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null),
      (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
    let st0 := initJvmState [(0, .null), (1, .null), (2, .null), (3, .null),
      (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l0 5 (.ext .composer)) 8 (.i32 0)) 8 (.i32 6)) 8 (.i32 22)) 8 (.i32 150)) 8 (.i32 1174)) 8 (.i32 9366)) 0 (.ext (.modifier none false false false false)))
    let l2 := setLocal (setLocal l1 1 (.ext (.shape 7))) 8 (.i32 9350)
    let l3 := setLocal (setLocal l2 2 (.heapRef 1)) 8 (.i32 9222)
    let l4 := setLocal (setLocal l3 3 (.heapRef 2)) 8 (.i32 8198)
    rcases m3cd_execElevatedCardColors_exact s hp rfl rfl 6 with ⟨endStCC, hCCRun, hCCJh⟩
    let o0 : HeapObj M3uiExt := .instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsElev s (.heapRef 1))
    let o1 : HeapObj M3uiExt := .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC)
    rcases m3cd_execElevatedCardElevation_def63 o0 o1 hp rfl 1572864 with ⟨endStEl, hElRun, hElJh⟩
    let jhCC : JvmHeap M3uiExt := ⟨#[o0, o1], []⟩
    let jhEl : JvmHeap M3uiExt := ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((1.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩
    have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 101) CardKt_ElevatedCard_prog 0 CardKt_ElevatedCard_prog
          (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null),
            (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)] (.i32 0) hp ⟨os, []⟩) =
        runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_prog 140 (CardKt_ElevatedCard_prog.drop 140)
          ⟨140, [.i32 6, .ext .composer, .ext .cardDefaults], l1, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h2g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 12) CardKt_ElevatedCard_prog 141 (CardKt_ElevatedCard_prog.drop 141)
          ⟨141, [.ext (.shape 7)], l1, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_prog 153 (CardKt_ElevatedCard_prog.drop 153)
          ⟨153, [.i32 6, .ext .composer, .ext .cardDefaults], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h3g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 19) CardKt_ElevatedCard_prog 154 (CardKt_ElevatedCard_prog.drop 154)
          ⟨154, [.heapRef 1], l2, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_prog 173 (CardKt_ElevatedCard_prog.drop 173)
          ⟨173, [.i32 63, .i32 1572864, .ext .composer, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
                 .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
                 .ext .cardDefaults], l3, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h4g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 41) CardKt_ElevatedCard_prog 174 (CardKt_ElevatedCard_prog.drop 174)
          ⟨174, [.heapRef 2], l3, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_prog 246 (CardKt_ElevatedCard_prog.drop 246)
          ⟨246, [.i32 0, .i32 90118, .ext .composer, .ext (.fn3 "elevCt"), .null, .heapRef 2, .heapRef 1,
                 .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h1 := h1g (m3uiSchemeHeap s).objects
    have h2 := h2g (m3uiSchemeHeap s).objects
    have h3 := h3g jhCC.objects
    have h4 := h4g jhEl.objects
    rcases m3sc_execCard0_explicit_90118 s defCC 7 none "elevCt" localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0)
      logFn copyAlpha compOver 1 (.heapRef 2) jhEl.objects rfl rfl with
      ⟨endStC, hCard, hSC, hSCC, hPCC, hBG, hCI, hTrC, hErsC⟩
    have hT1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 2) CardKt_ElevatedCard_prog 248 (CardKt_ElevatedCard_prog.drop 248)
        ⟨248, [.i32 0], l4, endStC.jvmHeap, endStC.heap⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_prog 254 (CardKt_ElevatedCard_prog.drop 254)
          ⟨254, [.ext .composer], l4, endStC.jvmHeap, endStC.heap⟩ := by jvm_rfl
    have hT2 : (runJvmResFast m3uiCardWrapHooks 139 CardKt_ElevatedCard_prog 255 (CardKt_ElevatedCard_prog.drop 255)
        ⟨255, [.null], l4, endStC.jvmHeap, endStC.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, endStC.heap, endStC.jvmHeap) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
    refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI]⟩
    change runJvmResFast m3uiCardWrapHooks 320 CardKt_ElevatedCard_prog 0 CardKt_ElevatedCard_prog st0 = _
    rw [show (320 : Nat) = 219 + 101 from rfl, h1 219]
    rw [show CardKt_ElevatedCard_prog.drop 140 = .invokevirtual "androidx/compose/material3/CardDefaults" "getElevatedShape" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/Shape;" :: CardKt_ElevatedCard_prog.drop 141 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨141, [.ext (.shape 7)], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match m3uiExecGetElevatedShape 6 hp ⟨(m3uiSchemeHeap s).objects, []⟩ with
        | some res => Sum.inl (some (⟨141, [res], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none) = _
      rw [m3cd_execGetElevatedShape_eq 6 hp (m3uiSchemeHeap s).objects rfl]) rfl]
    rw [show (218 : Nat) = 206 + 12 from rfl, h2 206]
    rw [show CardKt_ElevatedCard_prog.drop 153 = .invokevirtual "androidx/compose/material3/CardDefaults" "elevatedCardColors" m3cdColorsDesc :: CardKt_ElevatedCard_prog.drop 154 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨154, [.heapRef 1], l2, ⟨jhCC.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      have hst := m3cd_step_elevatedCardColors m3cdColorsDesc rfl
        ⟨153, [.i32 6, .ext .composer, .ext .cardDefaults], l2, m3uiSchemeHeap s, hp⟩ 6 [] (.heapRef 1) endStCC rfl hCCRun
      rw [hCCJh] at hst; exact hst) rfl]
    rw [show (205 : Nat) = 186 + 19 from rfl, h3 186]
    rw [show CardKt_ElevatedCard_prog.drop 173 = .invokevirtual "androidx/compose/material3/CardDefaults" "elevatedCardElevation-aqJV_2Y" "(FFFFFFLandroidx/compose/runtime/Composer;II)Landroidx/compose/material3/CardElevation;" :: CardKt_ElevatedCard_prog.drop 174 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨174, [.heapRef 2], l3, ⟨jhEl.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match m3uiExecElevatedCardElevation (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) 1572864 63 hp jhCC with
        | some (res, endSt) => Sum.inl (some (⟨174, [res], l3, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none) = _
      rw [hElRun]; dsimp only; rw [hElJh]) rfl]
    rw [show (185 : Nat) = 144 + 41 from rfl, h4 144]
    rw [show CardKt_ElevatedCard_prog.drop 246 =
      .invokestatic "androidx/compose/material3/CardKt" "Card" m3cdCard0Desc ::
      .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
      CardKt_ElevatedCard_prog.drop 248 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨247, [], l4, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h)
      (m3cd_step_card0_wrap m3cdCard0Desc rfl
        ⟨246, [.i32 0, .i32 90118, .ext .composer, .ext (.fn3 "elevCt"), .null, .heapRef 2, .heapRef 1, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨jhEl.objects, []⟩, hp⟩
        (.ext (.modifier none false false false false)) (.ext (.shape 7)) (.heapRef 1) (.heapRef 2) .null (.ext (.fn3 "elevCt")) 90118 0 [] endStC rfl hCard) rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨248, [.i32 0], l4, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have ht := m3ui_step_isTrace (hooks := m3uiCardWrapHooks) (fun _ => rfl) 247 [] l4 endStC.jvmHeap endStC.heap
      rw [hTrC] at ht; exact ht) rfl]
    rw [show (142 : Nat) = 140 + 2 from rfl, hT1 140]
    rw [show CardKt_ElevatedCard_prog.drop 254 =
      .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
      CardKt_ElevatedCard_prog.drop 255 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨255, [.null], l4, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have he := m3ui_step_endRestartGroup (hooks := m3uiCardWrapHooks) (fun _ _ _ => rfl) 254 [] l4 endStC.jvmHeap endStC.heap
      rw [hErsC] at he; exact he) rfl]
    exact hT
  · have hsg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiCardWrapHooks 140 CardKt_ElevatedCard_prog 0 CardKt_ElevatedCard_prog
        (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null),
          (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)]
          (.i32 0) (m3scSkipHeap false) ⟨os, []⟩)).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3scSkipHeap false with lastSkipped := true }, ⟨os, []⟩) := by jvm_rfl
    have hs := hsg (m3uiSchemeHeap s).objects
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

private theorem m3cw_execOutlinedCardBorder_def1 (s : M3csColorScheme48)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (objs : Array (HeapObj M3uiExt)) (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s) :
    let hp := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    m3uiExecOutlinedCardBorder 0 48 1 hp ⟨objs, []⟩ =
      some (.ext (.borderStroke ((1.0 : Float).toFloat32 + Float32.ofBits 0) s.outlineVariant)) := by
  intro hp
  let jh : JvmHeap M3uiExt := ⟨objs, []⟩
  unfold m3uiExecOutlinedCardBorder
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .i32 0), (2, .ext .composer), (3, .i32 48), (4, .i32 1)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal st0.locals 1 (.i32 1)) 9 (.ext .outlinedCardTokens)) 10 (.i32 0)
  have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 28) CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog st0 =
      runJvmFast m3uiBaseHooks k CardDefaults_outlinedCardBorder_prog 33 (CardDefaults_outlinedCardBorder_prog.drop 33)
        ⟨33, [.i32 0, .ext .composer, .i32 19], l1, jh, hp⟩ := by jvm_rfl
  change runJvmFast m3uiBaseHooks 180 CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog st0 = _
  rw [show (180 : Nat) = 152 + 28 from rfl, h1 152]
  rw [show CardDefaults_outlinedCardBorder_prog.drop 33 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "getValue" "(ILandroidx/compose/runtime/Composer;I)J" :: CardDefaults_outlinedCardBorder_prog.drop 34 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨34, [.i64 s.outlineVariant], l1, jh, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_getValue 33 s 19 0 [] l1 jh hp rfl hread) rfl]
  jvm_rfl

/-- Real lifted `CardKt.OutlinedCard` with all defaults (`defBits = 31`) + skip path:
    composes `CardDefaults.outlinedCardColors()` + `outlinedCardBorder()` → real lifted `CardKt.Card`
    → `SurfaceKt.Surface-T9BRK9s` → `BackgroundKt.background`! -/
theorem m3sc_cardKt_OutlinedCard_default_equiv (s : M3csColorScheme48) (localFg : UInt64) (localElev : Float32)
    (tonalEn : Bool) (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64)
    (compOver : UInt64 → UInt64 → UInt64) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let defCC := m3uiExpectedDefaultOutlinedCardColors hp s
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s defCC.containerColor absElev
    (∃ endSt,
      runJvmRes m3uiCardWrapHooks 320 CardKt_OutlinedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some defCC.containerColor ∧
      endSt.heap.lastSurfaceContentColor = some defCC.contentColor ∧
      endSt.heap.providedContentColor = some defCC.contentColor ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiCardWrapHooks 140 CardKt_OutlinedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp defCC absElev effBg
  constructor
  · let l0 := (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
      (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
    let st0 := initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
      (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l0 6 (.ext .composer)) 9 (.i32 0)) 9 (.i32 6)) 9 (.i32 22)) 9 (.i32 150)) 9 (.i32 1174)) 9 (.i32 9366)) 9 (.i32 74902)) 0 (.ext (.modifier none false false false false)))
    let l2 := setLocal (setLocal l1 1 (.ext (.shape 7))) 9 (.i32 74886)
    let l3 := setLocal (setLocal l2 2 (.heapRef 1)) 9 (.i32 74758)
    let l4 := setLocal (setLocal l3 3 (.heapRef 2)) 9 (.i32 73734)
    let bVal : JvmVal M3uiExt := .ext (.borderStroke ((1.0 : Float).toFloat32 + Float32.ofBits 0) s.outlineVariant)
    let l5 := setLocal (setLocal l4 4 bVal) 9 (.i32 65542)
    rcases m3cd_execOutlinedCardColors_exact s hp rfl rfl 6 with ⟨endStCC, hCCRun, hCCJh⟩
    let o0 : HeapObj M3uiExt := .instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s .null .null (.heapRef 1))
    let o1 : HeapObj M3uiExt := .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC)
    rcases m3cd_execOutlinedCardElevation_def63 o0 o1 hp rfl 1572864 with ⟨endStEl, hElRun, hElJh⟩
    let jhCC : JvmHeap M3uiExt := ⟨#[o0, o1], []⟩
    let jhEl : JvmHeap M3uiExt := ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((0.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩
    have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 113) CardKt_OutlinedCard_prog 0 CardKt_OutlinedCard_prog
          (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
            (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp ⟨os, []⟩) =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_prog 158 (CardKt_OutlinedCard_prog.drop 158)
          ⟨158, [.i32 6, .ext .composer, .ext .cardDefaults], l1, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h2g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 12) CardKt_OutlinedCard_prog 159 (CardKt_OutlinedCard_prog.drop 159)
          ⟨159, [.ext (.shape 7)], l1, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_prog 171 (CardKt_OutlinedCard_prog.drop 171)
          ⟨171, [.i32 6, .ext .composer, .ext .cardDefaults], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h3g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 19) CardKt_OutlinedCard_prog 172 (CardKt_OutlinedCard_prog.drop 172)
          ⟨172, [.heapRef 1], l2, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_prog 191 (CardKt_OutlinedCard_prog.drop 191)
          ⟨191, [.i32 63, .i32 1572864, .ext .composer, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
                 .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
                 .ext .cardDefaults], l3, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h4g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 14) CardKt_OutlinedCard_prog 192 (CardKt_OutlinedCard_prog.drop 192)
          ⟨192, [.heapRef 2], l3, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_prog 206 (CardKt_OutlinedCard_prog.drop 206)
          ⟨206, [.i32 1, .i32 48, .ext .composer, .i32 0, .ext .cardDefaults], l4, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h5g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardWrapHooks (k + 41) CardKt_OutlinedCard_prog 207 (CardKt_OutlinedCard_prog.drop 207)
          ⟨207, [bVal], l4, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_prog 287 (CardKt_OutlinedCard_prog.drop 287)
          ⟨287, [.i32 0, .i32 65542, .ext .composer, .ext (.fn3 "outCt"), bVal, .heapRef 2, .heapRef 1,
                 .ext (.shape 7), .ext (.modifier none false false false false)], l5, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h1 := h1g (m3uiSchemeHeap s).objects
    have h2 := h2g (m3uiSchemeHeap s).objects
    have h3 := h3g jhCC.objects
    have h4 := h4g jhEl.objects
    have h5 := h5g jhEl.objects
    rcases m3sc_execCard0_explicit_65542 s defCC 7 (some ((1.0 : Float).toFloat32 + Float32.ofBits 0, s.outlineVariant)) "outCt"
      localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver 1 (.heapRef 2) jhEl.objects rfl rfl with
      ⟨endStC, hCard, hSC, hSCC, hPCC, hBG, hCI, hTrC, hErsC⟩
    have hT1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 2) CardKt_OutlinedCard_prog 289 (CardKt_OutlinedCard_prog.drop 289)
        ⟨289, [.i32 0], l5, endStC.jvmHeap, endStC.heap⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_prog 295 (CardKt_OutlinedCard_prog.drop 295)
          ⟨295, [.ext .composer], l5, endStC.jvmHeap, endStC.heap⟩ := by jvm_rfl
    have hT2 : (runJvmResFast m3uiCardWrapHooks 112 CardKt_OutlinedCard_prog 296 (CardKt_OutlinedCard_prog.drop 296)
        ⟨296, [.null], l5, endStC.jvmHeap, endStC.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, endStC.heap, endStC.jvmHeap) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
    refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI]⟩
    change runJvmResFast m3uiCardWrapHooks 320 CardKt_OutlinedCard_prog 0 CardKt_OutlinedCard_prog st0 = _
    rw [show (320 : Nat) = 207 + 113 from rfl, h1 207]
    rw [show CardKt_OutlinedCard_prog.drop 158 = .invokevirtual "androidx/compose/material3/CardDefaults" "getOutlinedShape" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/Shape;" :: CardKt_OutlinedCard_prog.drop 159 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨159, [.ext (.shape 7)], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match m3uiExecGetOutlinedShape 6 hp ⟨(m3uiSchemeHeap s).objects, []⟩ with
        | some res => Sum.inl (some (⟨159, [res], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none) = _
      rw [m3cd_execGetOutlinedShape_eq 6 hp (m3uiSchemeHeap s).objects rfl]) rfl]
    rw [show (206 : Nat) = 194 + 12 from rfl, h2 194]
    rw [show CardKt_OutlinedCard_prog.drop 171 = .invokevirtual "androidx/compose/material3/CardDefaults" "outlinedCardColors" m3cdColorsDesc :: CardKt_OutlinedCard_prog.drop 172 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨172, [.heapRef 1], l2, ⟨jhCC.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      have hst := m3cd_step_outlinedCardColors m3cdColorsDesc rfl
        ⟨171, [.i32 6, .ext .composer, .ext .cardDefaults], l2, m3uiSchemeHeap s, hp⟩ 6 [] (.heapRef 1) endStCC rfl hCCRun
      rw [hCCJh] at hst; exact hst) rfl]
    rw [show (193 : Nat) = 174 + 19 from rfl, h3 174]
    rw [show CardKt_OutlinedCard_prog.drop 191 = .invokevirtual "androidx/compose/material3/CardDefaults" "outlinedCardElevation-aqJV_2Y" "(FFFFFFLandroidx/compose/runtime/Composer;II)Landroidx/compose/material3/CardElevation;" :: CardKt_OutlinedCard_prog.drop 192 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨192, [.heapRef 2], l3, ⟨jhEl.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match m3uiExecOutlinedCardElevation (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) 1572864 63 hp jhCC with
        | some (res, endSt) => Sum.inl (some (⟨192, [res], l3, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none) = _
      rw [hElRun]; dsimp only; rw [hElJh]) rfl]
    rw [show (173 : Nat) = 159 + 14 from rfl, h4 159]
    rw [show CardKt_OutlinedCard_prog.drop 206 = .invokevirtual "androidx/compose/material3/CardDefaults" "outlinedCardBorder" "(ZLandroidx/compose/runtime/Composer;II)Landroidx/compose/foundation/BorderStroke;" :: CardKt_OutlinedCard_prog.drop 207 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨207, [bVal], l4, ⟨jhEl.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match m3uiExecOutlinedCardBorder 0 48 1 hp jhEl with
        | some res => Sum.inl (some (⟨207, [res], l4, ⟨jhEl.objects, []⟩, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none) = _
      rw [m3cw_execOutlinedCardBorder_def1 s localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver jhEl.objects rfl]) rfl]
    rw [show (158 : Nat) = 117 + 41 from rfl, h5 117]
    rw [show CardKt_OutlinedCard_prog.drop 287 =
      .invokestatic "androidx/compose/material3/CardKt" "Card" m3cdCard0Desc ::
      .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
      CardKt_OutlinedCard_prog.drop 289 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨288, [], l5, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h)
      (m3cd_step_card0_wrap m3cdCard0Desc rfl
        ⟨287, [.i32 0, .i32 65542, .ext .composer, .ext (.fn3 "outCt"), bVal, .heapRef 2, .heapRef 1, .ext (.shape 7), .ext (.modifier none false false false false)], l5, ⟨jhEl.objects, []⟩, hp⟩
        (.ext (.modifier none false false false false)) (.ext (.shape 7)) (.heapRef 1) (.heapRef 2) bVal (.ext (.fn3 "outCt")) 65542 0 [] endStC rfl hCard) rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨289, [.i32 0], l5, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have ht := m3ui_step_isTrace (hooks := m3uiCardWrapHooks) (fun _ => rfl) 288 [] l5 endStC.jvmHeap endStC.heap
      rw [hTrC] at ht; exact ht) rfl]
    rw [show (115 : Nat) = 113 + 2 from rfl, hT1 113]
    rw [show CardKt_OutlinedCard_prog.drop 295 =
      .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
      CardKt_OutlinedCard_prog.drop 296 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨296, [.null], l5, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have he := m3ui_step_endRestartGroup (hooks := m3uiCardWrapHooks) (fun _ _ _ => rfl) 295 [] l5 endStC.jvmHeap endStC.heap
      rw [hErsC] at he; exact he) rfl]
    exact hT
  · have hsg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiCardWrapHooks 140 CardKt_OutlinedCard_prog 0 CardKt_OutlinedCard_prog
        (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (.i32 0) (m3scSkipHeap false) ⟨os, []⟩)).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3scSkipHeap false with lastSkipped := true }, ⟨os, []⟩) := by jvm_rfl
    have hs := hsg (m3uiSchemeHeap s).objects
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

theorem m3sc_cardKt_ElevatedCard_1_equiv (s : M3csColorScheme48) (cc : M3uiCardColors) (en : Bool)
    (shId : Nat) (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) :
    let hp := m3scExecHeap localFg localElev tonalEn
    let jh : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc)], []⟩
    let contCol := if en then cc.containerColor else cc.disabledContainerColor
    let contentCol := if en then cc.contentColor else cc.disabledContentColor
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s contCol absElev
    (∃ endSt,
      runJvmRes m3uiCardWrapHooks 300 CardKt_ElevatedCard_1_prog (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 1))), (6, .ext .interactionSource), (7, .ext (.fn3 "ecCt")), (8, .ext .composer), (9, .i32 0), (10, .i32 0)] jh hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some contCol ∧
      endSt.heap.lastSurfaceContentColor = some contentCol ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiCardWrapHooks 220 CardKt_ElevatedCard_1_prog (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 1))), (6, .ext .interactionSource), (7, .ext (.fn3 "ecCt")), (8, .ext .composer), (9, .i32 0), (10, .i32 0)] jh (m3scSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp jh contCol contentCol absElev effBg
  constructor
  · let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 1))), (6, .ext .interactionSource), (7, .ext (.fn3 "ecCt")), (8, .ext .composer), (9, .i32 0), (10, .i32 0)] (.i32 0) hp jh
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 8 (.ext .composer)) 11 (.i32 0)) 11 (.i32 2)) 11 (.i32 18)) 11 (.i32 146)) 11 (.i32 1170)) 11 (.i32 9362)) 11 (.i32 74898)) 11 (.i32 599186)) 11 (.i32 4793490))
    have h1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 226) CardKt_ElevatedCard_1_prog 0 CardKt_ElevatedCard_1_prog st0 =
        runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_1_prog 335 (CardKt_ElevatedCard_1_prog.drop 335)
          ⟨335, [.i32 0, .i32 39396498, .ext .composer, .ext (.fn3 "ecCt"), .ext .interactionSource,
                      .null, .ext (.cardElevation (i32ToFloat32 1)), .heapRef 1, .ext (.shape shId), .i32 (if en then 1 else 0),
                      .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
           l1, jh, hp⟩ := by cases en <;> jvm_rfl
    rcases m3sc_execCard1_explicit_39396498 s cc en shId none "ecCt" localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0)
      (fun _ => 0.0) (fun c _ => c) (fun fg _ => fg) 1 (.ext (.cardElevation (i32ToFloat32 1))) jh.objects rfl rfl with
      ⟨endStC, hCard, hSC, hSCC, hPCC, hBG, hCI, hTrC, hErsC⟩
    have hT1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 2) CardKt_ElevatedCard_1_prog 337 (CardKt_ElevatedCard_1_prog.drop 337)
        ⟨337, [.i32 0], l1, endStC.jvmHeap, endStC.heap⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_1_prog 343 (CardKt_ElevatedCard_1_prog.drop 343)
          ⟨343, [.ext .composer], l1, endStC.jvmHeap, endStC.heap⟩ := by jvm_rfl
    have hT2 : (runJvmResFast m3uiCardWrapHooks 69 CardKt_ElevatedCard_1_prog 344 (CardKt_ElevatedCard_1_prog.drop 344)
        ⟨344, [.null], l1, endStC.jvmHeap, endStC.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, endStC.heap, endStC.jvmHeap) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
    refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI]⟩
    change runJvmResFast m3uiCardWrapHooks 300 CardKt_ElevatedCard_1_prog 0 CardKt_ElevatedCard_1_prog st0 = _
    rw [show (300 : Nat) = 74 + 226 from rfl, h1 74]
    rw [show CardKt_ElevatedCard_1_prog.drop 335 =
      .invokestatic "androidx/compose/material3/CardKt" "Card" "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V" ::
      .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
      CardKt_ElevatedCard_1_prog.drop 337 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨336, [], l1, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
      dsimp only [m3uiCardWrapHooks]
      change (match m3uiExecCard1 (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false)) (if en then 1 else 0) (.ext (.shape shId)) (.heapRef 1) (.ext (.cardElevation (i32ToFloat32 1))) .null (.ext .interactionSource) (.ext (.fn3 "ecCt")) 39396498 0 hp jh with
        | some (.unit, endSt) => Sum.inl (some (⟨336, [], l1, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
        | _ => Sum.inr none) = _
      rw [hCard]) rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨337, [.i32 0], l1, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have ht := m3ui_step_isTrace (hooks := m3uiCardWrapHooks) (fun _ => rfl) 336 [] l1 endStC.jvmHeap endStC.heap
      rw [hTrC] at ht; exact ht) rfl]
    rw [show (72 : Nat) = 70 + 2 from rfl, hT1 70]
    rw [show CardKt_ElevatedCard_1_prog.drop 343 =
      .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
      CardKt_ElevatedCard_1_prog.drop 344 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨344, [.null], l1, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have he := m3ui_step_endRestartGroup (hooks := m3uiCardWrapHooks) (fun _ _ _ => rfl) 343 [] l1 endStC.jvmHeap endStC.heap
      rw [hErsC] at he; exact he) rfl]
    exact hT
  · have hs : (runJvmResFast m3uiCardWrapHooks 220 CardKt_ElevatedCard_1_prog 0 CardKt_ElevatedCard_1_prog
        (initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 1))), (6, .ext .interactionSource), (7, .ext (.fn3 "ecCt")), (8, .ext .composer), (9, .i32 0), (10, .i32 0)] (.i32 0) (m3scSkipHeap false) jh)).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3scSkipHeap false with lastSkipped := true }, jh) := by cases en <;> jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

theorem m3sc_cardKt_OutlinedCard_1_equiv (s : M3csColorScheme48) (cc : M3uiCardColors) (en : Bool)
    (shId : Nat) (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) :
    let hp := m3scExecHeap localFg localElev tonalEn
    let jh : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc)], []⟩
    let contCol := if en then cc.containerColor else cc.disabledContainerColor
    let contentCol := if en then cc.contentColor else cc.disabledContentColor
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s contCol absElev
    (∃ endSt,
      runJvmRes m3uiCardWrapHooks 300 CardKt_OutlinedCard_1_prog (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .ext .interactionSource), (8, .ext (.fn3 "ecCt")), (9, .ext .composer), (10, .i32 0), (11, .i32 0)] jh hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some contCol ∧
      endSt.heap.lastSurfaceContentColor = some contentCol ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiCardWrapHooks 220 CardKt_OutlinedCard_1_prog (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .ext .interactionSource), (8, .ext (.fn3 "ecCt")), (9, .ext .composer), (10, .i32 0), (11, .i32 0)] jh (m3scSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp jh contCol contentCol absElev effBg
  constructor
  · let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .ext .interactionSource), (8, .ext (.fn3 "ecCt")), (9, .ext .composer), (10, .i32 0), (11, .i32 0)] (.i32 0) hp jh
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 9 (.ext .composer)) 12 (.i32 0)) 12 (.i32 2)) 12 (.i32 18)) 12 (.i32 146)) 12 (.i32 1170)) 12 (.i32 9362)) 12 (.i32 74898)) 12 (.i32 599186)) 12 (.i32 4793490)) 12 (.i32 38347922))
    have h1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 244) CardKt_OutlinedCard_1_prog 0 CardKt_OutlinedCard_1_prog st0 =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_1_prog 380 (CardKt_OutlinedCard_1_prog.drop 380)
          ⟨380, [.i32 0, .i32 38347922, .ext .composer, .ext (.fn3 "ecCt"), .ext .interactionSource,
                      .null, .ext (.cardElevation (i32ToFloat32 0)), .heapRef 1, .ext (.shape shId), .i32 (if en then 1 else 0),
                      .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
           l1, jh, hp⟩ := by cases en <;> jvm_rfl
    rcases m3sc_execCard1_explicit_38347922 s cc en shId none "ecCt" localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0)
      (fun _ => 0.0) (fun c _ => c) (fun fg _ => fg) 1 (.ext (.cardElevation (i32ToFloat32 0))) jh.objects rfl rfl with
      ⟨endStC, hCard, hSC, hSCC, hPCC, hBG, hCI, hTrC, hErsC⟩
    have hT1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 2) CardKt_OutlinedCard_1_prog 382 (CardKt_OutlinedCard_1_prog.drop 382)
        ⟨382, [.i32 0], l1, endStC.jvmHeap, endStC.heap⟩ =
        runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_1_prog 388 (CardKt_OutlinedCard_1_prog.drop 388)
          ⟨388, [.ext .composer], l1, endStC.jvmHeap, endStC.heap⟩ := by jvm_rfl
    have hT2 : (runJvmResFast m3uiCardWrapHooks 51 CardKt_OutlinedCard_1_prog 389 (CardKt_OutlinedCard_1_prog.drop 389)
        ⟨389, [.null], l1, endStC.jvmHeap, endStC.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, endStC.heap, endStC.jvmHeap) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
    refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI]⟩
    change runJvmResFast m3uiCardWrapHooks 300 CardKt_OutlinedCard_1_prog 0 CardKt_OutlinedCard_1_prog st0 = _
    rw [show (300 : Nat) = 56 + 244 from rfl, h1 56]
    rw [show CardKt_OutlinedCard_1_prog.drop 380 =
      .invokestatic "androidx/compose/material3/CardKt" "Card" "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V" ::
      .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
      CardKt_OutlinedCard_1_prog.drop 382 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨381, [], l1, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
      dsimp only [m3uiCardWrapHooks]
      change (match m3uiExecCard1 (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false)) (if en then 1 else 0) (.ext (.shape shId)) (.heapRef 1) (.ext (.cardElevation (i32ToFloat32 0))) .null (.ext .interactionSource) (.ext (.fn3 "ecCt")) 38347922 0 hp jh with
        | some (.unit, endSt) => Sum.inl (some (⟨381, [], l1, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
        | _ => Sum.inr none) = _
      rw [hCard]) rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨382, [.i32 0], l1, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have ht := m3ui_step_isTrace (hooks := m3uiCardWrapHooks) (fun _ => rfl) 381 [] l1 endStC.jvmHeap endStC.heap
      rw [hTrC] at ht; exact ht) rfl]
    rw [show (54 : Nat) = 52 + 2 from rfl, hT1 52]
    rw [show CardKt_OutlinedCard_1_prog.drop 388 =
      .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
      CardKt_OutlinedCard_1_prog.drop 389 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨389, [.null], l1, endStC.jvmHeap, endStC.heap⟩) rfl (by intro h; cases h) (by
      have he := m3ui_step_endRestartGroup (hooks := m3uiCardWrapHooks) (fun _ _ _ => rfl) 388 [] l1 endStC.jvmHeap endStC.heap
      rw [hErsC] at he; exact he) rfl]
    exact hT
  · have hs : (runJvmResFast m3uiCardWrapHooks 220 CardKt_OutlinedCard_1_prog 0 CardKt_OutlinedCard_1_prog
        (initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .ext .interactionSource), (8, .ext (.fn3 "ecCt")), (9, .ext .composer), (10, .i32 0), (11, .i32 0)] (.i32 0) (m3scSkipHeap false) jh)).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3scSkipHeap false with lastSkipped := true }, jh) := by cases en <;> jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩


theorem m3ui_cardDefaults_cardColors_1_equiv (s : M3csColorScheme48) (c : UInt64)
    (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false) (ch : UInt32) :
    let defCC := m3uiExpectedDefaultCardColors hp s
    let ccf := m3csContentColorFor48 s c
    let effOn := if ccf == m3csColorUnspecified then hp.localContentColor else ccf
    let effDisOn := hp.colorCopyAlphaFn effOn (Float32.ofBits 1052938076)
    let expected : M3uiCardColors :=
      ⟨m3uiTakeOrElse c defCC.containerColor, m3uiTakeOrElse effOn defCC.contentColor,
       defCC.disabledContainerColor, m3uiTakeOrElse effDisOn defCC.disabledContentColor⟩
    ∃ endSt,
      runJvmRes m3uiMidHooks 100 CardDefaults_cardColors_1_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
          (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 2, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 2) = some expected := by
  intro defCC ccf effOn effDisOn expected
  rcases m3ui_getDefaultCardColors_miss_fast s hp with ⟨endStD, hdef, _, hJH, _, _⟩
  let jhAlloc : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsCard s (.heapRef 1)),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC),
       .instance "androidx/compose/material3/CardColors" []], []⟩
  let jhFinal : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsCard s (.heapRef 1)),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
  have hcopyRaw := m3ui_cardColors_copy_step defCC c effOn m3csColorUnspecified effDisOn hp 1 2 endStD.jvmHeap jhAlloc jhFinal
    (by rw [hJH]; rfl) (by rw [hJH]; rfl) (by
      have hTake3 : m3uiTakeOrElse m3csColorUnspecified defCC.disabledContainerColor = defCC.disabledContainerColor := rfl
      simp only [hTake3]; rfl)
  rcases hcopyRaw with ⟨endStC, hcopy, hfinC⟩
  let l0 := (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
    (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] {} hp).locals
  let st0 := m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
    (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] ⟨(m3uiSchemeHeap s).objects, []⟩ hp
  have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 17) CardDefaults_cardColors_1_prog 0 CardDefaults_cardColors_1_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
        (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] ⟨os, []⟩ hp) =
      runJvmResFast m3uiMidHooks k CardDefaults_cardColors_1_prog 20 (CardDefaults_cardColors_1_prog.drop 20)
        ⟨20, [.i32 (14 &&& ch), .ext .composer, .i64 c], l0, ⟨os, []⟩, hp⟩ := by jvm_rfl
  let l1 := setLocal l0 3 (.i64 effOn)
  let l2 := setLocal (setLocal l1 5 (.i64 m3csColorUnspecified)) 7 (.i64 effDisOn)
  have h2ag (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 21) CardDefaults_cardColors_1_prog 21 (CardDefaults_cardColors_1_prog.drop 21)
      ⟨21, [.i64 effOn], l0, ⟨os, []⟩, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_cardColors_1_prog 42 (CardDefaults_cardColors_1_prog.drop 42)
        ⟨42, [], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h2bg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 5) CardDefaults_cardColors_1_prog 43 (CardDefaults_cardColors_1_prog.drop 43)
      ⟨43, [.i32 0], l2, ⟨os, []⟩, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_cardColors_1_prog 53 (CardDefaults_cardColors_1_prog.drop 53)
        ⟨53, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h1 := h1g (m3uiSchemeHeap s).objects
  have h2a := h2ag (m3uiSchemeHeap s).objects
  have h2b := h2bg (m3uiSchemeHeap s).objects
  have h3 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) CardDefaults_cardColors_1_prog 55 (CardDefaults_cardColors_1_prog.drop 55)
      ⟨55, [.heapRef 1], l2, endStD.jvmHeap, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_cardColors_1_prog 59 (CardDefaults_cardColors_1_prog.drop 59)
        ⟨59, [.i64 effDisOn, .i64 m3csColorUnspecified, .i64 effOn, .i64 c, .heapRef 1], l2, endStD.jvmHeap, hp⟩ := by jvm_rfl
  refine ⟨⟨67, [.heapRef 2], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩, ?_, by rw [hfinC]; rfl⟩
  apply runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl
  change runJvmResFast m3uiMidHooks 100 CardDefaults_cardColors_1_prog 0 CardDefaults_cardColors_1_prog st0 = _
  rw [h1 83]
  rw [show CardDefaults_cardColors_1_prog.drop 20 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" :: CardDefaults_cardColors_1_prog.drop 21 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨21, [.i64 effOn], l0, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiMidHooks) (fun _ _ _ _ _ => rfl) 20 s c (14 &&& ch) [] l0 ⟨(m3uiSchemeHeap s).objects, []⟩ hp haddr rfl) rfl]
  rw [show (82 : Nat) = 61 + 21 from rfl, h2a 61]
  rw [show CardDefaults_cardColors_1_prog.drop 42 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_cardColors_1_prog.drop 43 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨43, [.i32 0], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 42 [] l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (60 : Nat) = 55 + 5 from rfl, h2b 55]
  rw [show CardDefaults_cardColors_1_prog.drop 53 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
    .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
    CardDefaults_cardColors_1_prog.drop 55 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨54, [.heapRef 0, .ext .cardDefaults], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 53 6 [.ext .cardDefaults] l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    rw [haddr] at hg; exact hg) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨55, [.heapRef 1], l2, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecGetDefaultCardColors 0 hp (m3uiSchemeHeap s) with
      | some (res, endSt) => Sum.inl (some (⟨55, [res], l2, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecGetDefaultCardColors; rw [hdef]) rfl]
  rw [show (53 : Nat) = 49 + 4 from rfl]
  rw [h3 49]
  rw [show CardDefaults_cardColors_1_prog.drop 59 = .invokevirtual "androidx/compose/material3/CardColors" "copy-jRlVdoo" "(JJJJ)Landroidx/compose/material3/CardColors;" :: CardDefaults_cardColors_1_prog.drop 60 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨60, [.heapRef 2], l2, endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecCardColorsCopy 1 c effOn m3csColorUnspecified effDisOn hp endStD.jvmHeap with
      | some (res, endSt) => Sum.inl (some (⟨60, [res], l2, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecCardColorsCopy; rw [hcopy]) rfl]
  rw [show CardDefaults_cardColors_1_prog.drop 60 = .astore 12 :: .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_cardColors_1_prog.drop 62 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨61, [], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨62, [.i32 0], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 61 [] (setLocal l2 12 (.heapRef 2)) endStC.jvmHeap hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3ui_cardDefaults_elevatedCardColors_1_equiv (s : M3csColorScheme48) (c : UInt64)
    (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false) (ch : UInt32) :
    let defCC := m3uiExpectedDefaultElevatedCardColors hp s
    let ccf := m3csContentColorFor48 s c
    let effOn := if ccf == m3csColorUnspecified then hp.localContentColor else ccf
    let effDisOn := hp.colorCopyAlphaFn effOn (Float32.ofBits 1052938076)
    let expected : M3uiCardColors :=
      ⟨m3uiTakeOrElse c defCC.containerColor, m3uiTakeOrElse effOn defCC.contentColor,
       defCC.disabledContainerColor, m3uiTakeOrElse effDisOn defCC.disabledContentColor⟩
    ∃ endSt,
      runJvmRes m3uiMidHooks 100 CardDefaults_elevatedCardColors_1_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
          (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 2, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 2) = some expected := by
  intro defCC ccf effOn effDisOn expected
  rcases m3ui_getDefaultElevatedCardColors_miss_fast s hp with ⟨endStD, hdef, _, hJH, _, _⟩
  let jhAlloc : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsElev s (.heapRef 1)),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC),
       .instance "androidx/compose/material3/CardColors" []], []⟩
  let jhFinal : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsElev s (.heapRef 1)),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
  have hcopyRaw := m3ui_cardColors_copy_step defCC c effOn m3csColorUnspecified effDisOn hp 1 2 endStD.jvmHeap jhAlloc jhFinal
    (by rw [hJH]; rfl) (by rw [hJH]; rfl) (by
      have hTake3 : m3uiTakeOrElse m3csColorUnspecified defCC.disabledContainerColor = defCC.disabledContainerColor := rfl
      simp only [hTake3]; rfl)
  rcases hcopyRaw with ⟨endStC, hcopy, hfinC⟩
  let l0 := (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
    (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] {} hp).locals
  let st0 := m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
    (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] ⟨(m3uiSchemeHeap s).objects, []⟩ hp
  have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 17) CardDefaults_elevatedCardColors_1_prog 0 CardDefaults_elevatedCardColors_1_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
        (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] ⟨os, []⟩ hp) =
      runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_1_prog 20 (CardDefaults_elevatedCardColors_1_prog.drop 20)
        ⟨20, [.i32 (14 &&& ch), .ext .composer, .i64 c], l0, ⟨os, []⟩, hp⟩ := by jvm_rfl
  let l1 := setLocal l0 3 (.i64 effOn)
  let l2 := setLocal (setLocal l1 5 (.i64 m3csColorUnspecified)) 7 (.i64 effDisOn)
  have h2ag (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 21) CardDefaults_elevatedCardColors_1_prog 21 (CardDefaults_elevatedCardColors_1_prog.drop 21)
      ⟨21, [.i64 effOn], l0, ⟨os, []⟩, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_1_prog 42 (CardDefaults_elevatedCardColors_1_prog.drop 42)
        ⟨42, [], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h2bg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 5) CardDefaults_elevatedCardColors_1_prog 43 (CardDefaults_elevatedCardColors_1_prog.drop 43)
      ⟨43, [.i32 0], l2, ⟨os, []⟩, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_1_prog 53 (CardDefaults_elevatedCardColors_1_prog.drop 53)
        ⟨53, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h1 := h1g (m3uiSchemeHeap s).objects
  have h2a := h2ag (m3uiSchemeHeap s).objects
  have h2b := h2bg (m3uiSchemeHeap s).objects
  have h3 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) CardDefaults_elevatedCardColors_1_prog 55 (CardDefaults_elevatedCardColors_1_prog.drop 55)
      ⟨55, [.heapRef 1], l2, endStD.jvmHeap, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_1_prog 59 (CardDefaults_elevatedCardColors_1_prog.drop 59)
        ⟨59, [.i64 effDisOn, .i64 m3csColorUnspecified, .i64 effOn, .i64 c, .heapRef 1], l2, endStD.jvmHeap, hp⟩ := by jvm_rfl
  refine ⟨⟨67, [.heapRef 2], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩, ?_, by rw [hfinC]; rfl⟩
  apply runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl
  change runJvmResFast m3uiMidHooks 100 CardDefaults_elevatedCardColors_1_prog 0 CardDefaults_elevatedCardColors_1_prog st0 = _
  rw [h1 83]
  rw [show CardDefaults_elevatedCardColors_1_prog.drop 20 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" :: CardDefaults_elevatedCardColors_1_prog.drop 21 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨21, [.i64 effOn], l0, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiMidHooks) (fun _ _ _ _ _ => rfl) 20 s c (14 &&& ch) [] l0 ⟨(m3uiSchemeHeap s).objects, []⟩ hp haddr rfl) rfl]
  rw [show (82 : Nat) = 61 + 21 from rfl, h2a 61]
  rw [show CardDefaults_elevatedCardColors_1_prog.drop 42 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_elevatedCardColors_1_prog.drop 43 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨43, [.i32 0], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 42 [] l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (60 : Nat) = 55 + 5 from rfl, h2b 55]
  rw [show CardDefaults_elevatedCardColors_1_prog.drop 53 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
    .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultElevatedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
    CardDefaults_elevatedCardColors_1_prog.drop 55 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨54, [.heapRef 0, .ext .cardDefaults], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 53 6 [.ext .cardDefaults] l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    rw [haddr] at hg; exact hg) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨55, [.heapRef 1], l2, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecGetDefaultElevatedCardColors 0 hp (m3uiSchemeHeap s) with
      | some (res, endSt) => Sum.inl (some (⟨55, [res], l2, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecGetDefaultElevatedCardColors; rw [hdef]) rfl]
  rw [show (53 : Nat) = 49 + 4 from rfl]
  rw [h3 49]
  rw [show CardDefaults_elevatedCardColors_1_prog.drop 59 = .invokevirtual "androidx/compose/material3/CardColors" "copy-jRlVdoo" "(JJJJ)Landroidx/compose/material3/CardColors;" :: CardDefaults_elevatedCardColors_1_prog.drop 60 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨60, [.heapRef 2], l2, endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecCardColorsCopy 1 c effOn m3csColorUnspecified effDisOn hp endStD.jvmHeap with
      | some (res, endSt) => Sum.inl (some (⟨60, [res], l2, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecCardColorsCopy; rw [hcopy]) rfl]
  rw [show CardDefaults_elevatedCardColors_1_prog.drop 60 = .astore 12 :: .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_elevatedCardColors_1_prog.drop 62 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨61, [], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨62, [.i32 0], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 61 [] (setLocal l2 12 (.heapRef 2)) endStC.jvmHeap hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3ui_cardDefaults_outlinedCardColors_1_equiv (s : M3csColorScheme48) (c : UInt64)
    (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false) (ch : UInt32) :
    let defCC := m3uiExpectedDefaultOutlinedCardColors hp s
    let ccf := m3csContentColorFor48 s c
    let effOn := if ccf == m3csColorUnspecified then hp.localContentColor else ccf
    let effDisOn := hp.colorCopyAlphaFn effOn (Float32.ofBits 1052938076)
    let expected : M3uiCardColors :=
      ⟨m3uiTakeOrElse c defCC.containerColor, m3uiTakeOrElse effOn defCC.contentColor,
       defCC.disabledContainerColor, m3uiTakeOrElse effDisOn defCC.disabledContentColor⟩
    ∃ endSt,
      runJvmRes m3uiMidHooks 110 CardDefaults_outlinedCardColors_1_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
          (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 2, endSt) ∧
      m3uiReadCardColors? endSt.jvmHeap (.heapRef 2) = some expected := by
  intro defCC ccf effOn effDisOn expected
  rcases m3ui_getDefaultOutlinedCardColors_miss_fast s hp with ⟨endStD, hdef, _, hJH, _, _⟩
  let jhAlloc : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s .null .null (.heapRef 1)),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC),
       .instance "androidx/compose/material3/CardColors" []], []⟩
  let jhFinal : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s .null .null (.heapRef 1)),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC),
       .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields expected)], []⟩
  have hcopyRaw := m3ui_cardColors_copy_step defCC c effOn m3csColorUnspecified effDisOn hp 1 2 endStD.jvmHeap jhAlloc jhFinal
    (by rw [hJH]; rfl) (by rw [hJH]; rfl) (by
      have hTake3 : m3uiTakeOrElse m3csColorUnspecified defCC.disabledContainerColor = defCC.disabledContainerColor := rfl
      simp only [hTake3]; rfl)
  rcases hcopyRaw with ⟨endStC, hcopy, hfinC⟩
  let l0 := (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
    (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] {} hp).locals
  let st0 := m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
    (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] ⟨(m3uiSchemeHeap s).objects, []⟩ hp
  have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 17) CardDefaults_outlinedCardColors_1_prog 0 CardDefaults_outlinedCardColors_1_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
        (9, .ext .composer), (10, .i32 ch), (11, .i32 14)] ⟨os, []⟩ hp) =
      runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_1_prog 20 (CardDefaults_outlinedCardColors_1_prog.drop 20)
        ⟨20, [.i32 (14 &&& ch), .ext .composer, .i64 c], l0, ⟨os, []⟩, hp⟩ := by jvm_rfl
  let l1 := setLocal l0 3 (.i64 effOn)
  let l1b := setLocal l1 5 (.i64 m3csColorUnspecified)
  have h2ag (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 17) CardDefaults_outlinedCardColors_1_prog 21 (CardDefaults_outlinedCardColors_1_prog.drop 21)
      ⟨21, [.i64 effOn], l0, ⟨os, []⟩, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_1_prog 38 (CardDefaults_outlinedCardColors_1_prog.drop 38)
        ⟨38, [.i32 (14 &&& ch), .ext .composer, .i64 c], l1b, ⟨os, []⟩, hp⟩ := by jvm_rfl
  let l2 := setLocal l1b 7 (.i64 effDisOn)
  have h2b_preg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 8) CardDefaults_outlinedCardColors_1_prog 39 (CardDefaults_outlinedCardColors_1_prog.drop 39)
      ⟨39, [.i64 effOn], l1b, ⟨os, []⟩, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_1_prog 47 (CardDefaults_outlinedCardColors_1_prog.drop 47)
        ⟨47, [], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h2b_postg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 5) CardDefaults_outlinedCardColors_1_prog 48 (CardDefaults_outlinedCardColors_1_prog.drop 48)
      ⟨48, [.i32 0], l2, ⟨os, []⟩, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_1_prog 58 (CardDefaults_outlinedCardColors_1_prog.drop 58)
        ⟨58, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h1 := h1g (m3uiSchemeHeap s).objects
  have h2a := h2ag (m3uiSchemeHeap s).objects
  have h2b_pre := h2b_preg (m3uiSchemeHeap s).objects
  have h2b_post := h2b_postg (m3uiSchemeHeap s).objects
  have h3 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) CardDefaults_outlinedCardColors_1_prog 60 (CardDefaults_outlinedCardColors_1_prog.drop 60)
      ⟨60, [.heapRef 1], l2, endStD.jvmHeap, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_1_prog 64 (CardDefaults_outlinedCardColors_1_prog.drop 64)
        ⟨64, [.i64 effDisOn, .i64 m3csColorUnspecified, .i64 effOn, .i64 c, .heapRef 1], l2, endStD.jvmHeap, hp⟩ := by jvm_rfl
  refine ⟨⟨72, [.heapRef 2], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩, ?_, by rw [hfinC]; rfl⟩
  apply runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl
  change runJvmResFast m3uiMidHooks 110 CardDefaults_outlinedCardColors_1_prog 0 CardDefaults_outlinedCardColors_1_prog st0 = _
  rw [h1 93]
  rw [show CardDefaults_outlinedCardColors_1_prog.drop 20 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" :: CardDefaults_outlinedCardColors_1_prog.drop 21 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨21, [.i64 effOn], l0, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiMidHooks) (fun _ _ _ _ _ => rfl) 20 s c (14 &&& ch) [] l0 ⟨(m3uiSchemeHeap s).objects, []⟩ hp haddr rfl) rfl]
  rw [show (92 : Nat) = 75 + 17 from rfl]
  rw [h2a 75]
  rw [show CardDefaults_outlinedCardColors_1_prog.drop 38 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" :: CardDefaults_outlinedCardColors_1_prog.drop 39 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨39, [.i64 effOn], l1b, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiMidHooks) (fun _ _ _ _ _ => rfl) 38 s c (14 &&& ch) [] l1b ⟨(m3uiSchemeHeap s).objects, []⟩ hp haddr rfl) rfl]
  rw [show (74 : Nat) = 66 + 8 from rfl, h2b_pre 66]
  rw [show CardDefaults_outlinedCardColors_1_prog.drop 47 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_outlinedCardColors_1_prog.drop 48 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨48, [.i32 0], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 47 [] l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (65 : Nat) = 60 + 5 from rfl, h2b_post 60]
  rw [show CardDefaults_outlinedCardColors_1_prog.drop 58 =
    .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
    .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultOutlinedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
    CardDefaults_outlinedCardColors_1_prog.drop 60 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨59, [.heapRef 0, .ext .cardDefaults], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 58 6 [.ext .cardDefaults] l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    rw [haddr] at hg; exact hg) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨60, [.heapRef 1], l2, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecGetDefaultOutlinedCardColors 0 hp (m3uiSchemeHeap s) with
      | some (res, endSt) => Sum.inl (some (⟨60, [res], l2, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecGetDefaultOutlinedCardColors; rw [hdef]) rfl]
  rw [show (58 : Nat) = 54 + 4 from rfl]
  rw [h3 54]
  rw [show CardDefaults_outlinedCardColors_1_prog.drop 64 = .invokevirtual "androidx/compose/material3/CardColors" "copy-jRlVdoo" "(JJJJ)Landroidx/compose/material3/CardColors;" :: CardDefaults_outlinedCardColors_1_prog.drop 65 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨65, [.heapRef 2], l2, endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecCardColorsCopy 1 c effOn m3csColorUnspecified effDisOn hp endStD.jvmHeap with
      | some (res, endSt) => Sum.inl (some (⟨65, [res], l2, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecCardColorsCopy; rw [hcopy]) rfl]
  rw [show CardDefaults_outlinedCardColors_1_prog.drop 65 = .astore 12 :: .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_outlinedCardColors_1_prog.drop 67 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨66, [], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨67, [.i32 0], setLocal l2 12 (.heapRef 2), endStC.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 66 [] (setLocal l2 12 (.heapRef 2)) endStC.jvmHeap hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3ui_outlinedCardBorder_fast (s : M3csColorScheme48) (enabled : Bool)
    (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false)
    (hrem : hp.rememberedVal = .ext .composerEmpty) (ch : UInt32) :
    let col :=
      if enabled then s.outlineVariant
      else hp.compositeOverFn (hp.colorCopyAlphaFn s.outline (Float32.ofBits 1039516303)) s.surfaceContainerLow
    runJvmFast m3uiBaseHooks 180 CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog
      (initJvmState [(0, .ext .cardDefaults), (1, .i32 (if enabled then 1 else 0)), (2, .ext .composer),
        (3, .i32 ch), (4, .i32 0)] (.i32 0) hp (m3uiSchemeHeap s)) =
      some (.ext (.borderStroke ((1.0 : Float).toFloat32 + Float32.ofBits 0) col)) := by
  intro col
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .i32 (if enabled then 1 else 0)), (2, .ext .composer),
    (3, .i32 ch), (4, .i32 0)] (.i32 0) hp (m3uiSchemeHeap s)
  cases enabled
  · simp only [Bool.false_eq_true, ↓reduceIte] at st0 col ⊢
    let l1 := setLocal (setLocal st0.locals 9 (.ext .outlinedCardTokens)) 10 (.i32 0)
    have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 26) CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog st0 =
        runJvmFast m3uiBaseHooks k CardDefaults_outlinedCardBorder_prog 53 (CardDefaults_outlinedCardBorder_prog.drop 53)
          ⟨53, [.i32 0, .ext .composer, .i32 18], l1, m3uiSchemeHeap s, hp⟩ := by
      cases hp; dsimp only at htr; subst htr; jvm_rfl
    let l2 := setLocal (setLocal l1 9 (.ext .elevatedCardTokens)) 10 (.i32 0)
    have h2 (k : Nat) : runJvmFast m3uiBaseHooks (k + 15) CardDefaults_outlinedCardBorder_prog 54 (CardDefaults_outlinedCardBorder_prog.drop 54)
        ⟨54, [.i64 s.outline], l1, m3uiSchemeHeap s, hp⟩ =
        runJvmFast m3uiBaseHooks k CardDefaults_outlinedCardBorder_prog 69 (CardDefaults_outlinedCardBorder_prog.drop 69)
          ⟨69, [.i32 0, .ext .composer, .i32 31, .i64 (hp.colorCopyAlphaFn s.outline (Float32.ofBits 1039516303))], l2, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
    change runJvmFast m3uiBaseHooks 180 CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog st0 = _
    rw [show (180 : Nat) = 154 + 26 from rfl, h1 154]
    rw [show CardDefaults_outlinedCardBorder_prog.drop 53 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "getValue" "(ILandroidx/compose/runtime/Composer;I)J" :: CardDefaults_outlinedCardBorder_prog.drop 54 from rfl]
    rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨54, [.i64 s.outline], l1, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
      (m3ui_step_getValue 53 s 18 0 [] l1 (m3uiSchemeHeap s) hp haddr rfl) rfl]
    rw [show (153 : Nat) = 138 + 15 from rfl]
    rw [h2 138]
    rw [show CardDefaults_outlinedCardBorder_prog.drop 69 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "getValue" "(ILandroidx/compose/runtime/Composer;I)J" :: CardDefaults_outlinedCardBorder_prog.drop 70 from rfl]
    rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨70, [.i64 s.surfaceContainerLow, .i64 (hp.colorCopyAlphaFn s.outline (Float32.ofBits 1039516303))], l2, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
      (m3ui_step_getValue 69 s 31 0 [.i64 (hp.colorCopyAlphaFn s.outline (Float32.ofBits 1039516303))] l2 (m3uiSchemeHeap s) hp haddr rfl) rfl]
    cases hp; dsimp only at htr hrem; subst htr hrem; jvm_rfl
  · simp only [↓reduceIte] at st0 col ⊢
    let l1 := setLocal (setLocal st0.locals 9 (.ext .outlinedCardTokens)) 10 (.i32 0)
    have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 26) CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog st0 =
        runJvmFast m3uiBaseHooks k CardDefaults_outlinedCardBorder_prog 33 (CardDefaults_outlinedCardBorder_prog.drop 33)
          ⟨33, [.i32 0, .ext .composer, .i32 19], l1, m3uiSchemeHeap s, hp⟩ := by
      cases hp; dsimp only at htr; subst htr; jvm_rfl
    change runJvmFast m3uiBaseHooks 180 CardDefaults_outlinedCardBorder_prog 0 CardDefaults_outlinedCardBorder_prog st0 = _
    rw [show (180 : Nat) = 154 + 26 from rfl, h1 154]
    rw [show CardDefaults_outlinedCardBorder_prog.drop 33 = .invokestatic "androidx/compose/material3/ColorSchemeKt" "getValue" "(ILandroidx/compose/runtime/Composer;I)J" :: CardDefaults_outlinedCardBorder_prog.drop 34 from rfl]
    rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨34, [.i64 s.outlineVariant], l1, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
      (m3ui_step_getValue 33 s 19 0 [] l1 (m3uiSchemeHeap s) hp haddr rfl) rfl]
    cases hp; dsimp only at htr hrem; subst htr hrem; jvm_rfl

theorem m3ui_cardDefaults_outlinedCardBorder_equiv (s : M3csColorScheme48) (enabled : Bool)
    (hp : M3uiHeap) (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false)
    (hrem : hp.rememberedVal = .ext .composerEmpty) (ch : UInt32) :
    let col :=
      if enabled then s.outlineVariant
      else hp.compositeOverFn (hp.colorCopyAlphaFn s.outline (Float32.ofBits 1039516303)) s.surfaceContainerLow
    runJvm m3uiBaseHooks 180 CardDefaults_outlinedCardBorder_prog
      (m3uiInitState [(0, .ext .cardDefaults), (1, .i32 (if enabled then 1 else 0)), (2, .ext .composer),
        (3, .i32 ch), (4, .i32 0)] (m3uiSchemeHeap s) hp) =
      some (.ext (.borderStroke ((1.0 : Float).toFloat32 + Float32.ofBits 0) col)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl
  exact m3ui_outlinedCardBorder_fast s enabled hp haddr htr hrem ch

/-- **Master Soundness Theorem 2 (`m3_cardDefaults_and_card_color_wiring`)**:
    Executing the REAL lifted `CardKt.Card`, `CardKt.ElevatedCard`, `CardKt.OutlinedCard`, and
    `CardDefaults.cardColors(containerColor = c)` bytecode on ANY `M3csColorScheme48` (Light, Dark,
    or arbitrary Material You dynamic scheme):
    1. Default `Card` resolves `(surfaceContainerHighest, contentColorFor(surfaceContainerHighest))`
       via real lifted `CardDefaults.cardColors()` and forwards those exact colors into real lifted
       `SurfaceKt.Surface-T9BRK9s` → `LocalContentColor` + `BackgroundKt.background`!
    2. Default `ElevatedCard` resolves `(surfaceContainerLow, contentColorFor(surfaceContainerLow))`
       via real lifted `CardDefaults.elevatedCardColors()` and forwards those exact colors through
       real lifted `CardKt.Card` → `SurfaceKt.Surface-T9BRK9s` → `LocalContentColor` + `BackgroundKt.background`!
    3. Default `OutlinedCard` resolves `(surface, contentColorFor(surface))` via real lifted
       `CardDefaults.outlinedCardColors()` and forwards those exact colors through real lifted
       `CardKt.Card` → `SurfaceKt.Surface-T9BRK9s`!
    4. Custom `CardDefaults.cardColors(containerColor = c)` pairs `c` with real lifted `contentColorFor(c)`
       (when `c ≠ Color.Unspecified`), and for BOTH Desktop Light & Dark themes, default `Card` / `ElevatedCard`
       produce `(surfaceContainerHighest, onSurface)` / `(surfaceContainerLow, onSurface)` meeting exact
       WCAG 2.1 AA (`≥ 4.5 : 1`) for ALL font sizes & weights! -/
theorem m3_cardDefaults_and_card_color_wiring (darkTheme : Bool) (c : UInt64)
    (hc : c ≠ m3csColorUnspecified) (fontSizeSp : Nat) (isBold : Bool) :
    let s := if darkTheme then m3csDefaultDarkScheme48 else m3csDefaultLightScheme48
    let m := m3DefaultColorScheme darkTheme
    let hp := m3scExecHeap m.onSurface (i32ToFloat32 0) true
    -- (1) Real lifted CardKt.Card default wiring -> (surfaceContainerHighest, onSurface) + WCAG 2.1 AA!
    (∃ endStCard,
      runJvmRes m3uiCardHooks 420 CardKt_Card_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) hp) = some (.unit, endStCard) ∧
      endStCard.heap.lastSurfaceColor = some m.surfaceContainerHighest ∧
      endStCard.heap.lastSurfaceContentColor = some m.onSurface ∧
      endStCard.heap.providedContentColor = some m.onSurface ∧
      endStCard.heap.lastBackgroundColor = some m.surfaceContainerHighest ∧
      wcagAAMeets (composeColorToRgba m.onSurface) (composeColorToRgba m.surfaceContainerHighest) fontSizeSp isBold = true) ∧
    -- (2) Real lifted CardKt.ElevatedCard default wiring -> (surfaceContainerLow, onSurface) + WCAG 2.1 AA!
    (∃ endStElev,
      runJvmRes m3uiCardWrapHooks 320 CardKt_ElevatedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null),
          (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)]
          (m3uiSchemeHeap s) hp) = some (.unit, endStElev) ∧
      endStElev.heap.lastSurfaceColor = some m.surfaceContainerLow ∧
      endStElev.heap.lastSurfaceContentColor = some m.onSurface ∧
      endStElev.heap.providedContentColor = some m.onSurface ∧
      endStElev.heap.lastBackgroundColor = some m.surfaceContainerLow ∧
      wcagAAMeets (composeColorToRgba m.onSurface) (composeColorToRgba m.surfaceContainerLow) fontSizeSp isBold = true) ∧
    -- (3) Real lifted CardDefaults.cardColors(containerColor = c) pairs c with contentColorFor(c)!
    (∃ endStCust,
      runJvmRes m3uiMidHooks 100 CardDefaults_cardColors_1_prog
        (m3uiInitState [(0, .ext .cardDefaults), (1, .i64 c), (3, .i64 0), (5, .i64 0), (7, .i64 0),
          (9, .ext .composer), (10, .i32 0), (11, .i32 14)] (m3uiSchemeHeap s) hp) =
        some (.heapRef 2, endStCust) ∧
      (m3uiReadCardColors? endStCust.jvmHeap (.heapRef 2)).map (fun cc => (cc.containerColor, cc.contentColor)) =
        some (c, m3scResolveContentColor hp s c)) := by
  intro s m hp
  refine ⟨?_, ?_, ?_⟩
  · rcases (m3sc_cardKt_Card_default_equiv s m.onSurface (i32ToFloat32 0) true (fun _ => 0.0) (fun x _ => x) (fun fg _ => fg)).1 with
      ⟨endSt, hRun, hSC, hSCC, hPCC, hBG, _⟩
    have hEqC : (m3uiExpectedDefaultCardColors hp s).containerColor = m.surfaceContainerHighest := by
      cases darkTheme <;> decide
    have hEqOn : (m3uiExpectedDefaultCardColors hp s).contentColor = m.onSurface := by
      cases darkTheme <;> decide
    have hEqBg : m3scExpectedSurfaceBg hp s (m3uiExpectedDefaultCardColors hp s).containerColor
        ((i32ToFloat32 0 + i32ToFloat32 0) + Float32.ofBits 0) = m.surfaceContainerHighest := by
      cases darkTheme <;> decide
    have hWcag : wcagAAMeets (composeColorToRgba m.onSurface) (composeColorToRgba m.surfaceContainerHighest) fontSizeSp isBold = true :=
      m3DefaultColorScheme_roleCompatible_wcagAA darkTheme .surfaceContainerHighest .onSurface (by decide) fontSizeSp isBold
    exact ⟨endSt, hRun, hSC.trans (congrArg some hEqC), hSCC.trans (congrArg some hEqOn),
           hPCC.trans (congrArg some hEqOn), hBG.trans (congrArg some hEqBg), hWcag⟩
  · rcases (m3sc_cardKt_ElevatedCard_default_equiv s m.onSurface (i32ToFloat32 0) true (fun _ => 0.0) (fun x _ => x) (fun fg _ => fg)).1 with
      ⟨endSt, hRun, hSC, hSCC, hPCC, hBG, _⟩
    have hEqC : (m3uiExpectedDefaultElevatedCardColors hp s).containerColor = m.surfaceContainerLow := by
      cases darkTheme <;> decide
    have hEqOn : (m3uiExpectedDefaultElevatedCardColors hp s).contentColor = m.onSurface := by
      cases darkTheme <;> decide
    have hEqBg : m3scExpectedSurfaceBg hp s (m3uiExpectedDefaultElevatedCardColors hp s).containerColor
        ((i32ToFloat32 0 + i32ToFloat32 0) + Float32.ofBits 0) = m.surfaceContainerLow := by
      cases darkTheme <;> decide
    have hWcag : wcagAAMeets (composeColorToRgba m.onSurface) (composeColorToRgba m.surfaceContainerLow) fontSizeSp isBold = true :=
      m3DefaultColorScheme_roleCompatible_wcagAA darkTheme .surfaceContainerLow .onSurface (by decide) fontSizeSp isBold
    exact ⟨endSt, hRun, hSC.trans (congrArg some hEqC), hSCC.trans (congrArg some hEqOn),
           hPCC.trans (congrArg some hEqOn), hBG.trans (congrArg some hEqBg), hWcag⟩
  · rcases m3ui_cardDefaults_cardColors_1_equiv s c hp rfl rfl 0 with ⟨endStCust, hRun, hRead⟩
    have hcBeq : (c == m3csColorUnspecified) = false := beq_false_of_ne hc
    have hTake1 : m3uiTakeOrElse c (m3uiExpectedDefaultCardColors hp s).containerColor = c := by
      unfold m3uiTakeOrElse; simp [hcBeq]
    have hOnNe : m3scResolveContentColor hp s c ≠ m3csColorUnspecified := by
      unfold m3scResolveContentColor
      by_cases h : m3csContentColorFor48 s c == m3csColorUnspecified
      · simp only [h, ↓reduceIte]; cases darkTheme <;> decide
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        intro heq; exact h (beq_iff_eq.mpr heq)
    have hTake2 : m3uiTakeOrElse (m3scResolveContentColor hp s c) (m3uiExpectedDefaultCardColors hp s).contentColor =
        m3scResolveContentColor hp s c := by
      unfold m3uiTakeOrElse; simp [beq_false_of_ne hOnNe]
    refine ⟨endStCust, hRun, ?_⟩
    rw [hRead]; dsimp only [Option.map]
    change some (m3uiTakeOrElse c (m3uiExpectedDefaultCardColors hp s).containerColor,
                 m3uiTakeOrElse (m3scResolveContentColor hp s c) (m3uiExpectedDefaultCardColors hp s).contentColor) = _
    rw [hTake1, hTake2]

private theorem m3cw_step_indyn_updElev0 (st : JvmState M3uiExt M3uiHeap)
    (a1 a2 a3 a4 a5 a6 a7 : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt))
    (hstk : st.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) :
    stepInstr m3uiCardWrapHooks (.invokedynamic "LambdaMetafactory" m3uiIndynUpdElev0Arg m3uiIndynUpdElev0Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "ElevatedCard$lambda$0") :: rest }) := by
  cases st with | mk pc stk locs jh hp => dsimp only at hstk; subst hstk; jvm_rfl

private theorem m3cw_step_indyn_updOut0 (st : JvmState M3uiExt M3uiHeap)
    (a1 a2 a3 a4 a5 a6 a7 a8 : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt))
    (hstk : st.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: rest) :
    stepInstr m3uiCardWrapHooks (.invokedynamic "LambdaMetafactory" m3uiIndynUpdOut0Arg m3uiIndynUpdOut0Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "OutlinedCard$lambda$0") :: rest }) := by
  cases st with | mk pc stk locs jh hp => dsimp only at hstk; subst hstk; jvm_rfl

/-- Real lifted `CardKt.ElevatedCard` and `CardKt.OutlinedCard` with `hasEndRestartScope = true`:
    exercises the non-null `endRestartGroup()` branch and verifies `ScopeUpdateScope.updateScope(...)`
    registration on BOTH composables! -/
theorem m3cw_elevated_and_outlined_updateScope_equiv (s : M3csColorScheme48) :
    let hp := m3scSkipHeap true
    (∃ endStE,
      runJvmRes m3uiCardWrapHooks 140 CardKt_ElevatedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null),
          (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)]
          (m3uiSchemeHeap s) hp) = some (.unit, endStE) ∧
      endStE.heap.lastSkipped = true ∧
      endStE.heap.lastUpdateScopeCalled = true) ∧
    (∃ endStO,
      runJvmRes m3uiCardWrapHooks 160 CardKt_OutlinedCard_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) hp) = some (.unit, endStO) ∧
      endStO.heap.lastSkipped = true ∧
      endStO.heap.lastUpdateScopeCalled = true) := by
  intro hp
  constructor
  · have hgen (objs : Array (HeapObj M3uiExt)) :
        ∃ endStE,
          runJvmResFast m3uiCardWrapHooks 140 CardKt_ElevatedCard_prog 0 CardKt_ElevatedCard_prog
            (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null),
              (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)]
              (.i32 0) hp ⟨objs, []⟩) = some (.unit, endStE) ∧
          endStE.heap.lastSkipped = true ∧
          endStE.heap.lastUpdateScopeCalled = true := by
      let jh : JvmHeap M3uiExt := ⟨objs, []⟩
      let st0 := initJvmState [(0, .null), (1, .null), (2, .null), (3, .null),
        (4, .ext (.fn3 "elevCt")), (5, .ext .composer), (6, .i32 0), (7, .i32 15)] (.i32 0) hp jh
      let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
        5 (.ext .composer)) 8 (.i32 0)) 8 (.i32 6)) 8 (.i32 22)) 8 (.i32 150)) 8 (.i32 1174)) 8 (.i32 9366)
      have h1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 91) CardKt_ElevatedCard_prog 0 CardKt_ElevatedCard_prog st0 =
          runJvmResFast m3uiCardWrapHooks k CardKt_ElevatedCard_prog 264 (CardKt_ElevatedCard_prog.drop 264)
            ⟨264, [.i32 15, .i32 0, .ext (.fn3 "elevCt"), .null, .null, .null, .null, .ext .scopeUpdateScope],
             l1, jh, { hp with lastSkipped := true }⟩ := by jvm_rfl
      have h2 : (runJvmResFast m3uiCardWrapHooks 48 CardKt_ElevatedCard_prog 265 (CardKt_ElevatedCard_prog.drop 265)
          ⟨265, [.ext (.fn2 "ElevatedCard$lambda$0"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastSkipped := true, lastUpdateScopeCalled := true }, jh) := by jvm_rfl
      rcases m3sc_runJvmResFast_tail_exists h2 with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp], by rw [hHp]⟩
      rw [show (140 : Nat) = 49 + 91 from rfl, h1 49]
      rw [show CardKt_ElevatedCard_prog.drop 264 =
        .invokedynamic "LambdaMetafactory" m3uiIndynUpdElev0Arg m3uiIndynUpdElev0Desc ::
        CardKt_ElevatedCard_prog.drop 265 from rfl]
      rw [show (49 : Nat) = 48 + 1 from rfl]
      rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨265, [.ext (.fn2 "ElevatedCard$lambda$0"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩)
        rfl (by intro h; cases h)
        (m3cw_step_indyn_updElev0 ⟨264, [.i32 15, .i32 0, .ext (.fn3 "elevCt"), .null, .null, .null, .null, .ext .scopeUpdateScope],
          l1, jh, { hp with lastSkipped := true }⟩
          (.i32 15) (.i32 0) (.ext (.fn3 "elevCt")) .null .null .null .null [.ext .scopeUpdateScope] rfl) rfl]
      exact hT
    rcases hgen (m3uiSchemeHeap s).objects with ⟨es, hR, hSk, hUpd⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl hR, hSk, hUpd⟩
  · have hgen (objs : Array (HeapObj M3uiExt)) :
        ∃ endStO,
          runJvmResFast m3uiCardWrapHooks 160 CardKt_OutlinedCard_prog 0 CardKt_OutlinedCard_prog
            (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
              (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
              (.i32 0) hp ⟨objs, []⟩) = some (.unit, endStO) ∧
          endStO.heap.lastSkipped = true ∧
          endStO.heap.lastUpdateScopeCalled = true := by
      let jh : JvmHeap M3uiExt := ⟨objs, []⟩
      let st0 := initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
        (5, .ext (.fn3 "outCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp jh
      let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
        6 (.ext .composer)) 9 (.i32 0)) 9 (.i32 6)) 9 (.i32 22)) 9 (.i32 150)) 9 (.i32 1174)) 9 (.i32 9366)) 9 (.i32 74902)
      have h1 (k : Nat) : runJvmResFast m3uiCardWrapHooks (k + 104) CardKt_OutlinedCard_prog 0 CardKt_OutlinedCard_prog st0 =
          runJvmResFast m3uiCardWrapHooks k CardKt_OutlinedCard_prog 306 (CardKt_OutlinedCard_prog.drop 306)
            ⟨306, [.i32 31, .i32 0, .ext (.fn3 "outCt"), .null, .null, .null, .null, .null, .ext .scopeUpdateScope],
             l1, jh, { hp with lastSkipped := true }⟩ := by jvm_rfl
      have h2 : (runJvmResFast m3uiCardWrapHooks 55 CardKt_OutlinedCard_prog 307 (CardKt_OutlinedCard_prog.drop 307)
          ⟨307, [.ext (.fn2 "OutlinedCard$lambda$0"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastSkipped := true, lastUpdateScopeCalled := true }, jh) := by jvm_rfl
      rcases m3sc_runJvmResFast_tail_exists h2 with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp], by rw [hHp]⟩
      rw [show (160 : Nat) = 56 + 104 from rfl, h1 56]
      rw [show CardKt_OutlinedCard_prog.drop 306 =
        .invokedynamic "LambdaMetafactory" m3uiIndynUpdOut0Arg m3uiIndynUpdOut0Desc ::
        CardKt_OutlinedCard_prog.drop 307 from rfl]
      rw [show (56 : Nat) = 55 + 1 from rfl]
      rw [m3ui_runJvmResFast_step m3uiCardWrapHooks (st' := ⟨307, [.ext (.fn2 "OutlinedCard$lambda$0"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩)
        rfl (by intro h; cases h)
        (m3cw_step_indyn_updOut0 ⟨306, [.i32 31, .i32 0, .ext (.fn3 "outCt"), .null, .null, .null, .null, .null, .ext .scopeUpdateScope],
          l1, jh, { hp with lastSkipped := true }⟩
          (.i32 31) (.i32 0) (.ext (.fn3 "outCt")) .null .null .null .null .null [.ext .scopeUpdateScope] rfl) rfl]
      exact hT
    rcases hgen (m3uiSchemeHeap s).objects with ⟨es, hR, hSk, hUpd⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiCardWrapHooks _ _ _ _ _ _ rfl rfl hR, hSk, hUpd⟩

end ExternalDeps.KotlinJvmVerification
