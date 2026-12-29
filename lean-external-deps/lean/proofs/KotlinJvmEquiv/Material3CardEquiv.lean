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

import proofs.KotlinJvmEquiv.Material3SurfaceEquiv

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3
open Jvm

set_option maxRecDepth 2048

/-!
# Material 3 1.13.0 `CardKt` (14 methods) & Master Soundness Theorem 2
-/

def m3cdCard0Desc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;Landroidx/compose/material3/CardColors;Landroidx/compose/material3/CardElevation;Landroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;II)V"

private theorem m3cd_match1_eq1_some (d : String) (hd : d = m3cdCard0Desc)
    (st : JvmState M3uiExt M3uiHeap) (mod sh colors elev border content : JvmVal M3uiExt)
    (ch defBits : UInt32) (rest : List (JvmVal M3uiExt))
    (g : JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → UInt32 → UInt32 → M3uiHeap → JvmHeap M3uiExt → Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap))
    (endSt : JvmState M3uiExt M3uiHeap)
    (hCard : g mod sh colors elev border content ch defBits st.heap st.jvmHeap = some (.unit, endSt))
    (h2 : UInt32 → UInt32 → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → UInt32 → JvmVal M3uiExt → JvmVal M3uiExt → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
    (h3 : String → String → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt)) :
    m3uiCardWrapInvokeStatic.match_1 (fun _ _ _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
      "Card" d (.i32 defBits :: .i32 ch :: .ext .composer :: content :: border :: elev :: colors :: sh :: mod :: rest)
      (fun defBits_1 ch_1 content_1 border_1 elev_1 colors_1 sh_1 mod_1 rest_1 =>
        m3uiExecCardColorsInit.match_1 (fun _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
          (g mod_1 sh_1 colors_1 elev_1 border_1 content_1 ch_1 defBits_1 st.heap st.jvmHeap)
          (fun endSt => Sum.inl (some { st with pc := st.pc + 1, stack := rest_1, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          (fun _ => Sum.inr none))
      h2 h3 =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }) := by
  unfold m3uiCardWrapInvokeStatic.match_1
  dsimp only [m3cdCard0Desc] at hd
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  rw [dite_eq_left_of_eq_true (eq_true hd)]
  cases hd
  dsimp only [m3uiPrim0Hooks._sparseCasesOn_1, m3uiExecColorHashCode._sparseCasesOn_1,
    m3uiStepInvokeInterface._sparseCasesOn_3, m3uiExtBeq._sparseCasesOn_4]
  rw [hCard]

set_option maxRecDepth 8192 in
theorem m3cd_step_card0_wrap (d : String) (hd : d = m3cdCard0Desc)
    (st : JvmState M3uiExt M3uiHeap) (mod sh colors elev border content : JvmVal M3uiExt)
    (ch defBits : UInt32) (rest : List (JvmVal M3uiExt)) (endSt : JvmState M3uiExt M3uiHeap)
    (hstk : st.stack = .i32 defBits :: .i32 ch :: .ext .composer :: content :: border :: elev :: colors :: sh :: mod :: rest)
    (hCard : m3uiExecCard0 mod sh colors elev border content ch defBits st.heap st.jvmHeap = some (.unit, endSt)) :
    stepInstr m3uiCardWrapHooks (.invokestatic "androidx/compose/material3/CardKt" "Card" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }) := by
  conv => lhs; whnf
  rw [hstk]
  exact m3cd_match1_eq1_some d hd st mod sh colors elev border content ch defBits rest m3uiExecCard0 endSt hCard _ _

private def m3cdSurf0Desc : String :=
  "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V"

private theorem m3cd_card_match1_eq1_some (d : String) (hd : d = m3cdSurf0Desc)
    (st : JvmState M3uiExt M3uiHeap) (mod sh border content : JvmVal M3uiExt)
    (col contentCol : UInt64) (tElev shElev : Float32) (ch defBits : UInt32) (rest : List (JvmVal M3uiExt))
    (g : JvmVal M3uiExt → JvmVal M3uiExt → UInt64 → UInt64 → Float32 → Float32 → JvmVal M3uiExt → JvmVal M3uiExt → UInt32 → UInt32 → M3uiHeap → JvmHeap M3uiExt → Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap))
    (endSt : JvmState M3uiExt M3uiHeap)
    (hSurf : g mod sh col contentCol tElev shElev border content ch defBits
      { st.heap with lastSurfaceColor := some col, lastSurfaceContentColor := some contentCol, lastSurfaceTonalElev := some tElev } st.jvmHeap = some (.unit, endSt))
    (h2 : UInt32 → UInt32 → UInt32 → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → Float32 → Float32 → UInt64 → UInt64 → JvmVal M3uiExt → UInt32 → JvmVal M3uiExt → JvmVal M3uiExt → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
    (h3 : String → String → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt)) :
    m3uiCardInvokeStatic.match_1 (fun _ _ _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
      "Surface-T9BRK9s" d (.i32 defBits :: .i32 ch :: .ext .composer :: content :: border :: .f32 shElev :: .f32 tElev :: .i64 contentCol :: .i64 col :: sh :: mod :: rest)
      (fun defBits_1 ch_1 content_1 border_1 shElev_1 tElev_1 contentCol_1 col_1 sh_1 mod_1 rest_1 =>
        let hpRec := { st.heap with lastSurfaceColor := some col_1, lastSurfaceContentColor := some contentCol_1, lastSurfaceTonalElev := some tElev_1 }
        m3uiExecCardColorsInit.match_1 (fun _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
          (g mod_1 sh_1 col_1 contentCol_1 tElev_1 shElev_1 border_1 content_1 ch_1 defBits_1 hpRec st.jvmHeap)
          (fun endSt => Sum.inl (some { st with pc := st.pc + 1, stack := rest_1, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          (fun _ => Sum.inr none))
      h2 h3 =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }) := by
  unfold m3uiCardInvokeStatic.match_1
  dsimp only [m3cdSurf0Desc] at hd
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  rw [dite_eq_left_of_eq_true (eq_true hd)]
  cases hd
  dsimp only [m3uiPrim0Hooks._sparseCasesOn_1, m3uiExecColorHashCode._sparseCasesOn_1,
    m3uiStepInvokeInterface._sparseCasesOn_3, m3uiExtBeq._sparseCasesOn_4,
    m3uiStepInvokeInterface._sparseCasesOn_4, m3uiReadCardColors?._sparseCasesOn_4]
  rw [hSurf]

set_option maxRecDepth 8192 in
private theorem m3cd_step_surface0_card (d : String) (hd : d = m3cdSurf0Desc)
    (st : JvmState M3uiExt M3uiHeap) (mod sh border content : JvmVal M3uiExt)
    (col contentCol : UInt64) (tElev shElev : Float32) (ch defBits : UInt32) (rest : List (JvmVal M3uiExt))
    (endSt : JvmState M3uiExt M3uiHeap)
    (hstk : st.stack = .i32 defBits :: .i32 ch :: .ext .composer :: content :: border :: .f32 shElev :: .f32 tElev :: .i64 contentCol :: .i64 col :: sh :: mod :: rest)
    (hSurf : m3uiExecSurface0 mod sh col contentCol tElev shElev border content ch defBits
      { st.heap with lastSurfaceColor := some col, lastSurfaceContentColor := some contentCol, lastSurfaceTonalElev := some tElev } st.jvmHeap = some (.unit, endSt)) :
    stepInstr m3uiCardHooks (.invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }) := by
  conv => lhs; whnf
  rw [hstk]
  exact m3cd_card_match1_eq1_some d hd st mod sh border content col contentCol tElev shElev ch defBits rest m3uiExecSurface0 endSt hSurf _ _

private def m3cdSurf1Desc : String :=
  "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)V"

private theorem m3cd_surf1_ne_surf0 : ("Surface-o_FOJdg" : String) ≠ "Surface-T9BRK9s" := by decide

private theorem m3cd_card_match1_eq2_some (d : String) (hd : d = m3cdSurf1Desc)
    (st : JvmState M3uiExt M3uiHeap) (onClick mod sh border isrc content : JvmVal M3uiExt)
    (en : UInt32) (col contentCol : UInt64) (tElev shElev : Float32) (ch1 ch2 defBits : UInt32)
    (rest : List (JvmVal M3uiExt))
    (g : JvmVal M3uiExt → JvmVal M3uiExt → UInt32 → JvmVal M3uiExt → UInt64 → UInt64 → Float32 → Float32 → JvmVal M3uiExt → JvmVal M3uiExt → JvmVal M3uiExt → UInt32 → UInt32 → UInt32 → M3uiHeap → JvmHeap M3uiExt → Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap))
    (endSt : JvmState M3uiExt M3uiHeap)
    (hSurf : g onClick mod en sh col contentCol tElev shElev border isrc content ch1 ch2 defBits
      { st.heap with lastSurfaceColor := some col, lastSurfaceContentColor := some contentCol, lastSurfaceTonalElev := some tElev } st.jvmHeap = some (.unit, endSt))
    (h1 : UInt32 → UInt32 → JvmVal M3uiExt → JvmVal M3uiExt → Float32 → Float32 → UInt64 → UInt64 → JvmVal M3uiExt → JvmVal M3uiExt → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
    (h3 : String → String → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt)) :
    m3uiCardInvokeStatic.match_1 (fun _ _ _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
      "Surface-o_FOJdg" d (.i32 defBits :: .i32 ch2 :: .i32 ch1 :: .ext .composer :: content :: isrc :: border :: .f32 shElev :: .f32 tElev :: .i64 contentCol :: .i64 col :: sh :: .i32 en :: mod :: onClick :: rest)
      h1
      (fun defBits_1 ch2_1 ch1_1 content_1 isrc_1 border_1 shElev_1 tElev_1 contentCol_1 col_1 sh_1 en_1 mod_1 onClick_1 rest_1 =>
        let hpRec := { st.heap with lastSurfaceColor := some col_1, lastSurfaceContentColor := some contentCol_1, lastSurfaceTonalElev := some tElev_1 }
        m3uiExecCardColorsInit.match_1 (fun _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
          (g onClick_1 mod_1 en_1 sh_1 col_1 contentCol_1 tElev_1 shElev_1 border_1 isrc_1 content_1 ch1_1 ch2_1 defBits_1 hpRec st.jvmHeap)
          (fun endSt => Sum.inl (some { st with pc := st.pc + 1, stack := rest_1, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
          (fun _ => Sum.inr none))
      h3 =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }) := by
  unfold m3uiCardInvokeStatic.match_1
  dsimp only [m3cdSurf1Desc] at hd
  rw [dite_eq_right_of_eq_false (eq_false m3cd_surf1_ne_surf0)]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]
  rw [dite_eq_left_of_eq_true (eq_true hd)]
  cases hd
  dsimp only [m3uiPrim0Hooks._sparseCasesOn_1, m3uiExecColorHashCode._sparseCasesOn_1,
    m3uiStepInvokeInterface._sparseCasesOn_3, m3uiExtBeq._sparseCasesOn_4,
    m3uiStepInvokeInterface._sparseCasesOn_4, m3uiReadCardColors?._sparseCasesOn_4]
  rw [hSurf]

set_option maxRecDepth 8192 in
private theorem m3cd_step_surface1_card (d : String) (hd : d = m3cdSurf1Desc)
    (st : JvmState M3uiExt M3uiHeap) (onClick mod sh border isrc content : JvmVal M3uiExt)
    (en : UInt32) (col contentCol : UInt64) (tElev shElev : Float32) (ch1 ch2 defBits : UInt32)
    (rest : List (JvmVal M3uiExt)) (endSt : JvmState M3uiExt M3uiHeap)
    (hstk : st.stack = .i32 defBits :: .i32 ch2 :: .i32 ch1 :: .ext .composer :: content :: isrc :: border :: .f32 shElev :: .f32 tElev :: .i64 contentCol :: .i64 col :: sh :: .i32 en :: mod :: onClick :: rest)
    (hSurf : m3uiExecSurface1 onClick mod en sh col contentCol tElev shElev border isrc content ch1 ch2 defBits
      { st.heap with lastSurfaceColor := some col, lastSurfaceContentColor := some contentCol, lastSurfaceTonalElev := some tElev } st.jvmHeap = some (.unit, endSt)) :
    stepInstr m3uiCardHooks (.invokestatic "androidx/compose/material3/SurfaceKt" "Surface-o_FOJdg" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }) := by
  conv => lhs; whnf
  rw [hstk]
  exact m3cd_card_match1_eq2_some d hd st onClick mod sh border isrc content en col contentCol tElev shElev ch1 ch2 defBits rest m3uiExecSurface1 endSt hSurf _ _

def m3cdColorsDesc : String :=
  "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/CardColors;"

private theorem m3cd_elev_ne_card : ("elevatedCardColors" : String) ≠ "cardColors" := by decide
private theorem m3cd_out_ne_card : ("outlinedCardColors" : String) ≠ "cardColors" := by decide
private theorem m3cd_out_ne_elev : ("outlinedCardColors" : String) ≠ "elevatedCardColors" := by decide

private theorem m3cd_tv_match1_eq1 (d : String) (hd : d = m3cdColorsDesc)
    (st : JvmState M3uiExt M3uiHeap) (ch : UInt32) (rest : List (JvmVal M3uiExt))
    (g : UInt32 → M3uiHeap → JvmHeap M3uiExt → Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap))
    (res : JvmVal M3uiExt) (endSt : JvmState M3uiExt M3uiHeap)
    (hCC : g ch st.heap st.jvmHeap = some (res, endSt))
    (h2 h3 : UInt32 → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
    (h4 : String → String → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt)) :
    m3uiTopInvokeVirtual.match_1 (fun _ _ _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
      "cardColors" d (.i32 ch :: .ext .composer :: .ext .cardDefaults :: rest)
      (fun ch_1 rest_1 =>
        m3uiMidInvokeVirtual.match_1 (fun _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
          (g ch_1 st.heap st.jvmHeap)
          (fun res endSt => Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest_1, jvmHeap := endSt.jvmHeap }))
          (fun _ => Sum.inr none))
      h2 h3 h4 =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap }) := by
  unfold m3uiTopInvokeVirtual.match_1
  dsimp only [m3cdColorsDesc] at hd
  rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hd)]
  cases hd
  dsimp only [m3uiPrim0Hooks._sparseCasesOn_1, m3uiExecColorHashCode._sparseCasesOn_1,
    m3uiStepInvokeInterface._sparseCasesOn_3, m3uiExtBeq._sparseCasesOn_4]
  rw [hCC]

private theorem m3cd_tv_match1_eq2 (d : String) (hd : d = m3cdColorsDesc)
    (st : JvmState M3uiExt M3uiHeap) (ch : UInt32) (rest : List (JvmVal M3uiExt))
    (g : UInt32 → M3uiHeap → JvmHeap M3uiExt → Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap))
    (res : JvmVal M3uiExt) (endSt : JvmState M3uiExt M3uiHeap)
    (hCC : g ch st.heap st.jvmHeap = some (res, endSt))
    (h1 h3 : UInt32 → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
    (h4 : String → String → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt)) :
    m3uiTopInvokeVirtual.match_1 (fun _ _ _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
      "elevatedCardColors" d (.i32 ch :: .ext .composer :: .ext .cardDefaults :: rest)
      h1
      (fun ch_1 rest_1 =>
        m3uiMidInvokeVirtual.match_1 (fun _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
          (g ch_1 st.heap st.jvmHeap)
          (fun res endSt => Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest_1, jvmHeap := endSt.jvmHeap }))
          (fun _ => Sum.inr none))
      h3 h4 =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap }) := by
  unfold m3uiTopInvokeVirtual.match_1
  dsimp only [m3cdColorsDesc] at hd
  rw [dite_eq_right_of_eq_false (eq_false m3cd_elev_ne_card),
      dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hd)]
  cases hd
  dsimp only [m3uiPrim0Hooks._sparseCasesOn_1, m3uiExecColorHashCode._sparseCasesOn_1,
    m3uiStepInvokeInterface._sparseCasesOn_3, m3uiExtBeq._sparseCasesOn_4]
  rw [hCC]

private theorem m3cd_tv_match1_eq3 (d : String) (hd : d = m3cdColorsDesc)
    (st : JvmState M3uiExt M3uiHeap) (ch : UInt32) (rest : List (JvmVal M3uiExt))
    (g : UInt32 → M3uiHeap → JvmHeap M3uiExt → Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap))
    (res : JvmVal M3uiExt) (endSt : JvmState M3uiExt M3uiHeap)
    (hCC : g ch st.heap st.jvmHeap = some (res, endSt))
    (h1 h2 : UInt32 → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
    (h4 : String → String → List (JvmVal M3uiExt) → Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt)) :
    m3uiTopInvokeVirtual.match_1 (fun _ _ _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
      "outlinedCardColors" d (.i32 ch :: .ext .composer :: .ext .cardDefaults :: rest)
      h1 h2
      (fun ch_1 rest_1 =>
        m3uiMidInvokeVirtual.match_1 (fun _ => Option (JvmState M3uiExt M3uiHeap) ⊕ Option (JvmVal M3uiExt))
          (g ch_1 st.heap st.jvmHeap)
          (fun res endSt => Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest_1, jvmHeap := endSt.jvmHeap }))
          (fun _ => Sum.inr none))
      h4 =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap }) := by
  unfold m3uiTopInvokeVirtual.match_1
  dsimp only [m3cdColorsDesc] at hd
  rw [dite_eq_right_of_eq_false (eq_false m3cd_out_ne_card),
      dite_eq_right_of_eq_false (eq_false m3cd_out_ne_elev),
      dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true hd)]
  cases hd
  dsimp only [m3uiPrim0Hooks._sparseCasesOn_1, m3uiExecColorHashCode._sparseCasesOn_1,
    m3uiStepInvokeInterface._sparseCasesOn_3, m3uiExtBeq._sparseCasesOn_4]
  rw [hCC]

set_option maxRecDepth 8192 in
theorem m3cd_step_cardColors (d : String) (hd : d = m3cdColorsDesc)
    (st : JvmState M3uiExt M3uiHeap) (ch : UInt32) (rest : List (JvmVal M3uiExt))
    (res : JvmVal M3uiExt) (endSt : JvmState M3uiExt M3uiHeap)
    (hstk : st.stack = .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest)
    (hCC : m3uiExecCardColors ch st.heap st.jvmHeap = some (res, endSt)) :
    stepInstr m3uiCardHooks (.invokevirtual "androidx/compose/material3/CardDefaults" "cardColors" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap }) := by
  conv => lhs; whnf
  rw [hstk]
  exact m3cd_tv_match1_eq1 d hd st ch rest m3uiExecCardColors res endSt hCC _ _ _

set_option maxRecDepth 8192 in
theorem m3cd_step_elevatedCardColors (d : String) (hd : d = m3cdColorsDesc)
    (st : JvmState M3uiExt M3uiHeap) (ch : UInt32) (rest : List (JvmVal M3uiExt))
    (res : JvmVal M3uiExt) (endSt : JvmState M3uiExt M3uiHeap)
    (hstk : st.stack = .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest)
    (hCC : m3uiExecElevatedCardColors ch st.heap st.jvmHeap = some (res, endSt)) :
    stepInstr m3uiCardWrapHooks (.invokevirtual "androidx/compose/material3/CardDefaults" "elevatedCardColors" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap }) := by
  conv => lhs; whnf
  rw [hstk]
  exact m3cd_tv_match1_eq2 d hd st ch rest m3uiExecElevatedCardColors res endSt hCC _ _ _

set_option maxRecDepth 8192 in
theorem m3cd_step_outlinedCardColors (d : String) (hd : d = m3cdColorsDesc)
    (st : JvmState M3uiExt M3uiHeap) (ch : UInt32) (rest : List (JvmVal M3uiExt))
    (res : JvmVal M3uiExt) (endSt : JvmState M3uiExt M3uiHeap)
    (hstk : st.stack = .i32 ch :: .ext .composer :: .ext .cardDefaults :: rest)
    (hCC : m3uiExecOutlinedCardColors ch st.heap st.jvmHeap = some (res, endSt)) :
    stepInstr m3uiCardWrapHooks (.invokevirtual "androidx/compose/material3/CardDefaults" "outlinedCardColors" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap }) := by
  conv => lhs; whnf
  rw [hstk]
  exact m3cd_tv_match1_eq3 d hd st ch rest m3uiExecOutlinedCardColors res endSt hCC _ _ _

/-! ### Section D: `CardKt` (14 methods) -/

theorem m3sc_cardKt_Card_lambda_0_equiv :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 240 CardKt_Card_lambda_0_prog
        (m3uiInitState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] {} (m3scExecHeap 0)) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiBaseHooks 30 CardKt_Card_lambda_0_prog
        (m3uiInitState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] {} (m3scSkipHeap false)) =
        some (.ext .unitVal, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  constructor
  · have h : (runJvmResFast m3uiBaseHooks 240 CardKt_Card_lambda_0_prog 0 CardKt_Card_lambda_0_prog
        (initJvmState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] (.i32 0) (m3scExecHeap 0) {})).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scExecHeap 0 with lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩
  · have h : (runJvmResFast m3uiBaseHooks 30 CardKt_Card_lambda_0_prog 0 CardKt_Card_lambda_0_prog
        (initJvmState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] (.i32 0) (m3scSkipHeap false) {})).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3sc_cardKt_Card_lambda_3_equiv :
    (∃ endSt,
      runJvmRes m3uiBaseHooks 240 CardKt_Card_lambda_3_prog
        (m3uiInitState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] {} (m3scExecHeap 0)) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiBaseHooks 30 CardKt_Card_lambda_3_prog
        (m3uiInitState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] {} (m3scSkipHeap false)) =
        some (.ext .unitVal, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  constructor
  · have h : (runJvmResFast m3uiBaseHooks 240 CardKt_Card_lambda_3_prog 0 CardKt_Card_lambda_3_prog
        (initJvmState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] (.i32 0) (m3scExecHeap 0) {})).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scExecHeap 0 with lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩
  · have h : (runJvmResFast m3uiBaseHooks 30 CardKt_Card_lambda_3_prog 0 CardKt_Card_lambda_3_prog
        (initJvmState [(0, .ext (.fn3 "cardContent")), (1, .ext .composer), (2, .i32 0)] (.i32 0) (m3scSkipHeap false) {})).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3sc_cardKt_Card_lambda_1_equiv (ch defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 30 CardKt_Card_lambda_1_prog (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape 7)), (2, .heapRef 1), (3, .ext (.cardElevation (i32ToFloat32 0))), (4, .null), (5, .ext (.fn3 "ct")), (6, .i32 ch), (7, .i32 defBits), (8, .ext .composer), (9, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 30 CardKt_Card_lambda_1_prog 0 CardKt_Card_lambda_1_prog (initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape 7)), (2, .heapRef 1), (3, .ext (.cardElevation (i32ToFloat32 0))), (4, .null), (5, .ext (.fn3 "ct")), (6, .i32 ch), (7, .i32 defBits), (8, .ext .composer), (9, .i32 0)] (.i32 0) {} {})).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3sc_cardKt_Card_lambda_4_equiv (ch defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 30 CardKt_Card_lambda_4_prog (m3uiInitState [(0, .ext (.fn0 "oc")), (1, .ext (.modifier none false false false false)), (2, .i32 1), (3, .ext (.shape 7)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .null), (8, .ext (.fn3 "ct")), (9, .i32 ch), (10, .i32 defBits), (11, .ext .composer), (12, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 30 CardKt_Card_lambda_4_prog 0 CardKt_Card_lambda_4_prog (initJvmState [(0, .ext (.fn0 "oc")), (1, .ext (.modifier none false false false false)), (2, .i32 1), (3, .ext (.shape 7)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .null), (8, .ext (.fn3 "ct")), (9, .i32 ch), (10, .i32 defBits), (11, .ext .composer), (12, .i32 0)] (.i32 0) {} {})).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3sc_cardKt_ElevatedCard_lambda_0_equiv (ch defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 30 CardKt_ElevatedCard_lambda_0_prog (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape 7)), (2, .heapRef 1), (3, .ext (.cardElevation (i32ToFloat32 1))), (4, .ext (.fn3 "ct")), (5, .i32 ch), (6, .i32 defBits), (7, .ext .composer), (8, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 30 CardKt_ElevatedCard_lambda_0_prog 0 CardKt_ElevatedCard_lambda_0_prog (initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape 7)), (2, .heapRef 1), (3, .ext (.cardElevation (i32ToFloat32 1))), (4, .ext (.fn3 "ct")), (5, .i32 ch), (6, .i32 defBits), (7, .ext .composer), (8, .i32 0)] (.i32 0) {} {})).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3sc_cardKt_ElevatedCard_lambda_1_equiv (ch defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 30 CardKt_ElevatedCard_lambda_1_prog (m3uiInitState [(0, .ext (.fn0 "oc")), (1, .ext (.modifier none false false false false)), (2, .i32 1), (3, .ext (.shape 7)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 1))), (6, .null), (7, .ext (.fn3 "ct")), (8, .i32 ch), (9, .i32 defBits), (10, .ext .composer), (11, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 30 CardKt_ElevatedCard_lambda_1_prog 0 CardKt_ElevatedCard_lambda_1_prog (initJvmState [(0, .ext (.fn0 "oc")), (1, .ext (.modifier none false false false false)), (2, .i32 1), (3, .ext (.shape 7)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 1))), (6, .null), (7, .ext (.fn3 "ct")), (8, .i32 ch), (9, .i32 defBits), (10, .ext .composer), (11, .i32 0)] (.i32 0) {} {})).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3sc_cardKt_OutlinedCard_lambda_0_equiv (ch defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 30 CardKt_OutlinedCard_lambda_0_prog (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape 7)), (2, .heapRef 1), (3, .ext (.cardElevation (i32ToFloat32 0))), (4, .null), (5, .ext (.fn3 "ct")), (6, .i32 ch), (7, .i32 defBits), (8, .ext .composer), (9, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 30 CardKt_OutlinedCard_lambda_0_prog 0 CardKt_OutlinedCard_lambda_0_prog (initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape 7)), (2, .heapRef 1), (3, .ext (.cardElevation (i32ToFloat32 0))), (4, .null), (5, .ext (.fn3 "ct")), (6, .i32 ch), (7, .i32 defBits), (8, .ext .composer), (9, .i32 0)] (.i32 0) {} {})).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3sc_cardKt_OutlinedCard_lambda_1_equiv (ch defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 30 CardKt_OutlinedCard_lambda_1_prog (m3uiInitState [(0, .ext (.fn0 "oc")), (1, .ext (.modifier none false false false false)), (2, .i32 1), (3, .ext (.shape 7)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .null), (8, .ext (.fn3 "ct")), (9, .i32 ch), (10, .i32 defBits), (11, .ext .composer), (12, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 30 CardKt_OutlinedCard_lambda_1_prog 0 CardKt_OutlinedCard_lambda_1_prog (initJvmState [(0, .ext (.fn0 "oc")), (1, .ext (.modifier none false false false false)), (2, .i32 1), (3, .ext (.shape 7)), (4, .heapRef 1), (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .null), (8, .ext (.fn3 "ct")), (9, .i32 ch), (10, .i32 defBits), (11, .ext .composer), (12, .i32 0)] (.i32 0) {} {})).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

private theorem m3cd_execGetShape_eq (ch : UInt32) (hp : M3uiHeap) (objs : Array (HeapObj M3uiExt))
    (htr : hp.traceEnabled = false) :
    m3uiExecGetShape ch hp ⟨objs, []⟩ = some (.ext (.shape 7)) := by
  let jh : JvmHeap M3uiExt := ⟨objs, []⟩
  unfold m3uiExecGetShape
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal st0.locals 4 (.ext .filledCardTokens)) 5 (.i32 0)) 3 (.ext (.shape 7))
  have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 4) CardDefaults_getShape_prog 0 CardDefaults_getShape_prog st0 =
      runJvmFast m3uiBaseHooks k CardDefaults_getShape_prog 4 (CardDefaults_getShape_prog.drop 4) ⟨4, [], st0.locals, jh, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmFast m3uiBaseHooks (k + 11) CardDefaults_getShape_prog 5 (CardDefaults_getShape_prog.drop 5)
      ⟨5, [.i32 0], st0.locals, jh, hp⟩ =
      runJvmFast m3uiBaseHooks k CardDefaults_getShape_prog 21 (CardDefaults_getShape_prog.drop 21) ⟨21, [], l1, jh, hp⟩ := by jvm_rfl
  change runJvmFast m3uiBaseHooks 50 CardDefaults_getShape_prog 0 CardDefaults_getShape_prog st0 = _
  rw [show (50 : Nat) = 46 + 4 from rfl, h1 46, show CardDefaults_getShape_prog.drop 4 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_getShape_prog.drop 5 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨5, [.i32 0], st0.locals, jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 4 [] st0.locals jh hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (45 : Nat) = 34 + 11 from rfl, h2 34, show CardDefaults_getShape_prog.drop 21 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_getShape_prog.drop 22 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨22, [.i32 0], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 21 [] l1 jh hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3cd_execGetElevatedShape_eq (ch : UInt32) (hp : M3uiHeap) (objs : Array (HeapObj M3uiExt))
    (htr : hp.traceEnabled = false) :
    m3uiExecGetElevatedShape ch hp ⟨objs, []⟩ = some (.ext (.shape 7)) := by
  let jh : JvmHeap M3uiExt := ⟨objs, []⟩
  unfold m3uiExecGetElevatedShape
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal st0.locals 4 (.ext .elevatedCardTokens)) 5 (.i32 0)) 3 (.ext (.shape 7))
  have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 4) CardDefaults_getElevatedShape_prog 0 CardDefaults_getElevatedShape_prog st0 =
      runJvmFast m3uiBaseHooks k CardDefaults_getElevatedShape_prog 4 (CardDefaults_getElevatedShape_prog.drop 4) ⟨4, [], st0.locals, jh, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmFast m3uiBaseHooks (k + 11) CardDefaults_getElevatedShape_prog 5 (CardDefaults_getElevatedShape_prog.drop 5)
      ⟨5, [.i32 0], st0.locals, jh, hp⟩ =
      runJvmFast m3uiBaseHooks k CardDefaults_getElevatedShape_prog 21 (CardDefaults_getElevatedShape_prog.drop 21) ⟨21, [], l1, jh, hp⟩ := by jvm_rfl
  change runJvmFast m3uiBaseHooks 50 CardDefaults_getElevatedShape_prog 0 CardDefaults_getElevatedShape_prog st0 = _
  rw [show (50 : Nat) = 46 + 4 from rfl, h1 46, show CardDefaults_getElevatedShape_prog.drop 4 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_getElevatedShape_prog.drop 5 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨5, [.i32 0], st0.locals, jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 4 [] st0.locals jh hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (45 : Nat) = 34 + 11 from rfl, h2 34, show CardDefaults_getElevatedShape_prog.drop 21 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_getElevatedShape_prog.drop 22 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨22, [.i32 0], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 21 [] l1 jh hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3cd_execGetOutlinedShape_eq (ch : UInt32) (hp : M3uiHeap) (objs : Array (HeapObj M3uiExt))
    (htr : hp.traceEnabled = false) :
    m3uiExecGetOutlinedShape ch hp ⟨objs, []⟩ = some (.ext (.shape 7)) := by
  let jh : JvmHeap M3uiExt := ⟨objs, []⟩
  unfold m3uiExecGetOutlinedShape
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal st0.locals 4 (.ext .outlinedCardTokens)) 5 (.i32 0)) 3 (.ext (.shape 7))
  have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 4) CardDefaults_getOutlinedShape_prog 0 CardDefaults_getOutlinedShape_prog st0 =
      runJvmFast m3uiBaseHooks k CardDefaults_getOutlinedShape_prog 4 (CardDefaults_getOutlinedShape_prog.drop 4) ⟨4, [], st0.locals, jh, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmFast m3uiBaseHooks (k + 11) CardDefaults_getOutlinedShape_prog 5 (CardDefaults_getOutlinedShape_prog.drop 5)
      ⟨5, [.i32 0], st0.locals, jh, hp⟩ =
      runJvmFast m3uiBaseHooks k CardDefaults_getOutlinedShape_prog 21 (CardDefaults_getOutlinedShape_prog.drop 21) ⟨21, [], l1, jh, hp⟩ := by jvm_rfl
  change runJvmFast m3uiBaseHooks 50 CardDefaults_getOutlinedShape_prog 0 CardDefaults_getOutlinedShape_prog st0 = _
  rw [show (50 : Nat) = 46 + 4 from rfl, h1 46, show CardDefaults_getOutlinedShape_prog.drop 4 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_getOutlinedShape_prog.drop 5 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨5, [.i32 0], st0.locals, jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 4 [] st0.locals jh hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (45 : Nat) = 34 + 11 from rfl, h2 34, show CardDefaults_getOutlinedShape_prog.drop 21 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_getOutlinedShape_prog.drop 22 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨22, [.i32 0], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 21 [] l1 jh hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3sc_execCard0_explicit_0 (s : M3csColorScheme48) (cc : M3uiCardColors) (shId : Nat)
    (border : Option (Float32 × UInt64)) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (ccAddr : Nat) (elevVal : JvmVal M3uiExt) (objs : Array (HeapObj M3uiExt))
    (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (hcc : (⟨objs, []⟩ : JvmHeap M3uiExt).get? ccAddr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc))) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s cc.containerColor absElev
    ∃ endSt,
      m3uiExecCard0 (.ext (.modifier none false false false false)) (.ext (.shape shId))
        (.heapRef ccAddr) elevVal borderVal (.ext (.fn3 cTag)) 0 0 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some cc.containerColor ∧
      endSt.heap.lastSurfaceContentColor = some cc.contentColor ∧
      endSt.heap.providedContentColor = some cc.contentColor ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hp borderVal absElev effBg
  unfold m3uiExecCard0
  let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
    (2, .heapRef ccAddr), (3, elevVal), (4, borderVal), (5, .ext (.fn3 cTag)),
    (6, .ext .composer), (7, .i32 0), (8, .i32 0)] (.i32 0) hp jh
  let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 6 (.ext .composer)) 9 (.i32 0)) 9 (.i32 2)) 9 (.i32 18)) 9 (.i32 146)) 9 (.i32 1170)) 9 (.i32 9362)) 9 (.i32 74898))
  have h1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 150) CardKt_Card_prog 0 CardKt_Card_prog st0 =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 248 (CardKt_Card_prog.drop 248)
        ⟨248, [.i32 1, .heapRef ccAddr, .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 249 (CardKt_Card_prog.drop 249)
      ⟨249, [.i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 251 (CardKt_Card_prog.drop 251)
        ⟨251, [.i32 1, .heapRef ccAddr, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiCardHooks (k + 42) CardKt_Card_prog 252 (CardKt_Card_prog.drop 252)
      ⟨252, [.i64 cc.contentColor, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 294 (CardKt_Card_prog.drop 294)
        ⟨294, [.i32 16, .i32 13107218, .ext .composer, .ext (.cardLambda cTag), borderVal,
               .f32 cardShadow, .f32 (Float32.ofBits 0), .i64 cc.contentColor, .i64 cc.containerColor,
               .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  rcases m3sc_execSurface0_def16_eq s none shId cc.containerColor cc.contentColor (Float32.ofBits 0) cardShadow border cTag 13107218
    localFg localElev tonalEn density cardShadow logFn copyAlpha compOver objs hread
    (some cc.containerColor) (some cc.contentColor) (some (Float32.ofBits 0)) with
    ⟨endStS, hSurf, hPCC, _, hBG, hCI, hSC, hSCC, hTrS, hErsS⟩
  have hT1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 296 (CardKt_Card_prog.drop 296)
      ⟨296, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 302 (CardKt_Card_prog.drop 302)
        ⟨302, [.ext .composer], l1, endStS.jvmHeap, endStS.heap⟩ := by jvm_rfl
  have hT2 : (runJvmResFast m3uiCardHooks 219 CardKt_Card_prog 303 (CardKt_Card_prog.drop 303)
      ⟨303, [.null], l1, endStS.jvmHeap, endStS.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, endStS.heap, endStS.jvmHeap) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI], by rw [hHp, hTrS], by rw [hHp, hErsS]⟩
  change runJvmResFast m3uiCardHooks 420 CardKt_Card_prog 0 CardKt_Card_prog st0 = _
  rw [show (420 : Nat) = 270 + 150 from rfl, h1 270]
  rw [show CardKt_Card_prog.drop 248 =
    .invokevirtual "androidx/compose/material3/CardColors" "containerColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_prog.drop 249 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨249, [.i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 1)] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨249, [.i64 c, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_containerColor_true cc ccAddr jh hp hcc]) rfl]
  rw [show (269 : Nat) = 267 + 2 from rfl, h2 267]
  rw [show CardKt_Card_prog.drop 251 =
    .invokevirtual "androidx/compose/material3/CardColors" "contentColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_prog.drop 252 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨252, [.i64 cc.contentColor, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 1)] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨252, [.i64 c, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_contentColor_true cc ccAddr jh hp hcc]) rfl]
  rw [show (266 : Nat) = 224 + 42 from rfl, h3 224]
  rw [show CardKt_Card_prog.drop 294 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V" ::
    .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardKt_Card_prog.drop 296 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨295, [], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    exact m3cd_step_surface0_card _ rfl _ (.ext (.modifier none false false false false)) (.ext (.shape shId)) borderVal (.ext (.cardLambda cTag)) cc.containerColor cc.contentColor (Float32.ofBits 0) cardShadow 13107218 16 [] endStS rfl (by rcases border with ⟨w, bc⟩ | _ <;> (dsimp only [borderVal, jh, hp]; exact hSurf))) rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨296, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiCardHooks) (fun _ => rfl) 295 [] l1 endStS.jvmHeap endStS.heap
    rw [hTrS] at ht; exact ht) rfl]
  rw [show (222 : Nat) = 220 + 2 from rfl, hT1 220]
  rw [show CardKt_Card_prog.drop 302 =
    .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
    CardKt_Card_prog.drop 303 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨303, [.null], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have he := m3ui_step_endRestartGroup (hooks := m3uiCardHooks) (fun _ _ _ => rfl) 302 [] l1 endStS.jvmHeap endStS.heap
    rw [hErsS] at he; exact he) rfl]
  exact hT

theorem m3sc_execCard0_explicit_90118 (s : M3csColorScheme48) (cc : M3uiCardColors) (shId : Nat)
    (border : Option (Float32 × UInt64)) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (ccAddr : Nat) (elevVal : JvmVal M3uiExt) (objs : Array (HeapObj M3uiExt))
    (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (hcc : (⟨objs, []⟩ : JvmHeap M3uiExt).get? ccAddr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc))) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s cc.containerColor absElev
    ∃ endSt,
      m3uiExecCard0 (.ext (.modifier none false false false false)) (.ext (.shape shId))
        (.heapRef ccAddr) elevVal borderVal (.ext (.fn3 cTag)) 90118 0 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some cc.containerColor ∧
      endSt.heap.lastSurfaceContentColor = some cc.contentColor ∧
      endSt.heap.providedContentColor = some cc.contentColor ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hp borderVal absElev effBg
  unfold m3uiExecCard0
  let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
    (2, .heapRef ccAddr), (3, elevVal), (4, borderVal), (5, .ext (.fn3 cTag)),
    (6, .ext .composer), (7, .i32 90118), (8, .i32 0)] (.i32 0) hp jh
  let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 6 (.ext .composer)) 9 (.i32 90118)) 9 (.i32 90134)) 9 (.i32 90262)) 9 (.i32 91286))
  have h1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 126) CardKt_Card_prog 0 CardKt_Card_prog st0 =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 248 (CardKt_Card_prog.drop 248)
        ⟨248, [.i32 1, .heapRef ccAddr, .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 249 (CardKt_Card_prog.drop 249)
      ⟨249, [.i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 251 (CardKt_Card_prog.drop 251)
        ⟨251, [.i32 1, .heapRef ccAddr, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiCardHooks (k + 42) CardKt_Card_prog 252 (CardKt_Card_prog.drop 252)
      ⟨252, [.i64 cc.contentColor, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 294 (CardKt_Card_prog.drop 294)
        ⟨294, [.i32 16, .i32 14155798, .ext .composer, .ext (.cardLambda cTag), borderVal,
               .f32 cardShadow, .f32 (Float32.ofBits 0), .i64 cc.contentColor, .i64 cc.containerColor,
               .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  rcases m3sc_execSurface0_def16_eq s none shId cc.containerColor cc.contentColor (Float32.ofBits 0) cardShadow border cTag 14155798
    localFg localElev tonalEn density cardShadow logFn copyAlpha compOver objs hread
    (some cc.containerColor) (some cc.contentColor) (some (Float32.ofBits 0)) with
    ⟨endStS, hSurf, hPCC, _, hBG, hCI, hSC, hSCC, hTrS, hErsS⟩
  have hT1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 296 (CardKt_Card_prog.drop 296)
      ⟨296, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 302 (CardKt_Card_prog.drop 302)
        ⟨302, [.ext .composer], l1, endStS.jvmHeap, endStS.heap⟩ := by jvm_rfl
  have hT2 : (runJvmResFast m3uiCardHooks 243 CardKt_Card_prog 303 (CardKt_Card_prog.drop 303)
      ⟨303, [.null], l1, endStS.jvmHeap, endStS.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, endStS.heap, endStS.jvmHeap) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI], by rw [hHp, hTrS], by rw [hHp, hErsS]⟩
  change runJvmResFast m3uiCardHooks 420 CardKt_Card_prog 0 CardKt_Card_prog st0 = _
  rw [show (420 : Nat) = 294 + 126 from rfl, h1 294]
  rw [show CardKt_Card_prog.drop 248 =
    .invokevirtual "androidx/compose/material3/CardColors" "containerColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_prog.drop 249 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨249, [.i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 1)] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨249, [.i64 c, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_containerColor_true cc ccAddr jh hp hcc]) rfl]
  rw [show (293 : Nat) = 291 + 2 from rfl, h2 291]
  rw [show CardKt_Card_prog.drop 251 =
    .invokevirtual "androidx/compose/material3/CardColors" "contentColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_prog.drop 252 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨252, [.i64 cc.contentColor, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 1)] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨252, [.i64 c, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_contentColor_true cc ccAddr jh hp hcc]) rfl]
  rw [show (290 : Nat) = 248 + 42 from rfl, h3 248]
  rw [show CardKt_Card_prog.drop 294 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V" ::
    .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardKt_Card_prog.drop 296 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨295, [], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    exact m3cd_step_surface0_card _ rfl _ (.ext (.modifier none false false false false)) (.ext (.shape shId)) borderVal (.ext (.cardLambda cTag)) cc.containerColor cc.contentColor (Float32.ofBits 0) cardShadow 14155798 16 [] endStS rfl (by rcases border with ⟨w, bc⟩ | _ <;> (dsimp only [borderVal, jh, hp]; exact hSurf))) rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨296, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiCardHooks) (fun _ => rfl) 295 [] l1 endStS.jvmHeap endStS.heap
    rw [hTrS] at ht; exact ht) rfl]
  rw [show (246 : Nat) = 244 + 2 from rfl, hT1 244]
  rw [show CardKt_Card_prog.drop 302 =
    .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
    CardKt_Card_prog.drop 303 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨303, [.null], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have he := m3ui_step_endRestartGroup (hooks := m3uiCardHooks) (fun _ _ _ => rfl) 302 [] l1 endStS.jvmHeap endStS.heap
    rw [hErsS] at he; exact he) rfl]
  exact hT

theorem m3sc_execCard0_explicit_65542 (s : M3csColorScheme48) (cc : M3uiCardColors) (shId : Nat)
    (border : Option (Float32 × UInt64)) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (ccAddr : Nat) (elevVal : JvmVal M3uiExt) (objs : Array (HeapObj M3uiExt))
    (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (hcc : (⟨objs, []⟩ : JvmHeap M3uiExt).get? ccAddr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc))) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s cc.containerColor absElev
    ∃ endSt,
      m3uiExecCard0 (.ext (.modifier none false false false false)) (.ext (.shape shId))
        (.heapRef ccAddr) elevVal borderVal (.ext (.fn3 cTag)) 65542 0 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some cc.containerColor ∧
      endSt.heap.lastSurfaceContentColor = some cc.contentColor ∧
      endSt.heap.providedContentColor = some cc.contentColor ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hp borderVal absElev effBg
  unfold m3uiExecCard0
  let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
    (2, .heapRef ccAddr), (3, elevVal), (4, borderVal), (5, .ext (.fn3 cTag)),
    (6, .ext .composer), (7, .i32 65542), (8, .i32 0)] (.i32 0) hp jh
  let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 6 (.ext .composer)) 9 (.i32 65542)) 9 (.i32 65558)) 9 (.i32 65686)) 9 (.i32 66710)) 9 (.i32 74902))
  have h1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 134) CardKt_Card_prog 0 CardKt_Card_prog st0 =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 248 (CardKt_Card_prog.drop 248)
        ⟨248, [.i32 1, .heapRef ccAddr, .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 249 (CardKt_Card_prog.drop 249)
      ⟨249, [.i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 251 (CardKt_Card_prog.drop 251)
        ⟨251, [.i32 1, .heapRef ccAddr, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiCardHooks (k + 42) CardKt_Card_prog 252 (CardKt_Card_prog.drop 252)
      ⟨252, [.i64 cc.contentColor, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 294 (CardKt_Card_prog.drop 294)
        ⟨294, [.i32 16, .i32 13107222, .ext .composer, .ext (.cardLambda cTag), borderVal,
               .f32 cardShadow, .f32 (Float32.ofBits 0), .i64 cc.contentColor, .i64 cc.containerColor,
               .ext (.shape shId), .ext (.modifier none false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  rcases m3sc_execSurface0_def16_eq s none shId cc.containerColor cc.contentColor (Float32.ofBits 0) cardShadow border cTag 13107222
    localFg localElev tonalEn density cardShadow logFn copyAlpha compOver objs hread
    (some cc.containerColor) (some cc.contentColor) (some (Float32.ofBits 0)) with
    ⟨endStS, hSurf, hPCC, _, hBG, hCI, hSC, hSCC, hTrS, hErsS⟩
  have hT1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 296 (CardKt_Card_prog.drop 296)
      ⟨296, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_prog 302 (CardKt_Card_prog.drop 302)
        ⟨302, [.ext .composer], l1, endStS.jvmHeap, endStS.heap⟩ := by jvm_rfl
  have hT2 : (runJvmResFast m3uiCardHooks 235 CardKt_Card_prog 303 (CardKt_Card_prog.drop 303)
      ⟨303, [.null], l1, endStS.jvmHeap, endStS.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, endStS.heap, endStS.jvmHeap) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI], by rw [hHp, hTrS], by rw [hHp, hErsS]⟩
  change runJvmResFast m3uiCardHooks 420 CardKt_Card_prog 0 CardKt_Card_prog st0 = _
  rw [show (420 : Nat) = 286 + 134 from rfl, h1 286]
  rw [show CardKt_Card_prog.drop 248 =
    .invokevirtual "androidx/compose/material3/CardColors" "containerColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_prog.drop 249 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨249, [.i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 1)] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨249, [.i64 c, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_containerColor_true cc ccAddr jh hp hcc]) rfl]
  rw [show (285 : Nat) = 283 + 2 from rfl, h2 283]
  rw [show CardKt_Card_prog.drop 251 =
    .invokevirtual "androidx/compose/material3/CardColors" "contentColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_prog.drop 252 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨252, [.i64 cc.contentColor, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 1)] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨252, [.i64 c, .i64 cc.containerColor, .ext (.shape shId), .ext (.modifier none false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_contentColor_true cc ccAddr jh hp hcc]) rfl]
  rw [show (282 : Nat) = 240 + 42 from rfl, h3 240]
  rw [show CardKt_Card_prog.drop 294 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;II)V" ::
    .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardKt_Card_prog.drop 296 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨295, [], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    exact m3cd_step_surface0_card _ rfl _ (.ext (.modifier none false false false false)) (.ext (.shape shId)) borderVal (.ext (.cardLambda cTag)) cc.containerColor cc.contentColor (Float32.ofBits 0) cardShadow 13107222 16 [] endStS rfl (by rcases border with ⟨w, bc⟩ | _ <;> (dsimp only [borderVal, jh, hp]; exact hSurf))) rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨296, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiCardHooks) (fun _ => rfl) 295 [] l1 endStS.jvmHeap endStS.heap
    rw [hTrS] at ht; exact ht) rfl]
  rw [show (238 : Nat) = 236 + 2 from rfl, hT1 236]
  rw [show CardKt_Card_prog.drop 302 =
    .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
    CardKt_Card_prog.drop 303 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨303, [.null], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have he := m3ui_step_endRestartGroup (hooks := m3uiCardHooks) (fun _ _ _ => rfl) 302 [] l1 endStS.jvmHeap endStS.heap
    rw [hErsS] at he; exact he) rfl]
  exact hT

private theorem m3cd_execCardColors_exact (s : M3csColorScheme48) (hp : M3uiHeap)
    (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false) (ch : UInt32) :
    let defCC := m3uiExpectedDefaultCardColors hp s
    let jhOut : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsCard s (.heapRef 1)),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC)], []⟩
    ∃ endSt,
      m3uiExecCardColors ch hp (m3uiSchemeHeap s) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = jhOut := by
  intro defCC jhOut
  unfold m3uiExecCardColors
  rcases m3ui_getDefaultCardColors_miss_fast s hp with ⟨endStD, hdef, _, hJH, _, _⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) CardDefaults_cardColors_prog 0 CardDefaults_cardColors_prog st0 =
      runJvmResFast m3uiMidHooks k CardDefaults_cardColors_prog 4 (CardDefaults_cardColors_prog.drop 4) ⟨4, [], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 5) CardDefaults_cardColors_prog 5 (CardDefaults_cardColors_prog.drop 5)
      ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_cardColors_prog 15 (CardDefaults_cardColors_prog.drop 15)
        ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  refine ⟨⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩, ?_, hJH⟩
  rw [show (60 : Nat) = 56 + 4 from rfl, h1 56]
  rw [show CardDefaults_cardColors_prog.drop 4 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_cardColors_prog.drop 5 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 4 [] st0.locals (m3uiSchemeHeap s) hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (55 : Nat) = 50 + 5 from rfl, h2 50]
  rw [show CardDefaults_cardColors_prog.drop 15 =
    .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
    .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
    .astore 3 :: .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardDefaults_cardColors_prog.drop 19 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
    rw [haddr] at hg; exact hg) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecGetDefaultCardColors 0 hp (m3uiSchemeHeap s) with
      | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecGetDefaultCardColors; rw [hdef]) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨18, [], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨19, [.i32 0], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 18 [] (setLocal st0.locals 3 (.heapRef 1)) endStD.jvmHeap hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3cd_execElevatedCardColors_exact (s : M3csColorScheme48) (hp : M3uiHeap)
    (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false) (ch : UInt32) :
    let defCC := m3uiExpectedDefaultElevatedCardColors hp s
    let jhOut : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsElev s (.heapRef 1)),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC)], []⟩
    ∃ endSt,
      m3uiExecElevatedCardColors ch hp (m3uiSchemeHeap s) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = jhOut := by
  intro defCC jhOut
  unfold m3uiExecElevatedCardColors
  rcases m3ui_getDefaultElevatedCardColors_miss_fast s hp with ⟨endStD, hdef, _, hJH, _, _⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) CardDefaults_elevatedCardColors_prog 0 CardDefaults_elevatedCardColors_prog st0 =
      runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_prog 4 (CardDefaults_elevatedCardColors_prog.drop 4) ⟨4, [], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 5) CardDefaults_elevatedCardColors_prog 5 (CardDefaults_elevatedCardColors_prog.drop 5)
      ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_elevatedCardColors_prog 15 (CardDefaults_elevatedCardColors_prog.drop 15)
        ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  refine ⟨⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩, ?_, hJH⟩
  rw [show (60 : Nat) = 56 + 4 from rfl, h1 56]
  rw [show CardDefaults_elevatedCardColors_prog.drop 4 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_elevatedCardColors_prog.drop 5 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 4 [] st0.locals (m3uiSchemeHeap s) hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (55 : Nat) = 50 + 5 from rfl, h2 50]
  rw [show CardDefaults_elevatedCardColors_prog.drop 15 =
    .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
    .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultElevatedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
    .astore 3 :: .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardDefaults_elevatedCardColors_prog.drop 19 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
    rw [haddr] at hg; exact hg) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecGetDefaultElevatedCardColors 0 hp (m3uiSchemeHeap s) with
      | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecGetDefaultElevatedCardColors; rw [hdef]) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨18, [], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨19, [.i32 0], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 18 [] (setLocal st0.locals 3 (.heapRef 1)) endStD.jvmHeap hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3cd_execOutlinedCardColors_exact (s : M3csColorScheme48) (hp : M3uiHeap)
    (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false) (ch : UInt32) :
    let defCC := m3uiExpectedDefaultOutlinedCardColors hp s
    let jhOut : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s .null .null (.heapRef 1)),
         .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC)], []⟩
    ∃ endSt,
      m3uiExecOutlinedCardColors ch hp (m3uiSchemeHeap s) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = jhOut := by
  intro defCC jhOut
  unfold m3uiExecOutlinedCardColors
  rcases m3ui_getDefaultOutlinedCardColors_miss_fast s hp with ⟨endStD, hdef, _, hJH, _, _⟩
  let st0 := initJvmState [(0, .ext .cardDefaults), (1, .ext .composer), (2, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) CardDefaults_outlinedCardColors_prog 0 CardDefaults_outlinedCardColors_prog st0 =
      runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_prog 4 (CardDefaults_outlinedCardColors_prog.drop 4) ⟨4, [], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 5) CardDefaults_outlinedCardColors_prog 5 (CardDefaults_outlinedCardColors_prog.drop 5)
      ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k CardDefaults_outlinedCardColors_prog 15 (CardDefaults_outlinedCardColors_prog.drop 15)
        ⟨15, [.i32 6, .ext .composer, .ext .materialTheme, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  refine ⟨⟨24, [.heapRef 1], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩, ?_, hJH⟩
  rw [show (60 : Nat) = 56 + 4 from rfl, h1 56]
  rw [show CardDefaults_outlinedCardColors_prog.drop 4 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: CardDefaults_outlinedCardColors_prog.drop 5 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 4 [] st0.locals (m3uiSchemeHeap s) hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (55 : Nat) = 50 + 5 from rfl, h2 50]
  rw [show CardDefaults_outlinedCardColors_prog.drop 15 =
    .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
    .invokevirtual "androidx/compose/material3/CardDefaults" "getDefaultOutlinedCardColors$org_jetbrains_compose_material3_material3" "(Landroidx/compose/material3/ColorScheme;)Landroidx/compose/material3/CardColors;" ::
    .astore 3 :: .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardDefaults_outlinedCardColors_prog.drop 19 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨16, [.heapRef 0, .ext .cardDefaults], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 15 6 [.ext .cardDefaults] st0.locals (m3uiSchemeHeap s) hp
    rw [haddr] at hg; exact hg) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨17, [.heapRef 1], st0.locals, endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match m3uiExecGetDefaultOutlinedCardColors 0 hp (m3uiSchemeHeap s) with
      | some (res, endSt) => Sum.inl (some (⟨17, [res], st0.locals, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    unfold m3uiExecGetDefaultOutlinedCardColors; rw [hdef]) rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨18, [], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨19, [.i32 0], setLocal st0.locals 3 (.heapRef 1), endStD.jvmHeap, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 18 [] (setLocal st0.locals 3 (.heapRef 1)) endStD.jvmHeap hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

private theorem m3cd_execCardElevation_def63 (o0 o1 : HeapObj M3uiExt) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (ch : UInt32) :
    let jhIn : JvmHeap M3uiExt := ⟨#[o0, o1], []⟩
    ∃ endSt,
      m3uiExecCardElevation (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) ch 63 hp jhIn =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap = ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((0.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩ := by
  intro jhIn
  unfold m3uiExecCardElevation
  let hp' := { hp with traceEnabled := false }
  have hhp : hp = hp' := by cases hp; dsimp only at htr; subst htr; rfl
  rw [hhp]
  have h : (runJvmResFast m3uiBaseHooks 220 CardDefaults_cardElevation_prog 0 CardDefaults_cardElevation_prog
      (initJvmState [(0, .ext .cardDefaults), (1, .f32 (Float32.ofBits 0)), (2, .f32 (Float32.ofBits 0)),
        (3, .f32 (Float32.ofBits 0)), (4, .f32 (Float32.ofBits 0)), (5, .f32 (Float32.ofBits 0)),
        (6, .f32 (Float32.ofBits 0)), (7, .ext .composer), (8, .i32 ch), (9, .i32 63)] (.i32 0) hp' jhIn)).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.heapRef 2, hp', ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((0.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, _, hJh⟩
  exact ⟨es, hR, hJh⟩

theorem m3cd_execElevatedCardElevation_def63 (o0 o1 : HeapObj M3uiExt) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (ch : UInt32) :
    let jhIn : JvmHeap M3uiExt := ⟨#[o0, o1], []⟩
    ∃ endSt,
      m3uiExecElevatedCardElevation (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) ch 63 hp jhIn =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap = ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((1.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩ := by
  intro jhIn
  unfold m3uiExecElevatedCardElevation
  let hp' := { hp with traceEnabled := false }
  have hhp : hp = hp' := by cases hp; dsimp only at htr; subst htr; rfl
  rw [hhp]
  have h : (runJvmResFast m3uiBaseHooks 220 CardDefaults_elevatedCardElevation_prog 0 CardDefaults_elevatedCardElevation_prog
      (initJvmState [(0, .ext .cardDefaults), (1, .f32 (Float32.ofBits 0)), (2, .f32 (Float32.ofBits 0)),
        (3, .f32 (Float32.ofBits 0)), (4, .f32 (Float32.ofBits 0)), (5, .f32 (Float32.ofBits 0)),
        (6, .f32 (Float32.ofBits 0)), (7, .ext .composer), (8, .i32 ch), (9, .i32 63)] (.i32 0) hp' jhIn)).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.heapRef 2, hp', ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((1.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, _, hJh⟩
  exact ⟨es, hR, hJh⟩

theorem m3cd_execOutlinedCardElevation_def63 (o0 o1 : HeapObj M3uiExt) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (ch : UInt32) :
    let jhIn : JvmHeap M3uiExt := ⟨#[o0, o1], []⟩
    ∃ endSt,
      m3uiExecOutlinedCardElevation (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) ch 63 hp jhIn =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap = ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((0.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩ := by
  intro jhIn
  unfold m3uiExecOutlinedCardElevation
  let hp' := { hp with traceEnabled := false }
  have hhp : hp = hp' := by cases hp; dsimp only at htr; subst htr; rfl
  rw [hhp]
  have h : (runJvmResFast m3uiBaseHooks 180 CardDefaults_outlinedCardElevation_prog 0 CardDefaults_outlinedCardElevation_prog
      (initJvmState [(0, .ext .cardDefaults), (1, .f32 (Float32.ofBits 0)), (2, .f32 (Float32.ofBits 0)),
        (3, .f32 (Float32.ofBits 0)), (4, .f32 (Float32.ofBits 0)), (5, .f32 (Float32.ofBits 0)),
        (6, .f32 (Float32.ofBits 0)), (7, .ext .composer), (8, .i32 ch), (9, .i32 63)] (.i32 0) hp' jhIn)).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.heapRef 2, hp', ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((0.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, _, hJh⟩
  exact ⟨es, hR, hJh⟩

/-- Real lifted `CardKt.Card` with default `colors = CardDefaults.cardColors()` (`defBits = 31`) + skip path! -/
theorem m3sc_cardKt_Card_default_equiv (s : M3csColorScheme48) (localFg : UInt64) (localElev : Float32)
    (tonalEn : Bool) (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64)
    (compOver : UInt64 → UInt64 → UInt64) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let defCC := m3uiExpectedDefaultCardColors hp s
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s defCC.containerColor absElev
    (∃ endSt,
      runJvmRes m3uiCardHooks 420 CardKt_Card_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some defCC.containerColor ∧
      endSt.heap.lastSurfaceContentColor = some defCC.contentColor ∧
      endSt.heap.providedContentColor = some defCC.contentColor ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiCardHooks 140 CardKt_Card_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp defCC absElev effBg
  constructor
  · let l0 := (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
      (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
    let st0 := initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
      (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l0 6 (.ext .composer)) 9 (.i32 0)) 9 (.i32 6)) 9 (.i32 22)) 9 (.i32 150)) 9 (.i32 1174)) 9 (.i32 25750)) 9 (.i32 91286)) 0 (.ext (.modifier none false false false false)))
    let l2 := setLocal (setLocal l1 1 (.ext (.shape 7))) 9 (.i32 91270)
    let l3 := setLocal (setLocal l2 2 (.heapRef 1)) 9 (.i32 91142)
    let l4 := setLocal (setLocal (setLocal l3 3 (.heapRef 2)) 9 (.i32 90118)) 4 .null
    rcases m3cd_execCardColors_exact s hp rfl rfl 6 with ⟨endStCC, hCCRun, hCCJh⟩
    let o0 : HeapObj M3uiExt := .instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFieldsCard s (.heapRef 1))
    let o1 : HeapObj M3uiExt := .instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields defCC)
    rcases m3cd_execCardElevation_def63 o0 o1 hp rfl 1572864 with ⟨endStEl, hElRun, hElJh⟩
    let jhCC : JvmHeap M3uiExt := ⟨#[o0, o1], []⟩
    let jhEl : JvmHeap M3uiExt := ⟨#[o0, o1, .instance "androidx/compose/material3/CardElevation" [("defaultElevation", .f32 ((0.0 : Float).toFloat32 + Float32.ofBits 0))]], []⟩
    have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardHooks (k + 110) CardKt_Card_prog 0 CardKt_Card_prog
          (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
            (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp ⟨os, []⟩) =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 163 (CardKt_Card_prog.drop 163)
          ⟨163, [.i32 6, .ext .composer, .ext .cardDefaults], l1, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h2g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardHooks (k + 12) CardKt_Card_prog 164 (CardKt_Card_prog.drop 164)
          ⟨164, [.ext (.shape 7)], l1, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 176 (CardKt_Card_prog.drop 176)
          ⟨176, [.i32 6, .ext .composer, .ext .cardDefaults], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h3g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardHooks (k + 19) CardKt_Card_prog 177 (CardKt_Card_prog.drop 177)
          ⟨177, [.heapRef 1], l2, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 196 (CardKt_Card_prog.drop 196)
          ⟨196, [.i32 63, .i32 1572864, .ext .composer, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
                 .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0),
                 .ext .cardDefaults], l3, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h4g (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiCardHooks (k + 20) CardKt_Card_prog 197 (CardKt_Card_prog.drop 197)
          ⟨197, [.heapRef 2], l3, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 248 (CardKt_Card_prog.drop 248)
          ⟨248, [.i32 1, .heapRef 1, .ext (.shape 7), .ext (.modifier none false false false false)],
           l4, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h5g (os : Array (HeapObj M3uiExt)) (c1 : UInt64) (k : Nat) :
        runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 249 (CardKt_Card_prog.drop 249)
          ⟨249, [.i64 c1, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 251 (CardKt_Card_prog.drop 251)
          ⟨251, [.i32 1, .heapRef 1, .i64 c1, .ext (.shape 7), .ext (.modifier none false false false false)],
           l4, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h6g (os : Array (HeapObj M3uiExt)) (c1 c2 : UInt64) (k : Nat) :
        runJvmResFast m3uiCardHooks (k + 42) CardKt_Card_prog 252 (CardKt_Card_prog.drop 252)
          ⟨252, [.i64 c2, .i64 c1, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 294 (CardKt_Card_prog.drop 294)
          ⟨294, [.i32 16, .i32 14155782, .ext .composer, .ext (.cardLambda "cardCt"), .null,
                 .f32 (i32ToFloat32 0), .f32 (Float32.ofBits 0), .i64 c2, .i64 c1,
                 .ext (.shape 7), .ext (.modifier none false false false false)],
           l4, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h1 := h1g (m3uiSchemeHeap s).objects
    have h2 := h2g (m3uiSchemeHeap s).objects
    have h3 := h3g jhCC.objects
    have h4 := h4g jhEl.objects
    have h5 := h5g jhEl.objects defCC.containerColor
    have h6 := h6g jhEl.objects defCC.containerColor defCC.contentColor
    rcases m3sc_execSurface0_def16_eq s none 7 defCC.containerColor defCC.contentColor (Float32.ofBits 0) (i32ToFloat32 0) none "cardCt" 14155782
      localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver jhEl.objects rfl
      (some defCC.containerColor) (some defCC.contentColor) (some (Float32.ofBits 0)) with
      ⟨endStS, hSurf, hPCC, _, hBG, hCI, hSC, hSCC, hTrS, hErsS⟩
    have hT1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_prog 296 (CardKt_Card_prog.drop 296)
        ⟨296, [.i32 0], l4, endStS.jvmHeap, endStS.heap⟩ =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 302 (CardKt_Card_prog.drop 302)
          ⟨302, [.ext .composer], l4, endStS.jvmHeap, endStS.heap⟩ := by jvm_rfl
    have hT2 : (runJvmResFast m3uiCardHooks 205 CardKt_Card_prog 303 (CardKt_Card_prog.drop 303)
        ⟨303, [.null], l4, endStS.jvmHeap, endStS.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, endStS.heap, endStS.jvmHeap) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
    refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiCardHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI]⟩
    change runJvmResFast m3uiCardHooks 420 CardKt_Card_prog 0 CardKt_Card_prog st0 = _
    rw [show (420 : Nat) = 310 + 110 from rfl, h1 310]
    rw [show CardKt_Card_prog.drop 163 = .invokevirtual "androidx/compose/material3/CardDefaults" "getShape" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/graphics/Shape;" :: CardKt_Card_prog.drop 164 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨164, [.ext (.shape 7)], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match m3uiExecGetShape 6 hp ⟨(m3uiSchemeHeap s).objects, []⟩ with
        | some res => Sum.inl (some (⟨164, [res], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none) = _
      rw [m3cd_execGetShape_eq 6 hp (m3uiSchemeHeap s).objects rfl]) rfl]
    rw [show (309 : Nat) = 297 + 12 from rfl, h2 297]
    rw [show CardKt_Card_prog.drop 176 = .invokevirtual "androidx/compose/material3/CardDefaults" "cardColors" m3cdColorsDesc :: CardKt_Card_prog.drop 177 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨177, [.heapRef 1], l2, ⟨jhCC.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      have hst := m3cd_step_cardColors m3cdColorsDesc rfl
        ⟨176, [.i32 6, .ext .composer, .ext .cardDefaults], l2, m3uiSchemeHeap s, hp⟩ 6 [] (.heapRef 1) endStCC rfl hCCRun
      rw [hCCJh] at hst; exact hst) rfl]
    rw [show (296 : Nat) = 277 + 19 from rfl, h3 277]
    rw [show CardKt_Card_prog.drop 196 = .invokevirtual "androidx/compose/material3/CardDefaults" "cardElevation-aqJV_2Y" "(FFFFFFLandroidx/compose/runtime/Composer;II)Landroidx/compose/material3/CardElevation;" :: CardKt_Card_prog.drop 197 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨197, [.heapRef 2], l3, ⟨jhEl.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match m3uiExecCardElevation (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) (Float32.ofBits 0) 1572864 63 hp jhCC with
        | some (res, endSt) => Sum.inl (some (⟨197, [res], l3, endSt.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
        | none => Sum.inr none) = _
      rw [hElRun]; dsimp only; rw [hElJh]) rfl]
    rw [show (276 : Nat) = 256 + 20 from rfl, h4 256]
    rw [show CardKt_Card_prog.drop 248 = .invokevirtual "androidx/compose/material3/CardColors" "containerColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" :: CardKt_Card_prog.drop 249 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨249, [.i64 defCC.containerColor, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨jhEl.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match runJvmFast m3uiPrim0Hooks 15 CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
          CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef 1), (1, .i32 1)] (.i32 0) hp jhEl) with
        | some (.i64 c) => Sum.inl (some (⟨249, [.i64 c, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨jhEl.objects, []⟩, hp⟩ : JvmState M3uiExt M3uiHeap))
        | _ => Sum.inr none) = _
      rw [m3sc_cardColors_containerColor_true defCC 1 jhEl hp rfl]) rfl]
    rw [show (255 : Nat) = 253 + 2 from rfl, h5 253]
    rw [show CardKt_Card_prog.drop 251 = .invokevirtual "androidx/compose/material3/CardColors" "contentColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" :: CardKt_Card_prog.drop 252 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨252, [.i64 defCC.contentColor, .i64 defCC.containerColor, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨jhEl.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeVirtualGeneric
      change (match runJvmFast m3uiPrim0Hooks 15 CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
          CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
          (initJvmState [(0, .heapRef 1), (1, .i32 1)] (.i32 0) hp jhEl) with
        | some (.i64 c) => Sum.inl (some (⟨252, [.i64 c, .i64 defCC.containerColor, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨jhEl.objects, []⟩, hp⟩ : JvmState M3uiExt M3uiHeap))
        | _ => Sum.inr none) = _
      rw [m3sc_cardColors_contentColor_true defCC 1 jhEl hp rfl]) rfl]
    rw [show (252 : Nat) = 210 + 42 from rfl, h6 210]
    rw [show CardKt_Card_prog.drop 294 =
      .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-T9BRK9s" m3cdSurf0Desc ::
      .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
      CardKt_Card_prog.drop 296 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨295, [], l4, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h)
      (m3cd_step_surface0_card m3cdSurf0Desc rfl
        ⟨294, [.i32 16, .i32 14155782, .ext .composer, .ext (.cardLambda "cardCt"), .null, .f32 (i32ToFloat32 0), .f32 (Float32.ofBits 0), .i64 defCC.contentColor, .i64 defCC.containerColor, .ext (.shape 7), .ext (.modifier none false false false false)], l4, ⟨jhEl.objects, []⟩, hp⟩
        (.ext (.modifier none false false false false)) (.ext (.shape 7)) .null (.ext (.cardLambda "cardCt"))
        defCC.containerColor defCC.contentColor (Float32.ofBits 0) (i32ToFloat32 0) 14155782 16 [] endStS rfl hSurf) rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨296, [.i32 0], l4, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
      have ht := m3ui_step_isTrace (hooks := m3uiCardHooks) (fun _ => rfl) 295 [] l4 endStS.jvmHeap endStS.heap
      rw [hTrS] at ht; exact ht) rfl]
    rw [show (208 : Nat) = 206 + 2 from rfl, hT1 206]
    rw [show CardKt_Card_prog.drop 302 =
      .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
      CardKt_Card_prog.drop 303 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨303, [.null], l4, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
      have he := m3ui_step_endRestartGroup (hooks := m3uiCardHooks) (fun _ _ _ => rfl) 302 [] l4 endStS.jvmHeap endStS.heap
      rw [hErsS] at he; exact he) rfl]
    exact hT
  · have hsg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiCardHooks 140 CardKt_Card_prog 0 CardKt_Card_prog
        (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (.i32 0) (m3scSkipHeap false) ⟨os, []⟩)).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3scSkipHeap false with lastSkipped := true }, ⟨os, []⟩) := by jvm_rfl
    have hs := hsg (m3uiSchemeHeap s).objects
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiCardHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

theorem m3sc_execCard1_explicit_0 (s : M3csColorScheme48) (cc : M3uiCardColors) (en : Bool)
    (shId : Nat) (border : Option (Float32 × UInt64)) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (ccAddr : Nat) (elevVal : JvmVal M3uiExt) (objs : Array (HeapObj M3uiExt))
    (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (hcc : (⟨objs, []⟩ : JvmHeap M3uiExt).get? ccAddr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc))) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    let contCol := if en then cc.containerColor else cc.disabledContainerColor
    let contentCol := if en then cc.contentColor else cc.disabledContentColor
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s contCol absElev
    ∃ endSt,
      m3uiExecCard1 (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false))
        (if en then 1 else 0) (.ext (.shape shId)) (.heapRef ccAddr) elevVal borderVal
        (.ext .interactionSource) (.ext (.fn3 cTag)) 0 0 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some contCol ∧
      endSt.heap.lastSurfaceContentColor = some contentCol ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hp borderVal contCol contentCol absElev effBg
  unfold m3uiExecCard1
  let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)),
    (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef ccAddr), (5, elevVal),
    (6, borderVal), (7, .ext .interactionSource), (8, .ext (.fn3 cTag)),
    (9, .ext .composer), (10, .i32 0), (11, .i32 0)] (.i32 0) hp jh
  let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 9 (.ext .composer)) 12 (.i32 0)) 12 (.i32 2)) 12 (.i32 18)) 12 (.i32 146)) 12 (.i32 1170)) 12 (.i32 9362)) 12 (.i32 74898)) 12 (.i32 599186)) 12 (.i32 4793490)) 12 (.i32 38347922)) 14 (.ext .interactionSource)) 13 (.ext .interactionSource))
  have h1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 215) CardKt_Card_1_prog 0 CardKt_Card_1_prog st0 =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 380 (CardKt_Card_1_prog.drop 380)
        ⟨380, [.i32 (if en then 1 else 0), .heapRef ccAddr, .ext (.shape shId), .i32 (if en then 1 else 0),
               .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_1_prog 381 (CardKt_Card_1_prog.drop 381)
      ⟨381, [.i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
             .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 383 (CardKt_Card_1_prog.drop 383)
        ⟨383, [.i32 (if en then 1 else 0), .heapRef ccAddr, .i64 contCol, .ext (.shape shId),
               .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiCardHooks (k + 55) CardKt_Card_1_prog 384 (CardKt_Card_1_prog.drop 384)
      ⟨384, [.i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
             .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 439 (CardKt_Card_1_prog.drop 439)
        ⟨439, [.i32 64, .i32 6, .i32 33555602, .ext .composer, .ext (.cardLambda cTag),
               .ext .interactionSource, borderVal, .f32 cardShadow, .f32 (Float32.ofBits 0),
               .i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
               .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  rcases m3sc_execSurface1_def64_eq s none en shId contCol contentCol (Float32.ofBits 0) cardShadow border cTag 33555602 6
    localFg localElev tonalEn density cardShadow logFn copyAlpha compOver objs hread
    (some contCol) (some contentCol) (some (Float32.ofBits 0)) with
    ⟨endStS, hSurf, hPCC, _, hBG, hCI, hSC, hSCC, hTrS, hErsS⟩
  have hT1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_1_prog 441 (CardKt_Card_1_prog.drop 441)
      ⟨441, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 447 (CardKt_Card_1_prog.drop 447)
        ⟨447, [.ext .composer], l1, endStS.jvmHeap, endStS.heap⟩ := by jvm_rfl
  have hT2 : (runJvmResFast m3uiCardHooks 281 CardKt_Card_1_prog 448 (CardKt_Card_1_prog.drop 448)
      ⟨448, [.null], l1, endStS.jvmHeap, endStS.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, endStS.heap, endStS.jvmHeap) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI], by rw [hHp, hTrS], by rw [hHp, hErsS]⟩
  change runJvmResFast m3uiCardHooks 560 CardKt_Card_1_prog 0 CardKt_Card_1_prog st0 = _
  rw [show (560 : Nat) = 345 + 215 from rfl, h1 345]
  rw [show CardKt_Card_1_prog.drop 380 =
    .invokevirtual "androidx/compose/material3/CardColors" "containerColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_1_prog.drop 381 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨381, [.i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 (if en then 1 else 0))] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨381, [.i64 c, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_containerColor_fast cc en ccAddr jh hp hcc]) rfl]
  rw [show (344 : Nat) = 342 + 2 from rfl, h2 342]
  rw [show CardKt_Card_1_prog.drop 383 =
    .invokevirtual "androidx/compose/material3/CardColors" "contentColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_1_prog.drop 384 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨384, [.i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 (if en then 1 else 0))] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨384, [.i64 c, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_contentColor_fast cc en ccAddr jh hp hcc]) rfl]
  rw [show (341 : Nat) = 286 + 55 from rfl, h3 286]
  rw [show CardKt_Card_1_prog.drop 439 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-o_FOJdg" "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)V" ::
    .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardKt_Card_1_prog.drop 441 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨440, [], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    exact m3cd_step_surface1_card _ rfl _ (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false)) (.ext (.shape shId)) borderVal (.ext .interactionSource) (.ext (.cardLambda cTag)) (if en then 1 else 0) contCol contentCol (Float32.ofBits 0) cardShadow 33555602 6 64 [] endStS rfl (by rcases border with ⟨w, bc⟩ | _ <;> (dsimp only [borderVal, jh, hp]; exact hSurf))) rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨441, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiCardHooks) (fun _ => rfl) 440 [] l1 endStS.jvmHeap endStS.heap
    rw [hTrS] at ht; exact ht) rfl]
  rw [show (284 : Nat) = 282 + 2 from rfl, hT1 282]
  rw [show CardKt_Card_1_prog.drop 447 =
    .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
    CardKt_Card_1_prog.drop 448 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨448, [.null], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have he := m3ui_step_endRestartGroup (hooks := m3uiCardHooks) (fun _ _ _ => rfl) 447 [] l1 endStS.jvmHeap endStS.heap
    rw [hErsS] at he; exact he) rfl]
  exact hT

theorem m3sc_execCard1_explicit_39396498 (s : M3csColorScheme48) (cc : M3uiCardColors) (en : Bool)
    (shId : Nat) (border : Option (Float32 × UInt64)) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (ccAddr : Nat) (elevVal : JvmVal M3uiExt) (objs : Array (HeapObj M3uiExt))
    (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (hcc : (⟨objs, []⟩ : JvmHeap M3uiExt).get? ccAddr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc))) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    let contCol := if en then cc.containerColor else cc.disabledContainerColor
    let contentCol := if en then cc.contentColor else cc.disabledContentColor
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s contCol absElev
    ∃ endSt,
      m3uiExecCard1 (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false))
        (if en then 1 else 0) (.ext (.shape shId)) (.heapRef ccAddr) elevVal borderVal
        (.ext .interactionSource) (.ext (.fn3 cTag)) 39396498 0 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some contCol ∧
      endSt.heap.lastSurfaceContentColor = some contentCol ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hp borderVal contCol contentCol absElev effBg
  unfold m3uiExecCard1
  let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)),
    (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef ccAddr), (5, elevVal),
    (6, borderVal), (7, .ext .interactionSource), (8, .ext (.fn3 cTag)),
    (9, .ext .composer), (10, .i32 39396498), (11, .i32 0)] (.i32 0) hp jh
  let l1 := (setLocal (setLocal (setLocal (setLocal st0.locals 9 (.ext .composer)) 12 (.i32 39396498)) 14 (.ext .interactionSource)) 13 (.ext .interactionSource))
  have h1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 131) CardKt_Card_1_prog 0 CardKt_Card_1_prog st0 =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 380 (CardKt_Card_1_prog.drop 380)
        ⟨380, [.i32 (if en then 1 else 0), .heapRef ccAddr, .ext (.shape shId), .i32 (if en then 1 else 0),
               .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_1_prog 381 (CardKt_Card_1_prog.drop 381)
      ⟨381, [.i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
             .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 383 (CardKt_Card_1_prog.drop 383)
        ⟨383, [.i32 (if en then 1 else 0), .heapRef ccAddr, .i64 contCol, .ext (.shape shId),
               .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiCardHooks (k + 55) CardKt_Card_1_prog 384 (CardKt_Card_1_prog.drop 384)
      ⟨384, [.i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
             .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 439 (CardKt_Card_1_prog.drop 439)
        ⟨439, [.i32 64, .i32 6, .i32 100664466, .ext .composer, .ext (.cardLambda cTag),
               .ext .interactionSource, borderVal, .f32 cardShadow, .f32 (Float32.ofBits 0),
               .i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
               .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  rcases m3sc_execSurface1_def64_eq s none en shId contCol contentCol (Float32.ofBits 0) cardShadow border cTag 100664466 6
    localFg localElev tonalEn density cardShadow logFn copyAlpha compOver objs hread
    (some contCol) (some contentCol) (some (Float32.ofBits 0)) with
    ⟨endStS, hSurf, hPCC, _, hBG, hCI, hSC, hSCC, hTrS, hErsS⟩
  have hT1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_1_prog 441 (CardKt_Card_1_prog.drop 441)
      ⟨441, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 447 (CardKt_Card_1_prog.drop 447)
        ⟨447, [.ext .composer], l1, endStS.jvmHeap, endStS.heap⟩ := by jvm_rfl
  have hT2 : (runJvmResFast m3uiCardHooks 365 CardKt_Card_1_prog 448 (CardKt_Card_1_prog.drop 448)
      ⟨448, [.null], l1, endStS.jvmHeap, endStS.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, endStS.heap, endStS.jvmHeap) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI], by rw [hHp, hTrS], by rw [hHp, hErsS]⟩
  change runJvmResFast m3uiCardHooks 560 CardKt_Card_1_prog 0 CardKt_Card_1_prog st0 = _
  rw [show (560 : Nat) = 429 + 131 from rfl, h1 429]
  rw [show CardKt_Card_1_prog.drop 380 =
    .invokevirtual "androidx/compose/material3/CardColors" "containerColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_1_prog.drop 381 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨381, [.i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 (if en then 1 else 0))] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨381, [.i64 c, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_containerColor_fast cc en ccAddr jh hp hcc]) rfl]
  rw [show (428 : Nat) = 426 + 2 from rfl, h2 426]
  rw [show CardKt_Card_1_prog.drop 383 =
    .invokevirtual "androidx/compose/material3/CardColors" "contentColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_1_prog.drop 384 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨384, [.i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 (if en then 1 else 0))] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨384, [.i64 c, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_contentColor_fast cc en ccAddr jh hp hcc]) rfl]
  rw [show (425 : Nat) = 370 + 55 from rfl, h3 370]
  rw [show CardKt_Card_1_prog.drop 439 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-o_FOJdg" "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)V" ::
    .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardKt_Card_1_prog.drop 441 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨440, [], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    exact m3cd_step_surface1_card _ rfl _ (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false)) (.ext (.shape shId)) borderVal (.ext .interactionSource) (.ext (.cardLambda cTag)) (if en then 1 else 0) contCol contentCol (Float32.ofBits 0) cardShadow 100664466 6 64 [] endStS rfl (by rcases border with ⟨w, bc⟩ | _ <;> (dsimp only [borderVal, jh, hp]; exact hSurf))) rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨441, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiCardHooks) (fun _ => rfl) 440 [] l1 endStS.jvmHeap endStS.heap
    rw [hTrS] at ht; exact ht) rfl]
  rw [show (368 : Nat) = 366 + 2 from rfl, hT1 366]
  rw [show CardKt_Card_1_prog.drop 447 =
    .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
    CardKt_Card_1_prog.drop 448 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨448, [.null], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have he := m3ui_step_endRestartGroup (hooks := m3uiCardHooks) (fun _ _ _ => rfl) 447 [] l1 endStS.jvmHeap endStS.heap
    rw [hErsS] at he; exact he) rfl]
  exact hT

theorem m3sc_execCard1_explicit_38347922 (s : M3csColorScheme48) (cc : M3uiCardColors) (en : Bool)
    (shId : Nat) (border : Option (Float32 × UInt64)) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (ccAddr : Nat) (elevVal : JvmVal M3uiExt) (objs : Array (HeapObj M3uiExt))
    (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (hcc : (⟨objs, []⟩ : JvmHeap M3uiExt).get? ccAddr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields cc))) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    let contCol := if en then cc.containerColor else cc.disabledContainerColor
    let contentCol := if en then cc.contentColor else cc.disabledContentColor
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s contCol absElev
    ∃ endSt,
      m3uiExecCard1 (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false))
        (if en then 1 else 0) (.ext (.shape shId)) (.heapRef ccAddr) elevVal borderVal
        (.ext .interactionSource) (.ext (.fn3 cTag)) 38347922 0 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some contCol ∧
      endSt.heap.lastSurfaceContentColor = some contentCol ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hp borderVal contCol contentCol absElev effBg
  unfold m3uiExecCard1
  let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)),
    (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef ccAddr), (5, elevVal),
    (6, borderVal), (7, .ext .interactionSource), (8, .ext (.fn3 cTag)),
    (9, .ext .composer), (10, .i32 38347922), (11, .i32 0)] (.i32 0) hp jh
  let l1 := (setLocal (setLocal (setLocal (setLocal st0.locals 9 (.ext .composer)) 12 (.i32 38347922)) 14 (.ext .interactionSource)) 13 (.ext .interactionSource))
  have h1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 131) CardKt_Card_1_prog 0 CardKt_Card_1_prog st0 =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 380 (CardKt_Card_1_prog.drop 380)
        ⟨380, [.i32 (if en then 1 else 0), .heapRef ccAddr, .ext (.shape shId), .i32 (if en then 1 else 0),
               .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_1_prog 381 (CardKt_Card_1_prog.drop 381)
      ⟨381, [.i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
             .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 383 (CardKt_Card_1_prog.drop 383)
        ⟨383, [.i32 (if en then 1 else 0), .heapRef ccAddr, .i64 contCol, .ext (.shape shId),
               .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiCardHooks (k + 55) CardKt_Card_1_prog 384 (CardKt_Card_1_prog.drop 384)
      ⟨384, [.i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
             .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 439 (CardKt_Card_1_prog.drop 439)
        ⟨439, [.i32 64, .i32 6, .i32 33555602, .ext .composer, .ext (.cardLambda cTag),
               .ext .interactionSource, borderVal, .f32 cardShadow, .f32 (Float32.ofBits 0),
               .i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0),
               .ext (.modifier none false false false false), .ext (.fn0 "onClick")],
         l1, jh, hp⟩ := by cases en <;> jvm_rfl
  rcases m3sc_execSurface1_def64_eq s none en shId contCol contentCol (Float32.ofBits 0) cardShadow border cTag 33555602 6
    localFg localElev tonalEn density cardShadow logFn copyAlpha compOver objs hread
    (some contCol) (some contentCol) (some (Float32.ofBits 0)) with
    ⟨endStS, hSurf, hPCC, _, hBG, hCI, hSC, hSCC, hTrS, hErsS⟩
  have hT1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 2) CardKt_Card_1_prog 441 (CardKt_Card_1_prog.drop 441)
      ⟨441, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩ =
      runJvmResFast m3uiCardHooks k CardKt_Card_1_prog 447 (CardKt_Card_1_prog.drop 447)
        ⟨447, [.ext .composer], l1, endStS.jvmHeap, endStS.heap⟩ := by jvm_rfl
  have hT2 : (runJvmResFast m3uiCardHooks 365 CardKt_Card_1_prog 448 (CardKt_Card_1_prog.drop 448)
      ⟨448, [.null], l1, endStS.jvmHeap, endStS.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, endStS.heap, endStS.jvmHeap) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hT2 with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp, hSC], by rw [hHp, hSCC], by rw [hHp, hPCC], by rw [hHp, hBG], by rw [hHp, hCI], by rw [hHp, hTrS], by rw [hHp, hErsS]⟩
  change runJvmResFast m3uiCardHooks 560 CardKt_Card_1_prog 0 CardKt_Card_1_prog st0 = _
  rw [show (560 : Nat) = 429 + 131 from rfl, h1 429]
  rw [show CardKt_Card_1_prog.drop 380 =
    .invokevirtual "androidx/compose/material3/CardColors" "containerColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_1_prog.drop 381 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨381, [.i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 (if en then 1 else 0))] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨381, [.i64 c, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_containerColor_fast cc en ccAddr jh hp hcc]) rfl]
  rw [show (428 : Nat) = 426 + 2 from rfl, h2 426]
  rw [show CardKt_Card_1_prog.drop 383 =
    .invokevirtual "androidx/compose/material3/CardColors" "contentColor-vNxB06k$org_jetbrains_compose_material3_material3" "(Z)J" ::
    CardKt_Card_1_prog.drop 384 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨384, [.i64 contentCol, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeVirtualGeneric
    change (match runJvmFast m3uiPrim0Hooks 15 CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef ccAddr), (1, .i32 (if en then 1 else 0))] (.i32 0) hp jh) with
      | some (.i64 c) => Sum.inl (some (⟨384, [.i64 c, .i64 contCol, .ext (.shape shId), .i32 (if en then 1 else 0), .ext (.modifier none false false false false), .ext (.fn0 "onClick")], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_cardColors_contentColor_fast cc en ccAddr jh hp hcc]) rfl]
  rw [show (425 : Nat) = 370 + 55 from rfl, h3 370]
  rw [show CardKt_Card_1_prog.drop 439 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "Surface-o_FOJdg" "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;ZLandroidx/compose/ui/graphics/Shape;JJFFLandroidx/compose/foundation/BorderStroke;Landroidx/compose/foundation/interaction/MutableInteractionSource;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)V" ::
    .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    CardKt_Card_1_prog.drop 441 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨440, [], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    exact m3cd_step_surface1_card _ rfl _ (.ext (.fn0 "onClick")) (.ext (.modifier none false false false false)) (.ext (.shape shId)) borderVal (.ext .interactionSource) (.ext (.cardLambda cTag)) (if en then 1 else 0) contCol contentCol (Float32.ofBits 0) cardShadow 33555602 6 64 [] endStS rfl (by rcases border with ⟨w, bc⟩ | _ <;> (dsimp only [borderVal, jh, hp]; exact hSurf))) rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨441, [.i32 0], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiCardHooks) (fun _ => rfl) 440 [] l1 endStS.jvmHeap endStS.heap
    rw [hTrS] at ht; exact ht) rfl]
  rw [show (368 : Nat) = 366 + 2 from rfl, hT1 366]
  rw [show CardKt_Card_1_prog.drop 447 =
    .invokeinterface "androidx/compose/runtime/Composer" "endRestartGroup" "()Landroidx/compose/runtime/ScopeUpdateScope;" ::
    CardKt_Card_1_prog.drop 448 from rfl]
  rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨448, [.null], l1, endStS.jvmHeap, endStS.heap⟩) rfl (by intro h; cases h) (by
    have he := m3ui_step_endRestartGroup (hooks := m3uiCardHooks) (fun _ _ _ => rfl) 447 [] l1 endStS.jvmHeap endStS.heap
    rw [hErsS] at he; exact he) rfl]
  exact hT

theorem m3sc_cardKt_Card_1_equiv (s : M3csColorScheme48) (cc : M3uiCardColors) (en : Bool)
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
      runJvmRes m3uiCardHooks 560 CardKt_Card_1_prog
        (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)),
          (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1),
          (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .ext .interactionSource),
          (8, .ext (.fn3 "cardCt")), (9, .ext .composer), (10, .i32 0), (11, .i32 0)] jh hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSurfaceColor = some contCol ∧
      endSt.heap.lastSurfaceContentColor = some contentCol ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiCardHooks 220 CardKt_Card_1_prog
        (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)),
          (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1),
          (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .ext .interactionSource),
          (8, .ext (.fn3 "cardCt")), (9, .ext .composer), (10, .i32 0), (11, .i32 0)] jh (m3scSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp jh contCol contentCol absElev effBg
  constructor
  · rcases m3sc_execCard1_explicit_0 s cc en shId none "cardCt" localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0)
      (fun _ => 0.0) (fun c _ => c) (fun fg _ => fg) 1 (.ext (.cardElevation (i32ToFloat32 0))) jh.objects rfl rfl with
      ⟨endSt, hE, hSC, hSCC, hPCC, hBG, hCI, _, _⟩
    unfold m3uiExecCard1 at hE
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiCardHooks _ _ _ _ _ _ rfl rfl hE, hSC, hSCC, hPCC, hBG, hCI⟩
  · have hs : (runJvmResFast m3uiCardHooks 220 CardKt_Card_1_prog 0 CardKt_Card_1_prog
        (initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)),
          (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .heapRef 1),
          (5, .ext (.cardElevation (i32ToFloat32 0))), (6, .null), (7, .ext .interactionSource),
          (8, .ext (.fn3 "cardCt")), (9, .ext .composer), (10, .i32 0), (11, .i32 0)] (.i32 0) (m3scSkipHeap false) jh)).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3scSkipHeap false with lastSkipped := true }, jh) := by cases en <;> jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiCardHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

private theorem m3cd_step_indyn_updCard0 (st : JvmState M3uiExt M3uiHeap)
    (a1 a2 a3 a4 a5 a6 a7 a8 : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt))
    (hstk : st.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: rest) :
    stepInstr m3uiCardHooks (.invokedynamic "LambdaMetafactory" m3uiIndynUpdCard0Arg m3uiIndynUpdCard0Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Card$lambda$1") :: rest }) := by
  cases st with | mk pc stk locs jh hp => dsimp only at hstk; subst hstk; jvm_rfl

/-- Real lifted `CardKt.Card` with `hasEndRestartScope = true`: exercises the non-null
    `endRestartGroup()` branch, creates `Card$lambda$1` via `invokedynamic`, and registers it
    with `ScopeUpdateScope.updateScope(...)`! -/
theorem m3cd_cardKt_Card_updateScope_equiv (s : M3csColorScheme48) :
    let hp := m3scSkipHeap true
    ∃ endSt,
      runJvmRes m3uiCardHooks 160 CardKt_Card_prog
        (m3uiInitState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
          (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
          (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSkipped = true ∧
      endSt.heap.lastUpdateScopeCalled = true := by
  intro hp
  have hgen (objs : Array (HeapObj M3uiExt)) :
      ∃ endSt,
        runJvmResFast m3uiCardHooks 160 CardKt_Card_prog 0 CardKt_Card_prog
          (initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
            (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)]
            (.i32 0) hp ⟨objs, []⟩) = some (.unit, endSt) ∧
        endSt.heap.lastSkipped = true ∧
        endSt.heap.lastUpdateScopeCalled = true := by
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let st0 := initJvmState [(0, .null), (1, .null), (2, .null), (3, .null), (4, .null),
      (5, .ext (.fn3 "cardCt")), (6, .ext .composer), (7, .i32 0), (8, .i32 31)] (.i32 0) hp jh
    let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      6 (.ext .composer)) 9 (.i32 0)) 9 (.i32 6)) 9 (.i32 22)) 9 (.i32 150)) 9 (.i32 1174)) 9 (.i32 25750)) 9 (.i32 91286)
    have h1 (k : Nat) : runJvmResFast m3uiCardHooks (k + 101) CardKt_Card_prog 0 CardKt_Card_prog st0 =
        runJvmResFast m3uiCardHooks k CardKt_Card_prog 313 (CardKt_Card_prog.drop 313)
          ⟨313, [.i32 31, .i32 0, .ext (.fn3 "cardCt"), .null, .null, .null, .null, .null, .ext .scopeUpdateScope],
           l1, jh, { hp with lastSkipped := true }⟩ := by jvm_rfl
    have h2 : (runJvmResFast m3uiCardHooks 58 CardKt_Card_prog 314 (CardKt_Card_prog.drop 314)
        ⟨314, [.ext (.fn2 "Card$lambda$1"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastSkipped := true, lastUpdateScopeCalled := true }, jh) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists h2 with ⟨es, hT, hHp, _⟩
    refine ⟨es, ?_, by rw [hHp], by rw [hHp]⟩
    rw [show (160 : Nat) = 59 + 101 from rfl, h1 59]
    rw [show CardKt_Card_prog.drop 313 =
      .invokedynamic "LambdaMetafactory" m3uiIndynUpdCard0Arg m3uiIndynUpdCard0Desc ::
      CardKt_Card_prog.drop 314 from rfl]
    rw [show (59 : Nat) = 58 + 1 from rfl]
    rw [m3ui_runJvmResFast_step m3uiCardHooks (st' := ⟨314, [.ext (.fn2 "Card$lambda$1"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩)
      rfl (by intro h; cases h)
      (m3cd_step_indyn_updCard0 ⟨313, [.i32 31, .i32 0, .ext (.fn3 "cardCt"), .null, .null, .null, .null, .null, .ext .scopeUpdateScope],
        l1, jh, { hp with lastSkipped := true }⟩
        (.i32 31) (.i32 0) (.ext (.fn3 "cardCt")) .null .null .null .null .null [.ext .scopeUpdateScope] rfl) rfl]
    exact hT
  rcases hgen (m3uiSchemeHeap s).objects with ⟨es, hR, hSk, hUpd⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiCardHooks _ _ _ _ _ _ rfl rfl hR, hSk, hUpd⟩

end ExternalDeps.KotlinJvmVerification
