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

import proofs.KotlinJvmEquiv.Material3UiComponentsEquiv

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3
open Jvm

set_option maxRecDepth 2048

/-!
# Material 3 1.13.0 `TextKt` (29 methods) & Master Soundness Theorem 3 (`m3_text_color_resolution_wiring`)

Proves JVM bytecode equivalence for 100% of all 29 lifted methods of `androidx/compose/material3/TextKt`
and establishes **Master Soundness Theorem 3 (`m3_text_color_resolution_wiring`)** directly over the real
lifted `Text-Nvy7gAk` (`String`) and `Text-Z58ophY` (`AnnotatedString`) `takeOrElse` bytecode!
-/

/-! ### 1. Exact `Text` Color Resolution Specification & Helpers -/

def m3txExecHeap (localFg : UInt64) : M3uiHeap :=
  { traceEnabled := false
    shouldExecute := true
    defaultsInvalid := false
    inserting := false
    hasEndRestartScope := false
    tonalElevationEnabled := true
    themeSchemeAddr := 0
    localContentColor := localFg
    localAbsTonalElevation := i32ToFloat32 0
    densityScale := i32ToFloat32 1
    rememberedVal := .ext .composerEmpty
    cardShadowElev := i32ToFloat32 0
    logFn := fun _ => 0.0
    colorCopyAlphaFn := fun c _ => c
    compositeOverFn := fun fg _ => fg }

def m3txSkipHeap (hasEndScope : Bool := false) : M3uiHeap :=
  { traceEnabled := false
    shouldExecute := false
    defaultsInvalid := false
    inserting := false
    hasEndRestartScope := hasEndScope
    themeSchemeAddr := 0
    rememberedVal := .ext .composerEmpty }

private theorem m3tx_runJvmResFast_tail_exists {r : Option (JvmVal M3uiExt × JvmState M3uiExt M3uiHeap)}
    {v : JvmVal M3uiExt} {hp' : M3uiHeap} {jh' : JvmHeap M3uiExt}
    (h : r.map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) = some (v, hp', jh')) :
    ∃ es, r = some (v, es) ∧ es.heap = hp' ∧ es.jvmHeap = jh' := by
  cases r with
  | none => cases h
  | some p =>
    cases p with
    | mk rv es =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h1, h2⟩
      exact ⟨es, rfl, h1, h2⟩

def m3txResolveTextColor (color styleColor localContentColor : UInt64) : UInt64 :=
  if color != m3csColorUnspecified then color
  else if styleColor != m3csColorUnspecified then styleColor
  else localContentColor

private theorem m3tx_lcmp_cases (a : UInt64) :
    (a.toBitVec.slt 16#64 = true ∧ a ≠ 16) ∨
    (a = 16) ∨
    (a.toBitVec.slt 16#64 = false ∧ a ≠ 16) := by
  by_cases h : a = 16
  · exact Or.inr (Or.inl h)
  · by_cases hlt : a.toBitVec.slt 16#64 = true
    · exact Or.inl ⟨hlt, h⟩
    · exact Or.inr (Or.inr ⟨Bool.eq_false_iff.mpr hlt, h⟩)

private theorem m3tx_step_lcmp (hooks : JvmHooks M3uiExt M3uiHeap) (pc : Nat) (a : UInt64)
    (stkRest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt)
    (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr hooks .lcmp ⟨pc, .i64 16 :: .i64 a :: stkRest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1,
        .i32 (if a = 16 then 0 else if a.toBitVec.slt 16#64 = true then 4294967295 else 1) :: stkRest,
        locs, jh, hp⟩) := by
  unfold stepInstr
  simp only [JvmVal.asI64?, beq_iff_eq]
  rfl

private def m3txTextStyleMergeDesc : String :=
  "(Landroidx/compose/ui/text/TextStyle;JJLandroidx/compose/ui/text/font/FontWeight;Landroidx/compose/ui/text/font/FontStyle;Landroidx/compose/ui/text/font/FontSynthesis;Landroidx/compose/ui/text/font/FontFamily;Ljava/lang/String;JLandroidx/compose/ui/text/style/BaselineShift;Landroidx/compose/ui/text/style/TextGeometricTransform;Landroidx/compose/ui/text/intl/LocaleList;JLandroidx/compose/ui/text/style/TextDecoration;Landroidx/compose/ui/graphics/Shadow;Landroidx/compose/ui/graphics/drawscope/DrawStyle;IIJLandroidx/compose/ui/text/style/TextIndent;Landroidx/compose/ui/text/style/LineHeightStyle;IILandroidx/compose/ui/text/PlatformTextStyle;Landroidx/compose/ui/text/style/TextMotion;ILjava/lang/Object;)Landroidx/compose/ui/text/TextStyle;"

set_option maxRecDepth 8192 in
private theorem m3tx_step_textStyle_merge_base (d : String) (hd : d = m3txTextStyleMergeDesc)
    (pc : Nat) (col baseCol : UInt64) (tag : Nat) (fsz : UInt64)
    (a1 : JvmVal M3uiExt) (mask : UInt32) (a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : JvmVal M3uiExt)
    (rest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr m3uiBaseHooks (.invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" d)
      ⟨pc, a1::(.i32 mask)::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21::a22::a23::a24 :: .i64 fsz :: .i64 col :: .ext (.textStyle baseCol tag) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.textStyle (let effCol := if (mask &&& 1) != 0 then m3csColorUnspecified else col; if effCol == m3csColorUnspecified then baseCol else effCol) tag) :: rest, locs, jh, hp⟩) := by
  conv => lhs; whnf
  unfold m3uiBaseInvokeStatic.match_91
  dsimp only [m3txTextStyleMergeDesc] at hd
  simp only [hd, ↓reduceDIte]
  subst hd
  rfl

set_option maxRecDepth 8192 in
private theorem m3tx_step_textStyle_merge_top (d : String) (hd : d = m3txTextStyleMergeDesc)
    (pc : Nat) (col baseCol : UInt64) (tag : Nat) (fsz : UInt64)
    (a1 : JvmVal M3uiExt) (mask : UInt32) (a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : JvmVal M3uiExt)
    (rest : List (JvmVal M3uiExt)) (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap) :
    stepInstr m3uiTopHooks (.invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" d)
      ⟨pc, a1::(.i32 mask)::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21::a22::a23::a24 :: .i64 fsz :: .i64 col :: .ext (.textStyle baseCol tag) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.textStyle (let effCol := if (mask &&& 1) != 0 then m3csColorUnspecified else col; if effCol == m3csColorUnspecified then baseCol else effCol) tag) :: rest, locs, jh, hp⟩) := by
  conv => lhs; whnf
  unfold m3uiBaseInvokeStatic.match_91
  dsimp only [m3txTextStyleMergeDesc] at hd
  simp only [hd, ↓reduceDIte]
  subst hd
  rfl

private def m3txRemLinkDesc : String :=
  "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/ui/text/TextLinkStyles;"

set_option maxRecDepth 8192 in
private theorem m3tx_step_rememberTextLinkStyles_top (d : String) (hd : d = m3txRemLinkDesc)
    (st : JvmState M3uiExt M3uiHeap) (ch : UInt32) (res : JvmVal M3uiExt) (endSt : JvmState M3uiExt M3uiHeap)
    (rest : List (JvmVal M3uiExt)) (hstk : st.stack = .i32 ch :: .ext .composer :: rest)
    (hRem : m3uiExecRememberTextLinkStyles ch st.heap st.jvmHeap = some (res, endSt)) :
    stepInstr m3uiTopHooks (.invokestatic "androidx/compose/material3/TextKt" "rememberTextLinkStyles" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap }) := by
  cases st with | mk pc stk locs jh hp =>
    dsimp only at hstk hRem ⊢; subst hstk; subst hd
    unfold stepInstr stepInvokeStaticGeneric
    change (match m3uiExecRememberTextLinkStyles ch hp jh with
      | some (r, e) => Sum.inl (some (⟨pc + 1, r :: rest, locs, e.jvmHeap, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [hRem]

private def m3txCreateLinkDesc : String :=
  "(Landroidx/compose/ui/text/AnnotatedString;Landroidx/compose/ui/text/TextLinkStyles;)Landroidx/compose/ui/text/AnnotatedString;"

set_option maxRecDepth 8192 in
private theorem m3tx_step_createTextWithLinkStyles_top (d : String) (hd : d = m3txCreateLinkDesc)
    (st : JvmState M3uiExt M3uiHeap) (astr tls res : JvmVal M3uiExt)
    (rest : List (JvmVal M3uiExt)) (hstk : st.stack = tls :: astr :: rest)
    (hCre : m3uiExecCreateTextWithLinkStyles astr tls st.heap st.jvmHeap = some res) :
    stepInstr m3uiTopHooks (.invokestatic "androidx/compose/material3/TextKt" "createTextWithLinkStyles" d) st =
      Sum.inl (some { st with pc := st.pc + 1, stack := res :: rest }) := by
  cases st with | mk pc stk locs jh hp =>
    dsimp only at hstk hCre ⊢; subst hstk; subst hd
    unfold stepInstr stepInvokeStaticGeneric
    change (match m3uiExecCreateTextWithLinkStyles astr tls hp jh with
      | some r => Sum.inl (some (⟨pc + 1, r :: rest, locs, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [hCre]

/-! ### 2. `TextKt` Static Init, CompositionLocal, `ProvideTextStyle`, Link Styles & Lambdas (21 methods) -/

theorem m3tx_textKt_clinit_equiv :
    runJvm m3uiBaseHooks 15 TextKt_clinit_prog (m3uiInitState []) = some .unit := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3tx_textKt_getLocalTextStyle_equiv :
    runJvm m3uiBaseHooks 5 TextKt_getLocalTextStyle_prog (m3uiInitState []) =
      some (.ext (.compositionLocal "LocalTextStyle")) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3tx_textKt_LocalTextStyle_lambda_0_equiv :
    runJvm m3uiBaseHooks 5 TextKt_LocalTextStyle_lambda_0_prog (m3uiInitState []) =
      some (.ext (.textStyle m3csColorUnspecified 0)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3tx_textKt_ProvideTextStyle_equiv (curStyleCol newStyleCol : UInt64) :
    let hp := { m3txExecHeap 0 with localTextStyleColor := curStyleCol }
    let mergedCol := if newStyleCol == m3csColorUnspecified then curStyleCol else newStyleCol
    (∃ endSt,
      runJvmRes m3uiBaseHooks 150 TextKt_ProvideTextStyle_prog
        (m3uiInitState [(0, .ext (.textStyle newStyleCol 1)), (1, .ext (.fn2 "ct")),
          (2, .ext .composer), (3, .i32 0)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.providedTextStyleColor = some mergedCol ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiBaseHooks 80 TextKt_ProvideTextStyle_prog
        (m3uiInitState [(0, .ext (.textStyle newStyleCol 1)), (1, .ext (.fn2 "ct")),
          (2, .ext .composer), (3, .i32 0)] {} (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp mergedCol
  constructor
  · have h : (runJvmResFast m3uiBaseHooks 150 TextKt_ProvideTextStyle_prog 0 TextKt_ProvideTextStyle_prog
        (initJvmState [(0, .ext (.textStyle newStyleCol 1)), (1, .ext (.fn2 "ct")),
          (2, .ext .composer), (3, .i32 0)] (.i32 0) hp {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with localTextStyleColor := mergedCol, providedTextStyleColor := some mergedCol, lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp]⟩
  · have h : (runJvmResFast m3uiBaseHooks 80 TextKt_ProvideTextStyle_prog 0 TextKt_ProvideTextStyle_prog
        (initJvmState [(0, .ext (.textStyle newStyleCol 1)), (1, .ext (.fn2 "ct")),
          (2, .ext .composer), (3, .i32 0)] (.i32 0) (m3txSkipHeap false) {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3tx_textKt_ProvideTextStyle_lambda_0_equiv (curStyleCol newStyleCol : UInt64) :
    let hp := { m3txExecHeap 0 with localTextStyleColor := curStyleCol }
    let mergedCol := if newStyleCol == m3csColorUnspecified then curStyleCol else newStyleCol
    ∃ endSt,
      runJvmRes m3uiTopHooks 20 TextKt_ProvideTextStyle_lambda_0_prog
        (m3uiInitState [(0, .ext (.textStyle newStyleCol 1)), (1, .ext (.fn2 "ct")),
          (2, .i32 0), (3, .ext .composer), (4, .i32 0)] {} hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.providedTextStyleColor = some mergedCol := by
  intro hp mergedCol
  have hExec : ∃ endStP,
      m3uiExecProvideTextStyle (.ext (.textStyle newStyleCol 1)) (.ext (.fn2 "ct")) 1 hp {} =
        some (.unit, endStP) ∧
      endStP.heap = { hp with localTextStyleColor := mergedCol, providedTextStyleColor := some mergedCol, lastContentInvoked := true } := by
    unfold m3uiExecProvideTextStyle
    have h : (runJvmResFast m3uiMidHooks 150 TextKt_ProvideTextStyle_prog 0 TextKt_ProvideTextStyle_prog
        (initJvmState [(0, .ext (.textStyle newStyleCol 1)), (1, .ext (.fn2 "ct")),
          (2, .ext .composer), (3, .i32 1)] (.i32 0) hp {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with localTextStyleColor := mergedCol, providedTextStyleColor := some mergedCol, lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, hR, hHp⟩
  rcases hExec with ⟨endStP, hP, hHpP⟩
  let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .ext (.textStyle newStyleCol 1)), (1, .ext (.fn2 "ct")),
    (2, .i32 0), (3, .ext .composer), (4, .i32 0)] (.i32 0) hp {}
  have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 7) TextKt_ProvideTextStyle_lambda_0_prog 0
      TextKt_ProvideTextStyle_lambda_0_prog st0 =
      runJvmResFast m3uiTopHooks k TextKt_ProvideTextStyle_lambda_0_prog 7
        (TextKt_ProvideTextStyle_lambda_0_prog.drop 7)
        ⟨7, [.i32 1, .ext .composer, .ext (.fn2 "ct"), .ext (.textStyle newStyleCol 1)], st0.locals, {}, hp⟩ := by jvm_rfl
  have h2 : (runJvmResFast m3uiTopHooks 12 TextKt_ProvideTextStyle_lambda_0_prog 8
      (TextKt_ProvideTextStyle_lambda_0_prog.drop 8)
      ⟨8, [], st0.locals, {}, endStP.heap⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, endStP.heap, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h2 with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp, hHpP]⟩
  change runJvmResFast m3uiTopHooks 20 TextKt_ProvideTextStyle_lambda_0_prog 0 TextKt_ProvideTextStyle_lambda_0_prog st0 = _
  rw [show (20 : Nat) = 13 + 7 from rfl, h1 13]
  rw [show TextKt_ProvideTextStyle_lambda_0_prog.drop 7 =
    .invokestatic "androidx/compose/material3/TextKt" "ProvideTextStyle" "(Landroidx/compose/ui/text/TextStyle;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
    TextKt_ProvideTextStyle_lambda_0_prog.drop 8 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨8, [], st0.locals, {}, endStP.heap⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiTopHooks]
    change (match m3uiExecProvideTextStyle (.ext (.textStyle newStyleCol 1)) (.ext (.fn2 "ct")) 1 hp {} with
      | some (.unit, endSt) => Sum.inl (some (⟨8, [], st0.locals, {}, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [hP]) rfl]
  exact hT

theorem m3tx_execCreateTextWithLinkStyles_eq (id : Nat) (tls : JvmVal M3uiExt) (hp : M3uiHeap) (objs : Array (HeapObj M3uiExt)) :
    m3uiExecCreateTextWithLinkStyles (.ext (.annotatedString id)) tls hp ⟨objs, []⟩ =
      some (.ext (.annotatedString id)) := by
  unfold m3uiExecCreateTextWithLinkStyles
  let l0 := (initJvmState [(0, .ext (.annotatedString id)), (1, tls)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
  have h1 (k : Nat) : runJvmFast m3uiMidHooks (k + 2) TextKt_createTextWithLinkStyles_prog 0 TextKt_createTextWithLinkStyles_prog
      (initJvmState [(0, .ext (.annotatedString id)), (1, tls)] (.i32 0) hp ⟨objs, []⟩) =
      runJvmFast m3uiMidHooks k TextKt_createTextWithLinkStyles_prog 2 (TextKt_createTextWithLinkStyles_prog.drop 2)
        ⟨2, [tls, .ext (.annotatedString id)], l0, ⟨objs, []⟩, hp⟩ := by jvm_rfl
  rw [show (15 : Nat) = 13 + 2 from rfl, h1 13]
  rw [show TextKt_createTextWithLinkStyles_prog.drop 2 =
    .invokedynamic "LambdaMetafactory" m3uiIndynCreateLinkArg m3uiIndynCreateLinkDesc ::
    TextKt_createTextWithLinkStyles_prog.drop 3 from rfl]
  rw [m3ui_runJvmFast_step m3uiMidHooks
    (st' := ⟨3, [.ext (.fn1 "createTextWithLinkStyles$lambda$0"), .ext (.annotatedString id)], l0, ⟨objs, []⟩, hp⟩)
    rfl (by intro h; cases h)
    (m3ui_step_indyn_createLink ⟨2, [tls, .ext (.annotatedString id)], l0, ⟨objs, []⟩, hp⟩ tls [.ext (.annotatedString id)] rfl) rfl]
  jvm_rfl

theorem m3tx_textKt_createTextWithLinkStyles_equiv (id tlsId : Nat) :
    runJvm m3uiMidHooks 15 TextKt_createTextWithLinkStyles_prog
      (m3uiInitState [(0, .ext (.annotatedString id)), (1, .ext (.textLinkStyles tlsId))]) =
      some (.ext (.annotatedString id)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl
  have h := m3tx_execCreateTextWithLinkStyles_eq id (.ext (.textLinkStyles tlsId)) {} #[]
  unfold m3uiExecCreateTextWithLinkStyles at h
  exact h

theorem m3tx_textKt_createTextWithLinkStyles_lambda_0_equiv (tlsId : Nat) :
    -- (1) Url without styles -> gets styled
    runJvm m3uiBaseHooks 80 TextKt_createTextWithLinkStyles_lambda_0_prog
      (m3uiInitState [(0, .ext (.textLinkStyles tlsId)), (1, .ext (.annotatedRange 1 false))]) =
      some (.ext (.annotatedRange 1 true)) ∧
    -- (2) Url with styles -> preserved
    runJvm m3uiBaseHooks 80 TextKt_createTextWithLinkStyles_lambda_0_prog
      (m3uiInitState [(0, .ext (.textLinkStyles tlsId)), (1, .ext (.annotatedRange 1 true))]) =
      some (.ext (.annotatedRange 1 true)) ∧
    -- (3) Clickable without styles -> gets styled
    runJvm m3uiBaseHooks 80 TextKt_createTextWithLinkStyles_lambda_0_prog
      (m3uiInitState [(0, .ext (.textLinkStyles tlsId)), (1, .ext (.annotatedRange 2 false))]) =
      some (.ext (.annotatedRange 2 true)) ∧
    -- (4) Clickable with styles -> preserved
    runJvm m3uiBaseHooks 80 TextKt_createTextWithLinkStyles_lambda_0_prog
      (m3uiInitState [(0, .ext (.textLinkStyles tlsId)), (1, .ext (.annotatedRange 2 true))]) =
      some (.ext (.annotatedRange 2 true)) ∧
    -- (5) Non-link annotation -> preserved unchanged
    runJvm m3uiBaseHooks 80 TextKt_createTextWithLinkStyles_lambda_0_prog
      (m3uiInitState [(0, .ext (.textLinkStyles tlsId)), (1, .ext (.annotatedRange 0 false))]) =
      some (.ext (.annotatedRange 0 false)) :=
  ⟨by apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl,
   by apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl,
   by apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl,
   by apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl,
   by apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl⟩

/-- Real lifted `TextKt.rememberTextLinkStyles`: cache miss composes real lifted
    `MaterialTheme.getColorScheme` → `ColorScheme.getPrimary-0d7_KjU` and allocates `SpanStyle` + `TextLinkStyles`! -/
theorem m3tx_execRememberTextLinkStyles_miss (s : M3csColorScheme48) (hp : M3uiHeap)
    (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false)
    (hrem : hp.rememberedVal = .ext .composerEmpty) (ch : UInt32) :
    ∃ endSt,
      m3uiExecRememberTextLinkStyles ch hp (m3uiSchemeHeap s) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap =
        ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
           .instance "androidx/compose/ui/text/TextLinkStyles" [("style", .heapRef 2)],
           .instance "androidx/compose/ui/text/SpanStyle" [("color", .i64 s.primary)]], []⟩ := by
  unfold m3uiExecRememberTextLinkStyles
  let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .ext .composer), (1, .i32 ch)] (.i32 0) hp (m3uiSchemeHeap s)
  let jhOut : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
       .instance "androidx/compose/ui/text/TextLinkStyles" [("style", .heapRef 2)],
       .instance "androidx/compose/ui/text/SpanStyle" [("color", .i64 s.primary)]], []⟩
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) TextKt_rememberTextLinkStyles_prog 0 TextKt_rememberTextLinkStyles_prog st0 =
      runJvmResFast m3uiMidHooks k TextKt_rememberTextLinkStyles_prog 4 (TextKt_rememberTextLinkStyles_prog.drop 4)
        ⟨4, [], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 4) TextKt_rememberTextLinkStyles_prog 5 (TextKt_rememberTextLinkStyles_prog.drop 5)
      ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k TextKt_rememberTextLinkStyles_prog 14 (TextKt_rememberTextLinkStyles_prog.drop 14)
        ⟨14, [.i32 6, .ext .composer, .ext .materialTheme], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  let l1 := setLocal (setLocal (setLocal (setLocal st0.locals 2 (.i64 s.primary)) 6 (.ext .composer)) 7 (.i32 0)) 8 (.i32 0)
  have h3 (k : Nat) : runJvmResFast m3uiMidHooks (k + 15) TextKt_rememberTextLinkStyles_prog 15 (TextKt_rememberTextLinkStyles_prog.drop 15)
      ⟨15, [.heapRef 0], st0.locals, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k TextKt_rememberTextLinkStyles_prog 30 (TextKt_rememberTextLinkStyles_prog.drop 30)
        ⟨30, [.ext .composer], l1, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  let lEnd := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1
    9 (.ext .composerEmpty)) 10 (.i32 0)) 11 (.i32 0)) 12 (.heapRef 1)) 5 (.heapRef 1)) 4 (.heapRef 1)
  have h4 (k : Nat) : runJvmResFast m3uiMidHooks (k + 56) TextKt_rememberTextLinkStyles_prog 31 (TextKt_rememberTextLinkStyles_prog.drop 31)
      ⟨31, [.ext .composerEmpty], l1, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k TextKt_rememberTextLinkStyles_prog 88 (TextKt_rememberTextLinkStyles_prog.drop 88)
        ⟨88, [], lEnd, jhOut, hp⟩ := by jvm_rfl
  have hTail : (runJvmResFast m3uiMidHooks 47 TextKt_rememberTextLinkStyles_prog 89 (TextKt_rememberTextLinkStyles_prog.drop 89)
      ⟨89, [.i32 0], lEnd, jhOut, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.heapRef 1, hp, jhOut) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists hTail with ⟨endSt, hT, _, hJh⟩
  refine ⟨endSt, ?_, hJh⟩
  change runJvmResFast m3uiMidHooks 130 TextKt_rememberTextLinkStyles_prog 0 TextKt_rememberTextLinkStyles_prog st0 = _
  rw [show (130 : Nat) = 126 + 4 from rfl, h1 126]
  rw [show TextKt_rememberTextLinkStyles_prog.drop 4 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: TextKt_rememberTextLinkStyles_prog.drop 5 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨5, [.i32 0], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 4 [] st0.locals (m3uiSchemeHeap s) hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (125 : Nat) = 121 + 4 from rfl, h2 121]
  rw [show TextKt_rememberTextLinkStyles_prog.drop 14 = .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" :: TextKt_rememberTextLinkStyles_prog.drop 15 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨15, [.heapRef 0], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiMidHooks) (fun _ _ _ _ => rfl) 14 6 [] st0.locals (m3uiSchemeHeap s) hp
    rw [haddr] at hg; exact hg) rfl]
  rw [show (120 : Nat) = 105 + 15 from rfl, h3 105]
  rw [show TextKt_rememberTextLinkStyles_prog.drop 30 = .invokeinterface "androidx/compose/runtime/Composer" "rememberedValue" "()Ljava/lang/Object;" :: TextKt_rememberTextLinkStyles_prog.drop 31 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨31, [.ext .composerEmpty], l1, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
    change Sum.inl (some (⟨31, [hp.rememberedVal], l1, m3uiSchemeHeap s, hp⟩ : JvmState M3uiExt M3uiHeap)) = _
    rw [hrem]) rfl]
  rw [show (104 : Nat) = 48 + 56 from rfl, h4 48]
  rw [show TextKt_rememberTextLinkStyles_prog.drop 88 = .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" :: TextKt_rememberTextLinkStyles_prog.drop 89 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨89, [.i32 0], lEnd, jhOut, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiMidHooks) (fun _ => rfl) 88 [] lEnd jhOut hp
    rw [htr] at ht; exact ht) rfl]
  exact hT

theorem m3tx_textKt_rememberTextLinkStyles_equiv (s : M3csColorScheme48) (cachedId : Nat) (ch : UInt32) :
    -- (1) Cache miss: allocates TextLinkStyles(style = SpanStyle(color = s.primary))
    (∃ endStM,
      runJvmRes m3uiMidHooks 130 TextKt_rememberTextLinkStyles_prog
        (m3uiInitState [(0, .ext .composer), (1, .i32 ch)] (m3uiSchemeHeap s) (m3txExecHeap 0)) =
        some (.heapRef 1, endStM) ∧
      endStM.jvmHeap.readField? (.heapRef 2) "color" = some (.i64 s.primary)) ∧
    -- (2) Cache hit: returns remembered TextLinkStyles directly
    runJvm m3uiMidHooks 100 TextKt_rememberTextLinkStyles_prog
      (m3uiInitState [(0, .ext .composer), (1, .i32 ch)] (m3uiSchemeHeap s)
        { m3txExecHeap 0 with rememberedVal := .ext (.textLinkStyles cachedId) }) =
      some (.ext (.textLinkStyles cachedId)) := by
  constructor
  · rcases m3tx_execRememberTextLinkStyles_miss s (m3txExecHeap 0) rfl rfl rfl ch with ⟨endStM, hRun, hJh⟩
    unfold m3uiExecRememberTextLinkStyles at hRun
    exact ⟨endStM, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hRun, by rw [hJh]; rfl⟩
  · apply m3ui_runJvm_of_fast rfl rfl rfl rfl
    jvm_rfl

theorem m3tx_textKt_Text_G6fR4hs_lambda_0_0_equiv :
    runJvm m3uiBaseHooks 5 TextKt_Text_G6fR4hs_lambda_0_0_prog (m3uiInitState [(0, .null)]) = some (.ext .unitVal) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3tx_textKt_Text_IbK3jfQ_lambda_0_0_equiv :
    runJvm m3uiBaseHooks 5 TextKt_Text_IbK3jfQ_lambda_0_0_prog (m3uiInitState [(0, .null)]) = some (.ext .unitVal) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3tx_textKt_Text_Z58ophY_lambda_0_0_equiv :
    runJvm m3uiBaseHooks 5 TextKt_Text_Z58ophY_lambda_0_0_prog (m3uiInitState [(0, .null)]) = some (.ext .unitVal) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3tx_textKt_Text__4IGK_g_lambda_1_0_equiv :
    runJvm m3uiBaseHooks 5 TextKt_Text__4IGK_g_lambda_1_0_prog (m3uiInitState [(0, .null)]) = some (.ext .unitVal) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3tx_textKt_Text_fLXpl1I_lambda_0_0_equiv :
    runJvm m3uiBaseHooks 5 TextKt_Text_fLXpl1I_lambda_0_0_prog (m3uiInitState [(0, .null)]) = some (.ext .unitVal) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

private def m3txUpdatedFlags (f : UInt32) : Option UInt32 :=
  m3uiExecUpdateChangedFlags f

theorem m3tx_textKt_Text_Nvy7gAk_lambda_1_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text_Nvy7gAk_lambda_1_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1), (20, .null), (21, .ext (.textStyle 16 0)), (22, .i32 ch1), (23, .i32 ch2), (24, .i32 defBits), (25, .ext .composer), (26, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 16 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text_Nvy7gAk_lambda_1_prog 0 TextKt_Text_Nvy7gAk_lambda_1_prog
      (initJvmState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1), (20, .null), (21, .ext (.textStyle 16 0)), (22, .i32 ch1), (23, .i32 ch2), (24, .i32 defBits), (25, .ext .composer), (26, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 16, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

theorem m3tx_textKt_Text_eWZoKXM_lambda_0_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text_eWZoKXM_lambda_0_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.colorProducer 0)), (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle 16 0)), (21, .i32 ch1), (22, .i32 ch2), (23, .i32 defBits), (24, .ext .composer), (25, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 0 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text_eWZoKXM_lambda_0_prog 0 TextKt_Text_eWZoKXM_lambda_0_prog
      (initJvmState [(0, .str "hi"), (1, .ext (.colorProducer 0)), (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle 16 0)), (21, .i32 ch1), (22, .i32 ch2), (23, .i32 defBits), (24, .ext .composer), (25, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 0, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

theorem m3tx_textKt_Text_Z58ophY_lambda_3_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text_Z58ophY_lambda_3_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1), (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle 16 0)), (23, .i32 ch1), (24, .i32 ch2), (25, .i32 defBits), (26, .ext .composer), (27, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 16 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text_Z58ophY_lambda_3_prog 0 TextKt_Text_Z58ophY_lambda_3_prog
      (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1), (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle 16 0)), (23, .i32 ch1), (24, .i32 ch2), (25, .i32 defBits), (26, .ext .composer), (27, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 16, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

theorem m3tx_textKt_Text_G6fR4hs_lambda_2_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text_G6fR4hs_lambda_2_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.colorProducer 0)), (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle 16 0)), (22, .i32 ch1), (23, .i32 ch2), (24, .i32 defBits), (25, .ext .composer), (26, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 0 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text_G6fR4hs_lambda_2_prog 0 TextKt_Text_G6fR4hs_lambda_2_prog
      (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.colorProducer 0)), (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle 16 0)), (22, .i32 ch1), (23, .i32 ch2), (24, .i32 defBits), (25, .ext .composer), (26, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 0, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

theorem m3tx_textKt_Text__4IGK_g_lambda_0_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text__4IGK_g_lambda_0_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle 16 0)), (21, .i32 ch1), (22, .i32 ch2), (23, .i32 defBits), (24, .ext .composer), (25, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 16 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text__4IGK_g_lambda_0_prog 0 TextKt_Text__4IGK_g_lambda_0_prog
      (initJvmState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle 16 0)), (21, .i32 ch1), (22, .i32 ch2), (23, .i32 defBits), (24, .ext .composer), (25, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 16, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

theorem m3tx_textKt_Text_IbK3jfQ_lambda_1_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text_IbK3jfQ_lambda_1_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle 16 0)), (22, .i32 ch1), (23, .i32 ch2), (24, .i32 defBits), (25, .ext .composer), (26, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 16 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text_IbK3jfQ_lambda_1_prog 0 TextKt_Text_IbK3jfQ_lambda_1_prog
      (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle 16 0)), (22, .i32 ch1), (23, .i32 ch2), (24, .i32 defBits), (25, .ext .composer), (26, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 16, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

theorem m3tx_textKt_Text_fLXpl1I_lambda_1_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text_fLXpl1I_lambda_1_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .null), (19, .ext (.textStyle 16 0)), (20, .i32 ch1), (21, .i32 ch2), (22, .i32 defBits), (23, .ext .composer), (24, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 16 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text_fLXpl1I_lambda_1_prog 0 TextKt_Text_fLXpl1I_lambda_1_prog
      (initJvmState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .null), (19, .ext (.textStyle 16 0)), (20, .i32 ch1), (21, .i32 ch2), (22, .i32 defBits), (23, .ext .composer), (24, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 16, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

theorem m3tx_textKt_Text__4IGK_g_lambda_2_equiv (ch1 ch2 defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 40 TextKt_Text__4IGK_g_lambda_2_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .ext .inlineMap), (19, .null), (20, .ext (.textStyle 16 0)), (21, .i32 ch1), (22, .i32 ch2), (23, .i32 defBits), (24, .ext .composer), (25, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDelegatedColor = some 16 ∧
      endSt.heap.lastDelegatedTextStyle = some 16 ∧
      endSt.heap.lastDelegatedChanged = m3txUpdatedFlags (ch1 ||| 1) ∧
      endSt.heap.lastContentInvoked = true := by
  have h : (runJvmResFast m3uiTopHooks 40 TextKt_Text__4IGK_g_lambda_2_prog 0 TextKt_Text__4IGK_g_lambda_2_prog
      (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 16), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .ext .inlineMap), (19, .null), (20, .ext (.textStyle 16 0)), (21, .i32 ch1), (22, .i32 ch2), (23, .i32 defBits), (24, .ext .composer), (25, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { lastDelegatedColor := some 16, lastDelegatedTextStyle := some 16, lastDelegatedChanged := m3txUpdatedFlags (ch1 ||| 1), lastContentInvoked := true }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩

/-! ### 3. `TextKt.Text-Nvy7gAk` (`String`): Exact 3-Way `takeOrElse` Color Resolution + Defaults + Skip -/

/-- Real lifted `TextKt.Text-Nvy7gAk` (`String`) for ALL symbolic `(col, styleCol, localFg) : UInt64`:
    proves ALL 3 `takeOrElse` branches directly through the `.lcmp` instructions at PC 618 and PC 645:
    - `col ≠ Color.Unspecified` → renders `col` in `BasicText-RWo7tUw`
    - `col = Color.Unspecified ∧ styleCol ≠ Color.Unspecified` → renders `styleCol`
    - `col = Color.Unspecified ∧ styleCol = Color.Unspecified` → renders `LocalContentColor.current` (`localFg`)!
    Plus the two-sided skip path (`shouldExecute = false`). -/
theorem m3tx_textKt_Text_equiv (txt : String) (col styleCol localFg : UInt64) :
    let hp := m3txExecHeap localFg
    let expected := m3txResolveTextColor col styleCol localFg
    (∃ endSt,
      runJvmRes m3uiBaseHooks 700 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 col),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastBasicTextColor = some expected) ∧
    (∃ endStS,
      runJvmRes m3uiBaseHooks 380 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 col),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] {} (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp expected
  constructor
  · let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 col),
      (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
      (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
      (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
      (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) hp {}
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 22 (.ext .composer)) 26 (.i32 0)) 27 (.i32 0)) 26 (.i32 2)) 26 (.i32 18)) 26 (.i32 146)) 26 (.i32 1170)) 26 (.i32 9362)) 26 (.i32 74898)) 26 (.i32 599186)) 26 (.i32 4793490)) 26 (.i32 38347922)) 26 (.i32 306783378)) 27 (.i32 2)) 27 (.i32 18)) 27 (.i32 146)) 27 (.i32 1170)) 27 (.i32 9362)) 27 (.i32 74898)) 27 (.i32 599186)) 27 (.i32 4793490)) 32 (.i64 col)) 34 (.i32 0)) 35 (.i64 col)) 37 (.i32 0))
    let l2 := (setLocal (setLocal (setLocal (setLocal (setLocal l1 38 (.i32 0)) 39 (.i64 styleCol)) 41 (.i32 0)) 42 (.i64 styleCol)) 44 (.i32 0))
    let l3Sty := (setLocal l2 51 (.i64 styleCol))
    let l3Loc := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l2 45 (.i32 0)) 46 (.ext (.compositionLocal "LocalContentColor"))) 47 (.ext .composer)) 48 (.i32 0)) 49 (.i32 0)) 50 (.ext (.boxedColor localFg))) 51 (.i64 localFg))
    have h1 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 414) TextKt_Text_prog 0 TextKt_Text_prog st0 =
        runJvmResFast m3uiBaseHooks k TextKt_Text_prog 618 (TextKt_Text_prog.drop 618)
          ⟨618, [.i64 16, .i64 col], l1, {}, hp⟩ := by jvm_rfl
    have hmid (k : Nat) : runJvmResFast m3uiBaseHooks (k + 22) TextKt_Text_prog 619 (TextKt_Text_prog.drop 619)
        ⟨619, [.i32 0], l1, {}, hp⟩ =
        runJvmResFast m3uiBaseHooks k TextKt_Text_prog 645 (TextKt_Text_prog.drop 645)
          ⟨645, [.i64 16, .i64 styleCol], l2, {}, hp⟩ := by jvm_rfl
    have hJumpCol (cmpRes : UInt32) (hcr : cmpRes = 4294967295 ∨ cmpRes = 1) (k : Nat) :
        runJvmResFast m3uiBaseHooks (k + 6) TextKt_Text_prog 619 (TextKt_Text_prog.drop 619)
          ⟨619, [.i32 cmpRes], l1, {}, hp⟩ =
        runJvmResFast m3uiBaseHooks k TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 col], l1, {}, hp⟩ := by rcases hcr with rfl | rfl <;> jvm_rfl
    have hJumpSty (cmpRes : UInt32) (hcr : cmpRes = 4294967295 ∨ cmpRes = 1) (k : Nat) :
        runJvmResFast m3uiBaseHooks (k + 11) TextKt_Text_prog 646 (TextKt_Text_prog.drop 646)
          ⟨646, [.i32 cmpRes], l2, {}, hp⟩ =
        runJvmResFast m3uiBaseHooks k TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 styleCol], l3Sty, {}, hp⟩ := by rcases hcr with rfl | rfl <;> jvm_rfl
    have hJumpLoc (k : Nat) :
        runJvmResFast m3uiBaseHooks (k + 33) TextKt_Text_prog 646 (TextKt_Text_prog.drop 646)
          ⟨646, [.i32 0], l2, {}, hp⟩ =
        runJvmResFast m3uiBaseHooks k TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 localFg], l3Loc, {}, hp⟩ := by jvm_rfl
    have hTailCol : ∃ endSt,
        runJvmResFast m3uiBaseHooks 279 TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 col], l1, {}, hp⟩ = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some (if col == m3csColorUnspecified then styleCol else col) := by
      let lM := (setLocal (setLocal (setLocal l1 30 (.i64 col)) 28 (.i64 col)) 30 (.i32 0x80000000))
      have hPre (k : Nat) : runJvmResFast m3uiBaseHooks (k + 41) TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 col], l1, {}, hp⟩ =
          runJvmResFast m3uiBaseHooks k TextKt_Text_prog 726 (TextKt_Text_prog.drop 726)
            ⟨726, [.null, .i32 16609104, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000, .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null, .i64 0, .i64 col, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩ := by jvm_rfl
      have hPost : (runJvmResFast m3uiBaseHooks 237 TextKt_Text_prog 727 (TextKt_Text_prog.drop 727)
          ⟨727, [.ext (.textStyle (if col == m3csColorUnspecified then styleCol else col) 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastBasicTextColor := some (if col == m3csColorUnspecified then styleCol else col), lastBasicTextProducerColor := none }, {}) := by jvm_rfl
      rcases m3tx_runJvmResFast_tail_exists hPost with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp]⟩
      rw [show (279 : Nat) = 238 + 41 from rfl, hPre 238]
      rw [show TextKt_Text_prog.drop 726 =
        .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
        TextKt_Text_prog.drop 727 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨727, [.ext (.textStyle (if col == m3csColorUnspecified then styleCol else col) 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_textStyle_merge_base m3txTextStyleMergeDesc rfl 726 col styleCol 0 0
          .null 16609104 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
          .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
          [.ext (.modifier none false false false false), .str txt] lM {} hp) rfl]
      exact hT
    have hTailSty : ∃ endSt,
        runJvmResFast m3uiBaseHooks 251 TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 styleCol], l3Sty, {}, hp⟩ = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some (if styleCol == m3csColorUnspecified then styleCol else styleCol) := by
      let lM := (setLocal (setLocal (setLocal l3Sty 30 (.i64 styleCol)) 28 (.i64 styleCol)) 30 (.i32 0x80000000))
      have hPre (k : Nat) : runJvmResFast m3uiBaseHooks (k + 41) TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 styleCol], l3Sty, {}, hp⟩ =
          runJvmResFast m3uiBaseHooks k TextKt_Text_prog 726 (TextKt_Text_prog.drop 726)
            ⟨726, [.null, .i32 16609104, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000, .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null, .i64 0, .i64 styleCol, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩ := by jvm_rfl
      have hPost : (runJvmResFast m3uiBaseHooks 209 TextKt_Text_prog 727 (TextKt_Text_prog.drop 727)
          ⟨727, [.ext (.textStyle (if styleCol == m3csColorUnspecified then styleCol else styleCol) 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastBasicTextColor := some (if styleCol == m3csColorUnspecified then styleCol else styleCol), lastBasicTextProducerColor := none }, {}) := by jvm_rfl
      rcases m3tx_runJvmResFast_tail_exists hPost with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp]⟩
      rw [show (251 : Nat) = 210 + 41 from rfl, hPre 210]
      rw [show TextKt_Text_prog.drop 726 =
        .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
        TextKt_Text_prog.drop 727 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨727, [.ext (.textStyle (if styleCol == m3csColorUnspecified then styleCol else styleCol) 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_textStyle_merge_base m3txTextStyleMergeDesc rfl 726 styleCol styleCol 0 0
          .null 16609104 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
          .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
          [.ext (.modifier none false false false false), .str txt] lM {} hp) rfl]
      exact hT
    have hTailLoc : ∃ endSt,
        runJvmResFast m3uiBaseHooks 229 TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 localFg], l3Loc, {}, hp⟩ = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some (if localFg == m3csColorUnspecified then styleCol else localFg) := by
      let lM := (setLocal (setLocal (setLocal l3Loc 30 (.i64 localFg)) 28 (.i64 localFg)) 30 (.i32 0x80000000))
      have hPre (k : Nat) : runJvmResFast m3uiBaseHooks (k + 41) TextKt_Text_prog 683 (TextKt_Text_prog.drop 683)
          ⟨683, [.i64 localFg], l3Loc, {}, hp⟩ =
          runJvmResFast m3uiBaseHooks k TextKt_Text_prog 726 (TextKt_Text_prog.drop 726)
            ⟨726, [.null, .i32 16609104, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000, .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null, .i64 0, .i64 localFg, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩ := by jvm_rfl
      have hPost : (runJvmResFast m3uiBaseHooks 187 TextKt_Text_prog 727 (TextKt_Text_prog.drop 727)
          ⟨727, [.ext (.textStyle (if localFg == m3csColorUnspecified then styleCol else localFg) 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastBasicTextColor := some (if localFg == m3csColorUnspecified then styleCol else localFg), lastBasicTextProducerColor := none }, {}) := by jvm_rfl
      rcases m3tx_runJvmResFast_tail_exists hPost with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp]⟩
      rw [show (229 : Nat) = 188 + 41 from rfl, hPre 188]
      rw [show TextKt_Text_prog.drop 726 =
        .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
        TextKt_Text_prog.drop 727 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨727, [.ext (.textStyle (if localFg == m3csColorUnspecified then styleCol else localFg) 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_textStyle_merge_base m3txTextStyleMergeDesc rfl 726 localFg styleCol 0 0
          .null 16609104 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
          .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
          [.ext (.modifier none false false false false), .str txt] lM {} hp) rfl]
      exact hT
    have hstep1 := m3tx_step_lcmp m3uiBaseHooks 618 col [] l1 {} hp
    have hstep2 := m3tx_step_lcmp m3uiBaseHooks 645 styleCol [] l2 {} hp
    have hmain : ∃ endSt,
        runJvmResFast m3uiBaseHooks 700 TextKt_Text_prog 0 TextKt_Text_prog st0 = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some expected := by
      rcases m3tx_lcmp_cases col with ⟨hlt, hne⟩ | hEq | ⟨hlt, hne⟩
      · rcases hTailCol with ⟨es, hT, hB⟩
        refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hne]⟩
        rw [show (700 : Nat) = 286 + 414 from rfl, h1 286]
        rw [show TextKt_Text_prog.drop 618 = .lcmp :: TextKt_Text_prog.drop 619 from rfl]
        rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨619, [.i32 4294967295], l1, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hne, hlt]) rfl]
        rw [show (285 : Nat) = 279 + 6 from rfl, hJumpCol 4294967295 (Or.inl rfl) 279]
        exact hT
      · rcases m3tx_lcmp_cases styleCol with ⟨hltS, hneS⟩ | hEqS | ⟨hltS, hneS⟩
        · rcases hTailSty with ⟨es, hT, hB⟩
          refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hEq, hneS]⟩
          rw [show (700 : Nat) = 286 + 414 from rfl, h1 286]
          rw [show TextKt_Text_prog.drop 618 = .lcmp :: TextKt_Text_prog.drop 619 from rfl]
          rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨619, [.i32 0], l1, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hEq]) rfl]
          rw [show (285 : Nat) = 263 + 22 from rfl, hmid 263]
          rw [show TextKt_Text_prog.drop 645 = .lcmp :: TextKt_Text_prog.drop 646 from rfl]
          rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨646, [.i32 4294967295], l2, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep2]; simp [hneS, hltS]) rfl]
          rw [show (262 : Nat) = 251 + 11 from rfl, hJumpSty 4294967295 (Or.inl rfl) 251]
          exact hT
        · rcases hTailLoc with ⟨es, hT, hB⟩
          refine ⟨es, ?_, by
            rw [hB]
            simp only [expected, m3txResolveTextColor, m3csColorUnspecified, hEq, hEqS, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
            by_cases hfg : localFg = 16 <;> simp [hfg]⟩
          rw [show (700 : Nat) = 286 + 414 from rfl, h1 286]
          rw [show TextKt_Text_prog.drop 618 = .lcmp :: TextKt_Text_prog.drop 619 from rfl]
          rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨619, [.i32 0], l1, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hEq]) rfl]
          rw [show (285 : Nat) = 263 + 22 from rfl, hmid 263]
          rw [show TextKt_Text_prog.drop 645 = .lcmp :: TextKt_Text_prog.drop 646 from rfl]
          rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨646, [.i32 0], l2, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep2]; simp [hEqS]) rfl]
          rw [show (262 : Nat) = 229 + 33 from rfl, hJumpLoc 229]
          exact hT
        · rcases hTailSty with ⟨es, hT, hB⟩
          refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hEq, hneS]⟩
          rw [show (700 : Nat) = 286 + 414 from rfl, h1 286]
          rw [show TextKt_Text_prog.drop 618 = .lcmp :: TextKt_Text_prog.drop 619 from rfl]
          rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨619, [.i32 0], l1, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hEq]) rfl]
          rw [show (285 : Nat) = 263 + 22 from rfl, hmid 263]
          rw [show TextKt_Text_prog.drop 645 = .lcmp :: TextKt_Text_prog.drop 646 from rfl]
          rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨646, [.i32 1], l2, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep2]; simp [hneS, hltS]) rfl]
          rw [show (262 : Nat) = 251 + 11 from rfl, hJumpSty 1 (Or.inr rfl) 251]
          exact hT
      · rcases hTailCol with ⟨es, hT, hB⟩
        refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hne]⟩
        rw [show (700 : Nat) = 286 + 414 from rfl, h1 286]
        rw [show TextKt_Text_prog.drop 618 = .lcmp :: TextKt_Text_prog.drop 619 from rfl]
        rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨619, [.i32 1], l1, {}, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hne, hlt]) rfl]
        rw [show (285 : Nat) = 279 + 6 from rfl, hJumpCol 1 (Or.inr rfl) 279]
        exact hT
    rcases hmain with ⟨es, hR, hB⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, hB⟩
  · have hs : (runJvmResFast m3uiBaseHooks 380 TextKt_Text_prog 0 TextKt_Text_prog
        (initJvmState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 col),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) (m3txSkipHeap false) {})).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists hs with ⟨es, hS, hHpS, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

/-- Real lifted `TextKt.Text-Nvy7gAk` with default `color = Color.Unspecified` and default
    `style = LocalTextStyle.current` (`defBits = 131076`, when `LocalTextStyle.color = Color.Unspecified`):
    resolves rendered text color directly to `LocalContentColor.current`! -/
theorem m3tx_textKt_Text_defaultColorStyle_equiv (txt : String) (localFg : UInt64) :
    let hp := { m3txExecHeap localFg with localTextStyleColor := m3csColorUnspecified }
    ∃ endSt,
      runJvmRes m3uiBaseHooks 700 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 0),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .null), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 131076)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastBasicTextColor = some localFg := by
  intro hp
  let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 0),
    (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
    (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
    (20, .null), (21, .null), (22, .ext .composer),
    (23, .i32 0), (24, .i32 0), (25, .i32 131076)] (.i32 0) hp {}
  let lM := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 22 (.ext .composer)) 26 (.i32 0)) 27 (.i32 0)) 26 (.i32 2)) 26 (.i32 18)) 26 (.i32 402)) 26 (.i32 1426)) 26 (.i32 9618)) 26 (.i32 75154)) 26 (.i32 599442)) 26 (.i32 4793746)) 26 (.i32 38348178)) 26 (.i32 306783634)) 27 (.i32 2)) 27 (.i32 18)) 27 (.i32 146)) 27 (.i32 1170)) 27 (.i32 9362)) 27 (.i32 74898)) 27 (.i32 599186)) 27 (.i32 4793490)) 2 (.i64 m3csColorUnspecified)) 28 (.ext (.compositionLocal "LocalTextStyle"))) 29 (.ext .composer)) 30 (.i32 6)) 31 (.i32 0)) 32 (.ext (.textStyle m3csColorUnspecified 0))) 21 (.ext (.textStyle m3csColorUnspecified 0))) 27 (.i32 599186)) 32 (.i64 m3csColorUnspecified)) 34 (.i32 0)) 35 (.i64 m3csColorUnspecified)) 37 (.i32 0)) 38 (.i32 0)) 39 (.i64 m3csColorUnspecified)) 41 (.i32 0)) 42 (.i64 m3csColorUnspecified)) 44 (.i32 0)) 45 (.i32 0)) 46 (.ext (.compositionLocal "LocalContentColor"))) 47 (.ext .composer)) 48 (.i32 0)) 49 (.i32 0)) 50 (.ext (.boxedColor localFg))) 51 (.i64 localFg)) 30 (.i64 localFg)) 28 (.i64 localFg)) 30 (.i32 0x80000000))
  have hPre (k : Nat) : runJvmResFast m3uiBaseHooks (k + 531) TextKt_Text_prog 0 TextKt_Text_prog st0 =
      runJvmResFast m3uiBaseHooks k TextKt_Text_prog 726 (TextKt_Text_prog.drop 726)
        ⟨726, [.null, .i32 16609104, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000,
               .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null,
               .i64 0, .i64 localFg, .ext (.textStyle m3csColorUnspecified 0), .ext (.modifier none false false false false), .str txt],
          lM, {}, hp⟩ := by jvm_rfl
  have hPost : (runJvmResFast m3uiBaseHooks 168 TextKt_Text_prog 727 (TextKt_Text_prog.drop 727)
      ⟨727, [.ext (.textStyle (if localFg == m3csColorUnspecified then m3csColorUnspecified else localFg) 0), .ext (.modifier none false false false false), .str txt],
        lM, {}, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, { hp with lastBasicTextColor := some (if localFg == m3csColorUnspecified then m3csColorUnspecified else localFg), lastBasicTextProducerColor := none }, {}) := by jvm_rfl
  rcases m3tx_runJvmResFast_tail_exists hPost with ⟨es, hT, hHp, _⟩
  refine ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl ?_, ?_⟩
  · change runJvmResFast m3uiBaseHooks 700 TextKt_Text_prog 0 TextKt_Text_prog st0 = _
    rw [show (700 : Nat) = 169 + 531 from rfl, hPre 169]
    rw [show TextKt_Text_prog.drop 726 =
      .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
      TextKt_Text_prog.drop 727 from rfl]
    rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨727, [.ext (.textStyle (if localFg == m3csColorUnspecified then m3csColorUnspecified else localFg) 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩) rfl (by intro h; cases h)
      (m3tx_step_textStyle_merge_base m3txTextStyleMergeDesc rfl 726 localFg m3csColorUnspecified 0 0
        .null 16609104 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
        .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
        [.ext (.modifier none false false false false), .str txt] lM {} hp) rfl]
    exact hT
  · rw [hHp]
    by_cases hfg : localFg = m3csColorUnspecified <;> simp [hfg]

/-! ### 4. `TextKt.Text-Z58ophY` (`AnnotatedString`): Exact 3-Way `takeOrElse` + Link Styles + Skip -/

/-- Real lifted `TextKt.Text-Z58ophY` (`AnnotatedString`) for ALL symbolic `(col, styleCol, localFg) : UInt64`:
    proves ALL 3 `takeOrElse` branches through `.lcmp` at PC 690 & PC 717, composes real lifted
    `rememberTextLinkStyles` + `createTextWithLinkStyles`, and verifies the exact `BasicText-CL7eQgs`
    rendered text color, plus the skip path! -/
theorem m3tx_textKt_Text_2_equiv (s : M3csColorScheme48) (aId : Nat) (col styleCol localFg : UInt64) :
    let hp := m3txExecHeap localFg
    let expected := m3txResolveTextColor col styleCol localFg
    (∃ endSt,
      runJvmRes m3uiTopHooks 800 TextKt_Text_2_prog
        (m3uiInitState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
          (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
          (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
          (24, .i32 0), (25, .i32 0), (26, .i32 0)] (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastBasicTextColor = some expected) ∧
    (∃ endStS,
      runJvmRes m3uiTopHooks 400 TextKt_Text_2_prog
        (m3uiInitState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
          (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
          (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
          (24, .i32 0), (25, .i32 0), (26, .i32 0)] (m3uiSchemeHeap s) (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp expected
  constructor
  · let l0 := (initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
      (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
      (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
      (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
      (24, .i32 0), (25, .i32 0), (26, .i32 0)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
    let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
      (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
      (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
      (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
      (24, .i32 0), (25, .i32 0), (26, .i32 0)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l0 23 (.ext .composer)) 27 (.i32 0)) 28 (.i32 0)) 27 (.i32 2)) 27 (.i32 18)) 27 (.i32 146)) 27 (.i32 1170)) 27 (.i32 9362)) 27 (.i32 74898)) 27 (.i32 599186)) 27 (.i32 4793490)) 27 (.i32 38347922)) 27 (.i32 306783378)) 28 (.i32 2)) 28 (.i32 18)) 28 (.i32 146)) 28 (.i32 1170)) 28 (.i32 9362)) 28 (.i32 74898)) 28 (.i32 599186)) 28 (.i32 4793490)) 28 (.i32 38347922)) 33 (.i64 col)) 35 (.i32 0)) 36 (.i64 col)) 38 (.i32 0))
    let l2 := (setLocal (setLocal (setLocal (setLocal (setLocal l1 39 (.i32 0)) 40 (.i64 styleCol)) 42 (.i32 0)) 43 (.i64 styleCol)) 45 (.i32 0))
    let l3Sty := (setLocal l2 52 (.i64 styleCol))
    let l3Loc := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l2 46 (.i32 0)) 47 (.ext (.compositionLocal "LocalContentColor"))) 48 (.ext .composer)) 49 (.i32 0)) 50 (.i32 0)) 51 (.ext (.boxedColor localFg))) 52 (.i64 localFg))
    rcases m3tx_execRememberTextLinkStyles_miss s hp rfl rfl rfl 0 with ⟨endStRem, hRemRun, hRemJh⟩
    let jhLink : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
         .instance "androidx/compose/ui/text/TextLinkStyles" [("style", .heapRef 2)],
         .instance "androidx/compose/ui/text/SpanStyle" [("color", .i64 s.primary)]], []⟩
    have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 439) TextKt_Text_2_prog 0 TextKt_Text_2_prog
        (initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
          (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
          (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
          (24, .i32 0), (25, .i32 0), (26, .i32 0)] (.i32 0) hp ⟨os, []⟩) =
        runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 690 (TextKt_Text_2_prog.drop 690)
          ⟨690, [.i64 16, .i64 col], l1, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have hmidg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 22) TextKt_Text_2_prog 691 (TextKt_Text_2_prog.drop 691)
        ⟨691, [.i32 0], l1, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 717 (TextKt_Text_2_prog.drop 717)
          ⟨717, [.i64 16, .i64 styleCol], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h1 := h1g (m3uiSchemeHeap s).objects
    have hmid := hmidg (m3uiSchemeHeap s).objects
    have hTailCol : ∃ endSt,
        runJvmResFast m3uiTopHooks 354 TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 col], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some (if col == m3csColorUnspecified then styleCol else col) := by
      let lA := (setLocal (setLocal l1 31 (.i64 col)) 29 (.i64 col))
      let lB := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1 31 (.i64 col)) 29 (.i64 col)) 31 (.heapRef 1)) 34 (.ext .composer)) 35 (.i32 0)) 36 (.i32 0)) 37 (.ext .composerEmpty)) 38 (.i32 0)) 39 (.i32 0))
      let lC := (setLocal (setLocal (setLocal (setLocal lB 40 (.ext (.annotatedString aId))) 33 (.ext (.annotatedString aId))) 32 (.ext (.annotatedString aId))) 33 (.i32 0x80000000))
      have hAg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 7) TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 col], l1, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 762 (TextKt_Text_2_prog.drop 762)
            ⟨762, [.i32 0, .ext .composer], lA, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hBg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 35) TextKt_Text_2_prog 763 (TextKt_Text_2_prog.drop 763)
          ⟨763, [.heapRef 1], lA, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 800 (TextKt_Text_2_prog.drop 800)
            ⟨800, [.heapRef 1, .ext (.annotatedString aId)], lB, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hCg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 50) TextKt_Text_2_prog 801 (TextKt_Text_2_prog.drop 801)
          ⟨801, [.ext (.annotatedString aId)], lB, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 854 (TextKt_Text_2_prog.drop 854)
            ⟨854, [.null, .i32 16609104, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000, .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null, .i64 0, .i64 col, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hDg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiTopHooks 259 TextKt_Text_2_prog 855 (TextKt_Text_2_prog.drop 855)
          ⟨855, [.ext (.textStyle (if col == m3csColorUnspecified then styleCol else col) 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨os, []⟩, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastBasicTextColor := some (if col == m3csColorUnspecified then styleCol else col), lastBasicTextProducerColor := none }, ⟨os, []⟩) := by jvm_rfl
      have hA := hAg (m3uiSchemeHeap s).objects
      have hB := hBg jhLink.objects
      have hC := hCg jhLink.objects
      have hD := hDg jhLink.objects
      rcases m3tx_runJvmResFast_tail_exists hD with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp]⟩
      rw [show (354 : Nat) = 347 + 7 from rfl, hA 347]
      rw [show TextKt_Text_2_prog.drop 762 =
        .invokestatic "androidx/compose/material3/TextKt" "rememberTextLinkStyles" m3txRemLinkDesc ::
        TextKt_Text_2_prog.drop 763 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨763, [.heapRef 1], lA, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
        have hstep := m3tx_step_rememberTextLinkStyles_top m3txRemLinkDesc rfl
          ⟨762, [.i32 0, .ext .composer], lA, m3uiSchemeHeap s, hp⟩ 0 (.heapRef 1) endStRem [] rfl hRemRun
        rw [hRemJh] at hstep; exact hstep) rfl]
      rw [show (346 : Nat) = 311 + 35 from rfl, hB 311]
      rw [show TextKt_Text_2_prog.drop 800 =
        .invokestatic "androidx/compose/material3/TextKt" "createTextWithLinkStyles" m3txCreateLinkDesc ::
        TextKt_Text_2_prog.drop 801 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨801, [.ext (.annotatedString aId)], lB, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_createTextWithLinkStyles_top m3txCreateLinkDesc rfl
          ⟨800, [.heapRef 1, .ext (.annotatedString aId)], lB, ⟨jhLink.objects, []⟩, hp⟩
          (.ext (.annotatedString aId)) (.heapRef 1) (.ext (.annotatedString aId)) [] rfl
          (m3tx_execCreateTextWithLinkStyles_eq aId (.heapRef 1) hp jhLink.objects)) rfl]
      rw [show (310 : Nat) = 260 + 50 from rfl, hC 260]
      rw [show TextKt_Text_2_prog.drop 854 =
        .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
        TextKt_Text_2_prog.drop 855 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨855, [.ext (.textStyle (if col == m3csColorUnspecified then styleCol else col) 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_textStyle_merge_top m3txTextStyleMergeDesc rfl 854 col styleCol 0 0
          .null 16609104 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
          .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
          [.ext (.modifier none false false false false), .ext (.annotatedString aId)] lC ⟨jhLink.objects, []⟩ hp) rfl]
      exact hT
    have hTailSty : ∃ endSt,
        runJvmResFast m3uiTopHooks 326 TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 styleCol], l3Sty, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some (if styleCol == m3csColorUnspecified then styleCol else styleCol) := by
      let lA := (setLocal (setLocal l3Sty 31 (.i64 styleCol)) 29 (.i64 styleCol))
      let lB := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l3Sty 31 (.i64 styleCol)) 29 (.i64 styleCol)) 31 (.heapRef 1)) 34 (.ext .composer)) 35 (.i32 0)) 36 (.i32 0)) 37 (.ext .composerEmpty)) 38 (.i32 0)) 39 (.i32 0))
      let lC := (setLocal (setLocal (setLocal (setLocal lB 40 (.ext (.annotatedString aId))) 33 (.ext (.annotatedString aId))) 32 (.ext (.annotatedString aId))) 33 (.i32 0x80000000))
      have hAg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 7) TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 styleCol], l3Sty, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 762 (TextKt_Text_2_prog.drop 762)
            ⟨762, [.i32 0, .ext .composer], lA, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hBg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 35) TextKt_Text_2_prog 763 (TextKt_Text_2_prog.drop 763)
          ⟨763, [.heapRef 1], lA, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 800 (TextKt_Text_2_prog.drop 800)
            ⟨800, [.heapRef 1, .ext (.annotatedString aId)], lB, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hCg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 50) TextKt_Text_2_prog 801 (TextKt_Text_2_prog.drop 801)
          ⟨801, [.ext (.annotatedString aId)], lB, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 854 (TextKt_Text_2_prog.drop 854)
            ⟨854, [.null, .i32 16609104, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000, .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null, .i64 0, .i64 styleCol, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hDg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiTopHooks 231 TextKt_Text_2_prog 855 (TextKt_Text_2_prog.drop 855)
          ⟨855, [.ext (.textStyle (if styleCol == m3csColorUnspecified then styleCol else styleCol) 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨os, []⟩, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastBasicTextColor := some (if styleCol == m3csColorUnspecified then styleCol else styleCol), lastBasicTextProducerColor := none }, ⟨os, []⟩) := by jvm_rfl
      have hA := hAg (m3uiSchemeHeap s).objects
      have hB := hBg jhLink.objects
      have hC := hCg jhLink.objects
      have hD := hDg jhLink.objects
      rcases m3tx_runJvmResFast_tail_exists hD with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp]⟩
      rw [show (326 : Nat) = 319 + 7 from rfl, hA 319]
      rw [show TextKt_Text_2_prog.drop 762 =
        .invokestatic "androidx/compose/material3/TextKt" "rememberTextLinkStyles" m3txRemLinkDesc ::
        TextKt_Text_2_prog.drop 763 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨763, [.heapRef 1], lA, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
        have hstep := m3tx_step_rememberTextLinkStyles_top m3txRemLinkDesc rfl
          ⟨762, [.i32 0, .ext .composer], lA, m3uiSchemeHeap s, hp⟩ 0 (.heapRef 1) endStRem [] rfl hRemRun
        rw [hRemJh] at hstep; exact hstep) rfl]
      rw [show (318 : Nat) = 283 + 35 from rfl, hB 283]
      rw [show TextKt_Text_2_prog.drop 800 =
        .invokestatic "androidx/compose/material3/TextKt" "createTextWithLinkStyles" m3txCreateLinkDesc ::
        TextKt_Text_2_prog.drop 801 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨801, [.ext (.annotatedString aId)], lB, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_createTextWithLinkStyles_top m3txCreateLinkDesc rfl
          ⟨800, [.heapRef 1, .ext (.annotatedString aId)], lB, ⟨jhLink.objects, []⟩, hp⟩
          (.ext (.annotatedString aId)) (.heapRef 1) (.ext (.annotatedString aId)) [] rfl
          (m3tx_execCreateTextWithLinkStyles_eq aId (.heapRef 1) hp jhLink.objects)) rfl]
      rw [show (282 : Nat) = 232 + 50 from rfl, hC 232]
      rw [show TextKt_Text_2_prog.drop 854 =
        .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
        TextKt_Text_2_prog.drop 855 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨855, [.ext (.textStyle (if styleCol == m3csColorUnspecified then styleCol else styleCol) 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_textStyle_merge_top m3txTextStyleMergeDesc rfl 854 styleCol styleCol 0 0
          .null 16609104 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
          .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
          [.ext (.modifier none false false false false), .ext (.annotatedString aId)] lC ⟨jhLink.objects, []⟩ hp) rfl]
      exact hT
    have hTailLoc : ∃ endSt,
        runJvmResFast m3uiTopHooks 304 TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 localFg], l3Loc, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some (if localFg == m3csColorUnspecified then styleCol else localFg) := by
      let lA := (setLocal (setLocal l3Loc 31 (.i64 localFg)) 29 (.i64 localFg))
      let lB := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l3Loc 31 (.i64 localFg)) 29 (.i64 localFg)) 31 (.heapRef 1)) 34 (.ext .composer)) 35 (.i32 0)) 36 (.i32 0)) 37 (.ext .composerEmpty)) 38 (.i32 0)) 39 (.i32 0))
      let lC := (setLocal (setLocal (setLocal (setLocal lB 40 (.ext (.annotatedString aId))) 33 (.ext (.annotatedString aId))) 32 (.ext (.annotatedString aId))) 33 (.i32 0x80000000))
      have hAg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 7) TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 localFg], l3Loc, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 762 (TextKt_Text_2_prog.drop 762)
            ⟨762, [.i32 0, .ext .composer], lA, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hBg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 35) TextKt_Text_2_prog 763 (TextKt_Text_2_prog.drop 763)
          ⟨763, [.heapRef 1], lA, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 800 (TextKt_Text_2_prog.drop 800)
            ⟨800, [.heapRef 1, .ext (.annotatedString aId)], lB, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hCg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 50) TextKt_Text_2_prog 801 (TextKt_Text_2_prog.drop 801)
          ⟨801, [.ext (.annotatedString aId)], lB, ⟨os, []⟩, hp⟩ =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 854 (TextKt_Text_2_prog.drop 854)
            ⟨854, [.null, .i32 16609104, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000, .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null, .i64 0, .i64 localFg, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨os, []⟩, hp⟩ := by jvm_rfl
      have hDg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiTopHooks 209 TextKt_Text_2_prog 855 (TextKt_Text_2_prog.drop 855)
          ⟨855, [.ext (.textStyle (if localFg == m3csColorUnspecified then styleCol else localFg) 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨os, []⟩, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastBasicTextColor := some (if localFg == m3csColorUnspecified then styleCol else localFg), lastBasicTextProducerColor := none }, ⟨os, []⟩) := by jvm_rfl
      have hA := hAg (m3uiSchemeHeap s).objects
      have hB := hBg jhLink.objects
      have hC := hCg jhLink.objects
      have hD := hDg jhLink.objects
      rcases m3tx_runJvmResFast_tail_exists hD with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp]⟩
      rw [show (304 : Nat) = 297 + 7 from rfl, hA 297]
      rw [show TextKt_Text_2_prog.drop 762 =
        .invokestatic "androidx/compose/material3/TextKt" "rememberTextLinkStyles" m3txRemLinkDesc ::
        TextKt_Text_2_prog.drop 763 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨763, [.heapRef 1], lA, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
        have hstep := m3tx_step_rememberTextLinkStyles_top m3txRemLinkDesc rfl
          ⟨762, [.i32 0, .ext .composer], lA, m3uiSchemeHeap s, hp⟩ 0 (.heapRef 1) endStRem [] rfl hRemRun
        rw [hRemJh] at hstep; exact hstep) rfl]
      rw [show (296 : Nat) = 261 + 35 from rfl, hB 261]
      rw [show TextKt_Text_2_prog.drop 800 =
        .invokestatic "androidx/compose/material3/TextKt" "createTextWithLinkStyles" m3txCreateLinkDesc ::
        TextKt_Text_2_prog.drop 801 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨801, [.ext (.annotatedString aId)], lB, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_createTextWithLinkStyles_top m3txCreateLinkDesc rfl
          ⟨800, [.heapRef 1, .ext (.annotatedString aId)], lB, ⟨jhLink.objects, []⟩, hp⟩
          (.ext (.annotatedString aId)) (.heapRef 1) (.ext (.annotatedString aId)) [] rfl
          (m3tx_execCreateTextWithLinkStyles_eq aId (.heapRef 1) hp jhLink.objects)) rfl]
      rw [show (260 : Nat) = 210 + 50 from rfl, hC 210]
      rw [show TextKt_Text_2_prog.drop 854 =
        .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
        TextKt_Text_2_prog.drop 855 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨855, [.ext (.textStyle (if localFg == m3csColorUnspecified then styleCol else localFg) 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], lC, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
        (m3tx_step_textStyle_merge_top m3txTextStyleMergeDesc rfl 854 localFg styleCol 0 0
          .null 16609104 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
          .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
          [.ext (.modifier none false false false false), .ext (.annotatedString aId)] lC ⟨jhLink.objects, []⟩ hp) rfl]
      exact hT
    have hJumpColg (os : Array (HeapObj M3uiExt)) (cmpRes : UInt32) (hcr : cmpRes = 4294967295 ∨ cmpRes = 1) (k : Nat) :
        runJvmResFast m3uiTopHooks (k + 6) TextKt_Text_2_prog 691 (TextKt_Text_2_prog.drop 691)
          ⟨691, [.i32 cmpRes], l1, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 col], l1, ⟨os, []⟩, hp⟩ := by
      rcases hcr with rfl | rfl <;> jvm_rfl
    have hJumpStyg (os : Array (HeapObj M3uiExt)) (cmpRes : UInt32) (hcr : cmpRes = 4294967295 ∨ cmpRes = 1) (k : Nat) :
        runJvmResFast m3uiTopHooks (k + 11) TextKt_Text_2_prog 718 (TextKt_Text_2_prog.drop 718)
          ⟨718, [.i32 cmpRes], l2, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 styleCol], l3Sty, ⟨os, []⟩, hp⟩ := by
      rcases hcr with rfl | rfl <;> jvm_rfl
    have hJumpLocg (os : Array (HeapObj M3uiExt)) (k : Nat) :
        runJvmResFast m3uiTopHooks (k + 33) TextKt_Text_2_prog 718 (TextKt_Text_2_prog.drop 718)
          ⟨718, [.i32 0], l2, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 755 (TextKt_Text_2_prog.drop 755)
          ⟨755, [.i64 localFg], l3Loc, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have hJumpCol := hJumpColg (m3uiSchemeHeap s).objects
    have hJumpSty := hJumpStyg (m3uiSchemeHeap s).objects
    have hJumpLoc := hJumpLocg (m3uiSchemeHeap s).objects
    have hstep1 := m3tx_step_lcmp m3uiTopHooks 690 col [] l1 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    have hstep2 := m3tx_step_lcmp m3uiTopHooks 717 styleCol [] l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp
    have hmain : ∃ endSt,
        runJvmResFast m3uiTopHooks 800 TextKt_Text_2_prog 0 TextKt_Text_2_prog st0 = some (.unit, endSt) ∧
        endSt.heap.lastBasicTextColor = some expected := by
      rcases m3tx_lcmp_cases col with ⟨hlt, hne⟩ | hEq | ⟨hlt, hne⟩
      · rcases hTailCol with ⟨es, hT, hB⟩
        refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hne]⟩
        rw [show (800 : Nat) = 361 + 439 from rfl, h1 361]
        rw [show TextKt_Text_2_prog.drop 690 = .lcmp :: TextKt_Text_2_prog.drop 691 from rfl]
        rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨691, [.i32 4294967295], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hne, hlt]) rfl]
        rw [show (360 : Nat) = 354 + 6 from rfl, hJumpCol 4294967295 (Or.inl rfl) 354]
        exact hT
      · rcases m3tx_lcmp_cases styleCol with ⟨hltS, hneS⟩ | hEqS | ⟨hltS, hneS⟩
        · rcases hTailSty with ⟨es, hT, hB⟩
          refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hEq, hneS]⟩
          rw [show (800 : Nat) = 361 + 439 from rfl, h1 361]
          rw [show TextKt_Text_2_prog.drop 690 = .lcmp :: TextKt_Text_2_prog.drop 691 from rfl]
          rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨691, [.i32 0], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hEq]) rfl]
          rw [show (360 : Nat) = 338 + 22 from rfl, hmid 338]
          rw [show TextKt_Text_2_prog.drop 717 = .lcmp :: TextKt_Text_2_prog.drop 718 from rfl]
          rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨718, [.i32 4294967295], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep2]; simp [hneS, hltS]) rfl]
          rw [show (337 : Nat) = 326 + 11 from rfl, hJumpSty 4294967295 (Or.inl rfl) 326]
          exact hT
        · rcases hTailLoc with ⟨es, hT, hB⟩
          refine ⟨es, ?_, by
            rw [hB]
            simp only [expected, m3txResolveTextColor, m3csColorUnspecified, hEq, hEqS, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
            by_cases hfg : localFg = 16 <;> simp [hfg]⟩
          rw [show (800 : Nat) = 361 + 439 from rfl, h1 361]
          rw [show TextKt_Text_2_prog.drop 690 = .lcmp :: TextKt_Text_2_prog.drop 691 from rfl]
          rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨691, [.i32 0], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hEq]) rfl]
          rw [show (360 : Nat) = 338 + 22 from rfl, hmid 338]
          rw [show TextKt_Text_2_prog.drop 717 = .lcmp :: TextKt_Text_2_prog.drop 718 from rfl]
          rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨718, [.i32 0], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep2]; simp [hEqS]) rfl]
          rw [show (337 : Nat) = 304 + 33 from rfl, hJumpLoc 304]
          exact hT
        · rcases hTailSty with ⟨es, hT, hB⟩
          refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hEq, hneS]⟩
          rw [show (800 : Nat) = 361 + 439 from rfl, h1 361]
          rw [show TextKt_Text_2_prog.drop 690 = .lcmp :: TextKt_Text_2_prog.drop 691 from rfl]
          rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨691, [.i32 0], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hEq]) rfl]
          rw [show (360 : Nat) = 338 + 22 from rfl, hmid 338]
          rw [show TextKt_Text_2_prog.drop 717 = .lcmp :: TextKt_Text_2_prog.drop 718 from rfl]
          rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨718, [.i32 1], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep2]; simp [hneS, hltS]) rfl]
          rw [show (337 : Nat) = 326 + 11 from rfl, hJumpSty 1 (Or.inr rfl) 326]
          exact hT
      · rcases hTailCol with ⟨es, hT, hB⟩
        refine ⟨es, ?_, by rw [hB]; simp [expected, m3txResolveTextColor, m3csColorUnspecified, hne]⟩
        rw [show (800 : Nat) = 361 + 439 from rfl, h1 361]
        rw [show TextKt_Text_2_prog.drop 690 = .lcmp :: TextKt_Text_2_prog.drop 691 from rfl]
        rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨691, [.i32 1], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep1]; simp [hne, hlt]) rfl]
        rw [show (360 : Nat) = 354 + 6 from rfl, hJumpCol 1 (Or.inr rfl) 354]
        exact hT
    rcases hmain with ⟨es, hR, hB⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, hB⟩
  · have hsg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiTopHooks 400 TextKt_Text_2_prog 0 TextKt_Text_2_prog
        (initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
          (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
          (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
          (24, .i32 0), (25, .i32 0), (26, .i32 0)] (.i32 0) (m3txSkipHeap false) ⟨os, []⟩)).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, ⟨os, []⟩) := by jvm_rfl
    have hs := hsg (m3uiSchemeHeap s).objects
    rcases m3tx_runJvmResFast_tail_exists hs with ⟨es, hS, hHpS, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

/-! ### 5. `Text_1`, `Text_3` (`ColorProducer` Overloads) & `Text_4..7` (Deprecated Delegators) -/

theorem m3tx_textKt_Text_1_equiv (txt : String) (pCol styleCol : UInt64) :
    let hp := m3txExecHeap 0
    (∃ endSt,
      runJvmRes m3uiBaseHooks 650 TextKt_Text_1_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.colorProducer pCol)),
          (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
          (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
          (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)),
          (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastBasicTextColor = some styleCol ∧
      endSt.heap.lastBasicTextProducerColor = some pCol) ∧
    (∃ endStS,
      runJvmRes m3uiBaseHooks 380 TextKt_Text_1_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.colorProducer pCol)),
          (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
          (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
          (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)),
          (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] {} (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp
  constructor
  · let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .str txt), (1, .ext (.colorProducer pCol)),
      (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
      (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
      (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)),
      (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] (.i32 0) hp {}
    let lM := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 21 (.ext .composer)) 25 (.i32 0)) 26 (.i32 0)) 25 (.i32 2)) 25 (.i32 18)) 25 (.i32 146)) 25 (.i32 1170)) 25 (.i32 9362)) 25 (.i32 74898)) 25 (.i32 599186)) 25 (.i32 4793490)) 25 (.i32 38347922)) 25 (.i32 306783378)) 26 (.i32 2)) 26 (.i32 18)) 26 (.i32 146)) 26 (.i32 1170)) 26 (.i32 9362)) 26 (.i32 74898)) 26 (.i32 599186)) 26 (.i32 4793490)) 27 (.i32 0x80000000))
    have hPre (k : Nat) : runJvmResFast m3uiBaseHooks (k + 431) TextKt_Text_1_prog 0 TextKt_Text_1_prog st0 =
        runJvmResFast m3uiBaseHooks k TextKt_Text_1_prog 632 (TextKt_Text_1_prog.drop 632)
          ⟨632, [.null, .i32 16609105, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000,
                 .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null,
                 .i64 0, .i64 0, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .str txt],
            lM, {}, hp⟩ := by jvm_rfl
    have hPost : (runJvmResFast m3uiBaseHooks 218 TextKt_Text_1_prog 633 (TextKt_Text_1_prog.drop 633)
        ⟨633, [.ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .str txt],
          lM, {}, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastBasicTextColor := some styleCol, lastBasicTextProducerColor := some pCol }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists hPost with ⟨es, hT, hHp, _⟩
    refine ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp], by rw [hHp]⟩
    change runJvmResFast m3uiBaseHooks 650 TextKt_Text_1_prog 0 TextKt_Text_1_prog st0 = _
    rw [show (650 : Nat) = 219 + 431 from rfl, hPre 219]
    rw [show TextKt_Text_1_prog.drop 632 =
      .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
      TextKt_Text_1_prog.drop 633 from rfl]
    rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨633, [.ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .str txt], lM, {}, hp⟩) rfl (by intro h; cases h)
      (m3tx_step_textStyle_merge_base m3txTextStyleMergeDesc rfl 632 0 styleCol 0 0
        .null 16609105 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
        .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
        [.ext (.modifier none false false false false), .str txt] lM {} hp) rfl]
    exact hT
  · have h : (runJvmResFast m3uiBaseHooks 380 TextKt_Text_1_prog 0 TextKt_Text_1_prog
        (initJvmState [(0, .str txt), (1, .ext (.colorProducer pCol)),
          (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
          (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
          (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)),
          (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] (.i32 0) (m3txSkipHeap false) {})).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3tx_textKt_Text_3_equiv (s : M3csColorScheme48) (aId : Nat) (pCol styleCol : UInt64) :
    let hp := m3txExecHeap 0
    (∃ endSt,
      runJvmRes m3uiTopHooks 720 TextKt_Text_3_prog
        (m3uiInitState [(0, .ext (.annotatedString aId)), (1, .ext (.colorProducer pCol)),
          (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
          (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
          (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null),
          (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastBasicTextColor = some styleCol ∧
      endSt.heap.lastBasicTextProducerColor = some pCol) ∧
    (∃ endStS,
      runJvmRes m3uiTopHooks 400 TextKt_Text_3_prog
        (m3uiInitState [(0, .ext (.annotatedString aId)), (1, .ext (.colorProducer pCol)),
          (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
          (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
          (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null),
          (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] (m3uiSchemeHeap s) (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp
  constructor
  · let l0 := (initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.colorProducer pCol)),
      (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
      (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
      (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null),
      (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
      (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
    let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.colorProducer pCol)),
      (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
      (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
      (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null),
      (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
      (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩
    let l1 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l0 22 (.ext .composer)) 26 (.i32 0)) 27 (.i32 0)) 26 (.i32 2)) 26 (.i32 18)) 26 (.i32 146)) 26 (.i32 1170)) 26 (.i32 9362)) 26 (.i32 74898)) 26 (.i32 599186)) 26 (.i32 4793490)) 26 (.i32 38347922)) 26 (.i32 306783378)) 27 (.i32 2)) 27 (.i32 18)) 27 (.i32 146)) 27 (.i32 1170)) 27 (.i32 9362)) 27 (.i32 74898)) 27 (.i32 599186)) 27 (.i32 4793490)) 27 (.i32 38347922))
    let l2 := (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1 28 (.heapRef 1)) 31 (.ext .composer)) 32 (.i32 0)) 33 (.i32 0)) 34 (.ext .composerEmpty)) 35 (.i32 0)) 36 (.i32 0))
    let l3 := (setLocal (setLocal (setLocal (setLocal l2 37 (.ext (.annotatedString aId))) 30 (.ext (.annotatedString aId))) 29 (.ext (.annotatedString aId))) 30 (.i32 0x80000000))
    rcases m3tx_execRememberTextLinkStyles_miss s hp rfl rfl rfl 0 with ⟨endStRem, hRemRun, hRemJh⟩
    let jhLink : JvmHeap M3uiExt :=
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
         .instance "androidx/compose/ui/text/TextLinkStyles" [("style", .heapRef 2)],
         .instance "androidx/compose/ui/text/SpanStyle" [("color", .i64 s.primary)]], []⟩
    have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 422) TextKt_Text_3_prog 0 TextKt_Text_3_prog
        (initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.colorProducer pCol)),
          (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
          (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
          (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null),
          (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) hp ⟨os, []⟩) =
        runJvmResFast m3uiTopHooks k TextKt_Text_3_prog 668 (TextKt_Text_3_prog.drop 668)
          ⟨668, [.i32 0, .ext .composer], l1, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h2g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 35) TextKt_Text_3_prog 669 (TextKt_Text_3_prog.drop 669)
        ⟨669, [.heapRef 1], l1, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiTopHooks k TextKt_Text_3_prog 706 (TextKt_Text_3_prog.drop 706)
          ⟨706, [.heapRef 1, .ext (.annotatedString aId)], l2, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h3g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 50) TextKt_Text_3_prog 707 (TextKt_Text_3_prog.drop 707)
        ⟨707, [.ext (.annotatedString aId)], l2, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiTopHooks k TextKt_Text_3_prog 760 (TextKt_Text_3_prog.drop 760)
          ⟨760, [.null, .i32 16609105, .null, .null, .i32 0, .i32 0, .null, .null, .i64 0, .i32 0, .i32 0x80000000, .null, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .null, .null, .null, .null, .i64 0, .i64 0, .ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], l3, ⟨os, []⟩, hp⟩ := by jvm_rfl
    have h4g (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiTopHooks 210 TextKt_Text_3_prog 761 (TextKt_Text_3_prog.drop 761)
        ⟨761, [.ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], l3, ⟨os, []⟩, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastBasicTextColor := some styleCol, lastBasicTextProducerColor := some pCol }, ⟨os, []⟩) := by jvm_rfl
    have h1 := h1g (m3uiSchemeHeap s).objects
    have h2 := h2g jhLink.objects
    have h3 := h3g jhLink.objects
    have h4 := h4g jhLink.objects
    rcases m3tx_runJvmResFast_tail_exists h4 with ⟨es, hT, hHp, _⟩
    refine ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp], by rw [hHp]⟩
    change runJvmResFast m3uiTopHooks 720 TextKt_Text_3_prog 0 TextKt_Text_3_prog st0 = _
    rw [show (720 : Nat) = 298 + 422 from rfl, h1 298]
    rw [show TextKt_Text_3_prog.drop 668 =
      .invokestatic "androidx/compose/material3/TextKt" "rememberTextLinkStyles" m3txRemLinkDesc ::
      TextKt_Text_3_prog.drop 669 from rfl]
    rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨669, [.heapRef 1], l1, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h) (by
      have hstep := m3tx_step_rememberTextLinkStyles_top m3txRemLinkDesc rfl
        ⟨668, [.i32 0, .ext .composer], l1, m3uiSchemeHeap s, hp⟩ 0 (.heapRef 1) endStRem [] rfl hRemRun
      rw [hRemJh] at hstep; exact hstep) rfl]
    rw [show (297 : Nat) = 262 + 35 from rfl, h2 262]
    rw [show TextKt_Text_3_prog.drop 706 =
      .invokestatic "androidx/compose/material3/TextKt" "createTextWithLinkStyles" m3txCreateLinkDesc ::
      TextKt_Text_3_prog.drop 707 from rfl]
    rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨707, [.ext (.annotatedString aId)], l2, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
      (m3tx_step_createTextWithLinkStyles_top m3txCreateLinkDesc rfl
        ⟨706, [.heapRef 1, .ext (.annotatedString aId)], l2, ⟨jhLink.objects, []⟩, hp⟩
        (.ext (.annotatedString aId)) (.heapRef 1) (.ext (.annotatedString aId)) [] rfl
        (m3tx_execCreateTextWithLinkStyles_eq aId (.heapRef 1) hp jhLink.objects)) rfl]
    rw [show (261 : Nat) = 211 + 50 from rfl, h3 211]
    rw [show TextKt_Text_3_prog.drop 760 =
      .invokestatic "androidx/compose/ui/text/TextStyle" "merge-dA7vx0o$default" m3txTextStyleMergeDesc ::
      TextKt_Text_3_prog.drop 761 from rfl]
    rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨761, [.ext (.textStyle styleCol 0), .ext (.modifier none false false false false), .ext (.annotatedString aId)], l3, ⟨jhLink.objects, []⟩, hp⟩) rfl (by intro h; cases h)
      (m3tx_step_textStyle_merge_top m3txTextStyleMergeDesc rfl 760 0 styleCol 0 0
        .null 16609105 .null .null (.i32 0) (.i32 0) .null .null (.i64 0) (.i32 0) (.i32 0x80000000)
        .null .null .null (.i64 0) .null .null .null (.i64 0) .null .null .null .null .null
        [.ext (.modifier none false false false false), .ext (.annotatedString aId)] l3 ⟨jhLink.objects, []⟩ hp) rfl]
    exact hT
  · have hsg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiTopHooks 400 TextKt_Text_3_prog 0 TextKt_Text_3_prog
        (initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.colorProducer pCol)),
          (2, .ext (.modifier none false false false false)), (3, .null), (4, .i64 0), (6, .null),
          (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1),
          (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null),
          (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) (m3txSkipHeap false) ⟨os, []⟩)).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, ⟨os, []⟩) := by jvm_rfl
    have hs := hsg (m3uiSchemeHeap s).objects
    rcases m3tx_runJvmResFast_tail_exists hs with ⟨es, hS, hHpS, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

theorem m3tx_textKt_Text_4_equiv (col styleCol : UInt64) :
    let hp := m3txExecHeap 0
    (∃ endSt,
      runJvmRes m3uiTopHooks 650 TextKt_Text_4_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastDelegatedColor = some col ∧
      endSt.heap.lastDelegatedTextStyle = some styleCol ∧
      endSt.heap.lastDelegatedChanged = some 306785426 ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiTopHooks 400 TextKt_Text_4_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] {} (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp
  constructor
  · have h : (runJvmResFast m3uiTopHooks 650 TextKt_Text_4_prog 0 TextKt_Text_4_prog
        (initJvmState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] (.i32 0) hp {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastDelegatedColor := some col, lastDelegatedTextStyle := some styleCol, lastDelegatedChanged := some 306785426, lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩
  · have h : (runJvmResFast m3uiTopHooks 400 TextKt_Text_4_prog 0 TextKt_Text_4_prog
        (initJvmState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] (.i32 0) (m3txSkipHeap false) {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3tx_textKt_Text_5_equiv (col styleCol : UInt64) :
    let hp := m3txExecHeap 0
    (∃ endSt,
      runJvmRes m3uiTopHooks 650 TextKt_Text_5_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer), (23, .i32 0), (24, .i32 0), (25, .i32 0)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastDelegatedColor = some col ∧
      endSt.heap.lastDelegatedTextStyle = some styleCol ∧
      endSt.heap.lastDelegatedChanged = some 306785426 ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiTopHooks 400 TextKt_Text_5_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer), (23, .i32 0), (24, .i32 0), (25, .i32 0)] {} (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp
  constructor
  · have h : (runJvmResFast m3uiTopHooks 650 TextKt_Text_5_prog 0 TextKt_Text_5_prog
        (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer), (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) hp {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastDelegatedColor := some col, lastDelegatedTextStyle := some styleCol, lastDelegatedChanged := some 306785426, lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩
  · have h : (runJvmResFast m3uiTopHooks 400 TextKt_Text_5_prog 0 TextKt_Text_5_prog
        (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .i32 1), (19, .ext .inlineMap), (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer), (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) (m3txSkipHeap false) {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3tx_textKt_Text_6_equiv (col styleCol : UInt64) :
    let hp := m3txExecHeap 0
    (∃ endSt,
      runJvmRes m3uiTopHooks 650 TextKt_Text_6_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .null), (19, .ext (.textStyle styleCol 0)), (20, .ext .composer), (21, .i32 0), (22, .i32 0), (23, .i32 0)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastDelegatedColor = some col ∧
      endSt.heap.lastDelegatedTextStyle = some styleCol ∧
      endSt.heap.lastDelegatedChanged = some 306782354 ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiTopHooks 400 TextKt_Text_6_prog (m3uiInitState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .null), (19, .ext (.textStyle styleCol 0)), (20, .ext .composer), (21, .i32 0), (22, .i32 0), (23, .i32 0)] {} (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp
  constructor
  · have h : (runJvmResFast m3uiTopHooks 650 TextKt_Text_6_prog 0 TextKt_Text_6_prog
        (initJvmState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .null), (19, .ext (.textStyle styleCol 0)), (20, .ext .composer), (21, .i32 0), (22, .i32 0), (23, .i32 0)] (.i32 0) hp {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastDelegatedColor := some col, lastDelegatedTextStyle := some styleCol, lastDelegatedChanged := some 306782354, lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩
  · have h : (runJvmResFast m3uiTopHooks 400 TextKt_Text_6_prog 0 TextKt_Text_6_prog
        (initJvmState [(0, .str "hi"), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .null), (19, .ext (.textStyle styleCol 0)), (20, .ext .composer), (21, .i32 0), (22, .i32 0), (23, .i32 0)] (.i32 0) (m3txSkipHeap false) {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

theorem m3tx_textKt_Text_7_equiv (col styleCol : UInt64) :
    let hp := m3txExecHeap 0
    (∃ endSt,
      runJvmRes m3uiTopHooks 650 TextKt_Text_7_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .ext .inlineMap), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] {} hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastDelegatedColor = some col ∧
      endSt.heap.lastDelegatedTextStyle = some styleCol ∧
      endSt.heap.lastDelegatedChanged = some 306782354 ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiTopHooks 400 TextKt_Text_7_prog (m3uiInitState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .ext .inlineMap), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] {} (m3txSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp
  constructor
  · have h : (runJvmResFast m3uiTopHooks 650 TextKt_Text_7_prog 0 TextKt_Text_7_prog
        (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .ext .inlineMap), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] (.i32 0) hp {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastDelegatedColor := some col, lastDelegatedTextStyle := some styleCol, lastDelegatedChanged := some 306782354, lastContentInvoked := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp], by rw [hHp], by rw [hHp]⟩
  · have h : (runJvmResFast m3uiTopHooks 400 TextKt_Text_7_prog 0 TextKt_Text_7_prog
        (initJvmState [(0, .ext (.annotatedString 0)), (1, .ext (.modifier none false false false false)), (2, .i64 col), (4, .i64 0), (6, .null), (7, .null), (8, .null), (9, .i64 0), (11, .null), (12, .null), (13, .i64 0), (15, .i32 1), (16, .i32 1), (17, .i32 100), (18, .ext .inlineMap), (19, .null), (20, .ext (.textStyle styleCol 0)), (21, .ext .composer), (22, .i32 0), (23, .i32 0), (24, .i32 0)] (.i32 0) (m3txSkipHeap false) {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3txSkipHeap false with lastSkipped := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

private theorem m3tx_step_indyn_updText0 (st : JvmState M3uiExt M3uiHeap)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt))
    (hstk : st.stack = a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21 :: rest) :
    stepInstr m3uiBaseHooks (.invokedynamic "LambdaMetafactory" m3uiIndynUpdText0Arg m3uiIndynUpdText0Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_Nvy7gAk$lambda$1") :: rest }) := by
  cases st with | mk pc stk locs jh hp => dsimp only at hstk; subst hstk; jvm_rfl

private theorem m3tx_step_indyn_updText2 (st : JvmState M3uiExt M3uiHeap)
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt))
    (hstk : st.stack = a1::a2::a3::a4::a5::a6::a7::a8::a9::a10::a11::a12::a13::a14::a15::a16::a17::a18::a19::a20::a21::a22 :: rest) :
    stepInstr m3uiTopHooks (.invokedynamic "LambdaMetafactory" m3uiIndynUpdText2Arg m3uiIndynUpdText2Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Text_Z58ophY$lambda$3") :: rest }) := by
  cases st with | mk pc stk locs jh hp => dsimp only at hstk; subst hstk; jvm_rfl

/-- Real lifted `TextKt.Text-Nvy7gAk` (`String`) and `TextKt.Text-Z58ophY` (`AnnotatedString`) with
    `hasEndRestartScope = true`: exercises the non-null `endRestartGroup()` branch and verifies
    `ScopeUpdateScope.updateScope(...)` registration on BOTH primary `Text` composables! -/
theorem m3tx_text_updateScope_equiv (s : M3csColorScheme48) (txt : String) (aId : Nat)
    (col styleCol : UInt64) :
    let hp := m3txSkipHeap true
    (∃ endSt0,
      runJvmRes m3uiBaseHooks 450 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 col),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] {} hp) = some (.unit, endSt0) ∧
      endSt0.heap.lastSkipped = true ∧
      endSt0.heap.lastUpdateScopeCalled = true) ∧
    (∃ endSt2,
      runJvmRes m3uiTopHooks 460 TextKt_Text_2_prog
        (m3uiInitState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
          (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
          (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
          (24, .i32 0), (25, .i32 0), (26, .i32 0)] (m3uiSchemeHeap s) hp) = some (.unit, endSt2) ∧
      endSt2.heap.lastSkipped = true ∧
      endSt2.heap.lastUpdateScopeCalled = true) := by
  intro hp
  constructor
  · let st0 : JvmState M3uiExt M3uiHeap := initJvmState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 col),
      (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
      (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
      (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
      (23, .i32 0), (24, .i32 0), (25, .i32 0)] (.i32 0) hp {}
    let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      22 (.ext .composer)) 26 (.i32 0)) 27 (.i32 0)) 26 (.i32 2)) 26 (.i32 18)) 26 (.i32 146)) 26 (.i32 1170))
      26 (.i32 9362)) 26 (.i32 74898)) 26 (.i32 599186)) 26 (.i32 4793490)) 26 (.i32 38347922)) 26 (.i32 306783378))
      27 (.i32 2)) 27 (.i32 18)) 27 (.i32 146)) 27 (.i32 1170)) 27 (.i32 9362)) 27 (.i32 74898)) 27 (.i32 599186)) 27 (.i32 4793490)
    have h1 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 344) TextKt_Text_prog 0 TextKt_Text_prog st0 =
        runJvmResFast m3uiBaseHooks k TextKt_Text_prog 811 (TextKt_Text_prog.drop 811)
          ⟨811, [.i32 0, .i32 0, .i32 0, .ext (.textStyle styleCol 0), .null, .i32 1, .i32 100, .i32 1, .i32 1,
                 .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 col,
                 .ext (.modifier none false false false false), .str txt, .ext .scopeUpdateScope],
           l1, {}, { hp with lastSkipped := true }⟩ := by jvm_rfl
    have h2 : (runJvmResFast m3uiBaseHooks 105 TextKt_Text_prog 812 (TextKt_Text_prog.drop 812)
        ⟨812, [.ext (.fn2 "Text_Nvy7gAk$lambda$1"), .ext .scopeUpdateScope], l1, {}, { hp with lastSkipped := true }⟩).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastSkipped := true, lastUpdateScopeCalled := true }, {}) := by jvm_rfl
    rcases m3tx_runJvmResFast_tail_exists h2 with ⟨es, hT, hHp, _⟩
    refine ⟨es, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp], by rw [hHp]⟩
    change runJvmResFast m3uiBaseHooks 450 TextKt_Text_prog 0 TextKt_Text_prog st0 = _
    rw [show (450 : Nat) = 106 + 344 from rfl, h1 106]
    rw [show TextKt_Text_prog.drop 811 =
      .invokedynamic "LambdaMetafactory" m3uiIndynUpdText0Arg m3uiIndynUpdText0Desc ::
      TextKt_Text_prog.drop 812 from rfl]
    rw [show (106 : Nat) = 105 + 1 from rfl]
    rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨812, [.ext (.fn2 "Text_Nvy7gAk$lambda$1"), .ext .scopeUpdateScope], l1, {}, { hp with lastSkipped := true }⟩)
      rfl (by intro h; cases h)
      (m3tx_step_indyn_updText0 ⟨811, [.i32 0, .i32 0, .i32 0, .ext (.textStyle styleCol 0), .null, .i32 1, .i32 100, .i32 1, .i32 1,
        .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 col,
        .ext (.modifier none false false false false), .str txt, .ext .scopeUpdateScope],
        l1, {}, { hp with lastSkipped := true }⟩
        (.i32 0) (.i32 0) (.i32 0) (.ext (.textStyle styleCol 0)) .null (.i32 1) (.i32 100) (.i32 1) (.i32 1)
        (.i64 0) .null .null (.i64 0) .null .null .null (.i64 0) .null (.i64 col)
        (.ext (.modifier none false false false false)) (.str txt) [.ext .scopeUpdateScope] rfl) rfl]
    exact hT
  · have hgen (objs : Array (HeapObj M3uiExt)) :
        ∃ endSt2,
          runJvmResFast m3uiTopHooks 460 TextKt_Text_2_prog 0 TextKt_Text_2_prog
            (initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
              (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
              (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
              (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
              (24, .i32 0), (25, .i32 0), (26, .i32 0)] (.i32 0) hp ⟨objs, []⟩) = some (.unit, endSt2) ∧
          endSt2.heap.lastSkipped = true ∧
          endSt2.heap.lastUpdateScopeCalled = true := by
      let jh : JvmHeap M3uiExt := ⟨objs, []⟩
      let st0 := initJvmState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
        (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
        (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
        (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
        (24, .i32 0), (25, .i32 0), (26, .i32 0)] (.i32 0) hp jh
      let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
        23 (.ext .composer)) 27 (.i32 0)) 28 (.i32 0)) 27 (.i32 2)) 27 (.i32 18)) 27 (.i32 146)) 27 (.i32 1170))
        27 (.i32 9362)) 27 (.i32 74898)) 27 (.i32 599186)) 27 (.i32 4793490)) 27 (.i32 38347922)) 27 (.i32 306783378))
        28 (.i32 2)) 28 (.i32 18)) 28 (.i32 146)) 28 (.i32 1170)) 28 (.i32 9362)) 28 (.i32 74898)) 28 (.i32 599186)) 28 (.i32 4793490)) 28 (.i32 38347922)
      have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 366) TextKt_Text_2_prog 0 TextKt_Text_2_prog st0 =
          runJvmResFast m3uiTopHooks k TextKt_Text_2_prog 942 (TextKt_Text_2_prog.drop 942)
            ⟨942, [.i32 0, .i32 0, .i32 0, .ext (.textStyle styleCol 0), .null, .ext .inlineMap, .i32 1, .i32 100, .i32 1, .i32 1,
                   .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 col,
                   .ext (.modifier none false false false false), .ext (.annotatedString aId), .ext .scopeUpdateScope],
             l1, jh, { hp with lastSkipped := true }⟩ := by jvm_rfl
      have h2 : (runJvmResFast m3uiTopHooks 93 TextKt_Text_2_prog 943 (TextKt_Text_2_prog.drop 943)
          ⟨943, [.ext (.fn2 "Text_Z58ophY$lambda$3"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.unit, { hp with lastSkipped := true, lastUpdateScopeCalled := true }, jh) := by jvm_rfl
      rcases m3tx_runJvmResFast_tail_exists h2 with ⟨es, hT, hHp, _⟩
      refine ⟨es, ?_, by rw [hHp], by rw [hHp]⟩
      rw [show (460 : Nat) = 94 + 366 from rfl, h1 94]
      rw [show TextKt_Text_2_prog.drop 942 =
        .invokedynamic "LambdaMetafactory" m3uiIndynUpdText2Arg m3uiIndynUpdText2Desc ::
        TextKt_Text_2_prog.drop 943 from rfl]
      rw [show (94 : Nat) = 93 + 1 from rfl]
      rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨943, [.ext (.fn2 "Text_Z58ophY$lambda$3"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩)
        rfl (by intro h; cases h)
        (m3tx_step_indyn_updText2 ⟨942, [.i32 0, .i32 0, .i32 0, .ext (.textStyle styleCol 0), .null, .ext .inlineMap, .i32 1, .i32 100, .i32 1, .i32 1,
          .i64 0, .null, .null, .i64 0, .null, .null, .null, .i64 0, .null, .i64 col,
          .ext (.modifier none false false false false), .ext (.annotatedString aId), .ext .scopeUpdateScope],
          l1, jh, { hp with lastSkipped := true }⟩
          (.i32 0) (.i32 0) (.i32 0) (.ext (.textStyle styleCol 0)) .null (.ext .inlineMap) (.i32 1) (.i32 100) (.i32 1) (.i32 1)
          (.i64 0) .null .null (.i64 0) .null .null .null (.i64 0) .null (.i64 col)
          (.ext (.modifier none false false false false)) (.ext (.annotatedString aId)) [.ext .scopeUpdateScope] rfl) rfl]
      exact hT
    rcases hgen (m3uiSchemeHeap s).objects with ⟨es, hR, hSk, hUpd⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, hSk, hUpd⟩

/-! ### Master Soundness Theorem 3 & End-to-End `Surface`/`Card` → `LocalContentColor` → `Text` WCAG 2.1 AA -/

/-- **Master Soundness Theorem 3 (`m3_text_color_resolution_wiring`)**:
    Executing the REAL lifted `TextKt.Text-Nvy7gAk` (`String`) and `TextKt.Text-Z58ophY` (`AnnotatedString`)
    bytecode directly through Material 3's `takeOrElse` `.lcmp` instructions:
    1. When `color = Color.Unspecified` and `style.color = Color.Unspecified` (including default `color`
       and default `style = LocalTextStyle.current`), BOTH `Text` overloads resolve the rendered
       `BasicText` text color to `LocalContentColor.current` (`localFg`)!
    2. When `color ≠ Color.Unspecified`, BOTH `Text` overloads render with that exact explicit `color`!
    3. When `color = Color.Unspecified` and `style.color ≠ Color.Unspecified`, BOTH `Text` overloads
       render with `style.color`! -/
theorem m3_text_color_resolution_wiring (s : M3csColorScheme48) (txt : String) (aId : Nat)
    (col styleCol localFg : UInt64) :
    let hp := m3txExecHeap localFg
    -- (1) Real lifted Text-Nvy7gAk (String): exact 3-way resolution
    (∃ endStStr,
      runJvmRes m3uiBaseHooks 700 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 col),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .ext (.textStyle styleCol 0)), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 0)] {} hp) = some (.unit, endStStr) ∧
      endStStr.heap.lastBasicTextColor = some (m3txResolveTextColor col styleCol localFg)) ∧
    -- (2) Real lifted Text-Z58ophY (AnnotatedString): exact 3-way resolution + link styles
    (∃ endStAnn,
      runJvmRes m3uiTopHooks 800 TextKt_Text_2_prog
        (m3uiInitState [(0, .ext (.annotatedString aId)), (1, .ext (.modifier none false false false false)),
          (2, .i64 col), (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0),
          (12, .null), (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .ext .inlineMap), (21, .null), (22, .ext (.textStyle styleCol 0)), (23, .ext .composer),
          (24, .i32 0), (25, .i32 0), (26, .i32 0)] (m3uiSchemeHeap s) hp) = some (.unit, endStAnn) ∧
      endStAnn.heap.lastBasicTextColor = some (m3txResolveTextColor col styleCol localFg)) ∧
    -- (3) Default color = Unspecified & default style = LocalTextStyle.current -> LocalContentColor.current
    (∃ endStDef,
      runJvmRes m3uiBaseHooks 700 TextKt_Text_prog
        (m3uiInitState [(0, .str txt), (1, .ext (.modifier none false false false false)), (2, .i64 0),
          (4, .null), (5, .i64 0), (7, .null), (8, .null), (9, .null), (10, .i64 0), (12, .null),
          (13, .null), (14, .i64 0), (16, .i32 1), (17, .i32 1), (18, .i32 100), (19, .i32 1),
          (20, .null), (21, .null), (22, .ext .composer),
          (23, .i32 0), (24, .i32 0), (25, .i32 131076)] {}
          { hp with localTextStyleColor := m3csColorUnspecified }) = some (.unit, endStDef) ∧
      endStDef.heap.lastBasicTextColor = some localFg) :=
  ⟨(m3tx_textKt_Text_equiv txt col styleCol localFg).1,
   (m3tx_textKt_Text_2_equiv s aId col styleCol localFg).1,
   m3tx_textKt_Text_defaultColorStyle_equiv txt localFg⟩

end ExternalDeps.KotlinJvmVerification
