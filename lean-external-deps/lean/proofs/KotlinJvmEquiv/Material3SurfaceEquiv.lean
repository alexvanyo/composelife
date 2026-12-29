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
# Material 3 1.13.0 `SurfaceKt` (22 methods) & `CardKt` (14 methods)

Proves JVM bytecode equivalence for 100% of all 36 lifted methods across:
1. `androidx/compose/material3/SurfaceKt` (19 methods)
2. `androidx/compose/material3/SurfaceKt$Surface$1$3$1` (3 methods)
3. `androidx/compose/material3/CardKt` (14 methods)

and establishes the two end-to-end real-bytecode soundness theorems:
- `m3_surface_color_and_contentColor_wiring`
- `m3_cardDefaults_and_card_color_wiring`
-/

/-! ### 1. Shared Execution Helpers & General Heap Array Lemmas -/

def m3scExecHeap (localFg : UInt64) (localElev : Float32 := i32ToFloat32 0)
    (tonalEn : Bool := true) (density : Float32 := i32ToFloat32 1)
    (cardShadow : Float32 := i32ToFloat32 0)
    (logFn : Float → Float := fun _ => 0.0)
    (copyAlpha : UInt64 → Float32 → UInt64 := fun c _ => c)
    (compOver : UInt64 → UInt64 → UInt64 := fun fg _ => fg) : M3uiHeap :=
  { traceEnabled := false
    shouldExecute := true
    defaultsInvalid := false
    inserting := false
    hasEndRestartScope := false
    tonalElevationEnabled := tonalEn
    themeSchemeAddr := 0
    localContentColor := localFg
    localAbsTonalElevation := localElev
    densityScale := density
    rememberedVal := .ext .composerEmpty
    rippleIsInsetRing := false
    cardShadowElev := cardShadow
    logFn := logFn
    colorCopyAlphaFn := copyAlpha
    compositeOverFn := compOver }

def m3scExecHeapFull (localFg : UInt64) (localElev : Float32) (tonalEn : Bool)
    (density cardShadow : Float32) (logFn : Float → Float)
    (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32)
    (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (lBg : Option UInt64 := none) (lCI : Bool := false) : M3uiHeap :=
  { traceEnabled := false
    shouldExecute := true
    defaultsInvalid := false
    inserting := false
    hasEndRestartScope := false
    tonalElevationEnabled := tonalEn
    themeSchemeAddr := 0
    localContentColor := localFg
    localAbsTonalElevation := localElev
    densityScale := density
    rememberedVal := .ext .composerEmpty
    rippleIsInsetRing := false
    cardShadowElev := cardShadow
    logFn := logFn
    colorCopyAlphaFn := copyAlpha
    compositeOverFn := compOver
    providedContentColor := pCC
    providedAbsElevation := pAE
    lastSurfaceColor := lSC
    lastSurfaceContentColor := lSCC
    lastSurfaceTonalElev := lSTE
    lastBackgroundColor := lBg
    lastContentInvoked := lCI }

def m3scSkipHeap (hasEndScope : Bool := false) : M3uiHeap :=
  { traceEnabled := false
    shouldExecute := false
    defaultsInvalid := false
    inserting := false
    hasEndRestartScope := hasEndScope
    themeSchemeAddr := 0
    rememberedVal := .ext .composerEmpty }

def m3scExpectedSurfaceBg (hp : M3uiHeap) (s : M3csColorScheme48)
    (col : UInt64) (absElev : Float32) : UInt64 :=
  if col == s.surface && hp.tonalElevationEnabled then
    m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev
  else col

def m3scResolveContentColor (hp : M3uiHeap) (s : M3csColorScheme48) (bg : UInt64) : UInt64 :=
  let ccf := m3csContentColorFor48 s bg
  if ccf == m3csColorUnspecified then hp.localContentColor else ccf

theorem m3sc_runJvmResFast_tail_exists {hooks : JvmHooks M3uiExt M3uiHeap} {f pc : Nat}
    {prog tail : List JvmInstr} {st : JvmState M3uiExt M3uiHeap} {ret : JvmVal M3uiExt}
    {hpOut : M3uiHeap} {jhOut : JvmHeap M3uiExt}
    (h : (runJvmResFast hooks f prog pc tail st).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (ret, hpOut, jhOut)) :
    ∃ endSt, runJvmResFast hooks f prog pc tail st = some (ret, endSt) ∧
      endSt.heap = hpOut ∧ endSt.jvmHeap = jhOut := by
  cases hrun : runJvmResFast hooks f prog pc tail st with
  | none => simp [hrun] at h
  | some p =>
    rcases p with ⟨v, es⟩
    simp [hrun] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨es, rfl, rfl, rfl⟩

private theorem m3sc_readScheme48_push (jh : JvmHeap M3uiExt) (obj : HeapObj M3uiExt)
    (s : M3csColorScheme48) (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    m3uiReadScheme48? (jh.alloc obj).2 (.heapRef 0) = some s := by
  have hpos : 0 < jh.objects.size := by
    unfold m3uiReadScheme48? JvmHeap.get? at hread
    cases h : jh.objects[0]? with
    | none => simp [h] at hread
    | some _ => exact (Array.getElem?_eq_some_iff.mp h).1
  have hne : (0 : Nat) ≠ jh.objects.size := by omega
  unfold m3uiReadScheme48? JvmHeap.get? at hread ⊢
  simp only [JvmHeap.alloc, Array.getElem?_push, hne, ↓reduceIte]
  exact hread

private theorem m3sc_readScheme48_set_ne (jh : JvmHeap M3uiExt) (addr : Nat) (hne : addr ≠ 0)
    (obj : HeapObj M3uiExt) (s : M3csColorScheme48)
    (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) :
    m3uiReadScheme48? (jh.set addr obj) (.heapRef 0) = some s := by
  unfold m3uiReadScheme48? JvmHeap.get? at hread ⊢
  unfold JvmHeap.set
  by_cases hlt : addr < jh.objects.size
  · simp only [hlt, ↓reduceDIte, Array.getElem?_set_ne hlt (by omega : addr ≠ 0)]
    exact hread
  · simp only [hlt, ↓reduceDIte]
    exact hread

private theorem m3sc_pos_of_readScheme48 (jh : JvmHeap M3uiExt) (s : M3csColorScheme48)
    (hread : m3uiReadScheme48? jh (.heapRef 0) = some s) : 0 < jh.objects.size := by
  unfold m3uiReadScheme48? JvmHeap.get? at hread
  cases h : jh.objects[0]? with
  | none => simp [h] at hread
  | some _ => exact (Array.getElem?_eq_some_iff.mp h).1

private theorem m3sc_get_alloc_self (jh : JvmHeap M3uiExt) (obj : HeapObj M3uiExt) :
    (jh.alloc obj).2.get? jh.objects.size = some obj := by
  unfold JvmHeap.get? JvmHeap.alloc
  simp

private theorem m3sc_get_set_self (jh : JvmHeap M3uiExt) (addr : Nat) (obj : HeapObj M3uiExt)
    (hlt : addr < jh.objects.size) :
    (jh.set addr obj).get? addr = some obj := by
  unfold JvmHeap.get? JvmHeap.set
  simp [hlt]

private theorem m3sc_size_alloc (jh : JvmHeap M3uiExt) (obj : HeapObj M3uiExt) :
    (jh.alloc obj).2.objects.size = jh.objects.size + 1 := by
  unfold JvmHeap.alloc
  simp

private theorem m3sc_size_set (jh : JvmHeap M3uiExt) (addr : Nat) (obj : HeapObj M3uiExt) :
    (jh.set addr obj).objects.size = jh.objects.size := by
  unfold JvmHeap.set
  split <;> simp

theorem m3sc_cardColors_containerColor_fast (c : M3uiCardColors) (enabled : Bool)
    (addr : Nat) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hget : jh.get? addr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields c))) :
    runJvmFast m3uiPrim0Hooks 15
      CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
      CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
      (initJvmState [(0, .heapRef addr), (1, .i32 (if enabled then 1 else 0))] (.i32 0) hp jh) =
      some (.i64 (if enabled then c.containerColor else c.disabledContainerColor)) := by
  cases enabled
  · have h1 (k : Nat) : runJvmFast m3uiPrim0Hooks (k + 3) CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef addr), (1, .i32 0)] (.i32 0) hp jh) =
        runJvmFast m3uiPrim0Hooks k CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 6
          (CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 6)
          ⟨6, [.heapRef addr], (initJvmState [(0, .heapRef addr), (1, .i32 0)] (.i32 0) hp jh).locals, jh, hp⟩ := by jvm_rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (15 : Nat) = 12 + 3 from rfl, h1 12, show CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 6 =
      .getfield "androidx/compose/material3/CardColors" "disabledContainerColor" "J" ::
      CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 7 from rfl]
    rw [m3ui_runJvmFast_step m3uiPrim0Hooks (st' := ⟨7, [.i64 c.disabledContainerColor], (initJvmState [(0, .heapRef addr), (1, .i32 0)] (.i32 0) hp jh).locals, jh, hp⟩)
      rfl (by intro h; cases h) (by unfold stepInstr; simp [hget, m3uiCardColorsFields]) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3uiPrim0Hooks (k + 3) CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh) =
        runJvmFast m3uiPrim0Hooks k CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 3
          (CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 3)
          ⟨3, [.heapRef addr], (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh).locals, jh, hp⟩ := by jvm_rfl
    simp only [↓reduceIte]
    rw [show (15 : Nat) = 12 + 3 from rfl, h1 12, show CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 3 =
      .getfield "androidx/compose/material3/CardColors" "containerColor" "J" ::
      CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 4 from rfl]
    rw [m3ui_runJvmFast_step m3uiPrim0Hooks (st' := ⟨4, [.i64 c.containerColor], (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh).locals, jh, hp⟩)
      rfl (by intro h; cases h) (by unfold stepInstr; simp [hget, m3uiCardColorsFields]) rfl]
    jvm_rfl

theorem m3sc_cardColors_contentColor_fast (c : M3uiCardColors) (enabled : Bool)
    (addr : Nat) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hget : jh.get? addr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields c))) :
    runJvmFast m3uiPrim0Hooks 15
      CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
      CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
      (initJvmState [(0, .heapRef addr), (1, .i32 (if enabled then 1 else 0))] (.i32 0) hp jh) =
      some (.i64 (if enabled then c.contentColor else c.disabledContentColor)) := by
  cases enabled
  · have h1 (k : Nat) : runJvmFast m3uiPrim0Hooks (k + 3) CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef addr), (1, .i32 0)] (.i32 0) hp jh) =
        runJvmFast m3uiPrim0Hooks k CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 6
          (CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 6)
          ⟨6, [.heapRef addr], (initJvmState [(0, .heapRef addr), (1, .i32 0)] (.i32 0) hp jh).locals, jh, hp⟩ := by jvm_rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (15 : Nat) = 12 + 3 from rfl, h1 12, show CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 6 =
      .getfield "androidx/compose/material3/CardColors" "disabledContentColor" "J" ::
      CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 7 from rfl]
    rw [m3ui_runJvmFast_step m3uiPrim0Hooks (st' := ⟨7, [.i64 c.disabledContentColor], (initJvmState [(0, .heapRef addr), (1, .i32 0)] (.i32 0) hp jh).locals, jh, hp⟩)
      rfl (by intro h; cases h) (by unfold stepInstr; simp [hget, m3uiCardColorsFields]) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3uiPrim0Hooks (k + 3) CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
        CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
        (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh) =
        runJvmFast m3uiPrim0Hooks k CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 3
          (CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 3)
          ⟨3, [.heapRef addr], (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh).locals, jh, hp⟩ := by jvm_rfl
    simp only [↓reduceIte]
    rw [show (15 : Nat) = 12 + 3 from rfl, h1 12, show CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 3 =
      .getfield "androidx/compose/material3/CardColors" "contentColor" "J" ::
      CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog.drop 4 from rfl]
    rw [m3ui_runJvmFast_step m3uiPrim0Hooks (st' := ⟨4, [.i64 c.contentColor], (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh).locals, jh, hp⟩)
      rfl (by intro h; cases h) (by unfold stepInstr; simp [hget, m3uiCardColorsFields]) rfl]
    jvm_rfl

theorem m3sc_cardColors_containerColor_true (c : M3uiCardColors)
    (addr : Nat) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hget : jh.get? addr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields c))) :
    runJvmFast m3uiPrim0Hooks 15
      CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
      CardColors_containerColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
      (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh) =
      some (.i64 c.containerColor) := by
  have h := m3sc_cardColors_containerColor_fast c true addr jh hp hget
  simpa using h

theorem m3sc_cardColors_contentColor_true (c : M3uiCardColors)
    (addr : Nat) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (hget : jh.get? addr = some (.instance "androidx/compose/material3/CardColors" (m3uiCardColorsFields c))) :
    runJvmFast m3uiPrim0Hooks 15
      CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog 0
      CardColors_contentColor_vNxB06k_org_jetbrains_compose_material3_material3_prog
      (initJvmState [(0, .heapRef addr), (1, .i32 1)] (.i32 0) hp jh) =
      some (.i64 c.contentColor) := by
  have h := m3sc_cardColors_contentColor_fast c true addr jh hp hget
  simpa using h

/-! ### Section C: `SurfaceKt` (19 methods) & `SurfaceKt$Surface$1$3$1` (3 methods) -/

theorem m3sc_surface_1_3_1_init_equiv :
    runJvm m3uiBaseHooks 5 SurfaceKt_Surface_1_3_1_init_prog
      (m3uiInitState [(0, .heapRef 0)] { objects := #[.instance "androidx/compose/material3/SurfaceKt$Surface$1$3$1" []] }) =
      some .unit := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3sc_surface_1_3_1_invoke_equiv :
    runJvm m3uiBaseHooks 5 SurfaceKt_Surface_1_3_1_invoke_prog
      (m3uiInitState [(0, .ext .surface131), (1, .ext .pointerInputScope), (2, .ext .continuation)]) =
      some (.ext .unitVal) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3sc_surface_1_3_1_clinit_equiv :
    runJvm m3uiBaseHooks 10 SurfaceKt_Surface_1_3_1_clinit_prog (m3uiInitState []) = some .unit := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3sc_surfaceKt_clinit_equiv :
    runJvm m3uiBaseHooks 15 SurfaceKt_clinit_prog (m3uiInitState []) = some .unit := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3sc_surfaceKt_getLocalAbsoluteTonalElevation_equiv :
    runJvm m3uiBaseHooks 5 SurfaceKt_getLocalAbsoluteTonalElevation_prog (m3uiInitState []) =
      some (.ext (.compositionLocal "LocalAbsoluteTonalElevation")) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3sc_surfaceKt_localAbsoluteTonalElevation_lambda_0_equiv :
    runJvm m3uiBaseHooks 15 SurfaceKt_LocalAbsoluteTonalElevation_lambda_0_prog (m3uiInitState []) =
      some (.ext (.boxedDp (i32ToFloat32 0))) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3sc_surfaceKt_T9BRK9s_lambda_0_1_0_equiv :
    ∃ endSt,
      runJvmRes m3uiBaseHooks 10 SurfaceKt_Surface_T9BRK9s_lambda_0_1_0_prog
        (m3uiInitState [(0, .ext .semanticsReceiver)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastContainerSemantics = true := by
  refine ⟨_, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl (by jvm_rfl), rfl⟩

theorem m3sc_surfaceKt_vz2T9sI_lambda_0_0_0_equiv (shElev density : Float32) :
    ∃ endSt,
      runJvmRes m3uiBaseHooks 15 SurfaceKt_Surface_vz2T9sI_lambda_0_0_0_prog
        (m3uiInitState [(0, .f32 shElev), (1, .ext .graphicsLayerScope)] {} (m3scExecHeap 0 (density := density))) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastShadowSet = some (shElev * density) := by
  refine ⟨_, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl (by jvm_rfl), rfl⟩

theorem m3sc_surfaceKt_vz2T9sI_lambda_1_equiv (pCol : UInt64) (tElev shElev : Float32) (ch defBits : UInt32) :
    ∃ endSt,
      runJvmRes m3uiTopHooks 25 SurfaceKt_Surface_vz2T9sI_lambda_1_prog
        (m3uiInitState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
          (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .i32 ch), (6, .i32 defBits),
          (7, .ext .composer), (8, .i32 0)]) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastSurfaceColor = some pCol := by
  have h : (runJvmResFast m3uiTopHooks 25 SurfaceKt_Surface_vz2T9sI_lambda_1_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_1_prog
      (initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
        (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .i32 ch), (6, .i32 defBits),
        (7, .ext .composer), (8, .i32 0)] (.i32 0) {} {})).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { ({} : M3uiHeap) with lastSurfaceColor := some pCol }, {}) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

/-- Real lifted `SurfaceKt.Surface-vz2T9sI$lambda$0$1$0`: calls `ColorProducer.invoke`, compares with
    `ColorScheme.getSurface`, calls real lifted `ColorSchemeKt.surfaceColorAtElevation` when equal and
    tonal elevation enabled, and draws via `DrawScope.drawRect`. -/
private theorem m3sc_execSurfaceVz10_eq (s : M3csColorScheme48) (pCol : UInt64)
    (tonalEn : Bool) (absElev : Float32) (hp : M3uiHeap) :
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    ∃ endSt,
      m3uiExecSurfaceVz10 pCol 0 tonalEn absElev hp (m3uiSchemeHeap s) = some (.ext .unitVal, endSt) ∧
      endSt.heap = { hp with lastDrawRectColor := some effCol } ∧
      endSt.jvmHeap = m3uiSchemeHeap s := by
  intro effCol
  unfold m3uiExecSurfaceVz10
  let st0 := initJvmState [(0, .ext (.colorProducer pCol)), (1, .heapRef 0),
    (2, .i32 (if tonalEn then 1 else 0)), (3, .f32 absElev), (4, .ext .drawScope)] (.i32 0) hp (m3uiSchemeHeap s)
  let l1 := setLocal st0.locals 5 (.i64 pCol)
  have h1 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 6) SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 0
      SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog st0 =
      runJvmResFast m3uiBaseHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 6
        (SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 6)
        ⟨6, [.i64 s.surface, .i64 pCol], l1, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  have heq : stepInstr m3uiBaseHooks (.invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z")
      ⟨6, [.i64 s.surface, .i64 pCol], l1, m3uiSchemeHeap s, hp⟩ =
      .inl (some ⟨7, [.i32 (if pCol == s.surface then 1 else 0)], l1, m3uiSchemeHeap s, hp⟩) := by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only
    change (match m3csExecColorEquals pCol s.surface with
      | some eq => Sum.inl (some (⟨7, [.i32 eq], l1, m3uiSchemeHeap s, hp⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [m3cs_execColorEquals_eq]
  cases hEq : (pCol == s.surface)
  · have htail : (runJvmResFast m3uiBaseHooks 33 SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 7
        (SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 7)
        ⟨7, [.i32 0], l1, m3uiSchemeHeap s, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { hp with lastDrawRectColor := some pCol }, m3uiSchemeHeap s) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
    refine ⟨endSt, ?_, by rw [hHp]; simp [effCol, hEq], hJh⟩
    rw [show (40 : Nat) = 34 + 6 from rfl, h1 34]
    rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 6 =
      .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" ::
      SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 7 from rfl]
    rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨7, [.i32 0], l1, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by rw [heq, hEq]; rfl) rfl]
    exact hT
  · cases tonalEn
    · have htail : (runJvmResFast m3uiBaseHooks 33 SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 7
          (SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 7)
          ⟨7, [.i32 1], l1, m3uiSchemeHeap s, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.ext .unitVal, { hp with lastDrawRectColor := some pCol }, m3uiSchemeHeap s) := by jvm_rfl
      rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
      refine ⟨endSt, ?_, by rw [hHp]; simp [effCol, hEq], hJh⟩
      rw [show (40 : Nat) = 34 + 6 from rfl, h1 34]
      rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 6 =
        .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" ::
        SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 7 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨7, [.i32 1], l1, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by rw [heq, hEq]; rfl) rfl]
      exact hT
    · have hpre2 (k : Nat) : runJvmResFast m3uiBaseHooks (k + 5) SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 7
          (SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 7)
          ⟨7, [.i32 1], l1, m3uiSchemeHeap s, hp⟩ =
          runJvmResFast m3uiBaseHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 12
            (SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 12)
            ⟨12, [.f32 absElev, .heapRef 0], l1, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
      let cElev := m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev
      have htail : (runJvmResFast m3uiBaseHooks 27 SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog 13
          (SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 13)
          ⟨13, [.i64 cElev], l1, m3uiSchemeHeap s, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.ext .unitVal, { hp with lastDrawRectColor := some cElev }, m3uiSchemeHeap s) := by jvm_rfl
      rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
      refine ⟨endSt, ?_, by rw [hHp]; simp [effCol, hEq, cElev], hJh⟩
      rw [show (40 : Nat) = 34 + 6 from rfl, h1 34]
      rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 6 =
        .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" ::
        SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 7 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨7, [.i32 1], l1, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by rw [heq, hEq]; rfl) rfl]
      rw [show (33 : Nat) = 28 + 5 from rfl, hpre2 28]
      rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 12 =
        .invokestatic "androidx/compose/material3/ColorSchemeKt" "surfaceColorAtElevation-3ABfNKs" "(Landroidx/compose/material3/ColorScheme;F)J" ::
        SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog.drop 13 from rfl]
      rw [m3ui_runJvmResFast_step m3uiBaseHooks (st' := ⟨13, [.i64 cElev], l1, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
        (m3ui_step_surfaceColorAtElevation 12 s absElev [] l1 (m3uiSchemeHeap s) hp rfl) rfl]
      exact hT

theorem m3sc_surfaceKt_vz2T9sI_lambda_0_1_0_equiv (s : M3csColorScheme48) (pCol : UInt64)
    (tonalEn : Bool) (absElev : Float32) (hp : M3uiHeap) :
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    ∃ endSt,
      runJvmRes m3uiBaseHooks 40 SurfaceKt_Surface_vz2T9sI_lambda_0_1_0_prog
        (m3uiInitState [(0, .ext (.colorProducer pCol)), (1, .heapRef 0),
          (2, .i32 (if tonalEn then 1 else 0)), (3, .f32 absElev), (4, .ext .drawScope)]
          (m3uiSchemeHeap s) hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDrawRectColor = some effCol := by
  intro effCol
  rcases m3sc_execSurfaceVz10_eq s pCol tonalEn absElev hp with ⟨endSt, hR, hHp, _⟩
  unfold m3uiExecSurfaceVz10 at hR
  exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

/-- Real lifted `SurfaceKt.surfaceColorAtElevation-CLU3JFs`: composes real lifted
    `MaterialTheme.getColorScheme` → `ColorSchemeKt.applyTonalElevation-RFCenO8`! -/
theorem m3sc_execSurfaceColorAtElevFn_eq (s : M3csColorScheme48) (col : UInt64) (elev : Float32)
    (ch : UInt32) (hp : M3uiHeap) (objs : Array (HeapObj M3uiExt))
    (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false)
    (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s) :
    m3uiExecSurfaceColorAtElevFn col elev ch hp ⟨objs, []⟩ =
      some (.i64 (m3scExpectedSurfaceBg hp s col elev)) := by
  unfold m3uiExecSurfaceColorAtElevFn
  let jh : JvmHeap M3uiExt := ⟨objs, []⟩
  let st0 := initJvmState [(0, .i64 col), (2, .f32 elev), (3, .ext .composer), (4, .i32 ch)] (.i32 0) hp jh
  let res := m3scExpectedSurfaceBg hp s col elev
  have h1 (k : Nat) : runJvmFast m3uiBaseHooks (k + 4) SurfaceKt_surfaceColorAtElevation_prog 0
      SurfaceKt_surfaceColorAtElevation_prog st0 =
      runJvmFast m3uiBaseHooks k SurfaceKt_surfaceColorAtElevation_prog 4
        (SurfaceKt_surfaceColorAtElevation_prog.drop 4) ⟨4, [], st0.locals, jh, hp⟩ := by jvm_rfl
  have h2 (k : Nat) : runJvmFast m3uiBaseHooks (k + 4) SurfaceKt_surfaceColorAtElevation_prog 5
      (SurfaceKt_surfaceColorAtElevation_prog.drop 5) ⟨5, [.i32 0], st0.locals, jh, hp⟩ =
      runJvmFast m3uiBaseHooks k SurfaceKt_surfaceColorAtElevation_prog 14
        (SurfaceKt_surfaceColorAtElevation_prog.drop 14)
        ⟨14, [.i32 6, .ext .composer, .ext .materialTheme], st0.locals, jh, hp⟩ := by jvm_rfl
  have h3 (k : Nat) : runJvmFast m3uiBaseHooks (k + 14) SurfaceKt_surfaceColorAtElevation_prog 15
      (SurfaceKt_surfaceColorAtElevation_prog.drop 15) ⟨15, [.heapRef 0], st0.locals, jh, hp⟩ =
      runJvmFast m3uiBaseHooks k SurfaceKt_surfaceColorAtElevation_prog 29
        (SurfaceKt_surfaceColorAtElevation_prog.drop 29)
        ⟨29, [.i32 (((112 : UInt32) &&& (ch <<< 3)) ||| ((896 : UInt32) &&& (ch <<< 3))), .ext .composer, .f32 elev, .i64 col, .heapRef 0],
         st0.locals, jh, hp⟩ := by jvm_rfl
  change runJvmFast m3uiBaseHooks 60 SurfaceKt_surfaceColorAtElevation_prog 0 SurfaceKt_surfaceColorAtElevation_prog st0 = _
  rw [show (60 : Nat) = 56 + 4 from rfl, h1 56]
  rw [show SurfaceKt_surfaceColorAtElevation_prog.drop 4 =
    .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    SurfaceKt_surfaceColorAtElevation_prog.drop 5 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨5, [.i32 0], st0.locals, jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 4 [] st0.locals jh hp
    rw [htr] at ht; exact ht) rfl]
  rw [show (55 : Nat) = 51 + 4 from rfl, h2 51]
  rw [show SurfaceKt_surfaceColorAtElevation_prog.drop 14 =
    .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
    SurfaceKt_surfaceColorAtElevation_prog.drop 15 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨15, [.heapRef 0], st0.locals, jh, hp⟩) rfl (by intro h; cases h) (by
    have hg := m3ui_step_getColorScheme (hooks := m3uiBaseHooks) (fun _ _ _ _ => rfl) 14 6 [] st0.locals jh hp
    rw [haddr] at hg; exact hg) rfl]
  rw [show (50 : Nat) = 36 + 14 from rfl, h3 36]
  rw [show SurfaceKt_surfaceColorAtElevation_prog.drop 29 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "applyTonalElevation-RFCenO8" "(Landroidx/compose/material3/ColorScheme;JFLandroidx/compose/runtime/Composer;I)J" ::
    .lstore 5 :: .invokestatic "androidx/compose/runtime/ComposerKt" "isTraceInProgress" "()Z" ::
    SurfaceKt_surfaceColorAtElevation_prog.drop 32 from rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨30, [.i64 res], st0.locals, jh, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_applyTonalElevation 29 s col elev (((112 : UInt32) &&& (ch <<< 3)) ||| ((896 : UInt32) &&& (ch <<< 3))) [] st0.locals jh hp hread) rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨31, [], setLocal st0.locals 5 (.i64 res), jh, hp⟩) rfl (by intro h; cases h) rfl rfl]
  rw [m3ui_runJvmFast_step m3uiBaseHooks (st' := ⟨32, [.i32 0], setLocal st0.locals 5 (.i64 res), jh, hp⟩) rfl (by intro h; cases h) (by
    have ht := m3ui_step_isTrace (hooks := m3uiBaseHooks) (fun _ => rfl) 31 [] (setLocal st0.locals 5 (.i64 res)) jh hp
    rw [htr] at ht; exact ht) rfl]
  jvm_rfl

theorem m3sc_surfaceKt_surfaceColorAtElevation_equiv (s : M3csColorScheme48) (col : UInt64)
    (elev : Float32) (ch : UInt32) (hp : M3uiHeap)
    (haddr : hp.themeSchemeAddr = 0) (htr : hp.traceEnabled = false) :
    runJvm m3uiBaseHooks 60 SurfaceKt_surfaceColorAtElevation_prog
      (m3uiInitState [(0, .i64 col), (2, .f32 elev), (3, .ext .composer), (4, .i32 ch)]
        (m3uiSchemeHeap s) hp) =
      some (.i64 (m3scExpectedSurfaceBg hp s col elev)) := by
  apply m3ui_runJvm_of_fast rfl rfl rfl rfl
  have h := m3sc_execSurfaceColorAtElevFn_eq s col elev ch hp (m3uiSchemeHeap s).objects haddr htr rfl
  unfold m3uiExecSurfaceColorAtElevFn at h
  exact h

/-- Real lifted `SurfaceKt.surface-XO-JAsU`: handles both `shadowElevation > 0` and `≤ 0`,
    and both `border = null` and non-null `BorderStroke`, painting `bg` via `BackgroundKt.background`
    and clipping to `shape`! -/
theorem m3sc_execSurfaceMod_eq (modBg : Option UInt64) (shId : Nat)
    (bg : UInt64) (border : Option (Float32 × UInt64)) (shElev : Float32)
    (hp : M3uiHeap) (objs : Array (HeapObj M3uiExt)) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    let hasSh := decide (shElev > Float32.ofBits 0)
    let hasB := border.isSome
    ∃ endSt,
      m3uiExecSurfaceMod (.ext (.modifier modBg false false false false)) (.ext (.shape shId)) bg borderVal shElev hp jh =
        some (.ext (.modifier (some bg) true hasB hasSh false), endSt) ∧
      endSt.heap = { hp with lastBackgroundColor := some bg } ∧
      endSt.jvmHeap = jh := by
  intro jh borderVal hasSh hasB
  unfold m3uiExecSurfaceMod
  let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext (.shape shId)),
    (2, .i64 bg), (4, borderVal), (5, .f32 shElev)] (.i32 0) hp jh
  have hcmp (k : Nat) : runJvmResFast m3uiBaseHooks (k + 4) SurfaceKt_surface_prog 0 SurfaceKt_surface_prog st0 =
      runJvmResFast m3uiBaseHooks k SurfaceKt_surface_prog 4 (SurfaceKt_surface_prog.drop 4)
        ⟨4, [.i32 (if shElev > Float32.ofBits 0 then 1 else if shElev == Float32.ofBits 0 then 0 else 0xFFFFFFFF),
             .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩ := by jvm_rfl
  by_cases hgt : shElev > Float32.ofBits 0
  · cases border with
    | none =>
      have htail : (runJvmResFast m3uiBaseHooks 76 SurfaceKt_surface_prog 4 (SurfaceKt_surface_prog.drop 4)
          ⟨4, [.i32 1, .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.ext (.modifier (some bg) true false true false), { hp with lastBackgroundColor := some bg }, jh) := by jvm_rfl
      rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
      refine ⟨endSt, ?_, hHp, hJh⟩
      simp only [hasSh, hasB, hgt, decide_true, Option.isSome_none]
      rw [show (80 : Nat) = 76 + 4 from rfl, hcmp 76]; simp only [hgt, ↓reduceIte]; exact hT
    | some p =>
      rcases p with ⟨bw, bc⟩
      have htail : (runJvmResFast m3uiBaseHooks 76 SurfaceKt_surface_prog 4 (SurfaceKt_surface_prog.drop 4)
          ⟨4, [.i32 1, .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩).map
          (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
          some (.ext (.modifier (some bg) true true true false), { hp with lastBackgroundColor := some bg }, jh) := by jvm_rfl
      rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
      refine ⟨endSt, ?_, hHp, hJh⟩
      simp only [hasSh, hasB, hgt, decide_true, Option.isSome_some]
      rw [show (80 : Nat) = 76 + 4 from rfl, hcmp 76]; simp only [hgt, ↓reduceIte]; exact hT
  · cases heq0 : (shElev == Float32.ofBits 0)
    · cases border with
      | none =>
        have htail : (runJvmResFast m3uiBaseHooks 76 SurfaceKt_surface_prog 4 (SurfaceKt_surface_prog.drop 4)
            ⟨4, [.i32 0xFFFFFFFF, .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩).map
            (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
            some (.ext (.modifier (some bg) true false false false), { hp with lastBackgroundColor := some bg }, jh) := by jvm_rfl
        rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
        refine ⟨endSt, ?_, hHp, hJh⟩
        simp only [hasSh, hasB, hgt, decide_false, Option.isSome_none]
        rw [show (80 : Nat) = 76 + 4 from rfl, hcmp 76]; simp only [hgt, heq0, ↓reduceIte, Bool.false_eq_true]; exact hT
      | some p =>
        rcases p with ⟨bw, bc⟩
        have htail : (runJvmResFast m3uiBaseHooks 76 SurfaceKt_surface_prog 4 (SurfaceKt_surface_prog.drop 4)
            ⟨4, [.i32 0xFFFFFFFF, .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩).map
            (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
            some (.ext (.modifier (some bg) true true false false), { hp with lastBackgroundColor := some bg }, jh) := by jvm_rfl
        rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
        refine ⟨endSt, ?_, hHp, hJh⟩
        simp only [hasSh, hasB, hgt, decide_false, Option.isSome_some]
        rw [show (80 : Nat) = 76 + 4 from rfl, hcmp 76]; simp only [hgt, heq0, ↓reduceIte, Bool.false_eq_true]; exact hT
    · cases border with
      | none =>
        have htail : (runJvmResFast m3uiBaseHooks 76 SurfaceKt_surface_prog 4 (SurfaceKt_surface_prog.drop 4)
            ⟨4, [.i32 0, .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩).map
            (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
            some (.ext (.modifier (some bg) true false false false), { hp with lastBackgroundColor := some bg }, jh) := by jvm_rfl
        rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
        refine ⟨endSt, ?_, hHp, hJh⟩
        simp only [hasSh, hasB, hgt, decide_false, Option.isSome_none]
        rw [show (80 : Nat) = 76 + 4 from rfl, hcmp 76]; simp only [hgt, heq0, ↓reduceIte]; exact hT
      | some p =>
        rcases p with ⟨bw, bc⟩
        have htail : (runJvmResFast m3uiBaseHooks 76 SurfaceKt_surface_prog 4 (SurfaceKt_surface_prog.drop 4)
            ⟨4, [.i32 0, .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩).map
            (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
            some (.ext (.modifier (some bg) true true false false), { hp with lastBackgroundColor := some bg }, jh) := by jvm_rfl
        rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
        refine ⟨endSt, ?_, hHp, hJh⟩
        simp only [hasSh, hasB, hgt, decide_false, Option.isSome_some]
        rw [show (80 : Nat) = 76 + 4 from rfl, hcmp 76]; simp only [hgt, heq0, ↓reduceIte]; exact hT

theorem m3sc_surfaceKt_surface_equiv (shId : Nat) (bg : UInt64) (border : Option (Float32 × UInt64))
    (shElev : Float32) :
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    ∃ endSt,
      runJvmRes m3uiBaseHooks 80 SurfaceKt_surface_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
          (2, .i64 bg), (4, borderVal), (5, .f32 shElev)]) =
        some (.ext (.modifier (some bg) true border.isSome (decide (shElev > Float32.ofBits 0)) false), endSt) ∧
      endSt.heap.lastBackgroundColor = some bg := by
  intro borderVal
  rcases m3sc_execSurfaceMod_eq none shId bg border shElev {} #[] with ⟨endSt, hE, hHp, _⟩
  unfold m3uiExecSurfaceMod at hE
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiBaseHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp]⟩
  exact hE

private theorem m3sc_lambda0_tail_a (modBg : Option UInt64) (shId : Nat)
    (absElev shElev : Float32) (col64 effBgV : UInt64) (borderVal : JvmVal M3uiExt)
    (mb ms : Bool) (cTag : String) (localFg : UInt64) (localElev : Float32) (tonalEn : Bool)
    (density cardShadow : Float32) (logFn : Float → Float)
    (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32) (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (objs : Array (HeapObj M3uiExt)) (k : Nat) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE
    let hp1 := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBgV) false
    let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext (.shape shId)),
      (2, .i64 col64), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 cTag)),
      (8, .ext .composer), (9, .i32 0)] (.i32 0) hp jh
    let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      10 (.ext (.compositionLocal "LocalDensity"))) 11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0))
      14 (.ext (.density density))) 11 (.ext (.density density))) 42 borderVal) 40 (.i64 effBgV))
      39 (.ext (.shape shId))) 38 (.ext (.modifier modBg false false false false))) 12 (.i32 0)) 43 (.f32 (shElev * density))
    let mod : JvmVal M3uiExt := .ext (.modifier (some effBgV) true mb ms false)
    let fn1 : JvmVal M3uiExt := .ext (.fn1 "Surface_T9BRK9s$lambda$0$1$0")
    let l3 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l2
      11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0)) 14 (.ext .composerEmpty)) 15 (.i32 0))
      39 (.i32 0)) 38 mod) 16 (.i32 0)) 40 fn1) 16 fn1) 10 fn1)
      11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0)) 14 (.ext .composerEmpty)) 15 (.i32 0))
      39 (.ext .unitVal)) 38 mod) 16 (.i32 0)) 40 (.ext .surface131)) 16 (.ext .surface131)) 10 (.ext .surface131))
      10 mod) 12 (.i32 1)) 13 (.ext .composer)) 14 (.i32 384)) 15 (.i32 0)
    runJvmResFast m3uiMidHooks (k + 97) SurfaceKt_Surface_T9BRK9s_lambda_0_prog 71
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 71) ⟨71, [mod], l2, jh, hp1⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_T9BRK9s_lambda_0_prog 170
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 170) ⟨170, [], l3, jh, hp1⟩ := by
  intro jh hp hp1 st0 l2 mod fn1 l3
  let l2a := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l2
    11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0)) 14 (.ext .composerEmpty)) 15 (.i32 0))
    39 (.i32 0)) 38 mod) 16 (.i32 0)
  have hPre (m : Nat) : runJvmResFast m3uiMidHooks (m + 24) SurfaceKt_Surface_T9BRK9s_lambda_0_prog 71
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 71) ⟨71, [mod], l2, jh, hp1⟩ =
    runJvmResFast m3uiMidHooks m SurfaceKt_Surface_T9BRK9s_lambda_0_prog 95
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 95) ⟨95, [], l2a, jh, hp1⟩ := by jvm_rfl
  have hPost (m : Nat) : runJvmResFast m3uiMidHooks (m + 72) SurfaceKt_Surface_T9BRK9s_lambda_0_prog 96
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 96) ⟨96, [fn1], l2a, jh, hp1⟩ =
    runJvmResFast m3uiMidHooks m SurfaceKt_Surface_T9BRK9s_lambda_0_prog 170
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 170) ⟨170, [], l3, jh, hp1⟩ := by jvm_rfl
  rw [show k + 97 = (k + 73) + 24 by omega, hPre (k + 73)]
  rw [show SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 95 =
    .invokedynamic "LambdaMetafactory" m3uiIndynSurf010Arg m3uiIndynSurf010Desc ::
    SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 96 from rfl]
  rw [show k + 73 = (k + 72) + 1 by omega]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨96, [fn1], l2a, jh, hp1⟩)
    rfl (by intro h; cases h) (m3ui_step_indyn_surf010 ⟨95, [], l2a, jh, hp1⟩) rfl]
  exact hPost k

private theorem m3sc_lambda0_tail_b (modBg : Option UInt64) (shId : Nat)
    (absElev shElev : Float32) (col64 effBgV : UInt64) (borderVal : JvmVal M3uiExt)
    (mb ms : Bool) (cTag : String) (localFg : UInt64) (localElev : Float32) (tonalEn : Bool)
    (density cardShadow : Float32) (logFn : Float → Float)
    (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32) (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (objs : Array (HeapObj M3uiExt)) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE
    let hp1 := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBgV) false
    let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext (.shape shId)),
      (2, .i64 col64), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 cTag)),
      (8, .ext .composer), (9, .i32 0)] (.i32 0) hp jh
    let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      10 (.ext (.compositionLocal "LocalDensity"))) 11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0))
      14 (.ext (.density density))) 11 (.ext (.density density))) 42 borderVal) 40 (.i64 effBgV))
      39 (.ext (.shape shId))) 38 (.ext (.modifier modBg false false false false))) 12 (.i32 0)) 43 (.f32 (shElev * density))
    let mod : JvmVal M3uiExt := .ext (.modifier (some effBgV) true mb ms false)
    let fn1 : JvmVal M3uiExt := .ext (.fn1 "Surface_T9BRK9s$lambda$0$1$0")
    let l3 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l2
      11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0)) 14 (.ext .composerEmpty)) 15 (.i32 0))
      39 (.i32 0)) 38 mod) 16 (.i32 0)) 40 fn1) 16 fn1) 10 fn1)
      11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0)) 14 (.ext .composerEmpty)) 15 (.i32 0))
      39 (.ext .unitVal)) 38 mod) 16 (.i32 0)) 40 (.ext .surface131)) 16 (.ext .surface131)) 10 (.ext .surface131))
      10 mod) 12 (.i32 1)) 13 (.ext .composer)) 14 (.i32 384)) 15 (.i32 0)
    (runJvmResFast m3uiMidHooks 238 SurfaceKt_Surface_T9BRK9s_lambda_0_prog 170
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 170) ⟨170, [], l3, jh, hp1⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBgV) true, jh) := by
  intro jh hp hp1 st0 l2 mod fn1 l3
  jvm_rfl

private theorem m3sc_lambda0_tail (modBg : Option UInt64) (shId : Nat)
    (absElev shElev : Float32) (col64 effBgV : UInt64) (borderVal : JvmVal M3uiExt)
    (mb ms : Bool) (cTag : String) (localFg : UInt64) (localElev : Float32) (tonalEn : Bool)
    (density cardShadow : Float32) (logFn : Float → Float)
    (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32) (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (objs : Array (HeapObj M3uiExt)) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE
    let hp1 := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBgV) false
    let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext (.shape shId)),
      (2, .i64 col64), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 cTag)),
      (8, .ext .composer), (9, .i32 0)] (.i32 0) hp jh
    let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      10 (.ext (.compositionLocal "LocalDensity"))) 11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0))
      14 (.ext (.density density))) 11 (.ext (.density density))) 42 borderVal) 40 (.i64 effBgV))
      39 (.ext (.shape shId))) 38 (.ext (.modifier modBg false false false false))) 12 (.i32 0)) 43 (.f32 (shElev * density))
    (runJvmResFast m3uiMidHooks 335 SurfaceKt_Surface_T9BRK9s_lambda_0_prog 71
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 71)
      ⟨71, [.ext (.modifier (some effBgV) true mb ms false)], l2, jh, hp1⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBgV) true, jh) := by
  intro jh hp hp1 st0 l2
  rw [show (335 : Nat) = 238 + 97 from rfl,
      m3sc_lambda0_tail_a modBg shId absElev shElev col64 effBgV borderVal mb ms cTag localFg localElev tonalEn
        density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE objs 238]
  exact m3sc_lambda0_tail_b modBg shId absElev shElev col64 effBgV borderVal mb ms cTag localFg localElev tonalEn
    density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE objs

/-- General real-bytecode execution lemma for `SurfaceKt.Surface-T9BRK9s$lambda$0` (works for any provided/recorded fields on `hp`). -/
theorem m3sc_execSurfaceLambda0_gen (s : M3csColorScheme48) (modBg : Option UInt64) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32) (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (objs : Array (HeapObj M3uiExt)) (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    ∃ endSt,
      m3uiExecSurfaceLambda0 modBg shId col absElev shElev hasB cTag hp jh =
        some (.ext .unitVal, endSt) ∧
      endSt.heap = m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) true ∧
      endSt.jvmHeap = jh := by
  intro jh hp effBg
  unfold m3uiExecSurfaceLambda0
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  let borderOpt : Option (Float32 × UInt64) := if hasB then some (i32ToFloat32 1, 0) else none
  let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext (.shape shId)),
    (2, .i64 col), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 cTag)),
    (8, .ext .composer), (9, .i32 0)] (.i32 0) hp jh
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 24) SurfaceKt_Surface_T9BRK9s_lambda_0_prog 0
      SurfaceKt_Surface_T9BRK9s_lambda_0_prog st0 =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_T9BRK9s_lambda_0_prog 30
        (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 30)
        ⟨30, [.i32 0, .ext .composer, .f32 absElev, .i64 col, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         st0.locals, jh, hp⟩ := by jvm_rfl
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    10 (.ext (.compositionLocal "LocalDensity"))) 11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0))
    14 (.ext (.density density))) 11 (.ext (.density density))) 42 borderVal) 40 (.i64 effBg))
    39 (.ext (.shape shId))) 38 (.ext (.modifier modBg false false false false))) 12 (.i32 0)) 43 (.f32 (shElev * density))
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 39) SurfaceKt_Surface_T9BRK9s_lambda_0_prog 31
      (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 31)
      ⟨31, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_T9BRK9s_lambda_0_prog 70
        (SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 70)
        ⟨70, [.f32 (shElev * density), borderVal, .i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         l2, jh, hp⟩ := by jvm_rfl
  have hBorderEq : (match borderOpt with | some (w, bc) => .ext (.borderStroke w bc) | none => .null) = borderVal := by
    cases hasB <;> rfl
  rcases m3sc_execSurfaceMod_eq modBg shId effBg borderOpt (shElev * density) hp objs with ⟨endStM, hMod, hHpM, hJhM⟩
  rw [hBorderEq] at hMod
  let resMod : JvmVal M3uiExt := .ext (.modifier (some effBg) true borderOpt.isSome (decide (shElev * density > Float32.ofBits 0)) false)
  let hp1 := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) false
  have htail := m3sc_lambda0_tail modBg shId absElev shElev col effBg borderVal borderOpt.isSome
    (decide (shElev * density > Float32.ofBits 0)) cTag localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    pCC pAE lSC lSCC lSTE objs
  rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
  refine ⟨endSt, ?_, hHp, hJh⟩
  change runJvmResFast m3uiMidHooks 400 SurfaceKt_Surface_T9BRK9s_lambda_0_prog 0 SurfaceKt_Surface_T9BRK9s_lambda_0_prog st0 = _
  rw [show (400 : Nat) = 376 + 24 from rfl, h1 376]
  rw [show SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 30 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surfaceColorAtElevation-CLU3JFs" "(JFLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 31 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨31, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceColorAtElevFn col absElev 0 hp jh with
      | some (.i64 c) => Sum.inl (some (⟨31, [.i64 c, .ext (.shape shId), .ext (.modifier modBg false false false false)], st0.locals, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_execSurfaceColorAtElevFn_eq s col absElev 0 hp objs rfl rfl hread]) rfl]
  rw [show (375 : Nat) = 336 + 39 from rfl, h2 336]
  rw [show SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 70 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surface-XO-JAsU" "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JLandroidx/compose/foundation/BorderStroke;F)Landroidx/compose/ui/Modifier;" ::
    SurfaceKt_Surface_T9BRK9s_lambda_0_prog.drop 71 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨71, [resMod], l2, jh, hp1⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceMod (.ext (.modifier modBg false false false false)) (.ext (.shape shId)) effBg borderVal (shElev * density) hp jh with
      | some (res, endSt) => Sum.inl (some (⟨71, [res], l2, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [hMod]; dsimp only; rw [hHpM, hJhM]; rfl) rfl]
  exact hT

theorem m3sc_surfaceKt_T9BRK9s_lambda_0_equiv (s : M3csColorScheme48) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (localFg : UInt64) (tonalEn : Bool) :
    let hp := m3scExecHeap localFg (i32ToFloat32 0) tonalEn
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    (∃ endSt,
      runJvmRes m3uiMidHooks 400 SurfaceKt_Surface_T9BRK9s_lambda_0_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
          (2, .i64 col), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 "ct")),
          (8, .ext .composer), (9, .i32 0)] (m3uiSchemeHeap s) hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastBackgroundColor = some (m3scExpectedSurfaceBg hp s col absElev) ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiMidHooks 30 SurfaceKt_Surface_T9BRK9s_lambda_0_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
          (2, .i64 col), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 "ct")),
          (8, .ext .composer), (9, .i32 0)] (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.ext .unitVal, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp borderVal
  constructor
  · rcases m3sc_execSurfaceLambda0_gen s none shId col absElev shElev hasB "ct" localFg (i32ToFloat32 0) tonalEn (i32ToFloat32 1) (i32ToFloat32 0) (fun _ => 0.0) (fun c _ => c) (fun fg _ => fg) none none none none none (m3uiSchemeHeap s).objects rfl with ⟨endSt, hE, hHp, _⟩
    unfold m3uiExecSurfaceLambda0 at hE
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hE, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  · have hs : (runJvmResFast m3uiMidHooks 30 SurfaceKt_Surface_T9BRK9s_lambda_0_prog 0
        SurfaceKt_Surface_T9BRK9s_lambda_0_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
          (2, .i64 col), (4, .f32 absElev), (5, borderVal), (6, .f32 shElev), (7, .ext (.fn2 "ct")),
          (8, .ext .composer), (9, .i32 0)] (.i32 0) (m3scSkipHeap false) (m3uiSchemeHeap s))).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scSkipHeap false with lastSkipped := true }, m3uiSchemeHeap s) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

theorem m3sc_execSurfaceLambda1_gen (s : M3csColorScheme48) (modBg : Option UInt64) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (en : Bool) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32) (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (objs : Array (HeapObj M3uiExt)) (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    ∃ endSt,
      m3uiExecSurfaceLambda1 modBg shId col absElev shElev hasB en cTag hp jh =
        some (.ext .unitVal, endSt) ∧
      endSt.heap = m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) true ∧
      endSt.jvmHeap = jh := by
  intro jh hp effBg
  unfold m3uiExecSurfaceLambda1
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  let borderOpt : Option (Float32 × UInt64) := if hasB then some (i32ToFloat32 1, 0) else none
  let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext .interactionSource),
    (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if en then 1 else 0)), (8, .ext (.fn0 "onClick")), (9, .f32 shElev), (10, .ext (.fn2 cTag)), (11, .ext .composer), (12, .i32 0)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    13 (.ext (.compositionLocal "LocalRippleThemeConfiguration"))) 14 (.ext .composer))
    15 (.i32 0)) 16 (.i32 0)) 17 (.ext (.rippleThemeConfig false))
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 52) SurfaceKt_Surface_o_FOJdg_lambda_1_prog 0 SurfaceKt_Surface_o_FOJdg_lambda_1_prog st0 =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_o_FOJdg_lambda_1_prog 76 (SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 76)
        ⟨76, [.i32 0, .ext .composer, .f32 absElev, .i64 col, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1
    13 (.ext (.compositionLocal "LocalDensity"))) 14 (.ext .composer)) 15 (.i32 0)) 16 (.i32 0))
    17 (.ext (.density density))) 14 (.ext (.density density))) 45 borderVal) 43 (.i64 effBg))
    42 (.ext (.shape shId))) 41 (.ext (.modifier modBg false false false false))) 15 (.i32 0)) 46 (.f32 (shElev * density))
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 39) SurfaceKt_Surface_o_FOJdg_lambda_1_prog 77 (SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 77)
      ⟨77, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_o_FOJdg_lambda_1_prog 116 (SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 116)
        ⟨116, [.f32 (shElev * density), borderVal, .i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         l2, jh, hp⟩ := by jvm_rfl
  have hBorderEq : (match borderOpt with | some (w, bc) => .ext (.borderStroke w bc) | none => .null) = borderVal := by
    cases hasB <;> rfl
  rcases m3sc_execSurfaceMod_eq modBg shId effBg borderOpt (shElev * density) hp objs with ⟨endStM, hMod, hHpM, hJhM⟩
  rw [hBorderEq] at hMod
  let resMod : JvmVal M3uiExt := .ext (.modifier (some effBg) true borderOpt.isSome (decide (shElev * density > Float32.ofBits 0)) false)
  let hp1 := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) false
  have htail : (runJvmResFast m3uiMidHooks 327 SurfaceKt_Surface_o_FOJdg_lambda_1_prog 117 (SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 117)
      ⟨117, [resMod], l2, jh, hp1⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) true, jh) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
  refine ⟨endSt, ?_, hHp, hJh⟩
  change runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_o_FOJdg_lambda_1_prog 0 SurfaceKt_Surface_o_FOJdg_lambda_1_prog st0 = _
  rw [show (420 : Nat) = 368 + 52 from rfl, h1 368]
  rw [show SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 76 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surfaceColorAtElevation-CLU3JFs" "(JFLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 77 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨77, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceColorAtElevFn col absElev 0 hp jh with
      | some (.i64 c) => Sum.inl (some (⟨77, [.i64 c, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_execSurfaceColorAtElevFn_eq s col absElev 0 hp objs rfl rfl hread]) rfl]
  rw [show (367 : Nat) = 328 + 39 from rfl, h2 328]
  rw [show SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 116 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surface-XO-JAsU" "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JLandroidx/compose/foundation/BorderStroke;F)Landroidx/compose/ui/Modifier;" ::
    SurfaceKt_Surface_o_FOJdg_lambda_1_prog.drop 117 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨117, [resMod], l2, jh, hp1⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceMod (.ext (.modifier modBg false false false false)) (.ext (.shape shId)) effBg borderVal (shElev * density) hp jh with
      | some (res, endSt) => Sum.inl (some (⟨117, [res], l2, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [hMod]; dsimp only; rw [hHpM, hJhM]; rfl) rfl]
  exact hT

theorem m3sc_surfaceKt_o_FOJdg_lambda_1_equiv (s : M3csColorScheme48) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (en : Bool) (localFg : UInt64) (tonalEn : Bool) :
    let hp := m3scExecHeap localFg (i32ToFloat32 0) tonalEn
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    let cTag := "ct"
    (∃ endSt,
      runJvmRes m3uiMidHooks 420 SurfaceKt_Surface_o_FOJdg_lambda_1_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if en then 1 else 0)), (8, .ext (.fn0 "onClick")), (9, .f32 shElev), (10, .ext (.fn2 cTag)), (11, .ext .composer), (12, .i32 0)]
          (m3uiSchemeHeap s) hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastBackgroundColor = some (m3scExpectedSurfaceBg hp s col absElev) ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiMidHooks 30 SurfaceKt_Surface_o_FOJdg_lambda_1_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if en then 1 else 0)), (8, .ext (.fn0 "onClick")), (9, .f32 shElev), (10, .ext (.fn2 cTag)), (11, .ext .composer), (12, .i32 0)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.ext .unitVal, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp borderVal cTag
  constructor
  · rcases m3sc_execSurfaceLambda1_gen s none shId col absElev shElev hasB en cTag localFg (i32ToFloat32 0) tonalEn (i32ToFloat32 1) (i32ToFloat32 0) (fun _ => 0.0) (fun c _ => c) (fun fg _ => fg) none none none none none (m3uiSchemeHeap s).objects rfl with ⟨endSt, hE, hHp, _⟩
    unfold m3uiExecSurfaceLambda1 at hE
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hE, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  · have hs : (runJvmResFast m3uiMidHooks 30 SurfaceKt_Surface_o_FOJdg_lambda_1_prog 0 SurfaceKt_Surface_o_FOJdg_lambda_1_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if en then 1 else 0)), (8, .ext (.fn0 "onClick")), (9, .f32 shElev), (10, .ext (.fn2 cTag)), (11, .ext .composer), (12, .i32 0)]
          (.i32 0) (m3scSkipHeap false) (m3uiSchemeHeap s))).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scSkipHeap false with lastSkipped := true }, m3uiSchemeHeap s) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

theorem m3sc_execSurfaceLambda2_gen (s : M3csColorScheme48) (modBg : Option UInt64) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (sel en : Bool) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32) (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (objs : Array (HeapObj M3uiExt)) (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    ∃ endSt,
      m3uiExecSurfaceLambda2 modBg shId col absElev shElev hasB sel en cTag hp jh =
        some (.ext .unitVal, endSt) ∧
      endSt.heap = m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) true ∧
      endSt.jvmHeap = jh := by
  intro jh hp effBg
  unfold m3uiExecSurfaceLambda2
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  let borderOpt : Option (Float32 × UInt64) := if hasB then some (i32ToFloat32 1, 0) else none
  let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext .interactionSource),
    (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if sel then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn0 "onClick")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    14 (.ext (.compositionLocal "LocalRippleThemeConfiguration"))) 15 (.ext .composer))
    16 (.i32 0)) 17 (.i32 0)) 18 (.ext (.rippleThemeConfig false))
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 52) SurfaceKt_Surface_d85dljk_lambda_1_prog 0 SurfaceKt_Surface_d85dljk_lambda_1_prog st0 =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_d85dljk_lambda_1_prog 76 (SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 76)
        ⟨76, [.i32 0, .ext .composer, .f32 absElev, .i64 col, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1
    14 (.ext (.compositionLocal "LocalDensity"))) 15 (.ext .composer)) 16 (.i32 0)) 17 (.i32 0))
    18 (.ext (.density density))) 15 (.ext (.density density))) 46 borderVal) 44 (.i64 effBg))
    43 (.ext (.shape shId))) 42 (.ext (.modifier modBg false false false false))) 16 (.i32 0)) 47 (.f32 (shElev * density))
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 39) SurfaceKt_Surface_d85dljk_lambda_1_prog 77 (SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 77)
      ⟨77, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_d85dljk_lambda_1_prog 116 (SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 116)
        ⟨116, [.f32 (shElev * density), borderVal, .i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         l2, jh, hp⟩ := by jvm_rfl
  have hBorderEq : (match borderOpt with | some (w, bc) => .ext (.borderStroke w bc) | none => .null) = borderVal := by
    cases hasB <;> rfl
  rcases m3sc_execSurfaceMod_eq modBg shId effBg borderOpt (shElev * density) hp objs with ⟨endStM, hMod, hHpM, hJhM⟩
  rw [hBorderEq] at hMod
  let resMod : JvmVal M3uiExt := .ext (.modifier (some effBg) true borderOpt.isSome (decide (shElev * density > Float32.ofBits 0)) false)
  let hp1 := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) false
  have htail : (runJvmResFast m3uiMidHooks 327 SurfaceKt_Surface_d85dljk_lambda_1_prog 117 (SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 117)
      ⟨117, [resMod], l2, jh, hp1⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) true, jh) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
  refine ⟨endSt, ?_, hHp, hJh⟩
  change runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_d85dljk_lambda_1_prog 0 SurfaceKt_Surface_d85dljk_lambda_1_prog st0 = _
  rw [show (420 : Nat) = 368 + 52 from rfl, h1 368]
  rw [show SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 76 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surfaceColorAtElevation-CLU3JFs" "(JFLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 77 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨77, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceColorAtElevFn col absElev 0 hp jh with
      | some (.i64 c) => Sum.inl (some (⟨77, [.i64 c, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_execSurfaceColorAtElevFn_eq s col absElev 0 hp objs rfl rfl hread]) rfl]
  rw [show (367 : Nat) = 328 + 39 from rfl, h2 328]
  rw [show SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 116 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surface-XO-JAsU" "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JLandroidx/compose/foundation/BorderStroke;F)Landroidx/compose/ui/Modifier;" ::
    SurfaceKt_Surface_d85dljk_lambda_1_prog.drop 117 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨117, [resMod], l2, jh, hp1⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceMod (.ext (.modifier modBg false false false false)) (.ext (.shape shId)) effBg borderVal (shElev * density) hp jh with
      | some (res, endSt) => Sum.inl (some (⟨117, [res], l2, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [hMod]; dsimp only; rw [hHpM, hJhM]; rfl) rfl]
  exact hT

theorem m3sc_surfaceKt_d85dljk_lambda_1_equiv (s : M3csColorScheme48) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (sel en : Bool) (localFg : UInt64) (tonalEn : Bool) :
    let hp := m3scExecHeap localFg (i32ToFloat32 0) tonalEn
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    let cTag := "ct"
    (∃ endSt,
      runJvmRes m3uiMidHooks 420 SurfaceKt_Surface_d85dljk_lambda_1_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if sel then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn0 "onClick")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)]
          (m3uiSchemeHeap s) hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastBackgroundColor = some (m3scExpectedSurfaceBg hp s col absElev) ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiMidHooks 30 SurfaceKt_Surface_d85dljk_lambda_1_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if sel then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn0 "onClick")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.ext .unitVal, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp borderVal cTag
  constructor
  · rcases m3sc_execSurfaceLambda2_gen s none shId col absElev shElev hasB sel en cTag localFg (i32ToFloat32 0) tonalEn (i32ToFloat32 1) (i32ToFloat32 0) (fun _ => 0.0) (fun c _ => c) (fun fg _ => fg) none none none none none (m3uiSchemeHeap s).objects rfl with ⟨endSt, hE, hHp, _⟩
    unfold m3uiExecSurfaceLambda2 at hE
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hE, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  · have hs : (runJvmResFast m3uiMidHooks 30 SurfaceKt_Surface_d85dljk_lambda_1_prog 0 SurfaceKt_Surface_d85dljk_lambda_1_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if sel then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn0 "onClick")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)]
          (.i32 0) (m3scSkipHeap false) (m3uiSchemeHeap s))).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scSkipHeap false with lastSkipped := true }, m3uiSchemeHeap s) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

theorem m3sc_execSurfaceLambda3_gen (s : M3csColorScheme48) (modBg : Option UInt64) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (chk en : Bool) (cTag : String)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (pCC : Option UInt64) (pAE : Option Float32) (lSC lSCC : Option UInt64) (lSTE : Option Float32)
    (objs : Array (HeapObj M3uiExt)) (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    ∃ endSt,
      m3uiExecSurfaceLambda3 modBg shId col absElev shElev hasB chk en cTag hp jh =
        some (.ext .unitVal, endSt) ∧
      endSt.heap = m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) true ∧
      endSt.jvmHeap = jh := by
  intro jh hp effBg
  unfold m3uiExecSurfaceLambda3
  let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
  let borderOpt : Option (Float32 × UInt64) := if hasB then some (i32ToFloat32 1, 0) else none
  let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext .interactionSource),
    (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if chk then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn1 "onChecked")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    14 (.ext (.compositionLocal "LocalRippleThemeConfiguration"))) 15 (.ext .composer))
    16 (.i32 0)) 17 (.i32 0)) 18 (.ext (.rippleThemeConfig false))
  have h1 (k : Nat) : runJvmResFast m3uiMidHooks (k + 52) SurfaceKt_Surface_d85dljk_lambda_3_prog 0 SurfaceKt_Surface_d85dljk_lambda_3_prog st0 =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_d85dljk_lambda_3_prog 76 (SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 76)
        ⟨76, [.i32 0, .ext .composer, .f32 absElev, .i64 col, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         l1, jh, hp⟩ := by jvm_rfl
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1
    14 (.ext (.compositionLocal "LocalDensity"))) 15 (.ext .composer)) 16 (.i32 0)) 17 (.i32 0))
    18 (.ext (.density density))) 15 (.ext (.density density))) 46 borderVal) 44 (.i64 effBg))
    43 (.ext (.shape shId))) 42 (.ext (.modifier modBg false false false false))) 16 (.i32 0)) 47 (.f32 (shElev * density))
  have h2 (k : Nat) : runJvmResFast m3uiMidHooks (k + 39) SurfaceKt_Surface_d85dljk_lambda_3_prog 77 (SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 77)
      ⟨77, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_d85dljk_lambda_3_prog 116 (SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 116)
        ⟨116, [.f32 (shElev * density), borderVal, .i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)],
         l2, jh, hp⟩ := by jvm_rfl
  have hBorderEq : (match borderOpt with | some (w, bc) => .ext (.borderStroke w bc) | none => .null) = borderVal := by
    cases hasB <;> rfl
  rcases m3sc_execSurfaceMod_eq modBg shId effBg borderOpt (shElev * density) hp objs with ⟨endStM, hMod, hHpM, hJhM⟩
  rw [hBorderEq] at hMod
  let resMod : JvmVal M3uiExt := .ext (.modifier (some effBg) true borderOpt.isSome (decide (shElev * density > Float32.ofBits 0)) false)
  let hp1 := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) false
  have htail : (runJvmResFast m3uiMidHooks 327 SurfaceKt_Surface_d85dljk_lambda_3_prog 117 (SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 117)
      ⟨117, [resMod], l2, jh, hp1⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver pCC pAE lSC lSCC lSTE (some effBg) true, jh) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists htail with ⟨endSt, hT, hHp, hJh⟩
  refine ⟨endSt, ?_, hHp, hJh⟩
  change runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_d85dljk_lambda_3_prog 0 SurfaceKt_Surface_d85dljk_lambda_3_prog st0 = _
  rw [show (420 : Nat) = 368 + 52 from rfl, h1 368]
  rw [show SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 76 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surfaceColorAtElevation-CLU3JFs" "(JFLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 77 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨77, [.i64 effBg, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceColorAtElevFn col absElev 0 hp jh with
      | some (.i64 c) => Sum.inl (some (⟨77, [.i64 c, .ext (.shape shId), .ext (.modifier modBg false false false false)], l1, jh, hp⟩ : JvmState M3uiExt M3uiHeap))
      | _ => Sum.inr none) = _
    rw [m3sc_execSurfaceColorAtElevFn_eq s col absElev 0 hp objs rfl rfl hread]) rfl]
  rw [show (367 : Nat) = 328 + 39 from rfl, h2 328]
  rw [show SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 116 =
    .invokestatic "androidx/compose/material3/SurfaceKt" "surface-XO-JAsU" "(Landroidx/compose/ui/Modifier;Landroidx/compose/ui/graphics/Shape;JLandroidx/compose/foundation/BorderStroke;F)Landroidx/compose/ui/Modifier;" ::
    SurfaceKt_Surface_d85dljk_lambda_3_prog.drop 117 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨117, [resMod], l2, jh, hp1⟩) rfl (by intro h; cases h) (by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
    dsimp only [m3uiMidHooks]
    change (match m3uiExecSurfaceMod (.ext (.modifier modBg false false false false)) (.ext (.shape shId)) effBg borderVal (shElev * density) hp jh with
      | some (res, endSt) => Sum.inl (some (⟨117, [res], l2, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
      | none => Sum.inr none) = _
    rw [hMod]; dsimp only; rw [hHpM, hJhM]; rfl) rfl]
  exact hT

theorem m3sc_surfaceKt_d85dljk_lambda_3_equiv (s : M3csColorScheme48) (shId : Nat)
    (col : UInt64) (absElev shElev : Float32) (hasB : Bool) (chk en : Bool) (localFg : UInt64) (tonalEn : Bool) :
    let hp := m3scExecHeap localFg (i32ToFloat32 0) tonalEn
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    let cTag := "ct"
    (∃ endSt,
      runJvmRes m3uiMidHooks 420 SurfaceKt_Surface_d85dljk_lambda_3_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if chk then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn1 "onChecked")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)]
          (m3uiSchemeHeap s) hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastBackgroundColor = some (m3scExpectedSurfaceBg hp s col absElev) ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiMidHooks 30 SurfaceKt_Surface_d85dljk_lambda_3_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if chk then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn1 "onChecked")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.ext .unitVal, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp borderVal cTag
  constructor
  · rcases m3sc_execSurfaceLambda3_gen s none shId col absElev shElev hasB chk en cTag localFg (i32ToFloat32 0) tonalEn (i32ToFloat32 1) (i32ToFloat32 0) (fun _ => 0.0) (fun c _ => c) (fun fg _ => fg) none none none none none (m3uiSchemeHeap s).objects rfl with ⟨endSt, hE, hHp, _⟩
    unfold m3uiExecSurfaceLambda3 at hE
    exact ⟨endSt, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hE, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  · have hs : (runJvmResFast m3uiMidHooks 30 SurfaceKt_Surface_d85dljk_lambda_3_prog 0 SurfaceKt_Surface_d85dljk_lambda_3_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext .interactionSource),
          (2, .ext (.shape shId)), (3, .i64 col), (5, .f32 absElev), (6, borderVal), (7, .i32 (if chk then 1 else 0)), (8, .i32 (if en then 1 else 0)), (9, .ext (.fn1 "onChecked")), (10, .f32 shElev), (11, .ext (.fn2 cTag)), (12, .ext .composer), (13, .i32 0)]
          (.i32 0) (m3scSkipHeap false) (m3uiSchemeHeap s))).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scSkipHeap false with lastSkipped := true }, m3uiSchemeHeap s) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

private theorem m3sc_step_drawBehind_vz10 (pc : Nat) (pCol : UInt64) (schAddr : Nat)
    (tonalEn : Bool) (absElev : Float32) (mod : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt))
    (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (endSt : JvmState M3uiExt M3uiHeap)
    (hExec : m3uiExecSurfaceVz10 pCol schAddr tonalEn absElev hp jh = some (.ext .unitVal, endSt)) :
    stepInstr m3uiMidHooks
      (.invokestatic "androidx/compose/ui/draw/DrawModifierKt" "drawBehind" "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;")
      ⟨pc, .ext (.drawBehindVz10 pCol schAddr tonalEn absElev) :: mod :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, mod :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
  dsimp only [m3uiMidHooks]
  change (match m3uiExecSurfaceVz10 pCol schAddr tonalEn absElev hp jh with
    | some (_, e) => Sum.inl (some (⟨pc + 1, mod :: rest, locs, e.jvmHeap, e.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hExec]

private theorem m3sc_vz2T9sI_lambda_0_from103 (s : M3csColorScheme48) (pCol : UInt64) (tonalEn : Bool)
    (absElev : Float32) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (hsh : hp.shouldExecute = true)
    (hins : hp.inserting = false) (hrem : hp.rememberedVal = .ext .composerEmpty)
    (lStart : Nat → JvmVal M3uiExt) (modTop modRes : JvmVal M3uiExt) (fuel : Nat)
    (h103 : ∀ (k : Nat), runJvmResFast m3uiMidHooks (k + 43) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 103
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 103)
        ⟨103, [modTop, .ext (.modifier none false false false false)], lStart, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 146
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 146)
        ⟨146, [.f32 absElev, .i32 (if tonalEn then 1 else 0), .heapRef 0, .ext (.colorProducer pCol)],
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lStart
            10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
            37 modRes) 15 (.i32 0),
          m3uiSchemeHeap s, hp⟩)
    (hMid : ∀ (k : Nat), runJvmResFast m3uiMidHooks (k + 15) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 147
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 147)
        ⟨147, [.ext (.drawBehindVz10 pCol 0 tonalEn absElev)],
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lStart
            10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
            37 modRes) 15 (.i32 0),
          m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 163
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 163)
        ⟨163, [.ext (.drawBehindVz10 pCol 0 tonalEn absElev), modRes],
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lStart
            10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
            37 modRes) 15 (.i32 0)) 16 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))) 9 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev)),
          m3uiSchemeHeap s, hp⟩)
    (hTail : ∀ (hpD : M3uiHeap),
        hpD.traceEnabled = false → hpD.inserting = false →
        (runJvmResFast m3uiMidHooks (fuel - 60) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 164
          (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 164)
          ⟨164, [modRes],
            setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lStart
              10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
              37 modRes) 15 (.i32 0)) 16 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))) 9 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev)),
            m3uiSchemeHeap s, hpD⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { hpD with lastContentInvoked := true }, m3uiSchemeHeap s))
    (hfuel : fuel ≥ 60) :
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    (runJvmResFast m3uiMidHooks fuel SurfaceKt_Surface_vz2T9sI_lambda_0_prog 103
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 103)
      ⟨103, [modTop, .ext (.modifier none false false false false)], lStart, m3uiSchemeHeap s, hp⟩).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { hp with lastDrawRectColor := some effCol, lastContentInvoked := true }, m3uiSchemeHeap s) := by
  intro effCol
  let _ := hsh
  let _ := hrem
  let l146 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lStart
    10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
    37 modRes) 15 (.i32 0)
  let l163 := setLocal (setLocal l146 16 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))) 9 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))
  rcases m3sc_execSurfaceVz10_eq s pCol tonalEn absElev hp with ⟨endStD, hDExec, hDHp, hDJh⟩
  rw [show fuel = (fuel - 43) + 43 by omega, h103 (fuel - 43)]
  rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 146 =
    .invokedynamic "LambdaMetafactory" m3uiIndynVz10Arg m3uiIndynVz10Desc ::
    SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 147 from rfl]
  rw [show fuel - 43 = (fuel - 44) + 1 by omega]
  have hBne : ((if tonalEn then (1 : UInt32) else 0) != 0) = tonalEn := by cases tonalEn <;> rfl
  rw [m3ui_runJvmResFast_step m3uiMidHooks
    (st' := ⟨147, [.ext (.drawBehindVz10 pCol 0 tonalEn absElev)], l146, m3uiSchemeHeap s, hp⟩)
    rfl (by intro h; cases h) (by
      have hi := m3ui_step_indyn_vz10
        ⟨146, [.f32 absElev, .i32 (if tonalEn then 1 else 0), .heapRef 0, .ext (.colorProducer pCol)],
          l146, m3uiSchemeHeap s, hp⟩
        absElev (if tonalEn then 1 else 0) 0 pCol [] rfl
      rw [hBne] at hi; exact hi) rfl]
  rw [show fuel - 44 = (fuel - 59) + 15 by omega, hMid (fuel - 59)]
  rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 163 =
    .invokestatic "androidx/compose/ui/draw/DrawModifierKt" "drawBehind" "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;" ::
    SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 164 from rfl]
  rw [show fuel - 59 = (fuel - 60) + 1 by omega]
  rw [m3ui_runJvmResFast_step m3uiMidHooks
    (st' := ⟨164, [modRes], l163, endStD.jvmHeap, endStD.heap⟩)
    rfl (by intro h; cases h)
    (m3sc_step_drawBehind_vz10 163 pCol 0 tonalEn absElev modRes [] l163 (m3uiSchemeHeap s) hp endStD hDExec) rfl]
  rw [hDJh, hDHp]
  exact hTail { hp with lastDrawRectColor := some effCol } htr hins

private theorem m3sc_vz2T9sI_lambda_0_branch_96 (s : M3csColorScheme48) (pCol : UInt64) (tonalEn : Bool)
    (shElev absElev : Float32) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (hsh : hp.shouldExecute = true)
    (hins : hp.inserting = false) (hrem : hp.rememberedVal = .ext .composerEmpty) :
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
      (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
      (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
      (.i32 0) hp (m3uiSchemeHeap s)
    let l1 := setLocal (setLocal st0.locals 9 (.i32 0)) 10 (.i32 0)
    (runJvmResFast m3uiMidHooks 391 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 96
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 96)
      ⟨96, [.ext (.modifier none false false false false)], l1, m3uiSchemeHeap s, hp⟩).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { hp with lastDrawRectColor := some effCol, lastContentInvoked := true }, m3uiSchemeHeap s) := by
  intro effCol st0 l1
  let mod0 : JvmVal M3uiExt := .ext (.modifier none false false false false)
  let l0 := (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
    (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
    (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
  let l1g := setLocal (setLocal l0 9 (.i32 0)) 10 (.i32 0)
  have h0g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 7) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 96
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 96)
      ⟨96, [mod0], l1g, ⟨os, []⟩, hp⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 103
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 103)
      ⟨103, [mod0, mod0], l1g, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h103g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 43) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 103
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 103)
      ⟨103, [mod0, mod0], l1g, ⟨os, []⟩, hp⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 146
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 146)
      ⟨146, [.f32 absElev, .i32 (if tonalEn then 1 else 0), .heapRef 0, .ext (.colorProducer pCol)],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1g
          10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
          37 mod0) 15 (.i32 0), ⟨os, []⟩, hp⟩ := by
    cases hp; dsimp only at hrem; subst hrem; cases tonalEn <;> jvm_rfl
  have hMidg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 15) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 147
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 147)
      ⟨147, [.ext (.drawBehindVz10 pCol 0 tonalEn absElev)],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1g
          10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
          37 mod0) 15 (.i32 0), ⟨os, []⟩, hp⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 163
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 163)
      ⟨163, [.ext (.drawBehindVz10 pCol 0 tonalEn absElev), mod0],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1g
          10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
          37 mod0) 15 (.i32 0)) 16 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))) 9 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev)),
        ⟨os, []⟩, hp⟩ := by jvm_rfl
  have hTailg (os : Array (HeapObj M3uiExt)) (hpD : M3uiHeap) (htrD : hpD.traceEnabled = false) (hinsD : hpD.inserting = false) :
      (runJvmResFast m3uiMidHooks (384 - 60) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 164
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 164)
        ⟨164, [mod0],
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1g
            10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
            37 mod0) 15 (.i32 0)) 16 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))) 9 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev)),
          ⟨os, []⟩, hpD⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { hpD with lastContentInvoked := true }, ⟨os, []⟩) := by
    cases hpD; dsimp only at htrD hinsD; subst htrD hinsD; jvm_rfl
  change (runJvmResFast m3uiMidHooks 391 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 96
    (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 96)
    ⟨96, [mod0], l1g, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) = _
  rw [show (391 : Nat) = 384 + 7 from rfl, h0g (m3uiSchemeHeap s).objects 384]
  exact m3sc_vz2T9sI_lambda_0_from103 s pCol tonalEn absElev hp htr hsh hins hrem l1g mod0 mod0 384
    (h103g (m3uiSchemeHeap s).objects) (hMidg (m3uiSchemeHeap s).objects) (hTailg (m3uiSchemeHeap s).objects) (by omega)

private theorem m3sc_vz2T9sI_lambda_0_branch_gt (s : M3csColorScheme48) (pCol : UInt64) (tonalEn : Bool)
    (shElev absElev : Float32) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (hsh : hp.shouldExecute = true)
    (hins : hp.inserting = false) (hrem : hp.rememberedVal = .ext .composerEmpty) :
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
      (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
      (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
      (.i32 0) hp (m3uiSchemeHeap s)
    let l1 := setLocal (setLocal st0.locals 9 (.i32 0)) 10 (.i32 0)
    (runJvmResFast m3uiMidHooks 392 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 34
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34)
      ⟨34, [.i32 1, .ext (.modifier none false false false false)], l1, m3uiSchemeHeap s, hp⟩).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { hp with lastDrawRectColor := some effCol, lastContentInvoked := true }, m3uiSchemeHeap s) := by
  intro effCol st0 l1
  let fn1 : JvmVal M3uiExt := .ext (.fn1 "Surface_vz2T9sI$lambda$0$0$0")
  let mod0 : JvmVal M3uiExt := .ext (.modifier none false false false false)
  let modSh : JvmVal M3uiExt := .ext (.modifier none false false true false)
  let l0 := (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
    (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
    (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
  let l1g := setLocal (setLocal l0 9 (.i32 0)) 10 (.i32 0)
  let lGt71 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l1g
    11 (.ext .composer)) 12 (.i32 0)) 13 (.i32 0)) 14 (.ext .composerEmpty)) 15 (.i32 0))
    38 mod0) 37 mod0) 16 (.i32 0)
  let lGt := setLocal (setLocal (setLocal (setLocal lGt71 39 fn1) 17 fn1) 10 fn1) 9 modSh
  have h0ag (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 37) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 34
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34)
      ⟨34, [.i32 1, mod0], l1g, ⟨os, []⟩, hp⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 71
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 71)
      ⟨71, [.f32 shElev], lGt71, ⟨os, []⟩, hp⟩ := by
    cases hp; dsimp only at hrem; subst hrem; jvm_rfl
  have h0bg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 23) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 72
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 72)
      ⟨72, [fn1], lGt71, ⟨os, []⟩, hp⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 103
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 103)
      ⟨103, [modSh, mod0], lGt, ⟨os, []⟩, hp⟩ := by jvm_rfl
  have h103g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 43) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 103
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 103)
      ⟨103, [modSh, mod0], lGt, ⟨os, []⟩, hp⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 146
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 146)
      ⟨146, [.f32 absElev, .i32 (if tonalEn then 1 else 0), .heapRef 0, .ext (.colorProducer pCol)],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lGt
          10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
          37 modSh) 15 (.i32 0), ⟨os, []⟩, hp⟩ := by
    cases hp; dsimp only at hrem; subst hrem; cases tonalEn <;> jvm_rfl
  have hMidg (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 15) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 147
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 147)
      ⟨147, [.ext (.drawBehindVz10 pCol 0 tonalEn absElev)],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lGt
          10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
          37 modSh) 15 (.i32 0), ⟨os, []⟩, hp⟩ =
    runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 163
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 163)
      ⟨163, [.ext (.drawBehindVz10 pCol 0 tonalEn absElev), modSh],
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lGt
          10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
          37 modSh) 15 (.i32 0)) 16 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))) 9 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev)),
        ⟨os, []⟩, hp⟩ := by jvm_rfl
  have hTailg (os : Array (HeapObj M3uiExt)) (hpD : M3uiHeap) (htrD : hpD.traceEnabled = false) (hinsD : hpD.inserting = false) :
      (runJvmResFast m3uiMidHooks (331 - 60) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 164
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 164)
        ⟨164, [modSh],
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal lGt
            10 (.ext .composer)) 11 (.i32 0)) 12 (.i32 0)) 13 (.ext .composerEmpty)) 14 (.i32 0))
            37 modSh) 15 (.i32 0)) 16 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev))) 9 (.ext (.drawBehindVz10 pCol 0 tonalEn absElev)),
          ⟨os, []⟩, hpD⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { hpD with lastContentInvoked := true }, ⟨os, []⟩) := by
    cases hpD; dsimp only at htrD hinsD; subst htrD hinsD; jvm_rfl
  change (runJvmResFast m3uiMidHooks 392 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 34
    (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34)
    ⟨34, [.i32 1, mod0], l1g, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) = _
  rw [show (392 : Nat) = 355 + 37 from rfl, h0ag (m3uiSchemeHeap s).objects 355]
  rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 71 =
    .invokedynamic "LambdaMetafactory" m3uiIndynVz00Arg m3uiIndynVz00Desc ::
    SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 72 from rfl]
  rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨72, [fn1], lGt71, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩)
    rfl (by intro h; cases h)
    (m3ui_step_indyn_vz00 ⟨71, [.f32 shElev], lGt71, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ (.f32 shElev) [] rfl) rfl]
  rw [show (354 : Nat) = 331 + 23 from rfl, h0bg (m3uiSchemeHeap s).objects 331]
  exact m3sc_vz2T9sI_lambda_0_from103 s pCol tonalEn absElev hp htr hsh hins hrem lGt modSh modSh 331
    (h103g (m3uiSchemeHeap s).objects) (hMidg (m3uiSchemeHeap s).objects) (hTailg (m3uiSchemeHeap s).objects) (by omega)

private theorem m3sc_vz2T9sI_lambda_0_branch (s : M3csColorScheme48) (pCol : UInt64) (tonalEn : Bool)
    (shElev absElev : Float32) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (hsh : hp.shouldExecute = true)
    (hins : hp.inserting = false) (hrem : hp.rememberedVal = .ext .composerEmpty)
    (cmpVal : UInt32) (hcmp : cmpVal = 0xFFFFFFFF ∨ cmpVal = 1 ∨ cmpVal = 0) :
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
      (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
      (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
      (.i32 0) hp (m3uiSchemeHeap s)
    let l1 := setLocal (setLocal st0.locals 9 (.i32 0)) 10 (.i32 0)
    (runJvmResFast m3uiMidHooks 392 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 34
      (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34)
      ⟨34, [.i32 cmpVal, .ext (.modifier none false false false false)], l1, m3uiSchemeHeap s, hp⟩).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitVal, { hp with lastDrawRectColor := some effCol, lastContentInvoked := true }, m3uiSchemeHeap s) := by
  intro effCol st0 l1
  rcases hcmp with rfl | rfl | rfl
  · have hstep (k : Nat) : runJvmResFast m3uiMidHooks (k + 1) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 34
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34)
        ⟨34, [.i32 0xFFFFFFFF, .ext (.modifier none false false false false)], l1, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 96
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 96)
        ⟨96, [.ext (.modifier none false false false false)], l1, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
    rw [show (392 : Nat) = 391 + 1 from rfl, hstep 391]
    exact m3sc_vz2T9sI_lambda_0_branch_96 s pCol tonalEn shElev absElev hp htr hsh hins hrem
  · exact m3sc_vz2T9sI_lambda_0_branch_gt s pCol tonalEn shElev absElev hp htr hsh hins hrem
  · have hstep (k : Nat) : runJvmResFast m3uiMidHooks (k + 1) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 34
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34)
        ⟨34, [.i32 0, .ext (.modifier none false false false false)], l1, m3uiSchemeHeap s, hp⟩ =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 96
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 96)
        ⟨96, [.ext (.modifier none false false false false)], l1, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
    rw [show (392 : Nat) = 391 + 1 from rfl, hstep 391]
    exact m3sc_vz2T9sI_lambda_0_branch_96 s pCol tonalEn shElev absElev hp htr hsh hins hrem

private theorem m3sc_execSurfaceLambda4_eq (s : M3csColorScheme48) (pCol : UInt64)
    (tonalEn : Bool) (shElev absElev : Float32) (hp : M3uiHeap)
    (htr : hp.traceEnabled = false) (hsh : hp.shouldExecute = true)
    (hins : hp.inserting = false) (hrem : hp.rememberedVal = .ext .composerEmpty) :
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    ∃ endSt,
      runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
          (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
          (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
          (.i32 0) hp (m3uiSchemeHeap s)) = some (.ext .unitVal, endSt) ∧
      endSt.heap = { hp with lastDrawRectColor := some effCol, lastContentInvoked := true } ∧
      endSt.jvmHeap = m3uiSchemeHeap s := by
  intro effCol
  let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
    (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
    (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
    (.i32 0) hp (m3uiSchemeHeap s)
  let l0 := (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
    (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
    (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
  let l1 := setLocal (setLocal l0 9 (.i32 0)) 10 (.i32 0)
  have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiMidHooks (k + 27) SurfaceKt_Surface_vz2T9sI_lambda_0_prog 0
      SurfaceKt_Surface_vz2T9sI_lambda_0_prog
      (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
        (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
        (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp ⟨os, []⟩) =
      runJvmResFast m3uiMidHooks k SurfaceKt_Surface_vz2T9sI_lambda_0_prog 33
        (SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 33)
        ⟨33, [.f32 (i32ToFloat32 0), .f32 shElev, .ext (.modifier none false false false false)],
         l1, ⟨os, []⟩, hp⟩ := by
    cases hp; dsimp only at htr hsh; subst htr hsh; cases tonalEn <;> jvm_rfl
  have h1 := h1g (m3uiSchemeHeap s).objects
  have hstep : stepInstr m3uiMidHooks (.invokestatic "androidx/compose/ui/unit/Dp" "compareTo-0680j_4" "(FF)I")
      ⟨33, [.f32 (i32ToFloat32 0), .f32 shElev, .ext (.modifier none false false false false)],
       l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩ =
      .inl (some ⟨34, [.i32 (if shElev < i32ToFloat32 0 then 0xFFFFFFFF else if shElev > i32ToFloat32 0 then 1 else 0),
                       .ext (.modifier none false false false false)], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) := by
    unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25; rfl
  by_cases hlt : shElev < i32ToFloat32 0
  · rcases m3sc_runJvmResFast_tail_exists (m3sc_vz2T9sI_lambda_0_branch s pCol tonalEn shElev absElev hp htr hsh hins hrem 0xFFFFFFFF (Or.inl rfl)) with ⟨es, hT, hHp, hJh⟩
    refine ⟨es, ?_, hHp, hJh⟩
    change runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
      (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
        (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
        (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩) = _
    rw [show (420 : Nat) = 393 + 27 from rfl, h1 393]
    rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 33 = .invokestatic "androidx/compose/ui/unit/Dp" "compareTo-0680j_4" "(FF)I" :: SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34 from rfl]
    rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨34, [.i32 0xFFFFFFFF, .ext (.modifier none false false false false)], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep]; simp [hlt]) rfl]
    exact hT
  · by_cases hgt : shElev > i32ToFloat32 0
    · rcases m3sc_runJvmResFast_tail_exists (m3sc_vz2T9sI_lambda_0_branch s pCol tonalEn shElev absElev hp htr hsh hins hrem 1 (Or.inr (Or.inl rfl))) with ⟨es, hT, hHp, hJh⟩
      refine ⟨es, ?_, hHp, hJh⟩
      change runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
          (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
          (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩) = _
      rw [show (420 : Nat) = 393 + 27 from rfl, h1 393]
      rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 33 = .invokestatic "androidx/compose/ui/unit/Dp" "compareTo-0680j_4" "(FF)I" :: SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨34, [.i32 1, .ext (.modifier none false false false false)], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep]; simp [hlt, hgt]) rfl]
      exact hT
    · rcases m3sc_runJvmResFast_tail_exists (m3sc_vz2T9sI_lambda_0_branch s pCol tonalEn shElev absElev hp htr hsh hins hrem 0 (Or.inr (Or.inr rfl))) with ⟨es, hT, hHp, hJh⟩
      refine ⟨es, ?_, hHp, hJh⟩
      change runJvmResFast m3uiMidHooks 420 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
          (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
          (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)] (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩) = _
      rw [show (420 : Nat) = 393 + 27 from rfl, h1 393]
      rw [show SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 33 = .invokestatic "androidx/compose/ui/unit/Dp" "compareTo-0680j_4" "(FF)I" :: SurfaceKt_Surface_vz2T9sI_lambda_0_prog.drop 34 from rfl]
      rw [m3ui_runJvmResFast_step m3uiMidHooks (st' := ⟨34, [.i32 0, .ext (.modifier none false false false false)], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h) (by rw [hstep]; simp [hlt, hgt]) rfl]
      exact hT

theorem m3sc_surfaceKt_vz2T9sI_lambda_0_equiv (s : M3csColorScheme48) (pCol : UInt64)
    (tonalEn : Bool) (shElev absElev : Float32)
    (logFn : Float → Float := fun _ => 0.0)
    (copyAlpha : UInt64 → Float32 → UInt64 := fun c _ => c)
    (compOver : UInt64 → UInt64 → UInt64 := fun fg _ => fg) :
    let hp := m3scExecHeap 0 (i32ToFloat32 0) tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let effCol := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s absElev else pCol
    (∃ endSt,
      runJvmRes m3uiMidHooks 420 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
          (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
          (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
          (m3uiSchemeHeap s) hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.lastDrawRectColor = some effCol ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiMidHooks 30 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
          (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
          (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.ext .unitVal, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp effCol
  constructor
  · rcases m3sc_execSurfaceLambda4_eq s pCol tonalEn shElev absElev hp rfl rfl rfl rfl with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp], by rw [hHp]⟩
  · have h : (runJvmResFast m3uiMidHooks 30 SurfaceKt_Surface_vz2T9sI_lambda_0_prog 0 SurfaceKt_Surface_vz2T9sI_lambda_0_prog
        (initJvmState [(0, .ext (.modifier none false false false false)), (1, .f32 shElev),
          (2, .ext (.colorProducer pCol)), (3, .heapRef 0), (4, .i32 (if tonalEn then 1 else 0)),
          (5, .f32 absElev), (6, .ext (.fn2 "ct")), (7, .ext .composer), (8, .i32 0)]
          (.i32 0) (m3scSkipHeap false) (m3uiSchemeHeap s))).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.ext .unitVal, { m3scSkipHeap false with lastSkipped := true }, m3uiSchemeHeap s) := by cases tonalEn <;> jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists h with ⟨es, hR, hHp, _⟩
    exact ⟨es, runJvmRes_of_runJvmResFast m3uiMidHooks _ _ _ _ _ _ rfl rfl hR, by rw [hHp]⟩

private theorem m3sc_step_clp_surfaceLambda0 (pc arrAddr : Nat)
    (modBg : Option UInt64) (shId : Nat) (col contentCol : UInt64) (absElev shElev : Float32)
    (hasB : Bool) (cTag : String) (locs : Nat → JvmVal M3uiExt)
    (jh : JvmHeap M3uiExt) (hp hp1 : M3uiHeap) (endSt : JvmState M3uiExt M3uiHeap)
    (hget : jh.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue"
      #[.ext (.providedVal "LocalContentColor" contentCol (i32ToFloat32 0) m3csColorUnspecified),
        .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)]))
    (hhp1 : { hp with localContentColor := contentCol, providedContentColor := some contentCol,
                      localAbsTonalElevation := absElev, providedAbsElevation := some absElev } = hp1)
    (hlam : m3uiExecSurfaceLambda0 modBg shId col absElev shElev hasB cTag hp1 jh = some (.ext .unitVal, endSt)) :
    stepInstr m3uiTopHooks
      (.invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
        "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
      ⟨pc, [.i32 48, .ext .composer, .ext (.surfaceLambda0 modBg shId col absElev shElev hasB cTag), .heapRef arrAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩) := by
  change (match m3uiExecSurfaceLambda0 modBg shId col absElev shElev hasB cTag
    (match jh.get? arrAddr with
     | some (.objArray _ elems) =>
       elems.foldl (fun acc v => match v with
         | .ext (.providedVal "LocalContentColor" c _ _) =>
           { acc with localContentColor := c, providedContentColor := some c }
         | .ext (.providedVal "LocalAbsoluteTonalElevation" _ dpVal _) =>
           { acc with localAbsTonalElevation := dpVal, providedAbsElevation := some dpVal }
         | _ => acc) hp
     | _ => hp) jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hget]
  change (match m3uiExecSurfaceLambda0 modBg shId col absElev shElev hasB cTag
    { hp with localContentColor := contentCol, providedContentColor := some contentCol,
              localAbsTonalElevation := absElev, providedAbsElevation := some absElev } jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hhp1, hlam]

private theorem m3sc_step_clp_surfaceLambda1 (pc arrAddr : Nat)
    (modBg : Option UInt64) (shId : Nat) (col contentCol : UInt64) (absElev shElev : Float32)
    (hasB en : Bool) (cTag : String) (locs : Nat → JvmVal M3uiExt)
    (jh : JvmHeap M3uiExt) (hp hp1 : M3uiHeap) (endSt : JvmState M3uiExt M3uiHeap)
    (hget : jh.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue"
      #[.ext (.providedVal "LocalContentColor" contentCol (i32ToFloat32 0) m3csColorUnspecified),
        .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)]))
    (hhp1 : { hp with localContentColor := contentCol, providedContentColor := some contentCol,
                      localAbsTonalElevation := absElev, providedAbsElevation := some absElev } = hp1)
    (hlam : m3uiExecSurfaceLambda1 modBg shId col absElev shElev hasB en cTag hp1 jh = some (.ext .unitVal, endSt)) :
    stepInstr m3uiTopHooks
      (.invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
        "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
      ⟨pc, [.i32 48, .ext .composer, .ext (.surfaceLambda1 modBg shId col absElev shElev hasB en cTag), .heapRef arrAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩) := by
  change (match m3uiExecSurfaceLambda1 modBg shId col absElev shElev hasB en cTag
    (match jh.get? arrAddr with
     | some (.objArray _ elems) =>
       elems.foldl (fun acc v => match v with
         | .ext (.providedVal "LocalContentColor" c _ _) =>
           { acc with localContentColor := c, providedContentColor := some c }
         | .ext (.providedVal "LocalAbsoluteTonalElevation" _ dpVal _) =>
           { acc with localAbsTonalElevation := dpVal, providedAbsElevation := some dpVal }
         | _ => acc) hp
     | _ => hp) jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hget]
  change (match m3uiExecSurfaceLambda1 modBg shId col absElev shElev hasB en cTag
    { hp with localContentColor := contentCol, providedContentColor := some contentCol,
              localAbsTonalElevation := absElev, providedAbsElevation := some absElev } jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hhp1, hlam]

private theorem m3sc_step_clp_surfaceLambda2 (pc arrAddr : Nat)
    (modBg : Option UInt64) (shId : Nat) (col contentCol : UInt64) (absElev shElev : Float32)
    (hasB sel en : Bool) (cTag : String) (locs : Nat → JvmVal M3uiExt)
    (jh : JvmHeap M3uiExt) (hp hp1 : M3uiHeap) (endSt : JvmState M3uiExt M3uiHeap)
    (hget : jh.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue"
      #[.ext (.providedVal "LocalContentColor" contentCol (i32ToFloat32 0) m3csColorUnspecified),
        .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)]))
    (hhp1 : { hp with localContentColor := contentCol, providedContentColor := some contentCol,
                      localAbsTonalElevation := absElev, providedAbsElevation := some absElev } = hp1)
    (hlam : m3uiExecSurfaceLambda2 modBg shId col absElev shElev hasB sel en cTag hp1 jh = some (.ext .unitVal, endSt)) :
    stepInstr m3uiTopHooks
      (.invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
        "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
      ⟨pc, [.i32 48, .ext .composer, .ext (.surfaceLambda2 modBg shId col absElev shElev hasB sel en cTag), .heapRef arrAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩) := by
  change (match m3uiExecSurfaceLambda2 modBg shId col absElev shElev hasB sel en cTag
    (match jh.get? arrAddr with
     | some (.objArray _ elems) =>
       elems.foldl (fun acc v => match v with
         | .ext (.providedVal "LocalContentColor" c _ _) =>
           { acc with localContentColor := c, providedContentColor := some c }
         | .ext (.providedVal "LocalAbsoluteTonalElevation" _ dpVal _) =>
           { acc with localAbsTonalElevation := dpVal, providedAbsElevation := some dpVal }
         | _ => acc) hp
     | _ => hp) jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hget]
  change (match m3uiExecSurfaceLambda2 modBg shId col absElev shElev hasB sel en cTag
    { hp with localContentColor := contentCol, providedContentColor := some contentCol,
              localAbsTonalElevation := absElev, providedAbsElevation := some absElev } jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hhp1, hlam]

private theorem m3sc_step_clp_surfaceLambda3 (pc arrAddr : Nat)
    (modBg : Option UInt64) (shId : Nat) (col contentCol : UInt64) (absElev shElev : Float32)
    (hasB sel en : Bool) (cTag : String) (locs : Nat → JvmVal M3uiExt)
    (jh : JvmHeap M3uiExt) (hp hp1 : M3uiHeap) (endSt : JvmState M3uiExt M3uiHeap)
    (hget : jh.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue"
      #[.ext (.providedVal "LocalContentColor" contentCol (i32ToFloat32 0) m3csColorUnspecified),
        .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)]))
    (hhp1 : { hp with localContentColor := contentCol, providedContentColor := some contentCol,
                      localAbsTonalElevation := absElev, providedAbsElevation := some absElev } = hp1)
    (hlam : m3uiExecSurfaceLambda3 modBg shId col absElev shElev hasB sel en cTag hp1 jh = some (.ext .unitVal, endSt)) :
    stepInstr m3uiTopHooks
      (.invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
        "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
      ⟨pc, [.i32 48, .ext .composer, .ext (.surfaceLambda3 modBg shId col absElev shElev hasB sel en cTag), .heapRef arrAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩) := by
  change (match m3uiExecSurfaceLambda3 modBg shId col absElev shElev hasB sel en cTag
    (match jh.get? arrAddr with
     | some (.objArray _ elems) =>
       elems.foldl (fun acc v => match v with
         | .ext (.providedVal "LocalContentColor" c _ _) =>
           { acc with localContentColor := c, providedContentColor := some c }
         | .ext (.providedVal "LocalAbsoluteTonalElevation" _ dpVal _) =>
           { acc with localAbsTonalElevation := dpVal, providedAbsElevation := some dpVal }
         | _ => acc) hp
     | _ => hp) jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hget]
  change (match m3uiExecSurfaceLambda3 modBg shId col absElev shElev hasB sel en cTag
    { hp with localContentColor := contentCol, providedContentColor := some contentCol,
              localAbsTonalElevation := absElev, providedAbsElevation := some absElev } jh with
    | some (_, endSt) => Sum.inl (some (⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hhp1, hlam]

/-- Real lifted `SurfaceKt.Surface-T9BRK9s` with `defBits = 16` (`tonalElevation` defaulted to `0.dp`,
    explicit `color`/`contentColor`, arbitrary heap `jh`): the exact call made by `CardKt.Card`! -/
theorem m3sc_execSurface0_def16_eq (s : M3csColorScheme48) (modBg : Option UInt64) (shId : Nat)
    (col contentCol : UInt64) (tElevArg shElev : Float32) (border : Option (Float32 × UInt64))
    (cTag : String) (ch : UInt32) (localFg : UInt64) (localElev : Float32) (tonalEn : Bool)
    (density cardShadow : Float32) (logFn : Float → Float)
    (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (objs : Array (HeapObj M3uiExt)) (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (recColor recContent : Option UInt64) (recElev : Option Float32) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hpBase := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver none none recColor recContent recElev
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hpBase s col absElev
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    ∃ endSt,
      m3uiExecSurface0 (.ext (.modifier modBg false false false false)) (.ext (.shape shId))
        col contentCol tElevArg shElev borderVal (.ext (.cardLambda cTag)) ch 16 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.providedAbsElevation = some absElev ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.lastSurfaceColor = recColor ∧
      endSt.heap.lastSurfaceContentColor = recContent ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hpBase hp absElev effBg borderVal
  unfold m3uiExecSurface0
  let st0 := initJvmState [(0, .ext (.modifier modBg false false false false)), (1, .ext (.shape shId)),
    (2, .i64 col), (4, .i64 contentCol), (6, .f32 tElevArg), (7, .f32 shElev), (8, borderVal),
    (9, .ext (.cardLambda cTag)), (10, .ext .composer), (11, .i32 ch), (12, .i32 16)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    13 (.i32 0)) 14 (.i32 0)) 6 (.f32 (i32ToFloat32 0)))
    14 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 15 (.ext .composer)) 16 (.i32 6)) 17 (.i32 0))
    18 (.ext (.boxedDp localElev))) 14 (.f32 localElev)) 15 (.f32 (i32ToFloat32 0))) 16 (.i32 0)) 13 (.f32 absElev)
  have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 77) SurfaceKt_Surface_prog 0 SurfaceKt_Surface_prog st0 =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_prog 112 (SurfaceKt_Surface_prog.drop 112)
        ⟨112, [.i32 2], l1, jh, hp⟩ := by jvm_rfl
  let arrAddr := jh.objects.size
  let jh1 : JvmHeap M3uiExt := ⟨objs.push (.objArray "androidx/compose/runtime/ProvidedValue" #[.null, .null]), []⟩
  let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" contentCol (i32ToFloat32 0) m3csColorUnspecified)
  let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
  have hlt1 : arrAddr < jh1.objects.size := by dsimp [arrAddr, jh, jh1]; rw [Array.size_push]; omega
  let jh2 : JvmHeap M3uiExt := ⟨jh1.objects.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, .null]) hlt1, []⟩
  have hlt2 : arrAddr < jh2.objects.size := by dsimp [jh2]; rw [Array.size_set]; exact hlt1
  let jh3 : JvmHeap M3uiExt := ⟨jh2.objects.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]) hlt2, []⟩
  have hset1 : jh1.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, .null]) = jh2 := by
    unfold JvmHeap.set; simp [hlt1]; rfl
  have hset2 : jh2.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]) = jh3 := by
    unfold JvmHeap.set; simp [hlt2]; rfl
  let l2 := setLocal l1 14 (.heapRef arrAddr)
  have h2 (k : Nat) : runJvmResFast m3uiTopHooks (k + 7) SurfaceKt_Surface_prog 113 (SurfaceKt_Surface_prog.drop 113)
      ⟨113, [.heapRef arrAddr], l1, jh1, hp⟩ =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_prog 120 (SurfaceKt_Surface_prog.drop 120)
        ⟨120, [pv0, .i32 0, .heapRef arrAddr], l2, jh1, hp⟩ := by jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiTopHooks (k + 6) SurfaceKt_Surface_prog 121 (SurfaceKt_Surface_prog.drop 121)
      ⟨121, [], l2, jh2, hp⟩ =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_prog 127 (SurfaceKt_Surface_prog.drop 127)
        ⟨127, [pv1, .i32 1, .heapRef arrAddr], l2, jh2, hp⟩ := by jvm_rfl
  have h4 (k : Nat) : runJvmResFast m3uiTopHooks (k + 17) SurfaceKt_Surface_prog 128 (SurfaceKt_Surface_prog.drop 128)
      ⟨128, [], l2, jh3, hp⟩ =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_prog 145 (SurfaceKt_Surface_prog.drop 145)
        ⟨145, [.i32 48, .ext .composer, .ext (.surfaceLambda0 modBg shId col absElev shElev border.isSome cTag), .heapRef arrAddr],
         l2, jh3, hp⟩ := by cases border <;> jvm_rfl
  have hpos : 0 < jh.objects.size := m3sc_pos_of_readScheme48 jh s hread
  have hne : arrAddr ≠ 0 := by omega
  have hread3 : m3uiReadScheme48? jh3 (.heapRef 0) = some s := by
    rw [← hset2]; apply m3sc_readScheme48_set_ne jh2 arrAddr hne _ s
    rw [← hset1]; apply m3sc_readScheme48_set_ne jh1 arrAddr hne _ s
    exact m3sc_readScheme48_push jh _ s hread
  have hget1 : jh1.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue" #[.null, .null]) :=
    m3sc_get_alloc_self jh _
  have hget2 : jh2.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, .null]) := by
    rw [← hset1]; exact m3sc_get_set_self jh1 arrAddr _ hlt1
  have hget3 : jh3.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]) := by
    rw [← hset2]; exact m3sc_get_set_self jh2 arrAddr _ hlt2
  rcases m3sc_execSurfaceLambda0_gen s modBg shId col absElev shElev border.isSome cTag
    contentCol absElev tonalEn density cardShadow logFn copyAlpha compOver
    (some contentCol) (some absElev) recColor recContent recElev jh3.objects hread3 with ⟨endStL, hLamRun, hLamHp, hLamJh⟩
  let hpOut := m3scExecHeapFull contentCol absElev tonalEn density cardShadow logFn copyAlpha compOver (some contentCol) (some absElev) recColor recContent recElev (some effBg) true
  have hTail : (runJvmResFast m3uiTopHooks 89
      SurfaceKt_Surface_prog 146 (SurfaceKt_Surface_prog.drop 146)
      ⟨146, [], l2, jh3, hpOut⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, hpOut, jh3) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hTail with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  change runJvmResFast m3uiTopHooks 200 SurfaceKt_Surface_prog 0 SurfaceKt_Surface_prog st0 = _
  rw [show (200 : Nat) = 123 + 77 from rfl, h1 123]
  rw [show SurfaceKt_Surface_prog.drop 112 = .anewarray "androidx/compose/runtime/ProvidedValue" :: SurfaceKt_Surface_prog.drop 113 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨113, [.heapRef arrAddr], l1, jh1, hp⟩) rfl (by intro h; cases h)
    (stepInstr_anewarray m3uiTopHooks "androidx/compose/runtime/ProvidedValue" (by decide)) rfl]
  rw [show (122 : Nat) = 115 + 7 from rfl, h2 115]
  rw [show SurfaceKt_Surface_prog.drop 120 = .aastore :: SurfaceKt_Surface_prog.drop 121 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨121, [], l2, jh2, hp⟩) rfl (by intro h; cases h)
    (by
      have hsz : (0 : UInt32).toNat < (#[.null, .null] : Array (JvmVal M3uiExt)).size := by decide
      have h := stepInstr_aastore m3uiTopHooks (pc := 120) (v := pv0) (idx := 0) (addr := arrAddr) (stkRest := []) (locs := l2) (hp := hp) (by rfl) hget1 (by decide) hsz
      have hArr : (#[.null, .null] : Array (JvmVal M3uiExt)).set (0 : UInt32).toNat pv0 hsz = #[pv0, .null] := rfl
      rw [hArr, hset1] at h; exact h) rfl]
  rw [show (114 : Nat) = 108 + 6 from rfl, h3 108]
  rw [show SurfaceKt_Surface_prog.drop 127 = .aastore :: SurfaceKt_Surface_prog.drop 128 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨128, [], l2, jh3, hp⟩) rfl (by intro h; cases h)
    (by
      have hsz : (1 : UInt32).toNat < (#[pv0, .null] : Array (JvmVal M3uiExt)).size := by simp
      have h := stepInstr_aastore m3uiTopHooks (pc := 127) (v := pv1) (idx := 1) (addr := arrAddr) (stkRest := []) (locs := l2) (hp := hp) (by rfl) hget2 (by decide) hsz
      have hArr : (#[pv0, .null] : Array (JvmVal M3uiExt)).set (1 : UInt32).toNat pv1 hsz = #[pv0, pv1] := rfl
      rw [hArr, hset2] at h; exact h) rfl]
  rw [show (107 : Nat) = 90 + 17 from rfl, h4 90]
  rw [show SurfaceKt_Surface_prog.drop 145 =
    .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
    SurfaceKt_Surface_prog.drop 146 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨146, [], l2, jh3, hpOut⟩) rfl (by intro h; cases h) (by
    have hst := m3sc_step_clp_surfaceLambda0 145 arrAddr modBg shId col contentCol absElev shElev border.isSome cTag l2 jh3 hp
      (m3scExecHeapFull contentCol absElev tonalEn density cardShadow logFn copyAlpha compOver (some contentCol) (some absElev) recColor recContent recElev)
      endStL hget3 rfl hLamRun
    rw [hLamHp, hLamJh] at hst; exact hst) rfl]
  exact hT

/-- Real lifted `SurfaceKt.Surface-o_FOJdg` with `defBits = 64` (`tonalElevation` defaulted to `0.dp`,
    explicit `color`/`contentColor`, arbitrary heap `jh`): the exact call made by clickable `CardKt.Card`! -/
theorem m3sc_execSurface1_def64_eq (s : M3csColorScheme48) (modBg : Option UInt64) (en : Bool)
    (shId : Nat) (col contentCol : UInt64) (tElevArg shElev : Float32)
    (border : Option (Float32 × UInt64)) (cTag : String) (ch1 ch2 : UInt32)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (density cardShadow : Float32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64)
    (objs : Array (HeapObj M3uiExt)) (hread : m3uiReadScheme48? ⟨objs, []⟩ (.heapRef 0) = some s)
    (recColor recContent : Option UInt64) (recElev : Option Float32) :
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let hpBase := m3scExecHeap localFg localElev tonalEn density cardShadow logFn copyAlpha compOver
    let hp := m3scExecHeapFull localFg localElev tonalEn density cardShadow logFn copyAlpha compOver none none recColor recContent recElev
    let absElev := (localElev + i32ToFloat32 0) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hpBase s col absElev
    let borderVal : JvmVal M3uiExt := match border with | some (w, bc) => .ext (.borderStroke w bc) | none => .null
    ∃ endSt,
      m3uiExecSurface1 (.ext (.fn0 "onClick")) (.ext (.modifier modBg false false false false))
        (if en then 1 else 0) (.ext (.shape shId)) col contentCol tElevArg shElev borderVal
        (.ext .interactionSource) (.ext (.cardLambda cTag)) ch1 ch2 64 hp jh =
        some (.unit, endSt) ∧
      endSt.heap.providedContentColor = some contentCol ∧
      endSt.heap.providedAbsElevation = some absElev ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true ∧
      endSt.heap.lastSurfaceColor = recColor ∧
      endSt.heap.lastSurfaceContentColor = recContent ∧
      endSt.heap.traceEnabled = false ∧
      endSt.heap.hasEndRestartScope = false := by
  intro jh hpBase hp absElev effBg borderVal
  unfold m3uiExecSurface1
  let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier modBg false false false false)),
    (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .i64 col), (6, .i64 contentCol),
    (8, .f32 tElevArg), (9, .f32 shElev), (10, borderVal), (11, .ext .interactionSource),
    (12, .ext (.cardLambda cTag)), (13, .ext .composer), (14, .i32 ch1), (15, .i32 ch2), (16, .i32 64)] (.i32 0) hp jh
  let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    17 (.i32 0)) 18 (.i32 0)) 8 (.f32 (i32ToFloat32 0)))
    18 (.ext .interactionSource)) 17 (.ext .interactionSource))
    19 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 20 (.ext .composer)) 21 (.i32 6)) 22 (.i32 0))
    23 (.ext (.boxedDp localElev))) 19 (.f32 localElev)) 20 (.f32 (i32ToFloat32 0))) 21 (.i32 0)) 18 (.f32 absElev)
  have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 96) SurfaceKt_Surface_1_prog 0 SurfaceKt_Surface_1_prog st0 =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_1_prog 182 (SurfaceKt_Surface_1_prog.drop 182)
        ⟨182, [.i32 2], l1, jh, hp⟩ := by jvm_rfl
  let arrAddr := jh.objects.size
  let jh1 : JvmHeap M3uiExt := ⟨objs.push (.objArray "androidx/compose/runtime/ProvidedValue" #[.null, .null]), []⟩
  let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" contentCol (i32ToFloat32 0) m3csColorUnspecified)
  let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
  have hlt1 : arrAddr < jh1.objects.size := by dsimp [arrAddr, jh, jh1]; rw [Array.size_push]; omega
  let jh2 : JvmHeap M3uiExt := ⟨jh1.objects.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, .null]) hlt1, []⟩
  have hlt2 : arrAddr < jh2.objects.size := by dsimp [jh2]; rw [Array.size_set]; exact hlt1
  let jh3 : JvmHeap M3uiExt := ⟨jh2.objects.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]) hlt2, []⟩
  have hset1 : jh1.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, .null]) = jh2 := by
    unfold JvmHeap.set; simp [hlt1]; rfl
  have hset2 : jh2.set arrAddr (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]) = jh3 := by
    unfold JvmHeap.set; simp [hlt2]; rfl
  let l2 := setLocal l1 19 (.heapRef arrAddr)
  have h2 (k : Nat) : runJvmResFast m3uiTopHooks (k + 7) SurfaceKt_Surface_1_prog 183 (SurfaceKt_Surface_1_prog.drop 183)
      ⟨183, [.heapRef arrAddr], l1, jh1, hp⟩ =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_1_prog 190 (SurfaceKt_Surface_1_prog.drop 190)
        ⟨190, [pv0, .i32 0, .heapRef arrAddr], l2, jh1, hp⟩ := by jvm_rfl
  have h3 (k : Nat) : runJvmResFast m3uiTopHooks (k + 6) SurfaceKt_Surface_1_prog 191 (SurfaceKt_Surface_1_prog.drop 191)
      ⟨191, [], l2, jh2, hp⟩ =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_1_prog 197 (SurfaceKt_Surface_1_prog.drop 197)
        ⟨197, [pv1, .i32 1, .heapRef arrAddr], l2, jh2, hp⟩ := by jvm_rfl
  have h4 (k : Nat) : runJvmResFast m3uiTopHooks (k + 20) SurfaceKt_Surface_1_prog 198 (SurfaceKt_Surface_1_prog.drop 198)
      ⟨198, [], l2, jh3, hp⟩ =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_1_prog 218 (SurfaceKt_Surface_1_prog.drop 218)
        ⟨218, [.i32 48, .ext .composer, .ext (.surfaceLambda1 modBg shId col absElev shElev border.isSome en cTag), .heapRef arrAddr],
         l2, jh3, hp⟩ := by cases border <;> cases en <;> jvm_rfl
  have hpos : 0 < jh.objects.size := m3sc_pos_of_readScheme48 jh s hread
  have hne : arrAddr ≠ 0 := by omega
  have hread3 : m3uiReadScheme48? jh3 (.heapRef 0) = some s := by
    rw [← hset2]; apply m3sc_readScheme48_set_ne jh2 arrAddr hne _ s
    rw [← hset1]; apply m3sc_readScheme48_set_ne jh1 arrAddr hne _ s
    exact m3sc_readScheme48_push jh _ s hread
  have hget1 : jh1.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue" #[.null, .null]) :=
    m3sc_get_alloc_self jh _
  have hget2 : jh2.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, .null]) := by
    rw [← hset1]; exact m3sc_get_set_self jh1 arrAddr _ hlt1
  have hget3 : jh3.get? arrAddr = some (.objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]) := by
    rw [← hset2]; exact m3sc_get_set_self jh2 arrAddr _ hlt2
  rcases m3sc_execSurfaceLambda1_gen s modBg shId col absElev shElev border.isSome en cTag
    contentCol absElev tonalEn density cardShadow logFn copyAlpha compOver
    (some contentCol) (some absElev) recColor recContent recElev jh3.objects hread3 with ⟨endStL, hLamRun, hLamHp, hLamJh⟩
  let hpOut := m3scExecHeapFull contentCol absElev tonalEn density cardShadow logFn copyAlpha compOver (some contentCol) (some absElev) recColor recContent recElev (some effBg) true
  have hTail : (runJvmResFast m3uiTopHooks 127
      SurfaceKt_Surface_1_prog 219 (SurfaceKt_Surface_1_prog.drop 219)
      ⟨219, [], l2, jh3, hpOut⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, hpOut, jh3) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hTail with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, ?_, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  change runJvmResFast m3uiTopHooks 260 SurfaceKt_Surface_1_prog 0 SurfaceKt_Surface_1_prog st0 = _
  rw [show (260 : Nat) = 164 + 96 from rfl, h1 164]
  rw [show SurfaceKt_Surface_1_prog.drop 182 = .anewarray "androidx/compose/runtime/ProvidedValue" :: SurfaceKt_Surface_1_prog.drop 183 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨183, [.heapRef arrAddr], l1, jh1, hp⟩) rfl (by intro h; cases h)
    (stepInstr_anewarray m3uiTopHooks "androidx/compose/runtime/ProvidedValue" (by decide)) rfl]
  rw [show (163 : Nat) = 156 + 7 from rfl, h2 156]
  rw [show SurfaceKt_Surface_1_prog.drop 190 = .aastore :: SurfaceKt_Surface_1_prog.drop 191 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨191, [], l2, jh2, hp⟩) rfl (by intro h; cases h)
    (by
      have hsz : (0 : UInt32).toNat < (#[.null, .null] : Array (JvmVal M3uiExt)).size := by decide
      have h := stepInstr_aastore m3uiTopHooks (pc := 190) (v := pv0) (idx := 0) (addr := arrAddr) (stkRest := []) (locs := l2) (hp := hp) (by rfl) hget1 (by decide) hsz
      have hArr : (#[.null, .null] : Array (JvmVal M3uiExt)).set (0 : UInt32).toNat pv0 hsz = #[pv0, .null] := rfl
      rw [hArr, hset1] at h; exact h) rfl]
  rw [show (155 : Nat) = 149 + 6 from rfl, h3 149]
  rw [show SurfaceKt_Surface_1_prog.drop 197 = .aastore :: SurfaceKt_Surface_1_prog.drop 198 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨198, [], l2, jh3, hp⟩) rfl (by intro h; cases h)
    (by
      have hsz : (1 : UInt32).toNat < (#[pv0, .null] : Array (JvmVal M3uiExt)).size := by simp
      have h := stepInstr_aastore m3uiTopHooks (pc := 197) (v := pv1) (idx := 1) (addr := arrAddr) (stkRest := []) (locs := l2) (hp := hp) (by rfl) hget2 (by decide) hsz
      have hArr : (#[pv0, .null] : Array (JvmVal M3uiExt)).set (1 : UInt32).toNat pv1 hsz = #[pv0, pv1] := rfl
      rw [hArr, hset2] at h; exact h) rfl]
  rw [show (148 : Nat) = 128 + 20 from rfl, h4 128]
  rw [show SurfaceKt_Surface_1_prog.drop 218 =
    .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
    SurfaceKt_Surface_1_prog.drop 219 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨219, [], l2, jh3, hpOut⟩) rfl (by intro h; cases h) (by
    have hst := m3sc_step_clp_surfaceLambda1 218 arrAddr modBg shId col contentCol absElev shElev border.isSome en cTag l2 jh3 hp
      (m3scExecHeapFull contentCol absElev tonalEn density cardShadow logFn copyAlpha compOver (some contentCol) (some absElev) recColor recContent recElev)
      endStL hget3 rfl hLamRun
    rw [hLamHp, hLamJh] at hst; exact hst) rfl]
  exact hT

theorem m3sc_surfaceKt_Surface_defaultContentColor_equiv (s : M3csColorScheme48) (shId : Nat)
    (col : UInt64) (tElev shElev : Float32) (hasB : Bool) (localFg : UInt64) (localElev : Float32)
    (tonalEn : Bool) (ch : UInt32)
    (logFn : Float → Float := fun _ => 0.0)
    (copyAlpha : UInt64 → Float32 → UInt64 := fun c _ => c)
    (compOver : UInt64 → UInt64 → UInt64 := fun fg _ => fg) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let resolvedContent := m3scResolveContentColor hp s col
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    ∃ endSt,
      runJvmRes m3uiTopHooks 200 SurfaceKt_Surface_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
          (2, .i64 col), (4, .i64 0), (6, .f32 tElev), (7, .f32 shElev), (8, borderVal),
          (9, .ext (.fn2 "ct")), (10, .ext .composer), (11, .i32 ch), (12, .i32 8)]
          (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.providedContentColor = some resolvedContent ∧
      endSt.heap.providedAbsElevation = some absElev ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true := by
  intro hp resolvedContent absElev effBg borderVal
  let st0 := initJvmState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
    (2, .i64 col), (4, .i64 0), (6, .f32 tElev), (7, .f32 shElev), (8, borderVal),
    (9, .ext (.fn2 "ct")), (10, .ext .composer), (11, .i32 ch), (12, .i32 8)] (.i32 0) hp (m3uiSchemeHeap s)
  have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 27) SurfaceKt_Surface_prog 0 SurfaceKt_Surface_prog st0 =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_prog 38 (SurfaceKt_Surface_prog.drop 38)
        ⟨38, [.i32 ((14 : UInt32) &&& ⟨ch.toBitVec.sshiftRight 6⟩), .ext .composer, .i64 col], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" resolvedContent (i32ToFloat32 0) m3csColorUnspecified)
  let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
  let jh3 : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
       .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    4 (.i64 resolvedContent))
    14 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 15 (.ext .composer)) 16 (.i32 6)) 17 (.i32 0))
    18 (.ext (.boxedDp localElev))) 14 (.f32 localElev)) 15 (.f32 tElev)) 16 (.i32 0)) 13 (.f32 absElev))
    14 (.heapRef 1)
  have h2gen (o0 : HeapObj M3uiExt) (k : Nat) : runJvmResFast m3uiTopHooks (k + 83) SurfaceKt_Surface_prog 39 (SurfaceKt_Surface_prog.drop 39)
      ⟨39, [.i64 resolvedContent], st0.locals, ⟨#[o0], []⟩, hp⟩ =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_prog 145 (SurfaceKt_Surface_prog.drop 145)
        ⟨145, [.i32 48, .ext .composer, .ext (.surfaceLambda0 none shId col absElev shElev hasB "ct"), .heapRef 1],
         l2, ⟨#[o0, .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩, hp⟩ := by cases hasB <;> jvm_rfl
  have h2 (k : Nat) := h2gen (.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s)) k
  rcases m3sc_execSurfaceLambda0_gen s none shId col absElev shElev hasB "ct"
    resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    (some resolvedContent) (some absElev) none none none jh3.objects rfl with ⟨endStL, hLamRun, hLamHp, hLamJh⟩
  let hpOut := m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver (some resolvedContent) (some absElev) none none none (some effBg) true
  have hTail : (runJvmResFast m3uiTopHooks 88 SurfaceKt_Surface_prog 146 (SurfaceKt_Surface_prog.drop 146)
      ⟨146, [], l2, jh3, hpOut⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, hpOut, jh3) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hTail with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  change runJvmResFast m3uiTopHooks 200 SurfaceKt_Surface_prog 0 SurfaceKt_Surface_prog st0 = _
  rw [show (200 : Nat) = 173 + 27 from rfl, h1 173]
  rw [show SurfaceKt_Surface_prog.drop 38 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_prog.drop 39 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨39, [.i64 resolvedContent], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiTopHooks) (fun _ _ _ _ _ => rfl) 38 s col ((14 : UInt32) &&& ⟨ch.toBitVec.sshiftRight 6⟩) [] st0.locals (m3uiSchemeHeap s) hp rfl rfl) rfl]
  unfold m3uiSchemeHeap
  rw [show (172 : Nat) = 89 + 83 from rfl, h2 89]
  rw [show SurfaceKt_Surface_prog.drop 145 =
    .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
    SurfaceKt_Surface_prog.drop 146 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨146, [], l2, jh3, hpOut⟩) rfl (by intro h; cases h) (by
    have hst := m3sc_step_clp_surfaceLambda0 145 1 none shId col resolvedContent absElev shElev hasB "ct" l2 jh3 hp
      (m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
        (some resolvedContent) (some absElev) none none none)
      endStL rfl rfl hLamRun
    rw [hLamHp, hLamJh] at hst; exact hst) rfl]
  exact hT

private theorem m3sc_surfaceKt_Surface_1_default_h2 (o0 : HeapObj M3uiExt) (en : Bool)
    (shId : Nat) (col resolvedContent : UInt64) (tElev shElev : Float32) (hasB : Bool)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (ch1 ch2 : UInt32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64) (k : Nat) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .i64 col), (6, .i64 0), (8, .f32 tElev), (9, .f32 shElev), (10, borderVal), (11, .ext .interactionSource), (12, .ext (.fn2 "ct")), (13, .ext .composer), (14, .i32 ch1), (15, .i32 ch2), (16, .i32 32)] (.i32 0) hp ⟨#[o0], []⟩
    let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" resolvedContent (i32ToFloat32 0) m3csColorUnspecified)
    let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
    let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      6 (.i64 resolvedContent)) 18 (.ext .interactionSource)) 17 (.ext .interactionSource)) 19 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 20 (.ext .composer)) 21 (.i32 6)) 22 (.i32 0)) 23 (.ext (.boxedDp localElev))) 19 (.f32 localElev)) 20 (.f32 tElev)) 21 (.i32 0)) 18 (.f32 absElev)) 19 (.heapRef 1)
    runJvmResFast m3uiTopHooks (k + 101) SurfaceKt_Surface_1_prog 45 (SurfaceKt_Surface_1_prog.drop 45)
      ⟨45, [.i64 resolvedContent], st0.locals, ⟨#[o0], []⟩, hp⟩ =
    runJvmResFast m3uiTopHooks k SurfaceKt_Surface_1_prog 218 (SurfaceKt_Surface_1_prog.drop 218)
      ⟨218, [.i32 48, .ext .composer, .ext (.surfaceLambda1 none shId col absElev shElev hasB en "ct"), .heapRef 1],
       l2, ⟨#[o0, .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩, hp⟩ := by
  intro hp absElev borderVal st0 pv0 pv1 l2
  cases hasB <;> cases en <;> jvm_rfl

theorem m3sc_surfaceKt_Surface_1_defaultContentColor_equiv (s : M3csColorScheme48) (en : Bool)
    (shId : Nat) (col : UInt64) (tElev shElev : Float32) (hasB : Bool)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (ch1 ch2 : UInt32)
    (logFn : Float → Float := fun _ => 0.0)
    (copyAlpha : UInt64 → Float32 → UInt64 := fun c _ => c)
    (compOver : UInt64 → UInt64 → UInt64 := fun fg _ => fg) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let resolvedContent := m3scResolveContentColor hp s col
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    ∃ endSt,
      runJvmRes m3uiTopHooks 260 SurfaceKt_Surface_1_prog
        (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .i64 col), (6, .i64 0), (8, .f32 tElev), (9, .f32 shElev), (10, borderVal), (11, .ext .interactionSource), (12, .ext (.fn2 "ct")), (13, .ext .composer), (14, .i32 ch1), (15, .i32 ch2), (16, .i32 32)] (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.providedContentColor = some resolvedContent ∧
      endSt.heap.providedAbsElevation = some absElev ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true := by
  intro hp resolvedContent absElev effBg borderVal
  let st0 := initJvmState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)), (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .i64 col), (6, .i64 0), (8, .f32 tElev), (9, .f32 shElev), (10, borderVal), (11, .ext .interactionSource), (12, .ext (.fn2 "ct")), (13, .ext .composer), (14, .i32 ch1), (15, .i32 ch2), (16, .i32 32)] (.i32 0) hp (m3uiSchemeHeap s)
  have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 31) SurfaceKt_Surface_1_prog 0 SurfaceKt_Surface_1_prog st0 =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_1_prog 44 (SurfaceKt_Surface_1_prog.drop 44)
        ⟨44, [.i32 ((14 : UInt32) &&& ⟨ch1.toBitVec.sshiftRight 12⟩), .ext .composer, .i64 col], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" resolvedContent (i32ToFloat32 0) m3csColorUnspecified)
  let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
  let jh3 : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
       .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    6 (.i64 resolvedContent)) 18 (.ext .interactionSource)) 17 (.ext .interactionSource)) 19 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 20 (.ext .composer)) 21 (.i32 6)) 22 (.i32 0)) 23 (.ext (.boxedDp localElev))) 19 (.f32 localElev)) 20 (.f32 tElev)) 21 (.i32 0)) 18 (.f32 absElev)) 19 (.heapRef 1)
  have h2 (k : Nat) : runJvmResFast m3uiTopHooks (k + 101) SurfaceKt_Surface_1_prog 45 (SurfaceKt_Surface_1_prog.drop 45)
      ⟨45, [.i64 resolvedContent], st0.locals, ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s)], []⟩, hp⟩ =
    runJvmResFast m3uiTopHooks k SurfaceKt_Surface_1_prog 218 (SurfaceKt_Surface_1_prog.drop 218)
      ⟨218, [.i32 48, .ext .composer, .ext (.surfaceLambda1 none shId col absElev shElev hasB en "ct"), .heapRef 1], l2, jh3, hp⟩ :=
    m3sc_surfaceKt_Surface_1_default_h2 (.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s)) en shId col resolvedContent tElev shElev hasB localFg localElev tonalEn ch1 ch2 logFn copyAlpha compOver k
  rcases m3sc_execSurfaceLambda1_gen s none shId col absElev shElev hasB en "ct"
    resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    (some resolvedContent) (some absElev) none none none jh3.objects rfl with ⟨endStL, hLamRun, hLamHp, hLamJh⟩
  let hpOut := m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver (some resolvedContent) (some absElev) none none none (some effBg) true
  have hTail : (runJvmResFast m3uiTopHooks 126 SurfaceKt_Surface_1_prog 219 (SurfaceKt_Surface_1_prog.drop 219)
      ⟨219, [], l2, jh3, hpOut⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, hpOut, jh3) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hTail with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  change runJvmResFast m3uiTopHooks 260 SurfaceKt_Surface_1_prog 0 SurfaceKt_Surface_1_prog st0 = _
  rw [show (260 : Nat) = 229 + 31 from rfl, h1 229]
  rw [show SurfaceKt_Surface_1_prog.drop 44 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_1_prog.drop 45 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨45, [.i64 resolvedContent], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiTopHooks) (fun _ _ _ _ _ => rfl) 44 s col ((14 : UInt32) &&& ⟨ch1.toBitVec.sshiftRight 12⟩) [] st0.locals (m3uiSchemeHeap s) hp rfl rfl) rfl]
  unfold m3uiSchemeHeap
  rw [show (228 : Nat) = 127 + 101 from rfl, h2 127]
  rw [show SurfaceKt_Surface_1_prog.drop 218 =
    .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
    SurfaceKt_Surface_1_prog.drop 219 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨219, [], l2, jh3, hpOut⟩) rfl (by intro h; cases h) (by
    have hst := m3sc_step_clp_surfaceLambda1 218 1 none shId col resolvedContent absElev shElev hasB en "ct" l2 jh3 hp
      (m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
        (some resolvedContent) (some absElev) none none none)
      endStL rfl rfl hLamRun
    rw [hLamHp, hLamJh] at hst; exact hst) rfl]
  exact hT

private theorem m3sc_surfaceKt_Surface_2_default_h2 (o0 : HeapObj M3uiExt) (sel : Bool) (en : Bool)
    (shId : Nat) (col resolvedContent : UInt64) (tElev shElev : Float32) (hasB : Bool)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (ch1 ch2 : UInt32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64) (k : Nat) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    let st0 := initJvmState [(0, .i32 (if sel then 1 else 0)), (1, .ext (.fn0 "onClick")), (2, .ext (.modifier none false false false false)), (3, .i32 (if en then 1 else 0)), (4, .ext (.shape shId)), (5, .i64 col), (7, .i64 0), (9, .f32 tElev), (10, .f32 shElev), (11, borderVal), (12, .ext .interactionSource), (13, .ext (.fn2 "ct")), (14, .ext .composer), (15, .i32 ch1), (16, .i32 ch2), (17, .i32 64)] (.i32 0) hp ⟨#[o0], []⟩
    let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" resolvedContent (i32ToFloat32 0) m3csColorUnspecified)
    let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
    let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      7 (.i64 resolvedContent)) 19 (.ext .interactionSource)) 18 (.ext .interactionSource)) 20 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 21 (.ext .composer)) 22 (.i32 6)) 23 (.i32 0)) 24 (.ext (.boxedDp localElev))) 20 (.f32 localElev)) 21 (.f32 tElev)) 22 (.i32 0)) 19 (.f32 absElev)) 20 (.heapRef 1)
    runJvmResFast m3uiTopHooks (k + 102) SurfaceKt_Surface_2_prog 45 (SurfaceKt_Surface_2_prog.drop 45)
      ⟨45, [.i64 resolvedContent], st0.locals, ⟨#[o0], []⟩, hp⟩ =
    runJvmResFast m3uiTopHooks k SurfaceKt_Surface_2_prog 219 (SurfaceKt_Surface_2_prog.drop 219)
      ⟨219, [.i32 48, .ext .composer, .ext (.surfaceLambda2 none shId col absElev shElev hasB sel en "ct"), .heapRef 1],
       l2, ⟨#[o0, .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩, hp⟩ := by
  intro hp absElev borderVal st0 pv0 pv1 l2
  cases hasB <;> cases sel <;> cases en <;> jvm_rfl

theorem m3sc_surfaceKt_Surface_2_defaultContentColor_equiv (s : M3csColorScheme48) (sel : Bool) (en : Bool)
    (shId : Nat) (col : UInt64) (tElev shElev : Float32) (hasB : Bool)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (ch1 ch2 : UInt32)
    (logFn : Float → Float := fun _ => 0.0)
    (copyAlpha : UInt64 → Float32 → UInt64 := fun c _ => c)
    (compOver : UInt64 → UInt64 → UInt64 := fun fg _ => fg) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let resolvedContent := m3scResolveContentColor hp s col
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    ∃ endSt,
      runJvmRes m3uiTopHooks 260 SurfaceKt_Surface_2_prog
        (m3uiInitState [(0, .i32 (if sel then 1 else 0)), (1, .ext (.fn0 "onClick")), (2, .ext (.modifier none false false false false)), (3, .i32 (if en then 1 else 0)), (4, .ext (.shape shId)), (5, .i64 col), (7, .i64 0), (9, .f32 tElev), (10, .f32 shElev), (11, borderVal), (12, .ext .interactionSource), (13, .ext (.fn2 "ct")), (14, .ext .composer), (15, .i32 ch1), (16, .i32 ch2), (17, .i32 64)] (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.providedContentColor = some resolvedContent ∧
      endSt.heap.providedAbsElevation = some absElev ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true := by
  intro hp resolvedContent absElev effBg borderVal
  let st0 := initJvmState [(0, .i32 (if sel then 1 else 0)), (1, .ext (.fn0 "onClick")), (2, .ext (.modifier none false false false false)), (3, .i32 (if en then 1 else 0)), (4, .ext (.shape shId)), (5, .i64 col), (7, .i64 0), (9, .f32 tElev), (10, .f32 shElev), (11, borderVal), (12, .ext .interactionSource), (13, .ext (.fn2 "ct")), (14, .ext .composer), (15, .i32 ch1), (16, .i32 ch2), (17, .i32 64)] (.i32 0) hp (m3uiSchemeHeap s)
  have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 31) SurfaceKt_Surface_2_prog 0 SurfaceKt_Surface_2_prog st0 =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_2_prog 44 (SurfaceKt_Surface_2_prog.drop 44)
        ⟨44, [.i32 ((14 : UInt32) &&& ⟨ch1.toBitVec.sshiftRight 15⟩), .ext .composer, .i64 col], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" resolvedContent (i32ToFloat32 0) m3csColorUnspecified)
  let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
  let jh3 : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
       .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    7 (.i64 resolvedContent)) 19 (.ext .interactionSource)) 18 (.ext .interactionSource)) 20 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 21 (.ext .composer)) 22 (.i32 6)) 23 (.i32 0)) 24 (.ext (.boxedDp localElev))) 20 (.f32 localElev)) 21 (.f32 tElev)) 22 (.i32 0)) 19 (.f32 absElev)) 20 (.heapRef 1)
  have h2 (k : Nat) : runJvmResFast m3uiTopHooks (k + 102) SurfaceKt_Surface_2_prog 45 (SurfaceKt_Surface_2_prog.drop 45)
      ⟨45, [.i64 resolvedContent], st0.locals, ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s)], []⟩, hp⟩ =
    runJvmResFast m3uiTopHooks k SurfaceKt_Surface_2_prog 219 (SurfaceKt_Surface_2_prog.drop 219)
      ⟨219, [.i32 48, .ext .composer, .ext (.surfaceLambda2 none shId col absElev shElev hasB sel en "ct"), .heapRef 1], l2, jh3, hp⟩ :=
    m3sc_surfaceKt_Surface_2_default_h2 (.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s)) sel en shId col resolvedContent tElev shElev hasB localFg localElev tonalEn ch1 ch2 logFn copyAlpha compOver k
  rcases m3sc_execSurfaceLambda2_gen s none shId col absElev shElev hasB sel en "ct"
    resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    (some resolvedContent) (some absElev) none none none jh3.objects rfl with ⟨endStL, hLamRun, hLamHp, hLamJh⟩
  let hpOut := m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver (some resolvedContent) (some absElev) none none none (some effBg) true
  have hTail : (runJvmResFast m3uiTopHooks 125 SurfaceKt_Surface_2_prog 220 (SurfaceKt_Surface_2_prog.drop 220)
      ⟨220, [], l2, jh3, hpOut⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, hpOut, jh3) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hTail with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  change runJvmResFast m3uiTopHooks 260 SurfaceKt_Surface_2_prog 0 SurfaceKt_Surface_2_prog st0 = _
  rw [show (260 : Nat) = 229 + 31 from rfl, h1 229]
  rw [show SurfaceKt_Surface_2_prog.drop 44 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_2_prog.drop 45 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨45, [.i64 resolvedContent], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiTopHooks) (fun _ _ _ _ _ => rfl) 44 s col ((14 : UInt32) &&& ⟨ch1.toBitVec.sshiftRight 15⟩) [] st0.locals (m3uiSchemeHeap s) hp rfl rfl) rfl]
  unfold m3uiSchemeHeap
  rw [show (228 : Nat) = 126 + 102 from rfl, h2 126]
  rw [show SurfaceKt_Surface_2_prog.drop 219 =
    .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
    SurfaceKt_Surface_2_prog.drop 220 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨220, [], l2, jh3, hpOut⟩) rfl (by intro h; cases h) (by
    have hst := m3sc_step_clp_surfaceLambda2 219 1 none shId col resolvedContent absElev shElev hasB sel en "ct" l2 jh3 hp
      (m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
        (some resolvedContent) (some absElev) none none none)
      endStL rfl rfl hLamRun
    rw [hLamHp, hLamJh] at hst; exact hst) rfl]
  exact hT

private theorem m3sc_surfaceKt_Surface_3_default_h2 (o0 : HeapObj M3uiExt) (sel : Bool) (en : Bool)
    (shId : Nat) (col resolvedContent : UInt64) (tElev shElev : Float32) (hasB : Bool)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (ch1 ch2 : UInt32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64) (compOver : UInt64 → UInt64 → UInt64) (k : Nat) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    let st0 := initJvmState [(0, .i32 (if sel then 1 else 0)), (1, .ext (.fn1 "onChecked")), (2, .ext (.modifier none false false false false)), (3, .i32 (if en then 1 else 0)), (4, .ext (.shape shId)), (5, .i64 col), (7, .i64 0), (9, .f32 tElev), (10, .f32 shElev), (11, borderVal), (12, .ext .interactionSource), (13, .ext (.fn2 "ct")), (14, .ext .composer), (15, .i32 ch1), (16, .i32 ch2), (17, .i32 64)] (.i32 0) hp ⟨#[o0], []⟩
    let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" resolvedContent (i32ToFloat32 0) m3csColorUnspecified)
    let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
    let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      7 (.i64 resolvedContent)) 19 (.ext .interactionSource)) 18 (.ext .interactionSource)) 20 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 21 (.ext .composer)) 22 (.i32 6)) 23 (.i32 0)) 24 (.ext (.boxedDp localElev))) 20 (.f32 localElev)) 21 (.f32 tElev)) 22 (.i32 0)) 19 (.f32 absElev)) 20 (.heapRef 1)
    runJvmResFast m3uiTopHooks (k + 102) SurfaceKt_Surface_3_prog 45 (SurfaceKt_Surface_3_prog.drop 45)
      ⟨45, [.i64 resolvedContent], st0.locals, ⟨#[o0], []⟩, hp⟩ =
    runJvmResFast m3uiTopHooks k SurfaceKt_Surface_3_prog 219 (SurfaceKt_Surface_3_prog.drop 219)
      ⟨219, [.i32 48, .ext .composer, .ext (.surfaceLambda3 none shId col absElev shElev hasB sel en "ct"), .heapRef 1],
       l2, ⟨#[o0, .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩, hp⟩ := by
  intro hp absElev borderVal st0 pv0 pv1 l2
  cases hasB <;> cases sel <;> cases en <;> jvm_rfl

theorem m3sc_surfaceKt_Surface_3_defaultContentColor_equiv (s : M3csColorScheme48) (sel : Bool) (en : Bool)
    (shId : Nat) (col : UInt64) (tElev shElev : Float32) (hasB : Bool)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (ch1 ch2 : UInt32)
    (logFn : Float → Float := fun _ => 0.0)
    (copyAlpha : UInt64 → Float32 → UInt64 := fun c _ => c)
    (compOver : UInt64 → UInt64 → UInt64 := fun fg _ => fg) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let resolvedContent := m3scResolveContentColor hp s col
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    ∃ endSt,
      runJvmRes m3uiTopHooks 260 SurfaceKt_Surface_3_prog
        (m3uiInitState [(0, .i32 (if sel then 1 else 0)), (1, .ext (.fn1 "onChecked")), (2, .ext (.modifier none false false false false)), (3, .i32 (if en then 1 else 0)), (4, .ext (.shape shId)), (5, .i64 col), (7, .i64 0), (9, .f32 tElev), (10, .f32 shElev), (11, borderVal), (12, .ext .interactionSource), (13, .ext (.fn2 "ct")), (14, .ext .composer), (15, .i32 ch1), (16, .i32 ch2), (17, .i32 64)] (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.providedContentColor = some resolvedContent ∧
      endSt.heap.providedAbsElevation = some absElev ∧
      endSt.heap.lastBackgroundColor = some effBg ∧
      endSt.heap.lastContentInvoked = true := by
  intro hp resolvedContent absElev effBg borderVal
  let st0 := initJvmState [(0, .i32 (if sel then 1 else 0)), (1, .ext (.fn1 "onChecked")), (2, .ext (.modifier none false false false false)), (3, .i32 (if en then 1 else 0)), (4, .ext (.shape shId)), (5, .i64 col), (7, .i64 0), (9, .f32 tElev), (10, .f32 shElev), (11, borderVal), (12, .ext .interactionSource), (13, .ext (.fn2 "ct")), (14, .ext .composer), (15, .i32 ch1), (16, .i32 ch2), (17, .i32 64)] (.i32 0) hp (m3uiSchemeHeap s)
  have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 31) SurfaceKt_Surface_3_prog 0 SurfaceKt_Surface_3_prog st0 =
      runJvmResFast m3uiTopHooks k SurfaceKt_Surface_3_prog 44 (SurfaceKt_Surface_3_prog.drop 44)
        ⟨44, [.i32 ((14 : UInt32) &&& ⟨ch1.toBitVec.sshiftRight 15⟩), .ext .composer, .i64 col], st0.locals, m3uiSchemeHeap s, hp⟩ := by jvm_rfl
  let pv0 : JvmVal M3uiExt := .ext (.providedVal "LocalContentColor" resolvedContent (i32ToFloat32 0) m3csColorUnspecified)
  let pv1 : JvmVal M3uiExt := .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)
  let jh3 : JvmHeap M3uiExt :=
    ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s),
       .objArray "androidx/compose/runtime/ProvidedValue" #[pv0, pv1]], []⟩
  let l2 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
    7 (.i64 resolvedContent)) 19 (.ext .interactionSource)) 18 (.ext .interactionSource)) 20 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 21 (.ext .composer)) 22 (.i32 6)) 23 (.i32 0)) 24 (.ext (.boxedDp localElev))) 20 (.f32 localElev)) 21 (.f32 tElev)) 22 (.i32 0)) 19 (.f32 absElev)) 20 (.heapRef 1)
  have h2 (k : Nat) : runJvmResFast m3uiTopHooks (k + 102) SurfaceKt_Surface_3_prog 45 (SurfaceKt_Surface_3_prog.drop 45)
      ⟨45, [.i64 resolvedContent], st0.locals, ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s)], []⟩, hp⟩ =
    runJvmResFast m3uiTopHooks k SurfaceKt_Surface_3_prog 219 (SurfaceKt_Surface_3_prog.drop 219)
      ⟨219, [.i32 48, .ext .composer, .ext (.surfaceLambda3 none shId col absElev shElev hasB sel en "ct"), .heapRef 1], l2, jh3, hp⟩ :=
    m3sc_surfaceKt_Surface_3_default_h2 (.instance "androidx/compose/material3/ColorScheme" (m3uiColorSchemeFields s)) sel en shId col resolvedContent tElev shElev hasB localFg localElev tonalEn ch1 ch2 logFn copyAlpha compOver k
  rcases m3sc_execSurfaceLambda3_gen s none shId col absElev shElev hasB sel en "ct"
    resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    (some resolvedContent) (some absElev) none none none jh3.objects rfl with ⟨endStL, hLamRun, hLamHp, hLamJh⟩
  let hpOut := m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver (some resolvedContent) (some absElev) none none none (some effBg) true
  have hTail : (runJvmResFast m3uiTopHooks 125 SurfaceKt_Surface_3_prog 220 (SurfaceKt_Surface_3_prog.drop 220)
      ⟨220, [], l2, jh3, hpOut⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.unit, hpOut, jh3) := by jvm_rfl
  rcases m3sc_runJvmResFast_tail_exists hTail with ⟨endSt, hT, hHp, _⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl, by rw [hHp]; rfl⟩
  change runJvmResFast m3uiTopHooks 260 SurfaceKt_Surface_3_prog 0 SurfaceKt_Surface_3_prog st0 = _
  rw [show (260 : Nat) = 229 + 31 from rfl, h1 229]
  rw [show SurfaceKt_Surface_3_prog.drop 44 =
    .invokestatic "androidx/compose/material3/ColorSchemeKt" "contentColorFor-ek8zF_U" "(JLandroidx/compose/runtime/Composer;I)J" ::
    SurfaceKt_Surface_3_prog.drop 45 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨45, [.i64 resolvedContent], st0.locals, m3uiSchemeHeap s, hp⟩) rfl (by intro h; cases h)
    (m3ui_step_contentColorFor1 (hooks := m3uiTopHooks) (fun _ _ _ _ _ => rfl) 44 s col ((14 : UInt32) &&& ⟨ch1.toBitVec.sshiftRight 15⟩) [] st0.locals (m3uiSchemeHeap s) hp rfl rfl) rfl]
  unfold m3uiSchemeHeap
  rw [show (228 : Nat) = 126 + 102 from rfl, h2 126]
  rw [show SurfaceKt_Surface_3_prog.drop 219 =
    .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" "([Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
    SurfaceKt_Surface_3_prog.drop 220 from rfl]
  rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨220, [], l2, jh3, hpOut⟩) rfl (by intro h; cases h) (by
    have hst := m3sc_step_clp_surfaceLambda3 219 1 none shId col resolvedContent absElev shElev hasB sel en "ct" l2 jh3 hp
      (m3scExecHeapFull resolvedContent absElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
        (some resolvedContent) (some absElev) none none none)
      endStL rfl rfl hLamRun
    rw [hLamHp, hLamJh] at hst; exact hst) rfl]
  exact hT

private theorem m3sc_step_clp_surfaceLambda4 (pc : Nat)
    (pCol : UInt64) (tonalEn : Bool) (tElev shElev absElev : Float32) (cTag : String)
    (locs : Nat → JvmVal M3uiExt) (jh : JvmHeap M3uiExt) (hp : M3uiHeap)
    (endSt : JvmState M3uiExt M3uiHeap)
    (hLam : m3uiExecSurfaceLambda4 none pCol 0 tonalEn tElev shElev cTag
      { hp with localAbsTonalElevation := absElev, providedAbsElevation := some absElev } jh = some (.ext .unitVal, endSt)) :
    stepInstr m3uiTopHooks
      (.invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider"
        "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
      ⟨pc, [.i32 56, .ext .composer, .ext (.surfaceLambda4 none pCol 0 tonalEn tElev shElev cTag),
            .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [], locs, endSt.jvmHeap, endSt.heap⟩) := by
  unfold stepInstr stepInvokeStaticGeneric stepInvokeStaticKotlin25
  dsimp only [m3uiTopHooks]
  change (match m3uiExecSurfaceLambda4 none pCol 0 tonalEn tElev shElev cTag
      { hp with localAbsTonalElevation := absElev, providedAbsElevation := some absElev } jh with
    | some (_, e) => Sum.inl (some (⟨pc + 1, [], locs, e.jvmHeap, e.heap⟩ : JvmState M3uiExt M3uiHeap))
    | none => Sum.inr none) = _
  rw [hLam]

theorem m3sc_surfaceKt_Surface_4_equiv (s : M3csColorScheme48) (pCol : UInt64)
    (tElev shElev localElev : Float32) (tonalEn : Bool)
    (logFn : Float → Float := fun _ => 0.0)
    (copyAlpha : UInt64 → Float32 → UInt64 := fun c _ => c)
    (compOver : UInt64 → UInt64 → UInt64 := fun fg _ => fg) :
    let hp := m3scExecHeap 0 localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let effDraw := if pCol == s.surface && tonalEn then m3csSurfaceColorAtElevation (m3uiToM3csHeap hp) s tElev else pCol
    (∃ endSt,
      runJvmRes m3uiTopHooks 260 SurfaceKt_Surface_4_prog
        (m3uiInitState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
          (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.providedAbsElevation = some absElev ∧
      endSt.heap.lastDrawRectColor = some effDraw ∧
      endSt.heap.lastContentInvoked = true) ∧
    (∃ endStS,
      runJvmRes m3uiTopHooks 140 SurfaceKt_Surface_4_prog
        (m3uiInitState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
          (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          (m3uiSchemeHeap s) (m3scSkipHeap false)) =
        some (.unit, endStS) ∧
      endStS.heap.lastSkipped = true) := by
  intro hp absElev effDraw
  constructor
  · let l0 := (initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
      (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
      (.i32 0) hp {} : JvmState M3uiExt M3uiHeap).locals
    let st0 := initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
      (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
      (.i32 0) hp (m3uiSchemeHeap s)
    let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal l0
      5 (.ext .composer)) 8 (.i32 0)) 8 (.i32 2)) 8 (.i32 18)) 8 (.i32 146)) 8 (.i32 1170)) 8 (.i32 9362))
      10 (.ext (.compositionLocal "LocalAbsoluteTonalElevation"))) 11 (.ext .composer)) 12 (.i32 6)) 13 (.i32 0))
      14 (.ext (.boxedDp localElev))) 10 (.f32 localElev)) 11 (.f32 tElev)) 12 (.i32 0)) 9 (.f32 absElev))
      11 (.ext (.compositionLocal "LocalTonalElevationEnabled"))) 12 (.ext .composer)) 13 (.i32 0)) 14 (.i32 0))
      15 (.boxedBool tonalEn)) 10 (.i32 (if tonalEn then 1 else 0))
    let l2 := setLocal l1 11 (.heapRef 0)
    have h1g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 164) SurfaceKt_Surface_4_prog 0 SurfaceKt_Surface_4_prog
        (initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
          (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          (.i32 0) hp ⟨os, []⟩) =
        runJvmResFast m3uiTopHooks k SurfaceKt_Surface_4_prog 210 (SurfaceKt_Surface_4_prog.drop 210)
          ⟨210, [.i32 6, .ext .composer, .ext .materialTheme], l1, ⟨os, []⟩, hp⟩ := by cases tonalEn <;> jvm_rfl
    have h2g (os : Array (HeapObj M3uiExt)) (k : Nat) : runJvmResFast m3uiTopHooks (k + 23) SurfaceKt_Surface_4_prog 211 (SurfaceKt_Surface_4_prog.drop 211)
        ⟨211, [.heapRef 0], l1, ⟨os, []⟩, hp⟩ =
        runJvmResFast m3uiTopHooks k SurfaceKt_Surface_4_prog 234 (SurfaceKt_Surface_4_prog.drop 234)
          ⟨234, [.i32 56, .ext .composer, .ext (.surfaceLambda4 none pCol 0 tonalEn tElev shElev "ct"),
                 .ext (.providedVal "LocalAbsoluteTonalElevation" 0 absElev m3csColorUnspecified)], l2, ⟨os, []⟩, hp⟩ := by
      cases tonalEn <;> jvm_rfl
    let hp1 := { hp with localAbsTonalElevation := absElev, providedAbsElevation := some absElev }
    rcases m3sc_execSurfaceLambda4_eq s pCol tonalEn shElev tElev hp1 rfl rfl rfl rfl with ⟨endStL, hLam, hLamHp, hLamJh⟩
    have hLamExec : m3uiExecSurfaceLambda4 none pCol 0 tonalEn tElev shElev "ct" hp1 (m3uiSchemeHeap s) = some (.ext .unitVal, endStL) := by
      unfold m3uiExecSurfaceLambda4
      exact hLam
    let hpOut := { hp1 with lastDrawRectColor := some effDraw, lastContentInvoked := true }
    have hTailg (os : Array (HeapObj M3uiExt)) : (runJvmResFast m3uiTopHooks 71 SurfaceKt_Surface_4_prog 235 (SurfaceKt_Surface_4_prog.drop 235)
        ⟨235, [], l2, ⟨os, []⟩, hpOut⟩).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, hpOut, ⟨os, []⟩) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists (hTailg (m3uiSchemeHeap s).objects) with ⟨endSt, hT, hHp, _⟩
    refine ⟨endSt, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl ?_, by rw [hHp], by rw [hHp], by rw [hHp]⟩
    change runJvmResFast m3uiTopHooks 260 SurfaceKt_Surface_4_prog 0 SurfaceKt_Surface_4_prog
      (initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
        (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
        (.i32 0) hp ⟨(m3uiSchemeHeap s).objects, []⟩) = _
    rw [show (260 : Nat) = 96 + 164 from rfl, h1g (m3uiSchemeHeap s).objects 96]
    rw [show SurfaceKt_Surface_4_prog.drop 210 =
      .invokevirtual "androidx/compose/material3/MaterialTheme" "getColorScheme" "(Landroidx/compose/runtime/Composer;I)Landroidx/compose/material3/ColorScheme;" ::
      SurfaceKt_Surface_4_prog.drop 211 from rfl]
    rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨211, [.heapRef 0], l1, ⟨(m3uiSchemeHeap s).objects, []⟩, hp⟩) rfl (by intro h; cases h)
      (m3ui_step_getColorScheme (hooks := m3uiTopHooks) (fun _ _ _ _ => rfl) 210 6 [] l1 ⟨(m3uiSchemeHeap s).objects, []⟩ hp) rfl]
    rw [show (95 : Nat) = 72 + 23 from rfl, h2g (m3uiSchemeHeap s).objects 72]
    rw [show SurfaceKt_Surface_4_prog.drop 234 =
      .invokestatic "androidx/compose/runtime/CompositionLocalKt" "CompositionLocalProvider" "(Landroidx/compose/runtime/ProvidedValue;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
      SurfaceKt_Surface_4_prog.drop 235 from rfl]
    rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨235, [], l2, ⟨(m3uiSchemeHeap s).objects, []⟩, hpOut⟩) rfl (by intro h; cases h) (by
      have hst := m3sc_step_clp_surfaceLambda4 234 pCol tonalEn tElev shElev absElev "ct" l2 ⟨(m3uiSchemeHeap s).objects, []⟩ hp endStL hLamExec
      rw [hLamJh, hLamHp] at hst; exact hst) rfl]
    exact hT
  · have hs : (runJvmResFast m3uiTopHooks 140 SurfaceKt_Surface_4_prog 0 SurfaceKt_Surface_4_prog
        (initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
          (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          (.i32 0) (m3scSkipHeap false) (m3uiSchemeHeap s))).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { m3scSkipHeap false with lastSkipped := true }, m3uiSchemeHeap s) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists hs with ⟨endStS, hS, hHpS, _⟩
    exact ⟨endStS, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hS, by rw [hHpS]⟩

private theorem m3sc_step_indyn_updSurf4 (st : JvmState M3uiExt M3uiHeap)
    (a1 a2 a3 a4 a5 a6 a7 : JvmVal M3uiExt) (rest : List (JvmVal M3uiExt))
    (hstk : st.stack = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: rest) :
    stepInstr m3uiTopHooks (.invokedynamic "LambdaMetafactory" m3uiIndynUpdSurf4Arg m3uiIndynUpdSurf4Desc) st =
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "Surface_vz2T9sI$lambda$1") :: rest }) := by
  cases st with | mk pc stk locs jh hp =>
    dsimp only at hstk; subst hstk
    unfold stepInstr; dsimp only [m3uiTopHooks, m3uiMidHooks, m3uiBaseHooks]
    unfold m3uiStepInvokeDynamic
    have h1 : ("LambdaMetafactory" != "LambdaMetafactory") = false := rfl
    have hn1 : (m3uiIndynUpdSurf4Desc == m3uiIndynCreateLinkDesc && m3uiIndynUpdSurf4Arg == m3uiIndynCreateLinkArg) = false := rfl
    have hn2 : (m3uiIndynUpdSurf4Desc == m3uiIndynVz10Desc && m3uiIndynUpdSurf4Arg == m3uiIndynVz10Arg) = false := rfl
    have hn3 : (m3uiIndynUpdSurf4Desc == m3uiIndynSurf010Desc && m3uiIndynUpdSurf4Arg == m3uiIndynSurf010Arg) = false := rfl
    have hn4 : (m3uiIndynUpdSurf4Desc == m3uiIndynVz00Desc && m3uiIndynUpdSurf4Arg == m3uiIndynVz00Arg) = false := rfl
    have hy : (m3uiIndynUpdSurf4Desc == m3uiIndynUpdSurf4Desc && m3uiIndynUpdSurf4Arg == m3uiIndynUpdSurf4Arg) = true := rfl
    rw [h1, hn1, hn2, hn3, hn4, hy]
    rfl

/-- Real lifted `SurfaceKt.Surface-vz2T9sI` with `hasEndRestartScope = true`: exercises the non-null
    `endRestartGroup()` branch and verifies `ScopeUpdateScope.updateScope(...)` registration! -/
theorem m3sc_surfaceKt_Surface_4_updateScope_equiv (s : M3csColorScheme48) (pCol : UInt64)
    (tElev shElev : Float32) :
    let hp := m3scSkipHeap true
    ∃ endSt,
      runJvmRes m3uiTopHooks 160 SurfaceKt_Surface_4_prog
        (m3uiInitState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
          (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
          (m3uiSchemeHeap s) hp) =
        some (.unit, endSt) ∧
      endSt.heap.lastSkipped = true ∧
      endSt.heap.lastUpdateScopeCalled = true := by
  intro hp
  have hgen (objs : Array (HeapObj M3uiExt)) :
      ∃ endSt,
        runJvmResFast m3uiTopHooks 160 SurfaceKt_Surface_4_prog 0 SurfaceKt_Surface_4_prog
          (initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
            (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
            (.i32 0) hp ⟨objs, []⟩) = some (.unit, endSt) ∧
        endSt.heap.lastSkipped = true ∧
        endSt.heap.lastUpdateScopeCalled = true := by
    let jh : JvmHeap M3uiExt := ⟨objs, []⟩
    let st0 := initJvmState [(0, .ext (.colorProducer pCol)), (1, .ext (.modifier none false false false false)),
      (2, .f32 tElev), (3, .f32 shElev), (4, .ext (.fn2 "ct")), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
      (.i32 0) hp jh
    let l1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      5 (.ext .composer)) 8 (.i32 0)) 8 (.i32 2)) 8 (.i32 18)) 8 (.i32 146)) 8 (.i32 1170)) 8 (.i32 9362)
    have h1 (k : Nat) : runJvmResFast m3uiTopHooks (k + 107) SurfaceKt_Surface_4_prog 0 SurfaceKt_Surface_4_prog st0 =
        runJvmResFast m3uiTopHooks k SurfaceKt_Surface_4_prog 252 (SurfaceKt_Surface_4_prog.drop 252)
          ⟨252, [.i32 0, .i32 0, .ext (.fn2 "ct"), .f32 shElev, .f32 tElev,
                 .ext (.modifier none false false false false), .ext (.colorProducer pCol), .ext .scopeUpdateScope],
           l1, jh, { hp with lastSkipped := true }⟩ := by jvm_rfl
    have h2 : (runJvmResFast m3uiTopHooks 52 SurfaceKt_Surface_4_prog 253 (SurfaceKt_Surface_4_prog.drop 253)
        ⟨253, [.ext (.fn2 "Surface_vz2T9sI$lambda$1"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩).map
        (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
        some (.unit, { hp with lastSkipped := true, lastUpdateScopeCalled := true }, jh) := by jvm_rfl
    rcases m3sc_runJvmResFast_tail_exists h2 with ⟨es, hT, hHp, _⟩
    refine ⟨es, ?_, by rw [hHp], by rw [hHp]⟩
    rw [show (160 : Nat) = 53 + 107 from rfl, h1 53]
    rw [show SurfaceKt_Surface_4_prog.drop 252 =
      .invokedynamic "LambdaMetafactory" m3uiIndynUpdSurf4Arg m3uiIndynUpdSurf4Desc ::
      SurfaceKt_Surface_4_prog.drop 253 from rfl]
    rw [show (53 : Nat) = 52 + 1 from rfl]
    rw [m3ui_runJvmResFast_step m3uiTopHooks (st' := ⟨253, [.ext (.fn2 "Surface_vz2T9sI$lambda$1"), .ext .scopeUpdateScope], l1, jh, { hp with lastSkipped := true }⟩)
      rfl (by intro h; cases h)
      (m3sc_step_indyn_updSurf4 ⟨252, [.i32 0, .i32 0, .ext (.fn2 "ct"), .f32 shElev, .f32 tElev,
        .ext (.modifier none false false false false), .ext (.colorProducer pCol), .ext .scopeUpdateScope],
        l1, jh, { hp with lastSkipped := true }⟩ (.i32 0) (.i32 0) (.ext (.fn2 "ct")) (.f32 shElev) (.f32 tElev)
        (.ext (.modifier none false false false false)) (.ext (.colorProducer pCol)) [.ext .scopeUpdateScope] rfl) rfl]
    exact hT
  rcases hgen (m3uiSchemeHeap s).objects with ⟨es, hR, hSk, hUpd⟩
  exact ⟨es, runJvmRes_of_runJvmResFast m3uiTopHooks _ _ _ _ _ _ rfl rfl hR, hSk, hUpd⟩


/-! ### Master Soundness Theorems (`Surface` & `Card` Real-Bytecode Wiring) -/

/-- **Master Soundness Theorem 1 (`m3_surface_color_and_contentColor_wiring`)**:
    Executing the REAL lifted `SurfaceKt.Surface-T9BRK9s`, `Surface-o_FOJdg` (clickable),
    `Surface-d85dljk` (selectable & toggleable) bytecode with default `contentColor`, universally
    quantified over arbitrary `(logFn, copyAlpha, compOver)` tonal-elevation arithmetic functions:
    1. Resolves `contentColor` via real lifted `ColorSchemeKt.contentColorFor-ek8zF_U` → `contentColorFor-4WTKRHQ`;
    2. Computes the actual painted background via real lifted `SurfaceKt.surfaceColorAtElevation-CLU3JFs` →
       `ColorSchemeKt.applyTonalElevation-RFCenO8` → `SurfaceKt.surface-XO-JAsU` → `BackgroundKt.background-bw27NRU`
       (including applying tonal elevation when `color == scheme.surface` and `tonalElevation > 0.dp`!);
    3. Provides BOTH `LocalContentColor = contentColor` AND `LocalAbsoluteTonalElevation = localElev + tonalElev`
       to the content lambda via `CompositionLocalProvider`! -/
theorem m3_surface_color_and_contentColor_wiring (s : M3csColorScheme48) (shId : Nat)
    (col : UInt64) (tElev shElev : Float32) (hasB sel en : Bool)
    (localFg : UInt64) (localElev : Float32) (tonalEn : Bool) (ch1 ch2 : UInt32)
    (logFn : Float → Float) (copyAlpha : UInt64 → Float32 → UInt64)
    (compOver : UInt64 → UInt64 → UInt64) :
    let hp := m3scExecHeap localFg localElev tonalEn (i32ToFloat32 1) (i32ToFloat32 0) logFn copyAlpha compOver
    let resolvedContent := m3scResolveContentColor hp s col
    let absElev := (localElev + tElev) + Float32.ofBits 0
    let effBg := m3scExpectedSurfaceBg hp s col absElev
    let borderVal : JvmVal M3uiExt := if hasB then .ext (.borderStroke (i32ToFloat32 1) 0) else .null
    -- (1) Plain Surface-T9BRK9s
    (∃ endSt0,
      runJvmRes m3uiTopHooks 200 SurfaceKt_Surface_prog
        (m3uiInitState [(0, .ext (.modifier none false false false false)), (1, .ext (.shape shId)),
          (2, .i64 col), (4, .i64 0), (6, .f32 tElev), (7, .f32 shElev), (8, borderVal),
          (9, .ext (.fn2 "ct")), (10, .ext .composer), (11, .i32 ch1), (12, .i32 8)]
          (m3uiSchemeHeap s) hp) = some (.unit, endSt0) ∧
      endSt0.heap.providedContentColor = some resolvedContent ∧
      endSt0.heap.providedAbsElevation = some absElev ∧
      endSt0.heap.lastBackgroundColor = some effBg ∧
      endSt0.heap.lastContentInvoked = true) ∧
    -- (2) Clickable Surface-o_FOJdg
    (∃ endSt1,
      runJvmRes m3uiTopHooks 260 SurfaceKt_Surface_1_prog
        (m3uiInitState [(0, .ext (.fn0 "onClick")), (1, .ext (.modifier none false false false false)),
          (2, .i32 (if en then 1 else 0)), (3, .ext (.shape shId)), (4, .i64 col), (6, .i64 0),
          (8, .f32 tElev), (9, .f32 shElev), (10, borderVal), (11, .ext .interactionSource),
          (12, .ext (.fn2 "ct")), (13, .ext .composer), (14, .i32 ch1), (15, .i32 ch2), (16, .i32 32)]
          (m3uiSchemeHeap s) hp) = some (.unit, endSt1) ∧
      endSt1.heap.providedContentColor = some resolvedContent ∧
      endSt1.heap.providedAbsElevation = some absElev ∧
      endSt1.heap.lastBackgroundColor = some effBg ∧
      endSt1.heap.lastContentInvoked = true) ∧
    -- (3) Selectable Surface-d85dljk
    (∃ endSt2,
      runJvmRes m3uiTopHooks 260 SurfaceKt_Surface_2_prog
        (m3uiInitState [(0, .i32 (if sel then 1 else 0)), (1, .ext (.fn0 "onClick")),
          (2, .ext (.modifier none false false false false)), (3, .i32 (if en then 1 else 0)),
          (4, .ext (.shape shId)), (5, .i64 col), (7, .i64 0), (9, .f32 tElev), (10, .f32 shElev),
          (11, borderVal), (12, .ext .interactionSource), (13, .ext (.fn2 "ct")),
          (14, .ext .composer), (15, .i32 ch1), (16, .i32 ch2), (17, .i32 64)]
          (m3uiSchemeHeap s) hp) = some (.unit, endSt2) ∧
      endSt2.heap.providedContentColor = some resolvedContent ∧
      endSt2.heap.providedAbsElevation = some absElev ∧
      endSt2.heap.lastBackgroundColor = some effBg ∧
      endSt2.heap.lastContentInvoked = true) :=
  ⟨m3sc_surfaceKt_Surface_defaultContentColor_equiv s shId col tElev shElev hasB localFg localElev tonalEn ch1 logFn copyAlpha compOver,
   m3sc_surfaceKt_Surface_1_defaultContentColor_equiv s en shId col tElev shElev hasB localFg localElev tonalEn ch1 ch2 logFn copyAlpha compOver,
   m3sc_surfaceKt_Surface_2_defaultContentColor_equiv s sel en shId col tElev shElev hasB localFg localElev tonalEn ch1 ch2 logFn copyAlpha compOver⟩

end ExternalDeps.KotlinJvmVerification
