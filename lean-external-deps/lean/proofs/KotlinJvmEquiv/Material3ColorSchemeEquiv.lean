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

import proofs.KotlinJvmEquiv.Material3TokensEquiv

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeJvm.M3Theme
open ComposeLife.ExternalDeps.Material3
open Jvm

set_option maxRecDepth 4096

/-!
# Material 3 1.13.0 `ColorScheme` (`copy`/`toString`) & `ColorSchemeKt` Bytecode Equivalence + WCAG 2.1 AA Bridges
-/

private def m3cs_m3_colorScheme_copy_default_equiv_tailProg : List JvmInstr := ColorScheme_copy__VG5OTI_default_prog.drop 336

private def m3cs_m3_colorScheme_copy_default_equiv_steps (orig inp : M3csColorScheme48) : List M3csCopyStep :=
  [
    ⟨97, 1, 1, "primary", orig.primary, inp.primary⟩,
    ⟨97, 3, 2, "onPrimary", orig.onPrimary, inp.onPrimary⟩,
    ⟨97, 5, 4, "primaryContainer", orig.primaryContainer, inp.primaryContainer⟩,
    ⟨97, 7, 8, "onPrimaryContainer", orig.onPrimaryContainer, inp.onPrimaryContainer⟩,
    ⟨97, 9, 16, "inversePrimary", orig.inversePrimary, inp.inversePrimary⟩,
    ⟨97, 11, 32, "secondary", orig.secondary, inp.secondary⟩,
    ⟨97, 13, 64, "onSecondary", orig.onSecondary, inp.onSecondary⟩,
    ⟨97, 15, 128, "secondaryContainer", orig.secondaryContainer, inp.secondaryContainer⟩,
    ⟨97, 17, 256, "onSecondaryContainer", orig.onSecondaryContainer, inp.onSecondaryContainer⟩,
    ⟨97, 19, 512, "tertiary", orig.tertiary, inp.tertiary⟩,
    ⟨97, 21, 1024, "onTertiary", orig.onTertiary, inp.onTertiary⟩,
    ⟨97, 23, 2048, "tertiaryContainer", orig.tertiaryContainer, inp.tertiaryContainer⟩,
    ⟨97, 25, 4096, "onTertiaryContainer", orig.onTertiaryContainer, inp.onTertiaryContainer⟩,
    ⟨97, 27, 8192, "background", orig.background, inp.background⟩,
    ⟨97, 29, 16384, "onBackground", orig.onBackground, inp.onBackground⟩,
    ⟨97, 31, 32768, "surface", orig.surface, inp.surface⟩,
    ⟨97, 33, 65536, "onSurface", orig.onSurface, inp.onSurface⟩,
    ⟨97, 35, 131072, "surfaceVariant", orig.surfaceVariant, inp.surfaceVariant⟩,
    ⟨97, 37, 262144, "onSurfaceVariant", orig.onSurfaceVariant, inp.onSurfaceVariant⟩,
    ⟨97, 39, 524288, "surfaceTint", orig.surfaceTint, inp.surfaceTint⟩,
    ⟨97, 41, 1048576, "inverseSurface", orig.inverseSurface, inp.inverseSurface⟩,
    ⟨97, 43, 2097152, "inverseOnSurface", orig.inverseOnSurface, inp.inverseOnSurface⟩,
    ⟨97, 45, 4194304, "error", orig.error, inp.error⟩,
    ⟨97, 47, 8388608, "onError", orig.onError, inp.onError⟩,
    ⟨97, 49, 16777216, "errorContainer", orig.errorContainer, inp.errorContainer⟩,
    ⟨97, 51, 33554432, "onErrorContainer", orig.onErrorContainer, inp.onErrorContainer⟩,
    ⟨97, 53, 67108864, "outline", orig.outline, inp.outline⟩,
    ⟨97, 55, 134217728, "outlineVariant", orig.outlineVariant, inp.outlineVariant⟩,
    ⟨97, 57, 268435456, "scrim", orig.scrim, inp.scrim⟩,
    ⟨97, 59, 536870912, "surfaceBright", orig.surfaceBright, inp.surfaceBright⟩,
    ⟨97, 61, 1073741824, "surfaceDim", orig.surfaceDim, inp.surfaceDim⟩,
    ⟨97, 63, 2147483648, "surfaceContainer", orig.surfaceContainer, inp.surfaceContainer⟩,
    ⟨98, 65, 1, "surfaceContainerHigh", orig.surfaceContainerHigh, inp.surfaceContainerHigh⟩,
    ⟨98, 67, 2, "surfaceContainerHighest", orig.surfaceContainerHighest, inp.surfaceContainerHighest⟩,
    ⟨98, 69, 4, "surfaceContainerLow", orig.surfaceContainerLow, inp.surfaceContainerLow⟩,
    ⟨98, 71, 8, "surfaceContainerLowest", orig.surfaceContainerLowest, inp.surfaceContainerLowest⟩,
    ⟨98, 73, 16, "primaryFixed", orig.primaryFixed, inp.primaryFixed⟩,
    ⟨98, 75, 32, "primaryFixedDim", orig.primaryFixedDim, inp.primaryFixedDim⟩,
    ⟨98, 77, 64, "onPrimaryFixed", orig.onPrimaryFixed, inp.onPrimaryFixed⟩,
    ⟨98, 79, 128, "onPrimaryFixedVariant", orig.onPrimaryFixedVariant, inp.onPrimaryFixedVariant⟩,
    ⟨98, 81, 256, "secondaryFixed", orig.secondaryFixed, inp.secondaryFixed⟩,
    ⟨98, 83, 512, "secondaryFixedDim", orig.secondaryFixedDim, inp.secondaryFixedDim⟩,
    ⟨98, 85, 1024, "onSecondaryFixed", orig.onSecondaryFixed, inp.onSecondaryFixed⟩,
    ⟨98, 87, 2048, "onSecondaryFixedVariant", orig.onSecondaryFixedVariant, inp.onSecondaryFixedVariant⟩,
    ⟨98, 89, 4096, "tertiaryFixed", orig.tertiaryFixed, inp.tertiaryFixed⟩,
    ⟨98, 91, 8192, "tertiaryFixedDim", orig.tertiaryFixedDim, inp.tertiaryFixedDim⟩,
    ⟨98, 93, 16384, "onTertiaryFixed", orig.onTertiaryFixed, inp.onTertiaryFixed⟩,
    ⟨98, 95, 32768, "onTertiaryFixedVariant", orig.onTertiaryFixedVariant, inp.onTertiaryFixedVariant⟩
  ]

private theorem m3cs_m3_colorScheme_copy_default_equiv_tail (orig expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 52) (h0 : locs 0 = .heapRef 0)
    (hinv : ∀ j, j < 48 → locs (1 + 2 * j) = .i64 (m3csInitSlotVal expected j)) :
    runJvmResFast m3csHooks f' ColorScheme_copy__VG5OTI_default_prog 336 m3cs_m3_colorScheme_copy_default_equiv_tailProg
      ⟨336, [], locs, m3csSchemeHeap orig, {}⟩ =
    some (.heapRef 1, ⟨386, [.heapRef 1], locs,
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields (expected))], []⟩, {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 51 := ⟨f' - 51, by omega⟩
  have hl0 : locs 1 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 3 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 5 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 7 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 9 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 11 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 13 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 15 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 17 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 19 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 21 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 23 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 25 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 27 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 29 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 31 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 33 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 35 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 37 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 39 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 41 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 43 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 45 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 47 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 49 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 51 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 53 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 55 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 57 = .i64 expected.scrim := hinv 28 (by decide)
  have hl29 : locs 59 = .i64 expected.surfaceBright := hinv 29 (by decide)
  have hl30 : locs 61 = .i64 expected.surfaceDim := hinv 30 (by decide)
  have hl31 : locs 63 = .i64 expected.surfaceContainer := hinv 31 (by decide)
  have hl32 : locs 65 = .i64 expected.surfaceContainerHigh := hinv 32 (by decide)
  have hl33 : locs 67 = .i64 expected.surfaceContainerHighest := hinv 33 (by decide)
  have hl34 : locs 69 = .i64 expected.surfaceContainerLow := hinv 34 (by decide)
  have hl35 : locs 71 = .i64 expected.surfaceContainerLowest := hinv 35 (by decide)
  have hl36 : locs 73 = .i64 expected.primaryFixed := hinv 36 (by decide)
  have hl37 : locs 75 = .i64 expected.primaryFixedDim := hinv 37 (by decide)
  have hl38 : locs 77 = .i64 expected.onPrimaryFixed := hinv 38 (by decide)
  have hl39 : locs 79 = .i64 expected.onPrimaryFixedVariant := hinv 39 (by decide)
  have hl40 : locs 81 = .i64 expected.secondaryFixed := hinv 40 (by decide)
  have hl41 : locs 83 = .i64 expected.secondaryFixedDim := hinv 41 (by decide)
  have hl42 : locs 85 = .i64 expected.onSecondaryFixed := hinv 42 (by decide)
  have hl43 : locs 87 = .i64 expected.onSecondaryFixedVariant := hinv 43 (by decide)
  have hl44 : locs 89 = .i64 expected.tertiaryFixed := hinv 44 (by decide)
  have hl45 : locs 91 = .i64 expected.tertiaryFixedDim := hinv 45 (by decide)
  have hl46 : locs 93 = .i64 expected.onTertiaryFixed := hinv 46 (by decide)
  have hl47 : locs 95 = .i64 expected.onTertiaryFixedVariant := hinv 47 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csHooks (m + 49) ColorScheme_copy__VG5OTI_default_prog 336 m3cs_m3_colorScheme_copy_default_equiv_tailProg
      ⟨336, [], locs, m3csSchemeHeap orig, {}⟩ =
      runJvmResFast m3csHooks m ColorScheme_copy__VG5OTI_default_prog 385 [.invokevirtual "androidx/compose/material3/ColorScheme" "copy-_VG5OTI" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨385, [locs 95, locs 93, locs 91, locs 89, locs 87, locs 85, locs 83, locs 81, locs 79, locs 77, locs 75, locs 73, locs 71, locs 69, locs 67, locs 65, locs 63, locs 61, locs 59, locs 57, locs 55, locs 53, locs 51, locs 49, locs 47, locs 45, locs 43, locs 41, locs 39, locs 37, locs 35, locs 33, locs 31, locs 29, locs 27, locs 25, locs 23, locs 21, locs 19, locs 17, locs 15, locs 13, locs 11, locs 9, locs 7, locs 5, locs 3, locs 1, locs 0], locs, m3csSchemeHeap orig, {}⟩ := by jvm_rfl
  rw [show k + 51 = (k + 2) + 49 by omega, hraw (k + 2), h0, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl35, hl36, hl37, hl38, hl39, hl40, hl41, hl42, hl43, hl44, hl45, hl46, hl47]
  jvm_rfl

private theorem m3cs_copy_default_fast (orig inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyCopyMask48 orig inp mask1 mask2
    ∃ endSt,
      runJvmResFast m3csHooks 500 ColorScheme_copy__VG5OTI_default_prog 0 ColorScheme_copy__VG5OTI_default_prog
        (m3csInitState (m3csInitSlots48 0 inp ++ [(97, .i32 mask1), (98, .i32 mask2), (99, .null)]) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields expected)], []⟩ := by
  intro expected
  have hprog : ColorScheme_copy__VG5OTI_default_prog = m3csCopyProg 0 m3cs_m3_colorScheme_copy_default_equiv_tailProg (m3cs_m3_colorScheme_copy_default_equiv_steps orig inp) := by jvm_rfl
  let st0 := m3csInitState (m3csInitSlots48 0 inp ++ [(97, .i32 mask1), (98, .i32 mask2), (99, .null)]) (m3csSchemeHeap orig)
  have h0 : st0.locals 0 = .heapRef 0 := rfl
  have hm1 : st0.locals 97 = .i32 mask1 := rfl
  have hm2 : st0.locals 98 = .i32 mask2 := rfl
  have hinv : ∀ j, j < 48 → st0.locals (1 + 2 * j) = .i64 (if j < 0 then m3csInitSlotVal expected j else m3csInitSlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl | 36 => rfl | 37 => rfl | 38 => rfl | 39 => rfl | 40 => rfl | 41 => rfl | 42 => rfl | 43 => rfl | 44 => rfl | 45 => rfl | 46 => rfl | 47 => rfl | _ + 48 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorScheme_copy_default_equiv_steps orig inp).length),
      let st := (m3cs_m3_colorScheme_copy_default_equiv_steps orig inp)[i]
      st.targetSlot = 1 + 2 * (0 + i) ∧ (st.maskSlot = 97 ∨ st.maskSlot = 98) ∧
      m3csInitSlotVal inp (0 + i) = st.inpVal ∧
      m3csInitSlotVal expected (0 + i) = (if ((if st.maskSlot = 97 then mask1 else mask2) &&& st.bit) == 0 then st.inpVal else st.origVal) ∧
      ((m3csColorSchemeFields orig).find? (fun x => x.fst == st.field)).map Prod.snd = some (.i64 st.origVal) := by
    intro i hi; have hlen : (m3cs_m3_colorScheme_copy_default_equiv_steps orig inp).length = 48 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 29 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 30 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 31 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 32 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 33 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 34 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 35 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 36 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 37 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 38 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 39 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 40 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 41 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 42 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 43 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 44 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 45 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 46 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 47 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | _ + 48 => omega
  have hpcEq : 0 + 7 * (m3cs_m3_colorScheme_copy_default_equiv_steps orig inp).length = 336 := by jvm_rfl
  have hfEq : 164 + 7 * (m3cs_m3_colorScheme_copy_default_equiv_steps orig inp).length = 500 := by jvm_rfl
  have hgo := m3cs_run_copy_blocks (m1Slot := 97) (m2Slot := 98) (n := 48) (by omega) (by omega) (m3cs_m3_colorScheme_copy_default_equiv_steps orig inp) 0 0 164 st0.locals rfl h0 hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' h0' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorScheme_copy_default_equiv_tail orig expected locs' f' (by omega) h0' hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorScheme_copy_default_equiv (orig inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyCopyMask48 orig inp mask1 mask2
    ∃ endSt,
      runJvmRes m3csHooks 500 ColorScheme_copy__VG5OTI_default_prog
        (m3csInitState (m3csInitSlots48 0 inp ++ [(97, .i32 mask1), (98, .i32 mask2), (99, .null)]) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 1) = some expected := by
  intro expected
  rcases m3cs_copy_default_fast orig inp mask1 mask2 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csHooks _ _ _ _ _ _ rfl rfl hrun, ?_⟩
  rw [hhp]; rfl

private theorem m3cs_deleg_copyDefault_step (pc : Nat) (orig inp : M3csColorScheme48) (m1 m2 : UInt32)
    (locs : Nat → JvmVal M3csExt) (endSt : JvmState M3csExt M3csHeap)
    (hdef : runJvmResFast m3csHooks 500 ColorScheme_copy__VG5OTI_default_prog 0 ColorScheme_copy__VG5OTI_default_prog
      (m3csInitState (m3csInitSlots48 0 inp ++ [(97, .i32 m1), (98, .i32 m2), (99, .null)]) (m3csSchemeHeap orig)) =
      some (.heapRef 1, endSt)) :
    stepInstr m3csDelegHooks
      (.invokestatic "androidx/compose/material3/ColorScheme" "copy-_VG5OTI$default"
        "(Landroidx/compose/material3/ColorScheme;JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;")
      ⟨pc, [.null, .i32 m2, .i32 m1, .i64 inp.onTertiaryFixedVariant, .i64 inp.onTertiaryFixed, .i64 inp.tertiaryFixedDim, .i64 inp.tertiaryFixed, .i64 inp.onSecondaryFixedVariant, .i64 inp.onSecondaryFixed, .i64 inp.secondaryFixedDim, .i64 inp.secondaryFixed, .i64 inp.onPrimaryFixedVariant, .i64 inp.onPrimaryFixed, .i64 inp.primaryFixedDim, .i64 inp.primaryFixed, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceDim, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary, .heapRef 0], locs, m3csSchemeHeap orig, {}⟩ =
      .inl (some ⟨pc + 1, [.heapRef 1], locs, endSt.jvmHeap, {}⟩) := by
  have hst : stepInstr m3csDelegHooks
      (.invokestatic "androidx/compose/material3/ColorScheme" "copy-_VG5OTI$default"
        "(Landroidx/compose/material3/ColorScheme;JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;")
      ⟨pc, [.null, .i32 m2, .i32 m1, .i64 inp.onTertiaryFixedVariant, .i64 inp.onTertiaryFixed, .i64 inp.tertiaryFixedDim, .i64 inp.tertiaryFixed, .i64 inp.onSecondaryFixedVariant, .i64 inp.onSecondaryFixed, .i64 inp.secondaryFixedDim, .i64 inp.secondaryFixed, .i64 inp.onPrimaryFixedVariant, .i64 inp.onPrimaryFixed, .i64 inp.primaryFixedDim, .i64 inp.primaryFixed, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceDim, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary, .heapRef 0], locs, m3csSchemeHeap orig, {}⟩ =
      (match runJvmResFast m3csHooks 500 ColorScheme_copy__VG5OTI_default_prog 0 ColorScheme_copy__VG5OTI_default_prog
          (m3csInitState (m3csInitSlots48 0 inp ++ [(97, .i32 m1), (98, .i32 m2), (99, .null)]) (m3csSchemeHeap orig)) with
        | some (res, e) => Sum.inl (some ⟨pc + 1, [res], locs, e.jvmHeap, {}⟩)
        | none => Sum.inr none) := by
    unfold stepInstr stepInvokeStaticGeneric m3csDelegHooks
    rfl
  rw [hst, hdef]

private theorem m3cs_copy_1_fast (orig inp : M3csColorScheme48) :
    let expected := m3csApplyCopyMask29 orig inp 0
    ∃ endSt,
      runJvmResFast m3csDelegHooks 100 ColorScheme_copy_1_prog 0 ColorScheme_copy_1_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 30) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields expected)], []⟩ := by
  intro expected
  let inp' : M3csColorScheme48 :=
    { inp with
      surfaceBright := 0, surfaceDim := 0, surfaceContainer := 0, surfaceContainerHigh := 0,
      surfaceContainerHighest := 0, surfaceContainerLow := 0, surfaceContainerLowest := 0,
      primaryFixed := 0, primaryFixedDim := 0, onPrimaryFixed := 0, onPrimaryFixedVariant := 0,
      secondaryFixed := 0, secondaryFixedDim := 0, onSecondaryFixed := 0, onSecondaryFixedVariant := 0,
      tertiaryFixed := 0, tertiaryFixedDim := 0, onTertiaryFixed := 0, onTertiaryFixedVariant := 0 }
  rcases m3cs_copy_default_fast orig inp' 3758096384 65535 with ⟨endStDef, hdef, hhp⟩
  let st0 := m3csInitState ((m3csInitSlots48 0 inp).take 30) (m3csSchemeHeap orig)
  have hpre (k : Nat) :
      runJvmResFast m3csDelegHooks (k + 52) ColorScheme_copy_1_prog 0 ColorScheme_copy_1_prog st0 =
      runJvmResFast m3csDelegHooks k ColorScheme_copy_1_prog 52
        [.invokestatic "androidx/compose/material3/ColorScheme" "copy-_VG5OTI$default"
          "(Landroidx/compose/material3/ColorScheme;JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
         .areturn]
        ⟨52, [.null, .i32 65535, .i32 3758096384,
              .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
              .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
              .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer,
              .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface,
              .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant,
              .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground,
              .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer,
              .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer,
              .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary,
              .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer,
              .i64 inp.onPrimary, .i64 inp.primary, .heapRef 0],
          st0.locals, m3csSchemeHeap orig, {}⟩ := by jvm_rfl
  refine ⟨⟨53, [.heapRef 1], st0.locals, endStDef.jvmHeap, {}⟩, ?_, hhp⟩
  rw [hpre 48]
  rw [m3cs_runJvmResFast_step m3csDelegHooks (st' := ⟨53, [.heapRef 1], st0.locals, endStDef.jvmHeap, {}⟩)
    rfl (by intro h; cases h) (m3cs_deleg_copyDefault_step 52 orig inp' 3758096384 65535 st0.locals endStDef hdef) rfl]
  jvm_rfl

theorem m3_colorScheme_copy_1_equiv (orig inp : M3csColorScheme48) :
    let expected := m3csApplyCopyMask29 orig inp 0
    ∃ endSt,
      runJvmRes m3csDelegHooks 100 ColorScheme_copy_1_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 30) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 1) = some expected := by
  intro expected
  rcases m3cs_copy_1_fast orig inp with ⟨endSt, hfast, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csDelegHooks _ _ _ _ _ _ rfl rfl hfast, ?_⟩
  rw [hhp]; rfl

private theorem m3cs_copy_2_fast (orig inp : M3csColorScheme48) :
    let expected := m3csApplyCopyMask36 orig inp 0 0
    ∃ endSt,
      runJvmResFast m3csDelegHooks 100 ColorScheme_copy_2_prog 0 ColorScheme_copy_2_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 37) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields expected)], []⟩ := by
  intro expected
  let inp' : M3csColorScheme48 :=
    { inp with
      primaryFixed := 0, primaryFixedDim := 0, onPrimaryFixed := 0, onPrimaryFixedVariant := 0,
      secondaryFixed := 0, secondaryFixedDim := 0, onSecondaryFixed := 0, onSecondaryFixedVariant := 0,
      tertiaryFixed := 0, tertiaryFixedDim := 0, onTertiaryFixed := 0, onTertiaryFixedVariant := 0 }
  rcases m3cs_copy_default_fast orig inp' 0 65520 with ⟨endStDef, hdef, hhp⟩
  let st0 := m3csInitState ((m3csInitSlots48 0 inp).take 37) (m3csSchemeHeap orig)
  have hpre (k : Nat) :
      runJvmResFast m3csDelegHooks (k + 52) ColorScheme_copy_2_prog 0 ColorScheme_copy_2_prog st0 =
      runJvmResFast m3csDelegHooks k ColorScheme_copy_2_prog 52
        [.invokestatic "androidx/compose/material3/ColorScheme" "copy-_VG5OTI$default"
          "(Landroidx/compose/material3/ColorScheme;JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
         .areturn]
        ⟨52, [.null, .i32 65520, .i32 0,
              .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0,
              .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest,
              .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceDim,
              .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline,
              .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error,
              .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint,
              .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface,
              .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer,
              .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary,
              .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary,
              .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer,
              .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary, .heapRef 0],
          st0.locals, m3csSchemeHeap orig, {}⟩ := by jvm_rfl
  refine ⟨⟨53, [.heapRef 1], st0.locals, endStDef.jvmHeap, {}⟩, ?_, hhp⟩
  rw [hpre 48]
  rw [m3cs_runJvmResFast_step m3csDelegHooks (st' := ⟨53, [.heapRef 1], st0.locals, endStDef.jvmHeap, {}⟩)
    rfl (by intro h; cases h) (m3cs_deleg_copyDefault_step 52 orig inp' 0 65520 st0.locals endStDef hdef) rfl]
  jvm_rfl

theorem m3_colorScheme_copy_2_equiv (orig inp : M3csColorScheme48) :
    let expected := m3csApplyCopyMask36 orig inp 0 0
    ∃ endSt,
      runJvmRes m3csDelegHooks 100 ColorScheme_copy_2_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 37) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 1) = some expected := by
  intro expected
  rcases m3cs_copy_2_fast orig inp with ⟨endSt, hfast, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csDelegHooks _ _ _ _ _ _ rfl rfl hfast, ?_⟩
  rw [hhp]; rfl

private def m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_tailProg : List JvmInstr := ColorScheme_copy_C_Xl9yA_default_prog.drop 252

private def m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps (orig inp : M3csColorScheme48) : List M3csCopyStep :=
  [
    ⟨73, 1, 1, "primary", orig.primary, inp.primary⟩,
    ⟨73, 3, 2, "onPrimary", orig.onPrimary, inp.onPrimary⟩,
    ⟨73, 5, 4, "primaryContainer", orig.primaryContainer, inp.primaryContainer⟩,
    ⟨73, 7, 8, "onPrimaryContainer", orig.onPrimaryContainer, inp.onPrimaryContainer⟩,
    ⟨73, 9, 16, "inversePrimary", orig.inversePrimary, inp.inversePrimary⟩,
    ⟨73, 11, 32, "secondary", orig.secondary, inp.secondary⟩,
    ⟨73, 13, 64, "onSecondary", orig.onSecondary, inp.onSecondary⟩,
    ⟨73, 15, 128, "secondaryContainer", orig.secondaryContainer, inp.secondaryContainer⟩,
    ⟨73, 17, 256, "onSecondaryContainer", orig.onSecondaryContainer, inp.onSecondaryContainer⟩,
    ⟨73, 19, 512, "tertiary", orig.tertiary, inp.tertiary⟩,
    ⟨73, 21, 1024, "onTertiary", orig.onTertiary, inp.onTertiary⟩,
    ⟨73, 23, 2048, "tertiaryContainer", orig.tertiaryContainer, inp.tertiaryContainer⟩,
    ⟨73, 25, 4096, "onTertiaryContainer", orig.onTertiaryContainer, inp.onTertiaryContainer⟩,
    ⟨73, 27, 8192, "background", orig.background, inp.background⟩,
    ⟨73, 29, 16384, "onBackground", orig.onBackground, inp.onBackground⟩,
    ⟨73, 31, 32768, "surface", orig.surface, inp.surface⟩,
    ⟨73, 33, 65536, "onSurface", orig.onSurface, inp.onSurface⟩,
    ⟨73, 35, 131072, "surfaceVariant", orig.surfaceVariant, inp.surfaceVariant⟩,
    ⟨73, 37, 262144, "onSurfaceVariant", orig.onSurfaceVariant, inp.onSurfaceVariant⟩,
    ⟨73, 39, 524288, "surfaceTint", orig.surfaceTint, inp.surfaceTint⟩,
    ⟨73, 41, 1048576, "inverseSurface", orig.inverseSurface, inp.inverseSurface⟩,
    ⟨73, 43, 2097152, "inverseOnSurface", orig.inverseOnSurface, inp.inverseOnSurface⟩,
    ⟨73, 45, 4194304, "error", orig.error, inp.error⟩,
    ⟨73, 47, 8388608, "onError", orig.onError, inp.onError⟩,
    ⟨73, 49, 16777216, "errorContainer", orig.errorContainer, inp.errorContainer⟩,
    ⟨73, 51, 33554432, "onErrorContainer", orig.onErrorContainer, inp.onErrorContainer⟩,
    ⟨73, 53, 67108864, "outline", orig.outline, inp.outline⟩,
    ⟨73, 55, 134217728, "outlineVariant", orig.outlineVariant, inp.outlineVariant⟩,
    ⟨73, 57, 268435456, "scrim", orig.scrim, inp.scrim⟩,
    ⟨73, 59, 536870912, "surfaceBright", orig.surfaceBright, inp.surfaceBright⟩,
    ⟨73, 61, 1073741824, "surfaceDim", orig.surfaceDim, inp.surfaceDim⟩,
    ⟨73, 63, 2147483648, "surfaceContainer", orig.surfaceContainer, inp.surfaceContainer⟩,
    ⟨74, 65, 1, "surfaceContainerHigh", orig.surfaceContainerHigh, inp.surfaceContainerHigh⟩,
    ⟨74, 67, 2, "surfaceContainerHighest", orig.surfaceContainerHighest, inp.surfaceContainerHighest⟩,
    ⟨74, 69, 4, "surfaceContainerLow", orig.surfaceContainerLow, inp.surfaceContainerLow⟩,
    ⟨74, 71, 8, "surfaceContainerLowest", orig.surfaceContainerLowest, inp.surfaceContainerLowest⟩
  ]

private theorem m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_tail (orig expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 40) (h0 : locs 0 = .heapRef 0)
    (hinv : ∀ j, j < 36 → locs (1 + 2 * j) = .i64 (m3csInitSlotVal expected j)) :
    runJvmResFast m3csTopHooks f' ColorScheme_copy_C_Xl9yA_default_prog 252 m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_tailProg
      ⟨252, [], locs, m3csSchemeHeap orig, {}⟩ =
    some (.heapRef 1, ⟨290, [.heapRef 1], locs,
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields (m3csApplyCopyMask36 orig expected 0 0))], []⟩, {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 39 := ⟨f' - 39, by omega⟩
  have hl0 : locs 1 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 3 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 5 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 7 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 9 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 11 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 13 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 15 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 17 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 19 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 21 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 23 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 25 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 27 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 29 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 31 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 33 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 35 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 37 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 39 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 41 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 43 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 45 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 47 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 49 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 51 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 53 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 55 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 57 = .i64 expected.scrim := hinv 28 (by decide)
  have hl29 : locs 59 = .i64 expected.surfaceBright := hinv 29 (by decide)
  have hl30 : locs 61 = .i64 expected.surfaceDim := hinv 30 (by decide)
  have hl31 : locs 63 = .i64 expected.surfaceContainer := hinv 31 (by decide)
  have hl32 : locs 65 = .i64 expected.surfaceContainerHigh := hinv 32 (by decide)
  have hl33 : locs 67 = .i64 expected.surfaceContainerHighest := hinv 33 (by decide)
  have hl34 : locs 69 = .i64 expected.surfaceContainerLow := hinv 34 (by decide)
  have hl35 : locs 71 = .i64 expected.surfaceContainerLowest := hinv 35 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csTopHooks (m + 37) ColorScheme_copy_C_Xl9yA_default_prog 252 m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_tailProg
      ⟨252, [], locs, m3csSchemeHeap orig, {}⟩ =
      runJvmResFast m3csTopHooks m ColorScheme_copy_C_Xl9yA_default_prog 289 [.invokevirtual "androidx/compose/material3/ColorScheme" "copy-C-Xl9yA" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨289, [locs 71, locs 69, locs 67, locs 65, locs 63, locs 61, locs 59, locs 57, locs 55, locs 53, locs 51, locs 49, locs 47, locs 45, locs 43, locs 41, locs 39, locs 37, locs 35, locs 33, locs 31, locs 29, locs 27, locs 25, locs 23, locs 21, locs 19, locs 17, locs 15, locs 13, locs 11, locs 9, locs 7, locs 5, locs 3, locs 1, locs 0], locs, m3csSchemeHeap orig, {}⟩ := by jvm_rfl
  rw [show k + 39 = (k + 2) + 37 by omega, hraw (k + 2), h0, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl35]
  rcases m3cs_copy_2_fast orig expected with ⟨endStC, hC, hCHp⟩
  rw [m3cs_runJvmResFast_step m3csTopHooks (st' := ⟨290, [.heapRef 1], locs, endStC.jvmHeap, {}⟩) rfl (by intro h; cases h) (by
    have hst : stepInstr m3csTopHooks
        (.invokevirtual "androidx/compose/material3/ColorScheme" "copy-C-Xl9yA" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;")
        ⟨289, [.i64 expected.surfaceContainerLowest, .i64 expected.surfaceContainerLow, .i64 expected.surfaceContainerHighest, .i64 expected.surfaceContainerHigh, .i64 expected.surfaceContainer, .i64 expected.surfaceDim, .i64 expected.surfaceBright, .i64 expected.scrim, .i64 expected.outlineVariant, .i64 expected.outline, .i64 expected.onErrorContainer, .i64 expected.errorContainer, .i64 expected.onError, .i64 expected.error, .i64 expected.inverseOnSurface, .i64 expected.inverseSurface, .i64 expected.surfaceTint, .i64 expected.onSurfaceVariant, .i64 expected.surfaceVariant, .i64 expected.onSurface, .i64 expected.surface, .i64 expected.onBackground, .i64 expected.background, .i64 expected.onTertiaryContainer, .i64 expected.tertiaryContainer, .i64 expected.onTertiary, .i64 expected.tertiary, .i64 expected.onSecondaryContainer, .i64 expected.secondaryContainer, .i64 expected.onSecondary, .i64 expected.secondary, .i64 expected.inversePrimary, .i64 expected.onPrimaryContainer, .i64 expected.primaryContainer, .i64 expected.onPrimary, .i64 expected.primary, .heapRef 0], locs, m3csSchemeHeap orig, {}⟩ =
        (match runJvmResFast m3csDelegHooks 100 ColorScheme_copy_2_prog 0 ColorScheme_copy_2_prog
            (m3csInitState ((m3csInitSlots48 0 expected).take 37) (m3csSchemeHeap orig)) with
          | some (res, e) => Sum.inl (some ⟨290, [res], locs, e.jvmHeap, {}⟩)
          | none => Sum.inr none) := by
      unfold stepInstr stepInvokeVirtualGeneric m3csTopHooks
      rfl
    rw [hst, hC]) rfl]
  rw [hCHp]
  jvm_rfl

private theorem m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_fast (orig inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyCopyMask36 orig inp mask1 mask2
    ∃ endSt,
      runJvmResFast m3csTopHooks 400 ColorScheme_copy_C_Xl9yA_default_prog 0 ColorScheme_copy_C_Xl9yA_default_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 37 ++ [(73, .i32 mask1), (74, .i32 mask2), (75, .null)]) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields expected)], []⟩ := by
  intro expected
  have hprog : ColorScheme_copy_C_Xl9yA_default_prog = m3csCopyProg 0 m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_tailProg (m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps orig inp) := by jvm_rfl
  let st0 := m3csInitState ((m3csInitSlots48 0 inp).take 37 ++ [(73, .i32 mask1), (74, .i32 mask2), (75, .null)]) (m3csSchemeHeap orig)
  have h0 : st0.locals 0 = .heapRef 0 := rfl
  have hm1 : st0.locals 73 = .i32 mask1 := rfl
  have hm2 : st0.locals 74 = .i32 mask2 := rfl
  have hinv : ∀ j, j < 36 → st0.locals (1 + 2 * j) = .i64 (if j < 0 then m3csInitSlotVal expected j else m3csInitSlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl | _ + 36 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps orig inp).length),
      let st := (m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps orig inp)[i]
      st.targetSlot = 1 + 2 * (0 + i) ∧ (st.maskSlot = 73 ∨ st.maskSlot = 74) ∧
      m3csInitSlotVal inp (0 + i) = st.inpVal ∧
      m3csInitSlotVal expected (0 + i) = (if ((if st.maskSlot = 73 then mask1 else mask2) &&& st.bit) == 0 then st.inpVal else st.origVal) ∧
      ((m3csColorSchemeFields orig).find? (fun x => x.fst == st.field)).map Prod.snd = some (.i64 st.origVal) := by
    intro i hi; have hlen : (m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps orig inp).length = 36 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 29 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 30 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 31 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 32 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 33 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 34 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 35 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | _ + 36 => omega
  have hpcEq : 0 + 7 * (m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps orig inp).length = 252 := by jvm_rfl
  have hfEq : 148 + 7 * (m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps orig inp).length = 400 := by jvm_rfl
  have hgo := m3cs_run_copy_blocks (m1Slot := 73) (m2Slot := 74) (n := 36) (by omega) (by omega) (m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_steps orig inp) 0 0 148 st0.locals rfl h0 hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' h0' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_tail orig expected locs' f' (by omega) h0' hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorScheme_copy_C_Xl9yA_default_equiv (orig inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyCopyMask36 orig inp mask1 mask2
    ∃ endSt,
      runJvmRes m3csTopHooks 400 ColorScheme_copy_C_Xl9yA_default_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 37 ++ [(73, .i32 mask1), (74, .i32 mask2), (75, .null)]) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 1) = some expected := by
  intro expected
  rcases m3cs_m3_colorScheme_copy_C_Xl9yA_default_equiv_fast orig inp mask1 mask2 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csTopHooks _ _ _ _ _ _ rfl rfl hrun, ?_⟩
  rw [hhp]; rfl

private def m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_tailProg : List JvmInstr := ColorScheme_copy_G1PFc_w_default_prog.drop 203

private def m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps (orig inp : M3csColorScheme48) : List M3csCopyStep :=
  [
    ⟨59, 1, 1, "primary", orig.primary, inp.primary⟩,
    ⟨59, 3, 2, "onPrimary", orig.onPrimary, inp.onPrimary⟩,
    ⟨59, 5, 4, "primaryContainer", orig.primaryContainer, inp.primaryContainer⟩,
    ⟨59, 7, 8, "onPrimaryContainer", orig.onPrimaryContainer, inp.onPrimaryContainer⟩,
    ⟨59, 9, 16, "inversePrimary", orig.inversePrimary, inp.inversePrimary⟩,
    ⟨59, 11, 32, "secondary", orig.secondary, inp.secondary⟩,
    ⟨59, 13, 64, "onSecondary", orig.onSecondary, inp.onSecondary⟩,
    ⟨59, 15, 128, "secondaryContainer", orig.secondaryContainer, inp.secondaryContainer⟩,
    ⟨59, 17, 256, "onSecondaryContainer", orig.onSecondaryContainer, inp.onSecondaryContainer⟩,
    ⟨59, 19, 512, "tertiary", orig.tertiary, inp.tertiary⟩,
    ⟨59, 21, 1024, "onTertiary", orig.onTertiary, inp.onTertiary⟩,
    ⟨59, 23, 2048, "tertiaryContainer", orig.tertiaryContainer, inp.tertiaryContainer⟩,
    ⟨59, 25, 4096, "onTertiaryContainer", orig.onTertiaryContainer, inp.onTertiaryContainer⟩,
    ⟨59, 27, 8192, "background", orig.background, inp.background⟩,
    ⟨59, 29, 16384, "onBackground", orig.onBackground, inp.onBackground⟩,
    ⟨59, 31, 32768, "surface", orig.surface, inp.surface⟩,
    ⟨59, 33, 65536, "onSurface", orig.onSurface, inp.onSurface⟩,
    ⟨59, 35, 131072, "surfaceVariant", orig.surfaceVariant, inp.surfaceVariant⟩,
    ⟨59, 37, 262144, "onSurfaceVariant", orig.onSurfaceVariant, inp.onSurfaceVariant⟩,
    ⟨59, 39, 524288, "surfaceTint", orig.surfaceTint, inp.surfaceTint⟩,
    ⟨59, 41, 1048576, "inverseSurface", orig.inverseSurface, inp.inverseSurface⟩,
    ⟨59, 43, 2097152, "inverseOnSurface", orig.inverseOnSurface, inp.inverseOnSurface⟩,
    ⟨59, 45, 4194304, "error", orig.error, inp.error⟩,
    ⟨59, 47, 8388608, "onError", orig.onError, inp.onError⟩,
    ⟨59, 49, 16777216, "errorContainer", orig.errorContainer, inp.errorContainer⟩,
    ⟨59, 51, 33554432, "onErrorContainer", orig.onErrorContainer, inp.onErrorContainer⟩,
    ⟨59, 53, 67108864, "outline", orig.outline, inp.outline⟩,
    ⟨59, 55, 134217728, "outlineVariant", orig.outlineVariant, inp.outlineVariant⟩,
    ⟨59, 57, 268435456, "scrim", orig.scrim, inp.scrim⟩
  ]

private theorem m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_tail (orig expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 33) (h0 : locs 0 = .heapRef 0)
    (hinv : ∀ j, j < 29 → locs (1 + 2 * j) = .i64 (m3csInitSlotVal expected j)) :
    runJvmResFast m3csTopHooks f' ColorScheme_copy_G1PFc_w_default_prog 203 m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_tailProg
      ⟨203, [], locs, m3csSchemeHeap orig, {}⟩ =
    some (.heapRef 1, ⟨234, [.heapRef 1], locs,
      ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields (m3csApplyCopyMask29 orig expected 0))], []⟩, {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 32 := ⟨f' - 32, by omega⟩
  have hl0 : locs 1 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 3 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 5 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 7 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 9 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 11 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 13 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 15 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 17 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 19 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 21 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 23 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 25 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 27 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 29 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 31 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 33 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 35 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 37 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 39 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 41 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 43 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 45 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 47 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 49 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 51 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 53 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 55 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 57 = .i64 expected.scrim := hinv 28 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csTopHooks (m + 30) ColorScheme_copy_G1PFc_w_default_prog 203 m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_tailProg
      ⟨203, [], locs, m3csSchemeHeap orig, {}⟩ =
      runJvmResFast m3csTopHooks m ColorScheme_copy_G1PFc_w_default_prog 233 [.invokevirtual "androidx/compose/material3/ColorScheme" "copy-G1PFc-w" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨233, [locs 57, locs 55, locs 53, locs 51, locs 49, locs 47, locs 45, locs 43, locs 41, locs 39, locs 37, locs 35, locs 33, locs 31, locs 29, locs 27, locs 25, locs 23, locs 21, locs 19, locs 17, locs 15, locs 13, locs 11, locs 9, locs 7, locs 5, locs 3, locs 1, locs 0], locs, m3csSchemeHeap orig, {}⟩ := by jvm_rfl
  rw [show k + 32 = (k + 2) + 30 by omega, hraw (k + 2), h0, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28]
  rcases m3cs_copy_1_fast orig expected with ⟨endStC, hC, hCHp⟩
  rw [m3cs_runJvmResFast_step m3csTopHooks (st' := ⟨234, [.heapRef 1], locs, endStC.jvmHeap, {}⟩) rfl (by intro h; cases h) (by
    have hst : stepInstr m3csTopHooks
        (.invokevirtual "androidx/compose/material3/ColorScheme" "copy-G1PFc-w" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;")
        ⟨233, [.i64 expected.scrim, .i64 expected.outlineVariant, .i64 expected.outline, .i64 expected.onErrorContainer, .i64 expected.errorContainer, .i64 expected.onError, .i64 expected.error, .i64 expected.inverseOnSurface, .i64 expected.inverseSurface, .i64 expected.surfaceTint, .i64 expected.onSurfaceVariant, .i64 expected.surfaceVariant, .i64 expected.onSurface, .i64 expected.surface, .i64 expected.onBackground, .i64 expected.background, .i64 expected.onTertiaryContainer, .i64 expected.tertiaryContainer, .i64 expected.onTertiary, .i64 expected.tertiary, .i64 expected.onSecondaryContainer, .i64 expected.secondaryContainer, .i64 expected.onSecondary, .i64 expected.secondary, .i64 expected.inversePrimary, .i64 expected.onPrimaryContainer, .i64 expected.primaryContainer, .i64 expected.onPrimary, .i64 expected.primary, .heapRef 0], locs, m3csSchemeHeap orig, {}⟩ =
        (match runJvmResFast m3csDelegHooks 100 ColorScheme_copy_1_prog 0 ColorScheme_copy_1_prog
            (m3csInitState ((m3csInitSlots48 0 expected).take 30) (m3csSchemeHeap orig)) with
          | some (res, e) => Sum.inl (some ⟨234, [res], locs, e.jvmHeap, {}⟩)
          | none => Sum.inr none) := by
      unfold stepInstr stepInvokeVirtualGeneric m3csTopHooks
      rfl
    rw [hst, hC]) rfl]
  rw [hCHp]
  jvm_rfl

private theorem m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_fast (orig inp : M3csColorScheme48) (mask1 : UInt32) :
    let expected := m3csApplyCopyMask29 orig inp mask1
    ∃ endSt,
      runJvmResFast m3csTopHooks 350 ColorScheme_copy_G1PFc_w_default_prog 0 ColorScheme_copy_G1PFc_w_default_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 30 ++ [(59, .i32 mask1), (60, .null)]) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap = ⟨#[.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields orig),
         .instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields expected)], []⟩ := by
  intro expected
  have hprog : ColorScheme_copy_G1PFc_w_default_prog = m3csCopyProg 0 m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_tailProg (m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps orig inp) := by jvm_rfl
  let st0 := m3csInitState ((m3csInitSlots48 0 inp).take 30 ++ [(59, .i32 mask1), (60, .null)]) (m3csSchemeHeap orig)
  have h0 : st0.locals 0 = .heapRef 0 := rfl
  have hm1 : st0.locals 59 = .i32 mask1 := rfl
  have hm2 : st0.locals 59 = .i32 mask1 := rfl
  have hinv : ∀ j, j < 29 → st0.locals (1 + 2 * j) = .i64 (if j < 0 then m3csInitSlotVal expected j else m3csInitSlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | _ + 29 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps orig inp).length),
      let st := (m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps orig inp)[i]
      st.targetSlot = 1 + 2 * (0 + i) ∧ (st.maskSlot = 59 ∨ st.maskSlot = 59) ∧
      m3csInitSlotVal inp (0 + i) = st.inpVal ∧
      m3csInitSlotVal expected (0 + i) = (if ((if st.maskSlot = 59 then mask1 else mask1) &&& st.bit) == 0 then st.inpVal else st.origVal) ∧
      ((m3csColorSchemeFields orig).find? (fun x => x.fst == st.field)).map Prod.snd = some (.i64 st.origVal) := by
    intro i hi; have hlen : (m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps orig inp).length = 29 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | _ + 29 => omega
  have hpcEq : 0 + 7 * (m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps orig inp).length = 203 := by jvm_rfl
  have hfEq : 147 + 7 * (m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps orig inp).length = 350 := by jvm_rfl
  have hgo := m3cs_run_copy_blocks (m1Slot := 59) (m2Slot := 59) (n := 29) (by omega) (by omega) (m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_steps orig inp) 0 0 147 st0.locals rfl h0 hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' h0' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_tail orig expected locs' f' (by omega) h0' hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorScheme_copy_G1PFc_w_default_equiv (orig inp : M3csColorScheme48) (mask1 : UInt32) :
    let expected := m3csApplyCopyMask29 orig inp mask1
    ∃ endSt,
      runJvmRes m3csTopHooks 350 ColorScheme_copy_G1PFc_w_default_prog
        (m3csInitState ((m3csInitSlots48 0 inp).take 30 ++ [(59, .i32 mask1), (60, .null)]) (m3csSchemeHeap orig)) =
        some (.heapRef 1, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 1) = some expected := by
  intro expected
  rcases m3cs_m3_colorScheme_copy_G1PFc_w_default_equiv_fast orig inp mask1 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csTopHooks _ _ _ _ _ _ rfl rfl hrun, ?_⟩
  rw [hhp]; rfl

private def m3csToStringChars0 : List Char := ['C', 'o', 'l', 'o', 'r', 'S', 'c', 'h', 'e', 'm', 'e', '(', 'p', 'r', 'i', 'm', 'a', 'r', 'y', '=', '\x01', 'o', 'n', 'P', 'r', 'i', 'm', 'a', 'r', 'y', '=', '\x01', 'p', 'r', 'i', 'm', 'a', 'r', 'y', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 'o', 'n', 'P', 'r', 'i', 'm', 'a', 'r', 'y', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 'i', 'n', 'v', 'e', 'r', 's', 'e', 'P', 'r', 'i', 'm', 'a', 'r', 'y', '=', '\x01', 's', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', '=', '\x01']
private theorem m3cs_toString_chars0_eq : m3csToStringChars0 = m3csRecipeChars ["ColorScheme(primary=", "onPrimary=", "primaryContainer=", "onPrimaryContainer=", "inversePrimary=", "secondary="] "" := by jvm_rfl

private def m3csToStringChars1 : List Char := ['o', 'n', 'S', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', '=', '\x01', 's', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 'o', 'n', 'S', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 't', 'e', 'r', 't', 'i', 'a', 'r', 'y', '=', '\x01', 'o', 'n', 'T', 'e', 'r', 't', 'i', 'a', 'r', 'y', '=', '\x01', 't', 'e', 'r', 't', 'i', 'a', 'r', 'y', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01']
private theorem m3cs_toString_chars1_eq : m3csToStringChars1 = m3csRecipeChars ["onSecondary=", "secondaryContainer=", "onSecondaryContainer=", "tertiary=", "onTertiary=", "tertiaryContainer="] "" := by jvm_rfl

private def m3csToStringChars2 : List Char := ['o', 'n', 'T', 'e', 'r', 't', 'i', 'a', 'r', 'y', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 'b', 'a', 'c', 'k', 'g', 'r', 'o', 'u', 'n', 'd', '=', '\x01', 'o', 'n', 'B', 'a', 'c', 'k', 'g', 'r', 'o', 'u', 'n', 'd', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', '=', '\x01', 'o', 'n', 'S', 'u', 'r', 'f', 'a', 'c', 'e', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'V', 'a', 'r', 'i', 'a', 'n', 't', '=', '\x01']
private theorem m3cs_toString_chars2_eq : m3csToStringChars2 = m3csRecipeChars ["onTertiaryContainer=", "background=", "onBackground=", "surface=", "onSurface=", "surfaceVariant="] "" := by jvm_rfl

private def m3csToStringChars3 : List Char := ['o', 'n', 'S', 'u', 'r', 'f', 'a', 'c', 'e', 'V', 'a', 'r', 'i', 'a', 'n', 't', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'T', 'i', 'n', 't', '=', '\x01', 'i', 'n', 'v', 'e', 'r', 's', 'e', 'S', 'u', 'r', 'f', 'a', 'c', 'e', '=', '\x01', 'i', 'n', 'v', 'e', 'r', 's', 'e', 'O', 'n', 'S', 'u', 'r', 'f', 'a', 'c', 'e', '=', '\x01', 'e', 'r', 'r', 'o', 'r', '=', '\x01', 'o', 'n', 'E', 'r', 'r', 'o', 'r', '=', '\x01']
private theorem m3cs_toString_chars3_eq : m3csToStringChars3 = m3csRecipeChars ["onSurfaceVariant=", "surfaceTint=", "inverseSurface=", "inverseOnSurface=", "error=", "onError="] "" := by jvm_rfl

private def m3csToStringChars4 : List Char := ['e', 'r', 'r', 'o', 'r', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 'o', 'n', 'E', 'r', 'r', 'o', 'r', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 'o', 'u', 't', 'l', 'i', 'n', 'e', '=', '\x01', 'o', 'u', 't', 'l', 'i', 'n', 'e', 'V', 'a', 'r', 'i', 'a', 'n', 't', '=', '\x01', 's', 'c', 'r', 'i', 'm', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'B', 'r', 'i', 'g', 'h', 't', '=', '\x01']
private theorem m3cs_toString_chars4_eq : m3csToStringChars4 = m3csRecipeChars ["errorContainer=", "onErrorContainer=", "outline=", "outlineVariant=", "scrim=", "surfaceBright="] "" := by jvm_rfl

private def m3csToStringChars5 : List Char := ['s', 'u', 'r', 'f', 'a', 'c', 'e', 'D', 'i', 'm', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', 'H', 'i', 'g', 'h', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', 'H', 'i', 'g', 'h', 'e', 's', 't', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', 'L', 'o', 'w', '=', '\x01', 's', 'u', 'r', 'f', 'a', 'c', 'e', 'C', 'o', 'n', 't', 'a', 'i', 'n', 'e', 'r', 'L', 'o', 'w', 'e', 's', 't', '=', '\x01']
private theorem m3cs_toString_chars5_eq : m3csToStringChars5 = m3csRecipeChars ["surfaceDim=", "surfaceContainer=", "surfaceContainerHigh=", "surfaceContainerHighest=", "surfaceContainerLow=", "surfaceContainerLowest="] "" := by jvm_rfl

private def m3csToStringChars6 : List Char := ['p', 'r', 'i', 'm', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', '=', '\x01', 'p', 'r', 'i', 'm', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', 'D', 'i', 'm', '=', '\x01', 'o', 'n', 'P', 'r', 'i', 'm', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', '=', '\x01', 'o', 'n', 'P', 'r', 'i', 'm', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', 'V', 'a', 'r', 'i', 'a', 'n', 't', '=', '\x01', 's', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', '=', '\x01', 's', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', 'D', 'i', 'm', '=', '\x01']
private theorem m3cs_toString_chars6_eq : m3csToStringChars6 = m3csRecipeChars ["primaryFixed=", "primaryFixedDim=", "onPrimaryFixed=", "onPrimaryFixedVariant=", "secondaryFixed=", "secondaryFixedDim="] "" := by jvm_rfl

private def m3csToStringChars7 : List Char := ['o', 'n', 'S', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', '=', '\x01', 'o', 'n', 'S', 'e', 'c', 'o', 'n', 'd', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', 'V', 'a', 'r', 'i', 'a', 'n', 't', '=', '\x01', 't', 'e', 'r', 't', 'i', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', '=', '\x01', 't', 'e', 'r', 't', 'i', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', 'D', 'i', 'm', '=', '\x01', 'o', 'n', 'T', 'e', 'r', 't', 'i', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', '=', '\x01', 'o', 'n', 'T', 'e', 'r', 't', 'i', 'a', 'r', 'y', 'F', 'i', 'x', 'e', 'd', 'V', 'a', 'r', 'i', 'a', 'n', 't', '=', '\x01', ')']
private theorem m3cs_toString_chars7_eq : m3csToStringChars7 = m3csRecipeChars ["onSecondaryFixed=", "onSecondaryFixedVariant=", "tertiaryFixed=", "tertiaryFixedDim=", "onTertiaryFixed=", "onTertiaryFixedVariant="] ")" := by jvm_rfl

private theorem m3csRecipeChars_append (l1 l2 : List String) (tail : String) :
    m3csRecipeChars (l1 ++ l2) tail = m3csRecipeChars l1 "" ++ m3csRecipeChars l2 tail := by
  induction l1 with
  | nil => simp [m3csRecipeChars]
  | cons a l1 ih => simp [m3csRecipeChars, ih, List.append_assoc]

set_option maxRecDepth 16384 in
private theorem m3cs_toString_recipe_eq :
    "ColorScheme(primary=\x01onPrimary=\x01primaryContainer=\x01onPrimaryContainer=\x01inversePrimary=\x01secondary=\x01onSecondary=\x01secondaryContainer=\x01onSecondaryContainer=\x01tertiary=\x01onTertiary=\x01tertiaryContainer=\x01onTertiaryContainer=\x01background=\x01onBackground=\x01surface=\x01onSurface=\x01surfaceVariant=\x01onSurfaceVariant=\x01surfaceTint=\x01inverseSurface=\x01inverseOnSurface=\x01error=\x01onError=\x01errorContainer=\x01onErrorContainer=\x01outline=\x01outlineVariant=\x01scrim=\x01surfaceBright=\x01surfaceDim=\x01surfaceContainer=\x01surfaceContainerHigh=\x01surfaceContainerHighest=\x01surfaceContainerLow=\x01surfaceContainerLowest=\x01primaryFixed=\x01primaryFixedDim=\x01onPrimaryFixed=\x01onPrimaryFixedVariant=\x01secondaryFixed=\x01secondaryFixedDim=\x01onSecondaryFixed=\x01onSecondaryFixedVariant=\x01tertiaryFixed=\x01tertiaryFixedDim=\x01onTertiaryFixed=\x01onTertiaryFixedVariant=\x01)" = m3csRecipeStr m3csToStringLits m3csToStringTail := by
  have h1 : "ColorScheme(primary=\x01onPrimary=\x01primaryContainer=\x01onPrimaryContainer=\x01inversePrimary=\x01secondary=\x01onSecondary=\x01secondaryContainer=\x01onSecondaryContainer=\x01tertiary=\x01onTertiary=\x01tertiaryContainer=\x01onTertiaryContainer=\x01background=\x01onBackground=\x01surface=\x01onSurface=\x01surfaceVariant=\x01onSurfaceVariant=\x01surfaceTint=\x01inverseSurface=\x01inverseOnSurface=\x01error=\x01onError=\x01errorContainer=\x01onErrorContainer=\x01outline=\x01outlineVariant=\x01scrim=\x01surfaceBright=\x01surfaceDim=\x01surfaceContainer=\x01surfaceContainerHigh=\x01surfaceContainerHighest=\x01surfaceContainerLow=\x01surfaceContainerLowest=\x01primaryFixed=\x01primaryFixedDim=\x01onPrimaryFixed=\x01onPrimaryFixedVariant=\x01secondaryFixed=\x01secondaryFixedDim=\x01onSecondaryFixed=\x01onSecondaryFixedVariant=\x01tertiaryFixed=\x01tertiaryFixedDim=\x01onTertiaryFixed=\x01onTertiaryFixedVariant=\x01)" = String.ofList
      (m3csToStringChars0 ++ m3csToStringChars1 ++ m3csToStringChars2 ++ m3csToStringChars3 ++
       m3csToStringChars4 ++ m3csToStringChars5 ++ m3csToStringChars6 ++ m3csToStringChars7) := rfl
  rw [h1, m3cs_toString_chars0_eq, m3cs_toString_chars1_eq, m3cs_toString_chars2_eq, m3cs_toString_chars3_eq,
      m3cs_toString_chars4_eq, m3cs_toString_chars5_eq, m3cs_toString_chars6_eq, m3cs_toString_chars7_eq]
  simp only [← m3csRecipeChars_append, List.cons_append, List.nil_append]
  exact m3cs_ofList_recipeChars m3csToStringLits m3csToStringTail

set_option maxRecDepth 16384 in
private theorem m3cs_toString_desc_eq :
    "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;)Ljava/lang/String;" = m3csMkStrDesc 48 := by
  unfold m3csMkStrDesc
  have htail : ")Ljava/lang/String;".toList = [')','L','j','a','v','a','/','l','a','n','g','/','S','t','r','i','n','g',';'] := rfl
  rw [htail]
  rfl

private theorem m3cs_toString_lits_noCtrl :
    m3csToStringLits.all (fun s => s.toList.all (fun c => c.toNat != 1 && c.toNat != 2)) = true := by
  decide

private theorem m3cs_toString_tail_noCtrl :
    m3csToStringTail.toList.all (fun c => c.toNat != 1 && c.toNat != 2) = true := by
  decide

private def m3csToStringPrefixProg (tail : List JvmInstr) : List (String × UInt64) → List JvmInstr
  | [] => tail
  | (fld, _) :: rest =>
    .aload 0 :: .getfield "androidx/compose/material3/ColorScheme" fld "J" ::
    .invokestatic "androidx/compose/ui/graphics/Color" "toString-impl" "(J)Ljava/lang/String;" ::
    m3csToStringPrefixProg tail rest

private theorem m3cs_run_toString_fields (s : M3csColorScheme48) (fmt : UInt64 → String)
    (prog tail : List JvmInstr) (items : List (String × UInt64))
    (pc f : Nat) (stk : List (JvmVal M3csExt)) (locs : Nat → JvmVal M3csExt)
    (h0 : locs 0 = .heapRef 0)
    (hitems : ∀ i (hi : i < items.length), ((m3csColorSchemeFields s).find? (fun x => x.fst == items[i].1)).map Prod.snd = some (.i64 items[i].2)) :
    runJvmFast m3csBaseHooks (f + 3 * items.length) prog pc (m3csToStringPrefixProg tail items)
      ⟨pc, stk, locs, m3csSchemeHeap s, { colorToStringFn := fmt }⟩ =
    runJvmFast m3csBaseHooks f prog (pc + 3 * items.length) tail
      ⟨pc + 3 * items.length, (items.map (fun p => JvmVal.str (fmt p.2))).reverse ++ stk,
        locs, m3csSchemeHeap s, { colorToStringFn := fmt }⟩ := by
  induction items generalizing pc f stk with
  | nil => simp [m3csToStringPrefixProg]
  | cons item rest ih =>
    rcases item with ⟨fld, val⟩
    have hfld : ((m3csColorSchemeFields s).find? (fun x => x.fst == fld)).map Prod.snd = some (.i64 val) :=
      hitems 0 (by simp)
    simp only [List.length_cons, m3csToStringPrefixProg]
    rw [show f + 3 * (rest.length + 1) = (f + 3 * rest.length) + 3 by omega]
    rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 1, .heapRef 0 :: stk, locs, m3csSchemeHeap s, { colorToStringFn := fmt }⟩)
      rfl (by intro h; cases h) (by unfold stepInstr; dsimp only; rw [h0]) rfl]
    rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 2, .i64 val :: stk, locs, m3csSchemeHeap s, { colorToStringFn := fmt }⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr; dsimp only
        rw [show (m3csSchemeHeap s).get? 0 = some (.instance "androidx/compose/material3/ColorScheme" (m3csColorSchemeFields s)) from rfl]
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfld]) rfl]
    rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨pc + 3, .str (fmt val) :: stk, locs, m3csSchemeHeap s, { colorToStringFn := fmt }⟩)
      rfl (by intro h; cases h) rfl rfl]
    rw [ih (pc + 3) f (.str (fmt val) :: stk) (fun i hi => hitems (i + 1) (by simp; omega))]
    simp [Nat.add_assoc, List.reverse_cons, List.append_assoc]
    congr 2 <;> omega

private def m3csToStringItems (s : M3csColorScheme48) : List (String × UInt64) :=
  [("primary", s.primary), ("onPrimary", s.onPrimary), ("primaryContainer", s.primaryContainer), ("onPrimaryContainer", s.onPrimaryContainer), ("inversePrimary", s.inversePrimary), ("secondary", s.secondary), ("onSecondary", s.onSecondary), ("secondaryContainer", s.secondaryContainer), ("onSecondaryContainer", s.onSecondaryContainer), ("tertiary", s.tertiary), ("onTertiary", s.onTertiary), ("tertiaryContainer", s.tertiaryContainer), ("onTertiaryContainer", s.onTertiaryContainer), ("background", s.background), ("onBackground", s.onBackground), ("surface", s.surface), ("onSurface", s.onSurface), ("surfaceVariant", s.surfaceVariant), ("onSurfaceVariant", s.onSurfaceVariant), ("surfaceTint", s.surfaceTint), ("inverseSurface", s.inverseSurface), ("inverseOnSurface", s.inverseOnSurface), ("error", s.error), ("onError", s.onError), ("errorContainer", s.errorContainer), ("onErrorContainer", s.onErrorContainer), ("outline", s.outline), ("outlineVariant", s.outlineVariant), ("scrim", s.scrim), ("surfaceBright", s.surfaceBright), ("surfaceDim", s.surfaceDim), ("surfaceContainer", s.surfaceContainer), ("surfaceContainerHigh", s.surfaceContainerHigh), ("surfaceContainerHighest", s.surfaceContainerHighest), ("surfaceContainerLow", s.surfaceContainerLow), ("surfaceContainerLowest", s.surfaceContainerLowest), ("primaryFixed", s.primaryFixed), ("primaryFixedDim", s.primaryFixedDim), ("onPrimaryContainer", s.onPrimaryContainer), ("onPrimaryFixedVariant", s.onPrimaryFixedVariant), ("secondaryFixed", s.secondaryFixed), ("secondaryFixedDim", s.secondaryFixedDim), ("onSecondaryFixed", s.onSecondaryFixed), ("onSecondaryFixedVariant", s.onSecondaryFixedVariant), ("tertiaryFixed", s.tertiaryFixed), ("tertiaryFixedDim", s.tertiaryFixedDim), ("onTertiaryFixed", s.onTertiaryFixed), ("onTertiaryFixedVariant", s.onTertiaryFixedVariant)]

private theorem m3cs_toString_items_find_0 (s : M3csColorScheme48) (i : Nat) (hi : i < 24) :
    ((m3csColorSchemeFields s).find? (fun x => x.fst == ((m3csToStringItems s)[i]'(by simp [m3csToStringItems]; omega)).1)).map Prod.snd =
      some (.i64 ((m3csToStringItems s)[i]'(by simp [m3csToStringItems]; omega)).2) := by
  match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | _ + 24 => omega

private theorem m3cs_toString_items_find_1 (s : M3csColorScheme48) (i : Nat) (hi : i < 24) :
    ((m3csColorSchemeFields s).find? (fun x => x.fst == ((m3csToStringItems s)[24 + i]'(by simp [m3csToStringItems]; omega)).1)).map Prod.snd =
      some (.i64 ((m3csToStringItems s)[24 + i]'(by simp [m3csToStringItems]; omega)).2) := by
  match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | _ + 24 => omega

private theorem m3cs_toString_items_find (s : M3csColorScheme48) (i : Nat) (hi : i < (m3csToStringItems s).length) :
    ((m3csColorSchemeFields s).find? (fun x => x.fst == (m3csToStringItems s)[i].1)).map Prod.snd =
      some (.i64 (m3csToStringItems s)[i].2) := by
  by_cases h24 : i < 24
  · exact m3cs_toString_items_find_0 s i h24
  · have hlen : (m3csToStringItems s).length = 48 := rfl
    have hsub := m3cs_toString_items_find_1 s (i - 24) (by omega)
    simpa [show 24 + (i - 24) = i by omega] using hsub

private def m3csToStringTailProg : List JvmInstr := ColorScheme_toString_prog.drop 144

private theorem m3cs_toString_concat_step (s : M3csColorScheme48) (fmt : UInt64 → String)
    (recipe desc : String) (locs : Nat → JvmVal M3csExt)
    (hrec : recipe = m3csRecipeStr m3csToStringLits m3csToStringTail)
    (hdesc : desc = m3csMkStrDesc 48) :
    let args : List String := [fmt s.primary, fmt s.onPrimary, fmt s.primaryContainer, fmt s.onPrimaryContainer, fmt s.inversePrimary, fmt s.secondary, fmt s.onSecondary, fmt s.secondaryContainer, fmt s.onSecondaryContainer, fmt s.tertiary, fmt s.onTertiary, fmt s.tertiaryContainer, fmt s.onTertiaryContainer, fmt s.background, fmt s.onBackground, fmt s.surface, fmt s.onSurface, fmt s.surfaceVariant, fmt s.onSurfaceVariant, fmt s.surfaceTint, fmt s.inverseSurface, fmt s.inverseOnSurface, fmt s.error, fmt s.onError, fmt s.errorContainer, fmt s.onErrorContainer, fmt s.outline, fmt s.outlineVariant, fmt s.scrim, fmt s.surfaceBright, fmt s.surfaceDim, fmt s.surfaceContainer, fmt s.surfaceContainerHigh, fmt s.surfaceContainerHighest, fmt s.surfaceContainerLow, fmt s.surfaceContainerLowest, fmt s.primaryFixed, fmt s.primaryFixedDim, fmt s.onPrimaryContainer, fmt s.onPrimaryFixedVariant, fmt s.secondaryFixed, fmt s.secondaryFixedDim, fmt s.onSecondaryFixed, fmt s.onSecondaryFixedVariant, fmt s.tertiaryFixed, fmt s.tertiaryFixedDim, fmt s.onTertiaryFixed, fmt s.onTertiaryFixedVariant]
    stepInstr m3csBaseHooks (.invokedynamic "makeConcatWithConstants" recipe desc)
      ⟨144, args.reverse.map JvmVal.str, locs, m3csSchemeHeap s, { colorToStringFn := fmt }⟩ =
      .inl (some ⟨145, [.str (m3csColorSchemeToString fmt s)], locs, m3csSchemeHeap s, { colorToStringFn := fmt }⟩) := by
  intro args
  unfold stepInstr
  dsimp only
  rw [hrec, hdesc]
  have hc := m3cs_evalConcat_lits (m3csBaseHooks.formatConcatArgExt (m3csSchemeHeap s) { colorToStringFn := fmt })
    m3csToStringLits args m3csToStringTail rfl m3cs_toString_lits_noCtrl m3cs_toString_tail_noCtrl
  have hlen48 : args.length = 48 := rfl
  rw [hlen48] at hc
  have hres : m3csRenderLitsArgs m3csToStringLits args m3csToStringTail = m3csColorSchemeToString fmt s := rfl
  rw [hres] at hc
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [hc]

theorem m3_colorScheme_toString_equiv (s : M3csColorScheme48) (fmt : UInt64 → String) :
    let hp : M3csHeap := { colorToStringFn := fmt }
    runJvm m3csBaseHooks 200 ColorScheme_toString_prog
      (m3csInitState [(0, .heapRef 0)] (m3csSchemeHeap s) hp) =
      some (.str (m3csColorSchemeToString fmt s)) := by
  intro hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let st0 := m3csInitState [(0, .heapRef 0)] (m3csSchemeHeap s) hp
  let args : List String := [fmt s.primary, fmt s.onPrimary, fmt s.primaryContainer, fmt s.onPrimaryContainer, fmt s.inversePrimary, fmt s.secondary, fmt s.onSecondary, fmt s.secondaryContainer, fmt s.onSecondaryContainer, fmt s.tertiary, fmt s.onTertiary, fmt s.tertiaryContainer, fmt s.onTertiaryContainer, fmt s.background, fmt s.onBackground, fmt s.surface, fmt s.onSurface, fmt s.surfaceVariant, fmt s.onSurfaceVariant, fmt s.surfaceTint, fmt s.inverseSurface, fmt s.inverseOnSurface, fmt s.error, fmt s.onError, fmt s.errorContainer, fmt s.onErrorContainer, fmt s.outline, fmt s.outlineVariant, fmt s.scrim, fmt s.surfaceBright, fmt s.surfaceDim, fmt s.surfaceContainer, fmt s.surfaceContainerHigh, fmt s.surfaceContainerHighest, fmt s.surfaceContainerLow, fmt s.surfaceContainerLowest, fmt s.primaryFixed, fmt s.primaryFixedDim, fmt s.onPrimaryContainer, fmt s.onPrimaryFixedVariant, fmt s.secondaryFixed, fmt s.secondaryFixedDim, fmt s.onSecondaryFixed, fmt s.onSecondaryFixedVariant, fmt s.tertiaryFixed, fmt s.tertiaryFixedDim, fmt s.onTertiaryFixed, fmt s.onTertiaryFixedVariant]
  have hprog : ColorScheme_toString_prog = m3csToStringPrefixProg m3csToStringTailProg (m3csToStringItems s) := by jvm_rfl
  have hrun := m3cs_run_toString_fields s fmt ColorScheme_toString_prog m3csToStringTailProg (m3csToStringItems s) 0 56 [] st0.locals rfl (m3cs_toString_items_find s)
  have hlen144 : 0 + 3 * (m3csToStringItems s).length = 144 := rfl
  have hf200 : 56 + 3 * (m3csToStringItems s).length = 200 := rfl
  rw [hlen144, hf200, ← hprog] at hrun
  rw [show m3csInitState [(0, .heapRef 0)] (m3csSchemeHeap s) hp = ⟨0, [], st0.locals, m3csSchemeHeap s, { colorToStringFn := fmt }⟩ from rfl, hrun]
  have hstk : ((m3csToStringItems s).map (fun p => JvmVal.str (Ext := M3csExt) (fmt p.2))).reverse ++ [] = args.reverse.map JvmVal.str := rfl
  rw [hstk]
  rw [show m3csToStringTailProg =
    .invokedynamic "makeConcatWithConstants" (m3csRecipeStr m3csToStringLits m3csToStringTail) (m3csMkStrDesc 48) ::
    ColorScheme_toString_prog.drop 145 from by
      unfold m3csToStringTailProg
      rw [← m3cs_toString_recipe_eq, ← m3cs_toString_desc_eq]
      rfl]
  rw [m3cs_runJvmFast_step m3csBaseHooks (st' := ⟨145, [.str (m3csColorSchemeToString fmt s)], st0.locals, m3csSchemeHeap s, { colorToStringFn := fmt }⟩)
    rfl (by intro h; cases h) (m3cs_toString_concat_step s fmt _ _ st0.locals rfl rfl) rfl]
  jvm_rfl

/-! ### Section G: `ColorSchemeKt` (22 methods) -/

theorem m3_colorSchemeKt_lightColorScheme_equiv (s : M3csColorScheme48) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 100 ColorSchemeKt_lightColorScheme_prog
        (m3csInitState (m3csFactorySlots48 s)) =
        some (.heapRef 0, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  jvm_prove

theorem m3_colorSchemeKt_darkColorScheme_equiv (s : M3csColorScheme48) :
    ∃ endSt,
      runJvmRes m3csBaseHooks 100 ColorSchemeKt_darkColorScheme_prog
        (m3csInitState (m3csFactorySlots48 s)) =
        some (.heapRef 0, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some s := by
  jvm_prove

private def m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_tailProg : List JvmInstr := ColorSchemeKt_lightColorScheme__VG5OTI_default_prog.drop 993

private def m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps (inp : M3csColorScheme48) : List M3csFactoryStep :=
  [
    .rgb 96 0 99 100 101 102 1 103 80 164 inp.primary,
    .rgb 96 2 99 100 101 102 2 255 255 255 inp.onPrimary,
    .rgb 96 4 99 100 101 102 4 234 221 255 inp.primaryContainer,
    .rgb 96 6 99 100 101 102 8 33 0 93 inp.onPrimaryContainer,
    .rgb 96 8 99 100 101 102 16 208 188 255 inp.inversePrimary,
    .rgb 96 10 99 100 101 102 32 98 91 113 inp.secondary,
    .rgb 96 12 99 100 101 102 64 255 255 255 inp.onSecondary,
    .rgb 96 14 99 100 101 102 128 232 222 248 inp.secondaryContainer,
    .rgb 96 16 99 100 101 102 256 29 25 43 inp.onSecondaryContainer,
    .rgb 96 18 99 100 101 102 512 125 82 96 inp.tertiary,
    .rgb 96 20 99 100 101 102 1024 255 255 255 inp.onTertiary,
    .rgb 96 22 99 100 101 102 2048 255 216 228 inp.tertiaryContainer,
    .rgb 96 24 99 100 101 102 4096 49 17 29 inp.onTertiaryContainer,
    .rgb 96 26 99 100 101 102 8192 254 247 255 inp.background,
    .rgb 96 28 99 100 101 102 16384 29 27 32 inp.onBackground,
    .rgb 96 30 99 100 101 102 32768 254 247 255 inp.surface,
    .rgb 96 32 99 100 101 102 65536 29 27 32 inp.onSurface,
    .rgb 96 34 99 100 101 102 131072 231 224 236 inp.surfaceVariant,
    .rgb 96 36 99 100 101 102 262144 73 69 79 inp.onSurfaceVariant,
    .surfaceTint 96 inp.surfaceTint,
    .rgb 96 40 99 100 101 102 1048576 50 47 53 inp.inverseSurface,
    .rgb 96 42 99 100 101 102 2097152 245 239 247 inp.inverseOnSurface,
    .rgb 96 44 99 100 101 102 4194304 179 38 30 inp.error,
    .rgb 96 46 99 100 101 102 8388608 255 255 255 inp.onError,
    .rgb 96 48 99 100 101 102 16777216 249 222 220 inp.errorContainer,
    .rgb 96 50 99 100 101 102 33554432 65 14 11 inp.onErrorContainer,
    .rgb 96 52 99 100 101 102 67108864 121 116 126 inp.outline,
    .rgb 96 54 99 100 101 102 134217728 202 196 208 inp.outlineVariant,
    .rgb 96 56 99 100 101 102 268435456 0 0 0 inp.scrim,
    .rgb 96 58 99 100 101 102 536870912 254 247 255 inp.surfaceBright,
    .rgb 96 60 99 100 101 102 1073741824 243 237 247 inp.surfaceContainer,
    .rgb 96 62 99 100 101 102 2147483648 236 230 240 inp.surfaceContainerHigh,
    .rgb 97 64 99 100 101 102 1 230 224 233 inp.surfaceContainerHighest,
    .rgb 97 66 99 100 101 102 2 247 242 250 inp.surfaceContainerLow,
    .rgb 97 68 99 100 101 102 4 255 255 255 inp.surfaceContainerLowest,
    .rgb 97 70 99 100 101 102 8 222 216 225 inp.surfaceDim,
    .rgb 97 72 99 100 101 102 16 234 221 255 inp.primaryFixed,
    .rgb 97 74 99 100 101 102 32 208 188 255 inp.primaryFixedDim,
    .rgb 97 76 99 100 101 102 64 33 0 93 inp.onPrimaryFixed,
    .rgb 97 78 99 100 101 102 128 79 55 139 inp.onPrimaryFixedVariant,
    .rgb 97 80 99 100 101 102 256 232 222 248 inp.secondaryFixed,
    .rgb 97 82 99 100 101 102 512 204 194 220 inp.secondaryFixedDim,
    .rgb 97 84 99 100 101 102 1024 29 25 43 inp.onSecondaryFixed,
    .rgb 97 86 99 100 101 102 2048 74 68 88 inp.onSecondaryFixedVariant,
    .rgb 97 88 99 100 101 102 4096 255 216 228 inp.tertiaryFixed,
    .rgb 97 90 99 100 101 102 8192 239 184 200 inp.tertiaryFixedDim,
    .rgb 97 92 99 100 101 102 16384 49 17 29 inp.onTertiaryFixed,
    .rgb 97 94 99 100 101 102 32768 99 59 72 inp.onTertiaryFixedVariant
  ]

private theorem m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_tail (expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 53)
    (hinv : ∀ j, j < 48 → locs (2 * j) = .i64 (m3csFactorySlotVal expected j)) :
    runJvmResFast m3csHooks f' ColorSchemeKt_lightColorScheme__VG5OTI_default_prog 993 m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_tailProg
      ⟨993, [], locs, {}, {}⟩ =
    some (.heapRef 0, ⟨1042, [.heapRef 0], locs, m3csSchemeHeap (expected), {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 50 := ⟨f' - 50, by omega⟩
  have hl0 : locs 0 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 2 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 4 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 6 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 8 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 10 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 12 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 14 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 16 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 18 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 20 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 22 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 24 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 26 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 28 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 30 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 32 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 34 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 36 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 38 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 40 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 42 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 44 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 46 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 48 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 50 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 52 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 54 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 56 = .i64 expected.scrim := hinv 28 (by decide)
  have hl29 : locs 58 = .i64 expected.surfaceBright := hinv 29 (by decide)
  have hl30 : locs 60 = .i64 expected.surfaceContainer := hinv 30 (by decide)
  have hl31 : locs 62 = .i64 expected.surfaceContainerHigh := hinv 31 (by decide)
  have hl32 : locs 64 = .i64 expected.surfaceContainerHighest := hinv 32 (by decide)
  have hl33 : locs 66 = .i64 expected.surfaceContainerLow := hinv 33 (by decide)
  have hl34 : locs 68 = .i64 expected.surfaceContainerLowest := hinv 34 (by decide)
  have hl35 : locs 70 = .i64 expected.surfaceDim := hinv 35 (by decide)
  have hl36 : locs 72 = .i64 expected.primaryFixed := hinv 36 (by decide)
  have hl37 : locs 74 = .i64 expected.primaryFixedDim := hinv 37 (by decide)
  have hl38 : locs 76 = .i64 expected.onPrimaryFixed := hinv 38 (by decide)
  have hl39 : locs 78 = .i64 expected.onPrimaryFixedVariant := hinv 39 (by decide)
  have hl40 : locs 80 = .i64 expected.secondaryFixed := hinv 40 (by decide)
  have hl41 : locs 82 = .i64 expected.secondaryFixedDim := hinv 41 (by decide)
  have hl42 : locs 84 = .i64 expected.onSecondaryFixed := hinv 42 (by decide)
  have hl43 : locs 86 = .i64 expected.onSecondaryFixedVariant := hinv 43 (by decide)
  have hl44 : locs 88 = .i64 expected.tertiaryFixed := hinv 44 (by decide)
  have hl45 : locs 90 = .i64 expected.tertiaryFixedDim := hinv 45 (by decide)
  have hl46 : locs 92 = .i64 expected.onTertiaryFixed := hinv 46 (by decide)
  have hl47 : locs 94 = .i64 expected.onTertiaryFixedVariant := hinv 47 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csHooks (m + 48) ColorSchemeKt_lightColorScheme__VG5OTI_default_prog 993 m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_tailProg
      ⟨993, [], locs, {}, {}⟩ =
      runJvmResFast m3csHooks m ColorSchemeKt_lightColorScheme__VG5OTI_default_prog 1041 [.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-_VG5OTI" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨1041, [locs 94, locs 92, locs 90, locs 88, locs 86, locs 84, locs 82, locs 80, locs 78, locs 76, locs 74, locs 72, locs 70, locs 68, locs 66, locs 64, locs 62, locs 60, locs 58, locs 56, locs 54, locs 52, locs 50, locs 48, locs 46, locs 44, locs 42, locs 40, locs 38, locs 36, locs 34, locs 32, locs 30, locs 28, locs 26, locs 24, locs 22, locs 20, locs 18, locs 16, locs 14, locs 12, locs 10, locs 8, locs 6, locs 4, locs 2, locs 0], locs, {}, {}⟩ := by jvm_rfl
  rw [show k + 50 = (k + 2) + 48 by omega, hraw (k + 2), hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl35, hl36, hl37, hl38, hl39, hl40, hl41, hl42, hl43, hl44, hl45, hl46, hl47]
  jvm_rfl

private theorem m3cs_lightColorScheme_default_fast (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask48 inp m3csDefaultLightScheme48 mask1 mask2
    ∃ endSt,
      runJvmResFast m3csHooks 1200 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog 0 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog
        (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 mask1), (97, .i32 mask2), (98, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  have hprog : ColorSchemeKt_lightColorScheme__VG5OTI_default_prog = m3csFactoryProg "androidx/compose/material3/tokens/ColorLightTokens" "Landroidx/compose/material3/tokens/ColorLightTokens;" 0 m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_tailProg (m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps inp) := by jvm_rfl
  let st0 := m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 mask1), (97, .i32 mask2), (98, .null)])
  have hm1 : st0.locals 96 = .i32 mask1 := rfl
  have hm2 : st0.locals 97 = .i32 mask2 := rfl
  have hinv : ∀ j, j < 48 → st0.locals (2 * j) = .i64 (if j < 0 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl | 36 => rfl | 37 => rfl | 38 => rfl | 39 => rfl | 40 => rfl | 41 => rfl | 42 => rfl | 43 => rfl | 44 => rfl | 45 => rfl | 46 => rfl | 47 => rfl | _ + 48 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps inp).length),
      match (m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps inp)[i] with
      | .rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
        ts = 2 * (0 + i) ∧ (ms = 96 ∨ ms = 97) ∧
        m3csScratchOk 48 96 97 s1 s2 s3 s4 = true ∧
        m3csFactorySlotVal inp (0 + i) = inpVal ∧
        m3csFactorySlotVal expected (0 + i) = (if ((if ms = 96 then mask1 else mask2) &&& bit) == 0 then inpVal else m3csPackRgb r g b)
      | .surfaceTint ms inpVal =>
        0 + i = 19 ∧ ms = 96 ∧ m3csFactorySlotVal inp 19 = inpVal ∧
        m3csFactorySlotVal expected 19 = (if (mask1 &&& 524288) == 0 then inpVal else m3csFactorySlotVal expected 0) := by
    intro i hi; have hlen : (m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps inp).length = 48 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 29 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 30 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 31 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 32 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 33 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 34 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 35 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 36 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 37 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 38 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 39 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 40 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 41 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 42 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 43 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 44 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 45 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 46 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 47 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | _ + 48 => omega
  have hpcEq : 0 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps inp) = 993 := by jvm_rfl
  have hfEq : 207 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps inp) = 1200 := by jvm_rfl
  have hgo := m3cs_run_factory_blocks (tokCls := "androidx/compose/material3/tokens/ColorLightTokens") (tokDesc := "Landroidx/compose/material3/tokens/ColorLightTokens;") (tokExt := .colorLightTokens) (fun _ => rfl) (fun _ => rfl) m3csHooks_colorDefault (m1Slot := 96) (m2Slot := 97) (n := 48) (by omega) (by omega) (m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_steps inp) 0 0 207 st0.locals rfl hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorSchemeKt_lightColorScheme_default_equiv_tail expected locs' f' (by omega) hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorSchemeKt_lightColorScheme_default_equiv (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask48 inp m3csDefaultLightScheme48 mask1 mask2
    ∃ endSt,
      runJvmRes m3csHooks 1200 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog
        (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 mask1), (97, .i32 mask2), (98, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_lightColorScheme_default_fast inp mask1 mask2 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csHooks _ _ _ _ _ _ rfl rfl hrun, hhp, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private def m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_tailProg : List JvmInstr := ColorSchemeKt_darkColorScheme__VG5OTI_default_prog.drop 993

private def m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps (inp : M3csColorScheme48) : List M3csFactoryStep :=
  [
    .rgb 96 0 99 100 101 102 1 208 188 255 inp.primary,
    .rgb 96 2 99 100 101 102 2 56 30 114 inp.onPrimary,
    .rgb 96 4 99 100 101 102 4 79 55 139 inp.primaryContainer,
    .rgb 96 6 99 100 101 102 8 234 221 255 inp.onPrimaryContainer,
    .rgb 96 8 99 100 101 102 16 103 80 164 inp.inversePrimary,
    .rgb 96 10 99 100 101 102 32 204 194 220 inp.secondary,
    .rgb 96 12 99 100 101 102 64 51 45 65 inp.onSecondary,
    .rgb 96 14 99 100 101 102 128 74 68 88 inp.secondaryContainer,
    .rgb 96 16 99 100 101 102 256 232 222 248 inp.onSecondaryContainer,
    .rgb 96 18 99 100 101 102 512 239 184 200 inp.tertiary,
    .rgb 96 20 99 100 101 102 1024 73 37 50 inp.onTertiary,
    .rgb 96 22 99 100 101 102 2048 99 59 72 inp.tertiaryContainer,
    .rgb 96 24 99 100 101 102 4096 255 216 228 inp.onTertiaryContainer,
    .rgb 96 26 99 100 101 102 8192 20 18 24 inp.background,
    .rgb 96 28 99 100 101 102 16384 230 224 233 inp.onBackground,
    .rgb 96 30 99 100 101 102 32768 20 18 24 inp.surface,
    .rgb 96 32 99 100 101 102 65536 230 224 233 inp.onSurface,
    .rgb 96 34 99 100 101 102 131072 73 69 79 inp.surfaceVariant,
    .rgb 96 36 99 100 101 102 262144 202 196 208 inp.onSurfaceVariant,
    .surfaceTint 96 inp.surfaceTint,
    .rgb 96 40 99 100 101 102 1048576 230 224 233 inp.inverseSurface,
    .rgb 96 42 99 100 101 102 2097152 50 47 53 inp.inverseOnSurface,
    .rgb 96 44 99 100 101 102 4194304 242 184 181 inp.error,
    .rgb 96 46 99 100 101 102 8388608 96 20 16 inp.onError,
    .rgb 96 48 99 100 101 102 16777216 140 29 24 inp.errorContainer,
    .rgb 96 50 99 100 101 102 33554432 249 222 220 inp.onErrorContainer,
    .rgb 96 52 99 100 101 102 67108864 147 143 153 inp.outline,
    .rgb 96 54 99 100 101 102 134217728 73 69 79 inp.outlineVariant,
    .rgb 96 56 99 100 101 102 268435456 0 0 0 inp.scrim,
    .rgb 96 58 99 100 101 102 536870912 59 56 62 inp.surfaceBright,
    .rgb 96 60 99 100 101 102 1073741824 33 31 38 inp.surfaceContainer,
    .rgb 96 62 99 100 101 102 2147483648 43 41 48 inp.surfaceContainerHigh,
    .rgb 97 64 99 100 101 102 1 54 52 59 inp.surfaceContainerHighest,
    .rgb 97 66 99 100 101 102 2 29 27 32 inp.surfaceContainerLow,
    .rgb 97 68 99 100 101 102 4 15 13 19 inp.surfaceContainerLowest,
    .rgb 97 70 99 100 101 102 8 20 18 24 inp.surfaceDim,
    .rgb 97 72 99 100 101 102 16 234 221 255 inp.primaryFixed,
    .rgb 97 74 99 100 101 102 32 208 188 255 inp.primaryFixedDim,
    .rgb 97 76 99 100 101 102 64 33 0 93 inp.onPrimaryFixed,
    .rgb 97 78 99 100 101 102 128 79 55 139 inp.onPrimaryFixedVariant,
    .rgb 97 80 99 100 101 102 256 232 222 248 inp.secondaryFixed,
    .rgb 97 82 99 100 101 102 512 204 194 220 inp.secondaryFixedDim,
    .rgb 97 84 99 100 101 102 1024 29 25 43 inp.onSecondaryFixed,
    .rgb 97 86 99 100 101 102 2048 74 68 88 inp.onSecondaryFixedVariant,
    .rgb 97 88 99 100 101 102 4096 255 216 228 inp.tertiaryFixed,
    .rgb 97 90 99 100 101 102 8192 239 184 200 inp.tertiaryFixedDim,
    .rgb 97 92 99 100 101 102 16384 49 17 29 inp.onTertiaryFixed,
    .rgb 97 94 99 100 101 102 32768 99 59 72 inp.onTertiaryFixedVariant
  ]

private theorem m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_tail (expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 53)
    (hinv : ∀ j, j < 48 → locs (2 * j) = .i64 (m3csFactorySlotVal expected j)) :
    runJvmResFast m3csHooks f' ColorSchemeKt_darkColorScheme__VG5OTI_default_prog 993 m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_tailProg
      ⟨993, [], locs, {}, {}⟩ =
    some (.heapRef 0, ⟨1042, [.heapRef 0], locs, m3csSchemeHeap (expected), {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 50 := ⟨f' - 50, by omega⟩
  have hl0 : locs 0 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 2 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 4 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 6 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 8 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 10 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 12 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 14 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 16 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 18 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 20 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 22 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 24 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 26 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 28 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 30 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 32 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 34 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 36 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 38 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 40 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 42 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 44 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 46 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 48 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 50 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 52 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 54 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 56 = .i64 expected.scrim := hinv 28 (by decide)
  have hl29 : locs 58 = .i64 expected.surfaceBright := hinv 29 (by decide)
  have hl30 : locs 60 = .i64 expected.surfaceContainer := hinv 30 (by decide)
  have hl31 : locs 62 = .i64 expected.surfaceContainerHigh := hinv 31 (by decide)
  have hl32 : locs 64 = .i64 expected.surfaceContainerHighest := hinv 32 (by decide)
  have hl33 : locs 66 = .i64 expected.surfaceContainerLow := hinv 33 (by decide)
  have hl34 : locs 68 = .i64 expected.surfaceContainerLowest := hinv 34 (by decide)
  have hl35 : locs 70 = .i64 expected.surfaceDim := hinv 35 (by decide)
  have hl36 : locs 72 = .i64 expected.primaryFixed := hinv 36 (by decide)
  have hl37 : locs 74 = .i64 expected.primaryFixedDim := hinv 37 (by decide)
  have hl38 : locs 76 = .i64 expected.onPrimaryFixed := hinv 38 (by decide)
  have hl39 : locs 78 = .i64 expected.onPrimaryFixedVariant := hinv 39 (by decide)
  have hl40 : locs 80 = .i64 expected.secondaryFixed := hinv 40 (by decide)
  have hl41 : locs 82 = .i64 expected.secondaryFixedDim := hinv 41 (by decide)
  have hl42 : locs 84 = .i64 expected.onSecondaryFixed := hinv 42 (by decide)
  have hl43 : locs 86 = .i64 expected.onSecondaryFixedVariant := hinv 43 (by decide)
  have hl44 : locs 88 = .i64 expected.tertiaryFixed := hinv 44 (by decide)
  have hl45 : locs 90 = .i64 expected.tertiaryFixedDim := hinv 45 (by decide)
  have hl46 : locs 92 = .i64 expected.onTertiaryFixed := hinv 46 (by decide)
  have hl47 : locs 94 = .i64 expected.onTertiaryFixedVariant := hinv 47 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csHooks (m + 48) ColorSchemeKt_darkColorScheme__VG5OTI_default_prog 993 m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_tailProg
      ⟨993, [], locs, {}, {}⟩ =
      runJvmResFast m3csHooks m ColorSchemeKt_darkColorScheme__VG5OTI_default_prog 1041 [.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-_VG5OTI" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨1041, [locs 94, locs 92, locs 90, locs 88, locs 86, locs 84, locs 82, locs 80, locs 78, locs 76, locs 74, locs 72, locs 70, locs 68, locs 66, locs 64, locs 62, locs 60, locs 58, locs 56, locs 54, locs 52, locs 50, locs 48, locs 46, locs 44, locs 42, locs 40, locs 38, locs 36, locs 34, locs 32, locs 30, locs 28, locs 26, locs 24, locs 22, locs 20, locs 18, locs 16, locs 14, locs 12, locs 10, locs 8, locs 6, locs 4, locs 2, locs 0], locs, {}, {}⟩ := by jvm_rfl
  rw [show k + 50 = (k + 2) + 48 by omega, hraw (k + 2), hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl35, hl36, hl37, hl38, hl39, hl40, hl41, hl42, hl43, hl44, hl45, hl46, hl47]
  jvm_rfl

private theorem m3cs_darkColorScheme_default_fast (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask48 inp m3csDefaultDarkScheme48 mask1 mask2
    ∃ endSt,
      runJvmResFast m3csHooks 1200 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog 0 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog
        (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 mask1), (97, .i32 mask2), (98, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  have hprog : ColorSchemeKt_darkColorScheme__VG5OTI_default_prog = m3csFactoryProg "androidx/compose/material3/tokens/ColorDarkTokens" "Landroidx/compose/material3/tokens/ColorDarkTokens;" 0 m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_tailProg (m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps inp) := by jvm_rfl
  let st0 := m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 mask1), (97, .i32 mask2), (98, .null)])
  have hm1 : st0.locals 96 = .i32 mask1 := rfl
  have hm2 : st0.locals 97 = .i32 mask2 := rfl
  have hinv : ∀ j, j < 48 → st0.locals (2 * j) = .i64 (if j < 0 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl | 36 => rfl | 37 => rfl | 38 => rfl | 39 => rfl | 40 => rfl | 41 => rfl | 42 => rfl | 43 => rfl | 44 => rfl | 45 => rfl | 46 => rfl | 47 => rfl | _ + 48 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps inp).length),
      match (m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps inp)[i] with
      | .rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
        ts = 2 * (0 + i) ∧ (ms = 96 ∨ ms = 97) ∧
        m3csScratchOk 48 96 97 s1 s2 s3 s4 = true ∧
        m3csFactorySlotVal inp (0 + i) = inpVal ∧
        m3csFactorySlotVal expected (0 + i) = (if ((if ms = 96 then mask1 else mask2) &&& bit) == 0 then inpVal else m3csPackRgb r g b)
      | .surfaceTint ms inpVal =>
        0 + i = 19 ∧ ms = 96 ∧ m3csFactorySlotVal inp 19 = inpVal ∧
        m3csFactorySlotVal expected 19 = (if (mask1 &&& 524288) == 0 then inpVal else m3csFactorySlotVal expected 0) := by
    intro i hi; have hlen : (m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps inp).length = 48 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 29 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 30 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 31 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 32 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 33 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 34 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 35 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 36 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 37 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 38 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 39 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 40 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 41 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 42 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 43 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 44 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 45 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 46 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 47 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | _ + 48 => omega
  have hpcEq : 0 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps inp) = 993 := by jvm_rfl
  have hfEq : 207 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps inp) = 1200 := by jvm_rfl
  have hgo := m3cs_run_factory_blocks (tokCls := "androidx/compose/material3/tokens/ColorDarkTokens") (tokDesc := "Landroidx/compose/material3/tokens/ColorDarkTokens;") (tokExt := .colorDarkTokens) (fun _ => rfl) (fun _ => rfl) m3csHooks_colorDefault (m1Slot := 96) (m2Slot := 97) (n := 48) (by omega) (by omega) (m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_steps inp) 0 0 207 st0.locals rfl hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorSchemeKt_darkColorScheme_default_equiv_tail expected locs' f' (by omega) hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorSchemeKt_darkColorScheme_default_equiv (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask48 inp m3csDefaultDarkScheme48 mask1 mask2
    ∃ endSt,
      runJvmRes m3csHooks 1200 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog
        (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 mask1), (97, .i32 mask2), (98, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_darkColorScheme_default_fast inp mask1 mask2 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csHooks _ _ _ _ _ _ rfl rfl hrun, hhp, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private theorem m3cs_deleg_lightDefault_step (pc : Nat) (inp : M3csColorScheme48) (m1 m2 : UInt32)
    (locs : Nat → JvmVal M3csExt) (endSt : JvmState M3csExt M3csHeap)
    (hdef : runJvmResFast m3csHooks 1200 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog 0 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog
      (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 m1), (97, .i32 m2), (98, .null)])) =
      some (.heapRef 0, endSt)) :
    stepInstr m3csDelegHooks
      (.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-_VG5OTI$default"
        "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;")
      ⟨pc, [.null, .i32 m2, .i32 m1, .i64 inp.onTertiaryFixedVariant, .i64 inp.onTertiaryFixed, .i64 inp.tertiaryFixedDim, .i64 inp.tertiaryFixed, .i64 inp.onSecondaryFixedVariant, .i64 inp.onSecondaryFixed, .i64 inp.secondaryFixedDim, .i64 inp.secondaryFixed, .i64 inp.onPrimaryFixedVariant, .i64 inp.onPrimaryFixed, .i64 inp.primaryFixedDim, .i64 inp.primaryFixed, .i64 inp.surfaceDim, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], locs, {}, {}⟩ =
      .inl (some ⟨pc + 1, [.heapRef 0], locs, endSt.jvmHeap, {}⟩) := by
  have hst : stepInstr m3csDelegHooks
      (.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-_VG5OTI$default"
        "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;")
      ⟨pc, [.null, .i32 m2, .i32 m1, .i64 inp.onTertiaryFixedVariant, .i64 inp.onTertiaryFixed, .i64 inp.tertiaryFixedDim, .i64 inp.tertiaryFixed, .i64 inp.onSecondaryFixedVariant, .i64 inp.onSecondaryFixed, .i64 inp.secondaryFixedDim, .i64 inp.secondaryFixed, .i64 inp.onPrimaryFixedVariant, .i64 inp.onPrimaryFixed, .i64 inp.primaryFixedDim, .i64 inp.primaryFixed, .i64 inp.surfaceDim, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], locs, {}, {}⟩ =
      (match runJvmResFast m3csHooks 1200 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog 0 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog
          (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 m1), (97, .i32 m2), (98, .null)])) with
        | some (res, e) => Sum.inl (some ⟨pc + 1, [res], locs, e.jvmHeap, {}⟩)
        | none => Sum.inr none) := by
    unfold stepInstr stepInvokeStaticGeneric m3csDelegHooks
    rfl
  rw [hst, hdef]

private theorem m3cs_deleg_darkDefault_step (pc : Nat) (inp : M3csColorScheme48) (m1 m2 : UInt32)
    (locs : Nat → JvmVal M3csExt) (endSt : JvmState M3csExt M3csHeap)
    (hdef : runJvmResFast m3csHooks 1200 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog 0 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog
      (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 m1), (97, .i32 m2), (98, .null)])) =
      some (.heapRef 0, endSt)) :
    stepInstr m3csDelegHooks
      (.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-_VG5OTI$default"
        "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;")
      ⟨pc, [.null, .i32 m2, .i32 m1, .i64 inp.onTertiaryFixedVariant, .i64 inp.onTertiaryFixed, .i64 inp.tertiaryFixedDim, .i64 inp.tertiaryFixed, .i64 inp.onSecondaryFixedVariant, .i64 inp.onSecondaryFixed, .i64 inp.secondaryFixedDim, .i64 inp.secondaryFixed, .i64 inp.onPrimaryFixedVariant, .i64 inp.onPrimaryFixed, .i64 inp.primaryFixedDim, .i64 inp.primaryFixed, .i64 inp.surfaceDim, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], locs, {}, {}⟩ =
      .inl (some ⟨pc + 1, [.heapRef 0], locs, endSt.jvmHeap, {}⟩) := by
  have hst : stepInstr m3csDelegHooks
      (.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-_VG5OTI$default"
        "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;")
      ⟨pc, [.null, .i32 m2, .i32 m1, .i64 inp.onTertiaryFixedVariant, .i64 inp.onTertiaryFixed, .i64 inp.tertiaryFixedDim, .i64 inp.tertiaryFixed, .i64 inp.onSecondaryFixedVariant, .i64 inp.onSecondaryFixed, .i64 inp.secondaryFixedDim, .i64 inp.secondaryFixed, .i64 inp.onPrimaryFixedVariant, .i64 inp.onPrimaryFixed, .i64 inp.primaryFixedDim, .i64 inp.primaryFixed, .i64 inp.surfaceDim, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], locs, {}, {}⟩ =
      (match runJvmResFast m3csHooks 1200 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog 0 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog
          (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 m1), (97, .i32 m2), (98, .null)])) with
        | some (res, e) => Sum.inl (some ⟨pc + 1, [res], locs, e.jvmHeap, {}⟩)
        | none => Sum.inr none) := by
    unfold stepInstr stepInvokeStaticGeneric m3csDelegHooks
    rfl
  rw [hst, hdef]

private theorem m3cs_lightColorScheme_1_fast (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultLightScheme48 0 0
    ∃ endSt,
      runJvmResFast m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_1_prog 0 ColorSchemeKt_lightColorScheme_1_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36)) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  let inp' : M3csColorScheme48 := { inp with primaryFixed := 0, primaryFixedDim := 0, onPrimaryFixed := 0, onPrimaryFixedVariant := 0, secondaryFixed := 0, secondaryFixedDim := 0, onSecondaryFixed := 0, onSecondaryFixedVariant := 0, tertiaryFixed := 0, tertiaryFixedDim := 0, onTertiaryFixed := 0, onTertiaryFixedVariant := 0 }
  rcases m3cs_lightColorScheme_default_fast inp' 0 65520 with ⟨endStDef, hdef, hhp⟩
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 36)
  have hpre (k : Nat) :
      runJvmResFast m3csDelegHooks (k + 51) ColorSchemeKt_lightColorScheme_1_prog 0 ColorSchemeKt_lightColorScheme_1_prog st0 =
      runJvmResFast m3csDelegHooks k ColorSchemeKt_lightColorScheme_1_prog 51
        [.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-_VG5OTI$default" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;", .areturn]
        ⟨51, [.null, .i32 65520, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 inp.surfaceDim, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], st0.locals, {}, {}⟩ := by jvm_rfl
  refine ⟨⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩, ?_, hhp⟩
  rw [hpre 49]
  rw [m3cs_runJvmResFast_step m3csDelegHooks (st' := ⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩)
    rfl (by intro h; cases h) (m3cs_deleg_lightDefault_step 51 inp' 0 65520 st0.locals endStDef hdef) rfl]
  jvm_rfl

theorem m3_colorSchemeKt_lightColorScheme_1_equiv (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultLightScheme48 0 0
    ∃ endSt,
      runJvmRes m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_1_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36)) =
        some (.heapRef 0, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_lightColorScheme_1_fast inp with ⟨endSt, hfast, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csDelegHooks _ _ _ _ _ _ rfl rfl hfast, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private theorem m3cs_lightColorScheme_2_fast (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultLightScheme48 0
    ∃ endSt,
      runJvmResFast m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_2_prog 0 ColorSchemeKt_lightColorScheme_2_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29)) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  let inp' : M3csColorScheme48 := { inp with surfaceBright := 0, surfaceContainer := 0, surfaceContainerHigh := 0, surfaceContainerHighest := 0, surfaceContainerLow := 0, surfaceContainerLowest := 0, surfaceDim := 0, primaryFixed := 0, primaryFixedDim := 0, onPrimaryFixed := 0, onPrimaryFixedVariant := 0, secondaryFixed := 0, secondaryFixedDim := 0, onSecondaryFixed := 0, onSecondaryFixedVariant := 0, tertiaryFixed := 0, tertiaryFixedDim := 0, onTertiaryFixed := 0, onTertiaryFixedVariant := 0 }
  rcases m3cs_lightColorScheme_default_fast inp' 3758096384 65535 with ⟨endStDef, hdef, hhp⟩
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 29)
  have hpre (k : Nat) :
      runJvmResFast m3csDelegHooks (k + 51) ColorSchemeKt_lightColorScheme_2_prog 0 ColorSchemeKt_lightColorScheme_2_prog st0 =
      runJvmResFast m3csDelegHooks k ColorSchemeKt_lightColorScheme_2_prog 51
        [.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-_VG5OTI$default" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;", .areturn]
        ⟨51, [.null, .i32 65535, .i32 3758096384, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], st0.locals, {}, {}⟩ := by jvm_rfl
  refine ⟨⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩, ?_, hhp⟩
  rw [hpre 49]
  rw [m3cs_runJvmResFast_step m3csDelegHooks (st' := ⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩)
    rfl (by intro h; cases h) (m3cs_deleg_lightDefault_step 51 inp' 3758096384 65535 st0.locals endStDef hdef) rfl]
  jvm_rfl

theorem m3_colorSchemeKt_lightColorScheme_2_equiv (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultLightScheme48 0
    ∃ endSt,
      runJvmRes m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_2_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29)) =
        some (.heapRef 0, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_lightColorScheme_2_fast inp with ⟨endSt, hfast, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csDelegHooks _ _ _ _ _ _ rfl rfl hfast, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private theorem m3cs_darkColorScheme_1_fast (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultDarkScheme48 0 0
    ∃ endSt,
      runJvmResFast m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_1_prog 0 ColorSchemeKt_darkColorScheme_1_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36)) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  let inp' : M3csColorScheme48 := { inp with primaryFixed := 0, primaryFixedDim := 0, onPrimaryFixed := 0, onPrimaryFixedVariant := 0, secondaryFixed := 0, secondaryFixedDim := 0, onSecondaryFixed := 0, onSecondaryFixedVariant := 0, tertiaryFixed := 0, tertiaryFixedDim := 0, onTertiaryFixed := 0, onTertiaryFixedVariant := 0 }
  rcases m3cs_darkColorScheme_default_fast inp' 0 65520 with ⟨endStDef, hdef, hhp⟩
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 36)
  have hpre (k : Nat) :
      runJvmResFast m3csDelegHooks (k + 51) ColorSchemeKt_darkColorScheme_1_prog 0 ColorSchemeKt_darkColorScheme_1_prog st0 =
      runJvmResFast m3csDelegHooks k ColorSchemeKt_darkColorScheme_1_prog 51
        [.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-_VG5OTI$default" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;", .areturn]
        ⟨51, [.null, .i32 65520, .i32 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 inp.surfaceDim, .i64 inp.surfaceContainerLowest, .i64 inp.surfaceContainerLow, .i64 inp.surfaceContainerHighest, .i64 inp.surfaceContainerHigh, .i64 inp.surfaceContainer, .i64 inp.surfaceBright, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], st0.locals, {}, {}⟩ := by jvm_rfl
  refine ⟨⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩, ?_, hhp⟩
  rw [hpre 49]
  rw [m3cs_runJvmResFast_step m3csDelegHooks (st' := ⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩)
    rfl (by intro h; cases h) (m3cs_deleg_darkDefault_step 51 inp' 0 65520 st0.locals endStDef hdef) rfl]
  jvm_rfl

theorem m3_colorSchemeKt_darkColorScheme_1_equiv (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultDarkScheme48 0 0
    ∃ endSt,
      runJvmRes m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_1_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36)) =
        some (.heapRef 0, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_darkColorScheme_1_fast inp with ⟨endSt, hfast, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csDelegHooks _ _ _ _ _ _ rfl rfl hfast, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private theorem m3cs_darkColorScheme_2_fast (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultDarkScheme48 0
    ∃ endSt,
      runJvmResFast m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_2_prog 0 ColorSchemeKt_darkColorScheme_2_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29)) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  let inp' : M3csColorScheme48 := { inp with surfaceBright := 0, surfaceContainer := 0, surfaceContainerHigh := 0, surfaceContainerHighest := 0, surfaceContainerLow := 0, surfaceContainerLowest := 0, surfaceDim := 0, primaryFixed := 0, primaryFixedDim := 0, onPrimaryFixed := 0, onPrimaryFixedVariant := 0, secondaryFixed := 0, secondaryFixedDim := 0, onSecondaryFixed := 0, onSecondaryFixedVariant := 0, tertiaryFixed := 0, tertiaryFixedDim := 0, onTertiaryFixed := 0, onTertiaryFixedVariant := 0 }
  rcases m3cs_darkColorScheme_default_fast inp' 3758096384 65535 with ⟨endStDef, hdef, hhp⟩
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 29)
  have hpre (k : Nat) :
      runJvmResFast m3csDelegHooks (k + 51) ColorSchemeKt_darkColorScheme_2_prog 0 ColorSchemeKt_darkColorScheme_2_prog st0 =
      runJvmResFast m3csDelegHooks k ColorSchemeKt_darkColorScheme_2_prog 51
        [.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-_VG5OTI$default" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;", .areturn]
        ⟨51, [.null, .i32 65535, .i32 3758096384, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 0, .i64 inp.scrim, .i64 inp.outlineVariant, .i64 inp.outline, .i64 inp.onErrorContainer, .i64 inp.errorContainer, .i64 inp.onError, .i64 inp.error, .i64 inp.inverseOnSurface, .i64 inp.inverseSurface, .i64 inp.surfaceTint, .i64 inp.onSurfaceVariant, .i64 inp.surfaceVariant, .i64 inp.onSurface, .i64 inp.surface, .i64 inp.onBackground, .i64 inp.background, .i64 inp.onTertiaryContainer, .i64 inp.tertiaryContainer, .i64 inp.onTertiary, .i64 inp.tertiary, .i64 inp.onSecondaryContainer, .i64 inp.secondaryContainer, .i64 inp.onSecondary, .i64 inp.secondary, .i64 inp.inversePrimary, .i64 inp.onPrimaryContainer, .i64 inp.primaryContainer, .i64 inp.onPrimary, .i64 inp.primary], st0.locals, {}, {}⟩ := by jvm_rfl
  refine ⟨⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩, ?_, hhp⟩
  rw [hpre 49]
  rw [m3cs_runJvmResFast_step m3csDelegHooks (st' := ⟨52, [.heapRef 0], st0.locals, endStDef.jvmHeap, {}⟩)
    rfl (by intro h; cases h) (m3cs_deleg_darkDefault_step 51 inp' 3758096384 65535 st0.locals endStDef hdef) rfl]
  jvm_rfl

theorem m3_colorSchemeKt_darkColorScheme_2_equiv (inp : M3csColorScheme48) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultDarkScheme48 0
    ∃ endSt,
      runJvmRes m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_2_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29)) =
        some (.heapRef 0, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_darkColorScheme_2_fast inp with ⟨endSt, hfast, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csDelegHooks _ _ _ _ _ _ rfl rfl hfast, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private def m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_tailProg : List JvmInstr := ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog.drop 741

private def m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps (inp : M3csColorScheme48) : List M3csFactoryStep :=
  [
    .rgb 72 0 75 76 77 78 1 103 80 164 inp.primary,
    .rgb 72 2 75 76 77 78 2 255 255 255 inp.onPrimary,
    .rgb 72 4 75 76 77 78 4 234 221 255 inp.primaryContainer,
    .rgb 72 6 75 76 77 78 8 33 0 93 inp.onPrimaryContainer,
    .rgb 72 8 75 76 77 78 16 208 188 255 inp.inversePrimary,
    .rgb 72 10 75 76 77 78 32 98 91 113 inp.secondary,
    .rgb 72 12 75 76 77 78 64 255 255 255 inp.onSecondary,
    .rgb 72 14 75 76 77 78 128 232 222 248 inp.secondaryContainer,
    .rgb 72 16 75 76 77 78 256 29 25 43 inp.onSecondaryContainer,
    .rgb 72 18 75 76 77 78 512 125 82 96 inp.tertiary,
    .rgb 72 20 75 76 77 78 1024 255 255 255 inp.onTertiary,
    .rgb 72 22 75 76 77 78 2048 255 216 228 inp.tertiaryContainer,
    .rgb 72 24 75 76 77 78 4096 49 17 29 inp.onTertiaryContainer,
    .rgb 72 26 75 76 77 78 8192 254 247 255 inp.background,
    .rgb 72 28 75 76 77 78 16384 29 27 32 inp.onBackground,
    .rgb 72 30 75 76 77 78 32768 254 247 255 inp.surface,
    .rgb 72 32 75 76 77 78 65536 29 27 32 inp.onSurface,
    .rgb 72 34 75 76 77 78 131072 231 224 236 inp.surfaceVariant,
    .rgb 72 36 75 76 77 78 262144 73 69 79 inp.onSurfaceVariant,
    .surfaceTint 72 inp.surfaceTint,
    .rgb 72 40 75 76 77 78 1048576 50 47 53 inp.inverseSurface,
    .rgb 72 42 75 76 77 78 2097152 245 239 247 inp.inverseOnSurface,
    .rgb 72 44 75 76 77 78 4194304 179 38 30 inp.error,
    .rgb 72 46 75 76 77 78 8388608 255 255 255 inp.onError,
    .rgb 72 48 75 76 77 78 16777216 249 222 220 inp.errorContainer,
    .rgb 72 50 75 76 77 78 33554432 65 14 11 inp.onErrorContainer,
    .rgb 72 52 75 76 77 78 67108864 121 116 126 inp.outline,
    .rgb 72 54 75 76 77 78 134217728 202 196 208 inp.outlineVariant,
    .rgb 72 56 75 76 77 78 268435456 0 0 0 inp.scrim,
    .rgb 72 58 75 76 77 78 536870912 254 247 255 inp.surfaceBright,
    .rgb 72 60 75 76 77 78 1073741824 243 237 247 inp.surfaceContainer,
    .rgb 72 62 75 76 77 78 2147483648 236 230 240 inp.surfaceContainerHigh,
    .rgb 73 64 75 76 77 78 1 230 224 233 inp.surfaceContainerHighest,
    .rgb 73 66 75 76 77 78 2 247 242 250 inp.surfaceContainerLow,
    .rgb 73 68 75 76 77 78 4 255 255 255 inp.surfaceContainerLowest,
    .rgb 73 70 75 76 77 78 8 222 216 225 inp.surfaceDim
  ]

private theorem m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_tail (expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 41)
    (hinv : ∀ j, j < 36 → locs (2 * j) = .i64 (m3csFactorySlotVal expected j)) :
    runJvmResFast m3csTopHooks f' ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog 741 m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_tailProg
      ⟨741, [], locs, {}, {}⟩ =
    some (.heapRef 0, ⟨778, [.heapRef 0], locs, m3csSchemeHeap (m3csApplyFactoryMask36 expected m3csDefaultLightScheme48 0 0), {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 38 := ⟨f' - 38, by omega⟩
  have hl0 : locs 0 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 2 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 4 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 6 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 8 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 10 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 12 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 14 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 16 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 18 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 20 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 22 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 24 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 26 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 28 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 30 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 32 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 34 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 36 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 38 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 40 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 42 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 44 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 46 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 48 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 50 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 52 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 54 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 56 = .i64 expected.scrim := hinv 28 (by decide)
  have hl29 : locs 58 = .i64 expected.surfaceBright := hinv 29 (by decide)
  have hl30 : locs 60 = .i64 expected.surfaceContainer := hinv 30 (by decide)
  have hl31 : locs 62 = .i64 expected.surfaceContainerHigh := hinv 31 (by decide)
  have hl32 : locs 64 = .i64 expected.surfaceContainerHighest := hinv 32 (by decide)
  have hl33 : locs 66 = .i64 expected.surfaceContainerLow := hinv 33 (by decide)
  have hl34 : locs 68 = .i64 expected.surfaceContainerLowest := hinv 34 (by decide)
  have hl35 : locs 70 = .i64 expected.surfaceDim := hinv 35 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csTopHooks (m + 36) ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog 741 m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_tailProg
      ⟨741, [], locs, {}, {}⟩ =
      runJvmResFast m3csTopHooks m ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog 777 [.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-C-Xl9yA" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨777, [locs 70, locs 68, locs 66, locs 64, locs 62, locs 60, locs 58, locs 56, locs 54, locs 52, locs 50, locs 48, locs 46, locs 44, locs 42, locs 40, locs 38, locs 36, locs 34, locs 32, locs 30, locs 28, locs 26, locs 24, locs 22, locs 20, locs 18, locs 16, locs 14, locs 12, locs 10, locs 8, locs 6, locs 4, locs 2, locs 0], locs, {}, {}⟩ := by jvm_rfl
  rw [show k + 38 = (k + 2) + 36 by omega, hraw (k + 2), hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl35]
  rcases m3cs_lightColorScheme_1_fast expected with ⟨endStF, hF, hFHp⟩
  rw [m3cs_runJvmResFast_step m3csTopHooks (st' := ⟨778, [.heapRef 0], locs, endStF.jvmHeap, {}⟩) rfl (by intro h; cases h) (by
    have hst : stepInstr m3csTopHooks
        (.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-C-Xl9yA" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;")
        ⟨777, [.i64 expected.surfaceDim, .i64 expected.surfaceContainerLowest, .i64 expected.surfaceContainerLow, .i64 expected.surfaceContainerHighest, .i64 expected.surfaceContainerHigh, .i64 expected.surfaceContainer, .i64 expected.surfaceBright, .i64 expected.scrim, .i64 expected.outlineVariant, .i64 expected.outline, .i64 expected.onErrorContainer, .i64 expected.errorContainer, .i64 expected.onError, .i64 expected.error, .i64 expected.inverseOnSurface, .i64 expected.inverseSurface, .i64 expected.surfaceTint, .i64 expected.onSurfaceVariant, .i64 expected.surfaceVariant, .i64 expected.onSurface, .i64 expected.surface, .i64 expected.onBackground, .i64 expected.background, .i64 expected.onTertiaryContainer, .i64 expected.tertiaryContainer, .i64 expected.onTertiary, .i64 expected.tertiary, .i64 expected.onSecondaryContainer, .i64 expected.secondaryContainer, .i64 expected.onSecondary, .i64 expected.secondary, .i64 expected.inversePrimary, .i64 expected.onPrimaryContainer, .i64 expected.primaryContainer, .i64 expected.onPrimary, .i64 expected.primary], locs, {}, {}⟩ =
        (match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_1_prog 0 ColorSchemeKt_lightColorScheme_1_prog
            (m3csInitState ((m3csFactorySlots48 expected).take 36)) with
          | some (res, e) => Sum.inl (some ⟨778, [res], locs, e.jvmHeap, {}⟩)
          | none => Sum.inr none) := by
      unfold stepInstr stepInvokeStaticGeneric m3csTopHooks
      rfl
    rw [hst, hF]) rfl]
  rw [hFHp]
  jvm_rfl

private theorem m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_fast (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultLightScheme48 mask1 mask2
    ∃ endSt,
      runJvmResFast m3csTopHooks 900 ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog 0 ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36 ++ [(72, .i32 mask1), (73, .i32 mask2), (74, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  have hprog : ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog = m3csFactoryProg "androidx/compose/material3/tokens/ColorLightTokens" "Landroidx/compose/material3/tokens/ColorLightTokens;" 0 m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_tailProg (m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps inp) := by jvm_rfl
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 36 ++ [(72, .i32 mask1), (73, .i32 mask2), (74, .null)])
  have hm1 : st0.locals 72 = .i32 mask1 := rfl
  have hm2 : st0.locals 73 = .i32 mask2 := rfl
  have hinv : ∀ j, j < 36 → st0.locals (2 * j) = .i64 (if j < 0 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl | _ + 36 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps inp).length),
      match (m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps inp)[i] with
      | .rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
        ts = 2 * (0 + i) ∧ (ms = 72 ∨ ms = 73) ∧
        m3csScratchOk 36 72 73 s1 s2 s3 s4 = true ∧
        m3csFactorySlotVal inp (0 + i) = inpVal ∧
        m3csFactorySlotVal expected (0 + i) = (if ((if ms = 72 then mask1 else mask2) &&& bit) == 0 then inpVal else m3csPackRgb r g b)
      | .surfaceTint ms inpVal =>
        0 + i = 19 ∧ ms = 72 ∧ m3csFactorySlotVal inp 19 = inpVal ∧
        m3csFactorySlotVal expected 19 = (if (mask1 &&& 524288) == 0 then inpVal else m3csFactorySlotVal expected 0) := by
    intro i hi; have hlen : (m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps inp).length = 36 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 29 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 30 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 31 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 32 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 33 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 34 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 35 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | _ + 36 => omega
  have hpcEq : 0 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps inp) = 741 := by jvm_rfl
  have hfEq : 159 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps inp) = 900 := by jvm_rfl
  have hgo := m3cs_run_factory_blocks (tokCls := "androidx/compose/material3/tokens/ColorLightTokens") (tokDesc := "Landroidx/compose/material3/tokens/ColorLightTokens;") (tokExt := .colorLightTokens) (fun _ => rfl) (fun _ => rfl) m3csTopHooks_colorDefault (m1Slot := 72) (m2Slot := 73) (n := 36) (by omega) (by omega) (m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_steps inp) 0 0 159 st0.locals rfl hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_tail expected locs' f' (by omega) hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultLightScheme48 mask1 mask2
    ∃ endSt,
      runJvmRes m3csTopHooks 900 ColorSchemeKt_lightColorScheme_C_Xl9yA_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36 ++ [(72, .i32 mask1), (73, .i32 mask2), (74, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_m3_colorSchemeKt_lightColorScheme_C_Xl9yA_default_equiv_fast inp mask1 mask2 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csTopHooks _ _ _ _ _ _ rfl rfl hrun, hhp, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private def m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_tailProg : List JvmInstr := ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog.drop 741

private def m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps (inp : M3csColorScheme48) : List M3csFactoryStep :=
  [
    .rgb 72 0 75 76 77 78 1 208 188 255 inp.primary,
    .rgb 72 2 75 76 77 78 2 56 30 114 inp.onPrimary,
    .rgb 72 4 75 76 77 78 4 79 55 139 inp.primaryContainer,
    .rgb 72 6 75 76 77 78 8 234 221 255 inp.onPrimaryContainer,
    .rgb 72 8 75 76 77 78 16 103 80 164 inp.inversePrimary,
    .rgb 72 10 75 76 77 78 32 204 194 220 inp.secondary,
    .rgb 72 12 75 76 77 78 64 51 45 65 inp.onSecondary,
    .rgb 72 14 75 76 77 78 128 74 68 88 inp.secondaryContainer,
    .rgb 72 16 75 76 77 78 256 232 222 248 inp.onSecondaryContainer,
    .rgb 72 18 75 76 77 78 512 239 184 200 inp.tertiary,
    .rgb 72 20 75 76 77 78 1024 73 37 50 inp.onTertiary,
    .rgb 72 22 75 76 77 78 2048 99 59 72 inp.tertiaryContainer,
    .rgb 72 24 75 76 77 78 4096 255 216 228 inp.onTertiaryContainer,
    .rgb 72 26 75 76 77 78 8192 20 18 24 inp.background,
    .rgb 72 28 75 76 77 78 16384 230 224 233 inp.onBackground,
    .rgb 72 30 75 76 77 78 32768 20 18 24 inp.surface,
    .rgb 72 32 75 76 77 78 65536 230 224 233 inp.onSurface,
    .rgb 72 34 75 76 77 78 131072 73 69 79 inp.surfaceVariant,
    .rgb 72 36 75 76 77 78 262144 202 196 208 inp.onSurfaceVariant,
    .surfaceTint 72 inp.surfaceTint,
    .rgb 72 40 75 76 77 78 1048576 230 224 233 inp.inverseSurface,
    .rgb 72 42 75 76 77 78 2097152 50 47 53 inp.inverseOnSurface,
    .rgb 72 44 75 76 77 78 4194304 242 184 181 inp.error,
    .rgb 72 46 75 76 77 78 8388608 96 20 16 inp.onError,
    .rgb 72 48 75 76 77 78 16777216 140 29 24 inp.errorContainer,
    .rgb 72 50 75 76 77 78 33554432 249 222 220 inp.onErrorContainer,
    .rgb 72 52 75 76 77 78 67108864 147 143 153 inp.outline,
    .rgb 72 54 75 76 77 78 134217728 73 69 79 inp.outlineVariant,
    .rgb 72 56 75 76 77 78 268435456 0 0 0 inp.scrim,
    .rgb 72 58 75 76 77 78 536870912 59 56 62 inp.surfaceBright,
    .rgb 72 60 75 76 77 78 1073741824 33 31 38 inp.surfaceContainer,
    .rgb 72 62 75 76 77 78 2147483648 43 41 48 inp.surfaceContainerHigh,
    .rgb 73 64 75 76 77 78 1 54 52 59 inp.surfaceContainerHighest,
    .rgb 73 66 75 76 77 78 2 29 27 32 inp.surfaceContainerLow,
    .rgb 73 68 75 76 77 78 4 15 13 19 inp.surfaceContainerLowest,
    .rgb 73 70 75 76 77 78 8 20 18 24 inp.surfaceDim
  ]

private theorem m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_tail (expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 41)
    (hinv : ∀ j, j < 36 → locs (2 * j) = .i64 (m3csFactorySlotVal expected j)) :
    runJvmResFast m3csTopHooks f' ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog 741 m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_tailProg
      ⟨741, [], locs, {}, {}⟩ =
    some (.heapRef 0, ⟨778, [.heapRef 0], locs, m3csSchemeHeap (m3csApplyFactoryMask36 expected m3csDefaultDarkScheme48 0 0), {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 38 := ⟨f' - 38, by omega⟩
  have hl0 : locs 0 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 2 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 4 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 6 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 8 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 10 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 12 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 14 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 16 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 18 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 20 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 22 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 24 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 26 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 28 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 30 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 32 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 34 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 36 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 38 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 40 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 42 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 44 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 46 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 48 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 50 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 52 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 54 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 56 = .i64 expected.scrim := hinv 28 (by decide)
  have hl29 : locs 58 = .i64 expected.surfaceBright := hinv 29 (by decide)
  have hl30 : locs 60 = .i64 expected.surfaceContainer := hinv 30 (by decide)
  have hl31 : locs 62 = .i64 expected.surfaceContainerHigh := hinv 31 (by decide)
  have hl32 : locs 64 = .i64 expected.surfaceContainerHighest := hinv 32 (by decide)
  have hl33 : locs 66 = .i64 expected.surfaceContainerLow := hinv 33 (by decide)
  have hl34 : locs 68 = .i64 expected.surfaceContainerLowest := hinv 34 (by decide)
  have hl35 : locs 70 = .i64 expected.surfaceDim := hinv 35 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csTopHooks (m + 36) ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog 741 m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_tailProg
      ⟨741, [], locs, {}, {}⟩ =
      runJvmResFast m3csTopHooks m ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog 777 [.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-C-Xl9yA" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨777, [locs 70, locs 68, locs 66, locs 64, locs 62, locs 60, locs 58, locs 56, locs 54, locs 52, locs 50, locs 48, locs 46, locs 44, locs 42, locs 40, locs 38, locs 36, locs 34, locs 32, locs 30, locs 28, locs 26, locs 24, locs 22, locs 20, locs 18, locs 16, locs 14, locs 12, locs 10, locs 8, locs 6, locs 4, locs 2, locs 0], locs, {}, {}⟩ := by jvm_rfl
  rw [show k + 38 = (k + 2) + 36 by omega, hraw (k + 2), hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28, hl29, hl30, hl31, hl32, hl33, hl34, hl35]
  rcases m3cs_darkColorScheme_1_fast expected with ⟨endStF, hF, hFHp⟩
  rw [m3cs_runJvmResFast_step m3csTopHooks (st' := ⟨778, [.heapRef 0], locs, endStF.jvmHeap, {}⟩) rfl (by intro h; cases h) (by
    have hst : stepInstr m3csTopHooks
        (.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-C-Xl9yA" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;")
        ⟨777, [.i64 expected.surfaceDim, .i64 expected.surfaceContainerLowest, .i64 expected.surfaceContainerLow, .i64 expected.surfaceContainerHighest, .i64 expected.surfaceContainerHigh, .i64 expected.surfaceContainer, .i64 expected.surfaceBright, .i64 expected.scrim, .i64 expected.outlineVariant, .i64 expected.outline, .i64 expected.onErrorContainer, .i64 expected.errorContainer, .i64 expected.onError, .i64 expected.error, .i64 expected.inverseOnSurface, .i64 expected.inverseSurface, .i64 expected.surfaceTint, .i64 expected.onSurfaceVariant, .i64 expected.surfaceVariant, .i64 expected.onSurface, .i64 expected.surface, .i64 expected.onBackground, .i64 expected.background, .i64 expected.onTertiaryContainer, .i64 expected.tertiaryContainer, .i64 expected.onTertiary, .i64 expected.tertiary, .i64 expected.onSecondaryContainer, .i64 expected.secondaryContainer, .i64 expected.onSecondary, .i64 expected.secondary, .i64 expected.inversePrimary, .i64 expected.onPrimaryContainer, .i64 expected.primaryContainer, .i64 expected.onPrimary, .i64 expected.primary], locs, {}, {}⟩ =
        (match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_1_prog 0 ColorSchemeKt_darkColorScheme_1_prog
            (m3csInitState ((m3csFactorySlots48 expected).take 36)) with
          | some (res, e) => Sum.inl (some ⟨778, [res], locs, e.jvmHeap, {}⟩)
          | none => Sum.inr none) := by
      unfold stepInstr stepInvokeStaticGeneric m3csTopHooks
      rfl
    rw [hst, hF]) rfl]
  rw [hFHp]
  jvm_rfl

private theorem m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_fast (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultDarkScheme48 mask1 mask2
    ∃ endSt,
      runJvmResFast m3csTopHooks 900 ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog 0 ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36 ++ [(72, .i32 mask1), (73, .i32 mask2), (74, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  have hprog : ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog = m3csFactoryProg "androidx/compose/material3/tokens/ColorDarkTokens" "Landroidx/compose/material3/tokens/ColorDarkTokens;" 0 m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_tailProg (m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps inp) := by jvm_rfl
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 36 ++ [(72, .i32 mask1), (73, .i32 mask2), (74, .null)])
  have hm1 : st0.locals 72 = .i32 mask1 := rfl
  have hm2 : st0.locals 73 = .i32 mask2 := rfl
  have hinv : ∀ j, j < 36 → st0.locals (2 * j) = .i64 (if j < 0 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | 29 => rfl | 30 => rfl | 31 => rfl | 32 => rfl | 33 => rfl | 34 => rfl | 35 => rfl | _ + 36 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps inp).length),
      match (m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps inp)[i] with
      | .rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
        ts = 2 * (0 + i) ∧ (ms = 72 ∨ ms = 73) ∧
        m3csScratchOk 36 72 73 s1 s2 s3 s4 = true ∧
        m3csFactorySlotVal inp (0 + i) = inpVal ∧
        m3csFactorySlotVal expected (0 + i) = (if ((if ms = 72 then mask1 else mask2) &&& bit) == 0 then inpVal else m3csPackRgb r g b)
      | .surfaceTint ms inpVal =>
        0 + i = 19 ∧ ms = 72 ∧ m3csFactorySlotVal inp 19 = inpVal ∧
        m3csFactorySlotVal expected 19 = (if (mask1 &&& 524288) == 0 then inpVal else m3csFactorySlotVal expected 0) := by
    intro i hi; have hlen : (m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps inp).length = 36 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 29 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 30 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 31 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 32 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 33 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 34 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | 35 => exact ⟨rfl, Or.inr rfl, rfl, rfl, rfl⟩ | _ + 36 => omega
  have hpcEq : 0 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps inp) = 741 := by jvm_rfl
  have hfEq : 159 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps inp) = 900 := by jvm_rfl
  have hgo := m3cs_run_factory_blocks (tokCls := "androidx/compose/material3/tokens/ColorDarkTokens") (tokDesc := "Landroidx/compose/material3/tokens/ColorDarkTokens;") (tokExt := .colorDarkTokens) (fun _ => rfl) (fun _ => rfl) m3csTopHooks_colorDefault (m1Slot := 72) (m2Slot := 73) (n := 36) (by omega) (by omega) (m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_steps inp) 0 0 159 st0.locals rfl hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_tail expected locs' f' (by omega) hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv (inp : M3csColorScheme48) (mask1 : UInt32) (mask2 : UInt32) :
    let expected := m3csApplyFactoryMask36 inp m3csDefaultDarkScheme48 mask1 mask2
    ∃ endSt,
      runJvmRes m3csTopHooks 900 ColorSchemeKt_darkColorScheme_C_Xl9yA_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 36 ++ [(72, .i32 mask1), (73, .i32 mask2), (74, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_m3_colorSchemeKt_darkColorScheme_C_Xl9yA_default_equiv_fast inp mask1 mask2 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csTopHooks _ _ _ _ _ _ rfl rfl hrun, hhp, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private def m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_tailProg : List JvmInstr := ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog.drop 594

private def m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps (inp : M3csColorScheme48) : List M3csFactoryStep :=
  [
    .rgb 58 0 60 61 62 63 1 103 80 164 inp.primary,
    .rgb 58 2 60 61 62 63 2 255 255 255 inp.onPrimary,
    .rgb 58 4 60 61 62 63 4 234 221 255 inp.primaryContainer,
    .rgb 58 6 60 61 62 63 8 33 0 93 inp.onPrimaryContainer,
    .rgb 58 8 60 61 62 63 16 208 188 255 inp.inversePrimary,
    .rgb 58 10 60 61 62 63 32 98 91 113 inp.secondary,
    .rgb 58 12 60 61 62 63 64 255 255 255 inp.onSecondary,
    .rgb 58 14 60 61 62 63 128 232 222 248 inp.secondaryContainer,
    .rgb 58 16 60 61 62 63 256 29 25 43 inp.onSecondaryContainer,
    .rgb 58 18 60 61 62 63 512 125 82 96 inp.tertiary,
    .rgb 58 20 60 61 62 63 1024 255 255 255 inp.onTertiary,
    .rgb 58 22 60 61 62 63 2048 255 216 228 inp.tertiaryContainer,
    .rgb 58 24 60 61 62 63 4096 49 17 29 inp.onTertiaryContainer,
    .rgb 58 26 60 61 62 63 8192 254 247 255 inp.background,
    .rgb 58 28 60 61 62 63 16384 29 27 32 inp.onBackground,
    .rgb 58 30 60 61 62 63 32768 254 247 255 inp.surface,
    .rgb 58 32 60 61 62 63 65536 29 27 32 inp.onSurface,
    .rgb 58 34 60 61 62 63 131072 231 224 236 inp.surfaceVariant,
    .rgb 58 36 60 61 62 63 262144 73 69 79 inp.onSurfaceVariant,
    .surfaceTint 58 inp.surfaceTint,
    .rgb 58 40 60 61 62 63 1048576 50 47 53 inp.inverseSurface,
    .rgb 58 42 60 61 62 63 2097152 245 239 247 inp.inverseOnSurface,
    .rgb 58 44 60 61 62 63 4194304 179 38 30 inp.error,
    .rgb 58 46 60 61 62 63 8388608 255 255 255 inp.onError,
    .rgb 58 48 60 61 62 63 16777216 249 222 220 inp.errorContainer,
    .rgb 58 50 60 61 62 63 33554432 65 14 11 inp.onErrorContainer,
    .rgb 58 52 60 61 62 63 67108864 121 116 126 inp.outline,
    .rgb 58 54 60 61 62 63 134217728 202 196 208 inp.outlineVariant,
    .rgb 58 56 60 61 62 63 268435456 0 0 0 inp.scrim
  ]

private theorem m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_tail (expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 34)
    (hinv : ∀ j, j < 29 → locs (2 * j) = .i64 (m3csFactorySlotVal expected j)) :
    runJvmResFast m3csTopHooks f' ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog 594 m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_tailProg
      ⟨594, [], locs, {}, {}⟩ =
    some (.heapRef 0, ⟨624, [.heapRef 0], locs, m3csSchemeHeap (m3csApplyFactoryMask29 expected m3csDefaultLightScheme48 0), {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 31 := ⟨f' - 31, by omega⟩
  have hl0 : locs 0 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 2 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 4 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 6 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 8 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 10 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 12 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 14 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 16 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 18 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 20 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 22 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 24 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 26 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 28 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 30 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 32 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 34 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 36 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 38 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 40 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 42 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 44 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 46 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 48 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 50 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 52 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 54 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 56 = .i64 expected.scrim := hinv 28 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csTopHooks (m + 29) ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog 594 m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_tailProg
      ⟨594, [], locs, {}, {}⟩ =
      runJvmResFast m3csTopHooks m ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog 623 [.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-G1PFc-w" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨623, [locs 56, locs 54, locs 52, locs 50, locs 48, locs 46, locs 44, locs 42, locs 40, locs 38, locs 36, locs 34, locs 32, locs 30, locs 28, locs 26, locs 24, locs 22, locs 20, locs 18, locs 16, locs 14, locs 12, locs 10, locs 8, locs 6, locs 4, locs 2, locs 0], locs, {}, {}⟩ := by jvm_rfl
  rw [show k + 31 = (k + 2) + 29 by omega, hraw (k + 2), hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28]
  rcases m3cs_lightColorScheme_2_fast expected with ⟨endStF, hF, hFHp⟩
  rw [m3cs_runJvmResFast_step m3csTopHooks (st' := ⟨624, [.heapRef 0], locs, endStF.jvmHeap, {}⟩) rfl (by intro h; cases h) (by
    have hst : stepInstr m3csTopHooks
        (.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-G1PFc-w" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;")
        ⟨623, [.i64 expected.scrim, .i64 expected.outlineVariant, .i64 expected.outline, .i64 expected.onErrorContainer, .i64 expected.errorContainer, .i64 expected.onError, .i64 expected.error, .i64 expected.inverseOnSurface, .i64 expected.inverseSurface, .i64 expected.surfaceTint, .i64 expected.onSurfaceVariant, .i64 expected.surfaceVariant, .i64 expected.onSurface, .i64 expected.surface, .i64 expected.onBackground, .i64 expected.background, .i64 expected.onTertiaryContainer, .i64 expected.tertiaryContainer, .i64 expected.onTertiary, .i64 expected.tertiary, .i64 expected.onSecondaryContainer, .i64 expected.secondaryContainer, .i64 expected.onSecondary, .i64 expected.secondary, .i64 expected.inversePrimary, .i64 expected.onPrimaryContainer, .i64 expected.primaryContainer, .i64 expected.onPrimary, .i64 expected.primary], locs, {}, {}⟩ =
        (match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_lightColorScheme_2_prog 0 ColorSchemeKt_lightColorScheme_2_prog
            (m3csInitState ((m3csFactorySlots48 expected).take 29)) with
          | some (res, e) => Sum.inl (some ⟨624, [res], locs, e.jvmHeap, {}⟩)
          | none => Sum.inr none) := by
      unfold stepInstr stepInvokeStaticGeneric m3csTopHooks
      rfl
    rw [hst, hF]) rfl]
  rw [hFHp]
  jvm_rfl

private theorem m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_fast (inp : M3csColorScheme48) (mask1 : UInt32) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultLightScheme48 mask1
    ∃ endSt,
      runJvmResFast m3csTopHooks 750 ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog 0 ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29 ++ [(58, .i32 mask1), (59, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  have hprog : ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog = m3csFactoryProg "androidx/compose/material3/tokens/ColorLightTokens" "Landroidx/compose/material3/tokens/ColorLightTokens;" 0 m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_tailProg (m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps inp) := by jvm_rfl
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 29 ++ [(58, .i32 mask1), (59, .null)])
  have hm1 : st0.locals 58 = .i32 mask1 := rfl
  have hm2 : st0.locals 58 = .i32 mask1 := rfl
  have hinv : ∀ j, j < 29 → st0.locals (2 * j) = .i64 (if j < 0 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | _ + 29 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps inp).length),
      match (m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps inp)[i] with
      | .rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
        ts = 2 * (0 + i) ∧ (ms = 58 ∨ ms = 58) ∧
        m3csScratchOk 29 58 58 s1 s2 s3 s4 = true ∧
        m3csFactorySlotVal inp (0 + i) = inpVal ∧
        m3csFactorySlotVal expected (0 + i) = (if ((if ms = 58 then mask1 else mask1) &&& bit) == 0 then inpVal else m3csPackRgb r g b)
      | .surfaceTint ms inpVal =>
        0 + i = 19 ∧ ms = 58 ∧ m3csFactorySlotVal inp 19 = inpVal ∧
        m3csFactorySlotVal expected 19 = (if (mask1 &&& 524288) == 0 then inpVal else m3csFactorySlotVal expected 0) := by
    intro i hi; have hlen : (m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps inp).length = 29 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | _ + 29 => omega
  have hpcEq : 0 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps inp) = 594 := by jvm_rfl
  have hfEq : 156 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps inp) = 750 := by jvm_rfl
  have hgo := m3cs_run_factory_blocks (tokCls := "androidx/compose/material3/tokens/ColorLightTokens") (tokDesc := "Landroidx/compose/material3/tokens/ColorLightTokens;") (tokExt := .colorLightTokens) (fun _ => rfl) (fun _ => rfl) m3csTopHooks_colorDefault (m1Slot := 58) (m2Slot := 58) (n := 29) (by omega) (by omega) (m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_steps inp) 0 0 156 st0.locals rfl hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_tail expected locs' f' (by omega) hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv (inp : M3csColorScheme48) (mask1 : UInt32) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultLightScheme48 mask1
    ∃ endSt,
      runJvmRes m3csTopHooks 750 ColorSchemeKt_lightColorScheme_G1PFc_w_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29 ++ [(58, .i32 mask1), (59, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_m3_colorSchemeKt_lightColorScheme_G1PFc_w_default_equiv_fast inp mask1 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csTopHooks _ _ _ _ _ _ rfl rfl hrun, hhp, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

private def m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_tailProg : List JvmInstr := ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog.drop 594

private def m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps (inp : M3csColorScheme48) : List M3csFactoryStep :=
  [
    .rgb 58 0 60 61 62 63 1 208 188 255 inp.primary,
    .rgb 58 2 60 61 62 63 2 56 30 114 inp.onPrimary,
    .rgb 58 4 60 61 62 63 4 79 55 139 inp.primaryContainer,
    .rgb 58 6 60 61 62 63 8 234 221 255 inp.onPrimaryContainer,
    .rgb 58 8 60 61 62 63 16 103 80 164 inp.inversePrimary,
    .rgb 58 10 60 61 62 63 32 204 194 220 inp.secondary,
    .rgb 58 12 60 61 62 63 64 51 45 65 inp.onSecondary,
    .rgb 58 14 60 61 62 63 128 74 68 88 inp.secondaryContainer,
    .rgb 58 16 60 61 62 63 256 232 222 248 inp.onSecondaryContainer,
    .rgb 58 18 60 61 62 63 512 239 184 200 inp.tertiary,
    .rgb 58 20 60 61 62 63 1024 73 37 50 inp.onTertiary,
    .rgb 58 22 60 61 62 63 2048 99 59 72 inp.tertiaryContainer,
    .rgb 58 24 60 61 62 63 4096 255 216 228 inp.onTertiaryContainer,
    .rgb 58 26 60 61 62 63 8192 20 18 24 inp.background,
    .rgb 58 28 60 61 62 63 16384 230 224 233 inp.onBackground,
    .rgb 58 30 60 61 62 63 32768 20 18 24 inp.surface,
    .rgb 58 32 60 61 62 63 65536 230 224 233 inp.onSurface,
    .rgb 58 34 60 61 62 63 131072 73 69 79 inp.surfaceVariant,
    .rgb 58 36 60 61 62 63 262144 202 196 208 inp.onSurfaceVariant,
    .surfaceTint 58 inp.surfaceTint,
    .rgb 58 40 60 61 62 63 1048576 230 224 233 inp.inverseSurface,
    .rgb 58 42 60 61 62 63 2097152 50 47 53 inp.inverseOnSurface,
    .rgb 58 44 60 61 62 63 4194304 242 184 181 inp.error,
    .rgb 58 46 60 61 62 63 8388608 96 20 16 inp.onError,
    .rgb 58 48 60 61 62 63 16777216 140 29 24 inp.errorContainer,
    .rgb 58 50 60 61 62 63 33554432 249 222 220 inp.onErrorContainer,
    .rgb 58 52 60 61 62 63 67108864 147 143 153 inp.outline,
    .rgb 58 54 60 61 62 63 134217728 73 69 79 inp.outlineVariant,
    .rgb 58 56 60 61 62 63 268435456 0 0 0 inp.scrim
  ]

private theorem m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_tail (expected : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (f' : Nat)
    (hf : f' ≥ 34)
    (hinv : ∀ j, j < 29 → locs (2 * j) = .i64 (m3csFactorySlotVal expected j)) :
    runJvmResFast m3csTopHooks f' ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog 594 m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_tailProg
      ⟨594, [], locs, {}, {}⟩ =
    some (.heapRef 0, ⟨624, [.heapRef 0], locs, m3csSchemeHeap (m3csApplyFactoryMask29 expected m3csDefaultDarkScheme48 0), {}⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, f' = k + 31 := ⟨f' - 31, by omega⟩
  have hl0 : locs 0 = .i64 expected.primary := hinv 0 (by decide)
  have hl1 : locs 2 = .i64 expected.onPrimary := hinv 1 (by decide)
  have hl2 : locs 4 = .i64 expected.primaryContainer := hinv 2 (by decide)
  have hl3 : locs 6 = .i64 expected.onPrimaryContainer := hinv 3 (by decide)
  have hl4 : locs 8 = .i64 expected.inversePrimary := hinv 4 (by decide)
  have hl5 : locs 10 = .i64 expected.secondary := hinv 5 (by decide)
  have hl6 : locs 12 = .i64 expected.onSecondary := hinv 6 (by decide)
  have hl7 : locs 14 = .i64 expected.secondaryContainer := hinv 7 (by decide)
  have hl8 : locs 16 = .i64 expected.onSecondaryContainer := hinv 8 (by decide)
  have hl9 : locs 18 = .i64 expected.tertiary := hinv 9 (by decide)
  have hl10 : locs 20 = .i64 expected.onTertiary := hinv 10 (by decide)
  have hl11 : locs 22 = .i64 expected.tertiaryContainer := hinv 11 (by decide)
  have hl12 : locs 24 = .i64 expected.onTertiaryContainer := hinv 12 (by decide)
  have hl13 : locs 26 = .i64 expected.background := hinv 13 (by decide)
  have hl14 : locs 28 = .i64 expected.onBackground := hinv 14 (by decide)
  have hl15 : locs 30 = .i64 expected.surface := hinv 15 (by decide)
  have hl16 : locs 32 = .i64 expected.onSurface := hinv 16 (by decide)
  have hl17 : locs 34 = .i64 expected.surfaceVariant := hinv 17 (by decide)
  have hl18 : locs 36 = .i64 expected.onSurfaceVariant := hinv 18 (by decide)
  have hl19 : locs 38 = .i64 expected.surfaceTint := hinv 19 (by decide)
  have hl20 : locs 40 = .i64 expected.inverseSurface := hinv 20 (by decide)
  have hl21 : locs 42 = .i64 expected.inverseOnSurface := hinv 21 (by decide)
  have hl22 : locs 44 = .i64 expected.error := hinv 22 (by decide)
  have hl23 : locs 46 = .i64 expected.onError := hinv 23 (by decide)
  have hl24 : locs 48 = .i64 expected.errorContainer := hinv 24 (by decide)
  have hl25 : locs 50 = .i64 expected.onErrorContainer := hinv 25 (by decide)
  have hl26 : locs 52 = .i64 expected.outline := hinv 26 (by decide)
  have hl27 : locs 54 = .i64 expected.outlineVariant := hinv 27 (by decide)
  have hl28 : locs 56 = .i64 expected.scrim := hinv 28 (by decide)
  have hraw (m : Nat) : runJvmResFast m3csTopHooks (m + 29) ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog 594 m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_tailProg
      ⟨594, [], locs, {}, {}⟩ =
      runJvmResFast m3csTopHooks m ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog 623 [.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-G1PFc-w" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;", .areturn]
      ⟨623, [locs 56, locs 54, locs 52, locs 50, locs 48, locs 46, locs 44, locs 42, locs 40, locs 38, locs 36, locs 34, locs 32, locs 30, locs 28, locs 26, locs 24, locs 22, locs 20, locs 18, locs 16, locs 14, locs 12, locs 10, locs 8, locs 6, locs 4, locs 2, locs 0], locs, {}, {}⟩ := by jvm_rfl
  rw [show k + 31 = (k + 2) + 29 by omega, hraw (k + 2), hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10, hl11, hl12, hl13, hl14, hl15, hl16, hl17, hl18, hl19, hl20, hl21, hl22, hl23, hl24, hl25, hl26, hl27, hl28]
  rcases m3cs_darkColorScheme_2_fast expected with ⟨endStF, hF, hFHp⟩
  rw [m3cs_runJvmResFast_step m3csTopHooks (st' := ⟨624, [.heapRef 0], locs, endStF.jvmHeap, {}⟩) rfl (by intro h; cases h) (by
    have hst : stepInstr m3csTopHooks
        (.invokestatic "androidx/compose/material3/ColorSchemeKt" "darkColorScheme-G1PFc-w" "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJ)Landroidx/compose/material3/ColorScheme;")
        ⟨623, [.i64 expected.scrim, .i64 expected.outlineVariant, .i64 expected.outline, .i64 expected.onErrorContainer, .i64 expected.errorContainer, .i64 expected.onError, .i64 expected.error, .i64 expected.inverseOnSurface, .i64 expected.inverseSurface, .i64 expected.surfaceTint, .i64 expected.onSurfaceVariant, .i64 expected.surfaceVariant, .i64 expected.onSurface, .i64 expected.surface, .i64 expected.onBackground, .i64 expected.background, .i64 expected.onTertiaryContainer, .i64 expected.tertiaryContainer, .i64 expected.onTertiary, .i64 expected.tertiary, .i64 expected.onSecondaryContainer, .i64 expected.secondaryContainer, .i64 expected.onSecondary, .i64 expected.secondary, .i64 expected.inversePrimary, .i64 expected.onPrimaryContainer, .i64 expected.primaryContainer, .i64 expected.onPrimary, .i64 expected.primary], locs, {}, {}⟩ =
        (match runJvmResFast m3csDelegHooks 100 ColorSchemeKt_darkColorScheme_2_prog 0 ColorSchemeKt_darkColorScheme_2_prog
            (m3csInitState ((m3csFactorySlots48 expected).take 29)) with
          | some (res, e) => Sum.inl (some ⟨624, [res], locs, e.jvmHeap, {}⟩)
          | none => Sum.inr none) := by
      unfold stepInstr stepInvokeStaticGeneric m3csTopHooks
      rfl
    rw [hst, hF]) rfl]
  rw [hFHp]
  jvm_rfl

private theorem m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_fast (inp : M3csColorScheme48) (mask1 : UInt32) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultDarkScheme48 mask1
    ∃ endSt,
      runJvmResFast m3csTopHooks 750 ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog 0 ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29 ++ [(58, .i32 mask1), (59, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected := by
  intro expected
  have hprog : ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog = m3csFactoryProg "androidx/compose/material3/tokens/ColorDarkTokens" "Landroidx/compose/material3/tokens/ColorDarkTokens;" 0 m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_tailProg (m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps inp) := by jvm_rfl
  let st0 := m3csInitState ((m3csFactorySlots48 inp).take 29 ++ [(58, .i32 mask1), (59, .null)])
  have hm1 : st0.locals 58 = .i32 mask1 := rfl
  have hm2 : st0.locals 58 = .i32 mask1 := rfl
  have hinv : ∀ j, j < 29 → st0.locals (2 * j) = .i64 (if j < 0 then m3csFactorySlotVal expected j else m3csFactorySlotVal inp j) := by
    intro j hj; match j with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl | 15 => rfl | 16 => rfl | 17 => rfl | 18 => rfl | 19 => rfl | 20 => rfl | 21 => rfl | 22 => rfl | 23 => rfl | 24 => rfl | 25 => rfl | 26 => rfl | 27 => rfl | 28 => rfl | _ + 29 => omega
  have hsteps : ∀ i (hi : i < (m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps inp).length),
      match (m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps inp)[i] with
      | .rgb ms ts s1 s2 s3 s4 bit r g b inpVal =>
        ts = 2 * (0 + i) ∧ (ms = 58 ∨ ms = 58) ∧
        m3csScratchOk 29 58 58 s1 s2 s3 s4 = true ∧
        m3csFactorySlotVal inp (0 + i) = inpVal ∧
        m3csFactorySlotVal expected (0 + i) = (if ((if ms = 58 then mask1 else mask1) &&& bit) == 0 then inpVal else m3csPackRgb r g b)
      | .surfaceTint ms inpVal =>
        0 + i = 19 ∧ ms = 58 ∧ m3csFactorySlotVal inp 19 = inpVal ∧
        m3csFactorySlotVal expected 19 = (if (mask1 &&& 524288) == 0 then inpVal else m3csFactorySlotVal expected 0) := by
    intro i hi; have hlen : (m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps inp).length = 29 := rfl; rw [hlen] at hi
    match i with | 0 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 1 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 2 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 3 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 4 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 5 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 6 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 7 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 8 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 9 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 10 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 11 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 12 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 13 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 14 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 15 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 16 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 17 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 18 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 19 => exact ⟨rfl, rfl, rfl, rfl⟩ | 20 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 21 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 22 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 23 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 24 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 25 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 26 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 27 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | 28 => exact ⟨rfl, Or.inl rfl, rfl, rfl, rfl⟩ | _ + 29 => omega
  have hpcEq : 0 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps inp) = 594 := by jvm_rfl
  have hfEq : 156 + m3csFactoryStepsLen (m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps inp) = 750 := by jvm_rfl
  have hgo := m3cs_run_factory_blocks (tokCls := "androidx/compose/material3/tokens/ColorDarkTokens") (tokDesc := "Landroidx/compose/material3/tokens/ColorDarkTokens;") (tokExt := .colorDarkTokens) (fun _ => rfl) (fun _ => rfl) m3csTopHooks_colorDefault (m1Slot := 58) (m2Slot := 58) (n := 29) (by omega) (by omega) (m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_steps inp) 0 0 156 st0.locals rfl hm1 hm2 hinv (List.drop_zero.trans hprog) hsteps (fun locs' f' hf' hinv' => by rw [hpcEq]; exact ⟨_, m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_tail expected locs' f' (by omega) hinv', rfl⟩)
  rw [hfEq, ← hprog] at hgo
  exact hgo

theorem m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv (inp : M3csColorScheme48) (mask1 : UInt32) :
    let expected := m3csApplyFactoryMask29 inp m3csDefaultDarkScheme48 mask1
    ∃ endSt,
      runJvmRes m3csTopHooks 750 ColorSchemeKt_darkColorScheme_G1PFc_w_default_prog
        (m3csInitState ((m3csFactorySlots48 inp).take 29 ++ [(58, .i32 mask1), (59, .null)])) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = m3csSchemeHeap expected ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some expected := by
  intro expected
  rcases m3cs_m3_colorSchemeKt_darkColorScheme_G1PFc_w_default_equiv_fast inp mask1 with ⟨endSt, hrun, hhp⟩
  refine ⟨endSt, runJvmRes_of_runJvmResFast m3csTopHooks _ _ _ _ _ _ rfl rfl hrun, hhp, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields expected

theorem m3_colorSchemeKt_expressiveLightColorScheme_equiv :
    ∃ endSt,
      runJvmRes m3csDelegHooks 120 ColorSchemeKt_expressiveLightColorScheme_prog (m3csInitState []) =
        some (.heapRef 0, endSt) ∧
      m3csReadScheme48? endSt.jvmHeap (.heapRef 0) = some m3csExpressiveLightScheme48 := by
  let inp' : M3csColorScheme48 :=
    { (default : M3csColorScheme48) with
      onPrimaryContainer := 0xFF4F378B00000000
      onSecondaryContainer := 0xFF4A445800000000
      onTertiaryContainer := 0xFF633B4800000000
      onErrorContainer := 0xFF8C1D1800000000 }
  rcases m3cs_lightColorScheme_default_fast inp' 4261408503 65535 with ⟨endStDef, hdef, hhp⟩
  let st0 := m3csInitState []
  let locs1 :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st0.locals
      0 (.ext .paletteTokens)) 1 (.i32 0)) 0 (.ext .paletteTokens)) 1 (.i32 0))
      0 (.ext .paletteTokens)) 1 (.i32 0)) 0 (.ext .paletteTokens)) 1 (.i32 0)
  have hpre (k : Nat) :
      runJvmResFast m3csDelegHooks (k + 91) ColorSchemeKt_expressiveLightColorScheme_prog 0
        ColorSchemeKt_expressiveLightColorScheme_prog st0 =
      runJvmResFast m3csDelegHooks k ColorSchemeKt_expressiveLightColorScheme_prog 91
        [.invokestatic "androidx/compose/material3/ColorSchemeKt" "lightColorScheme-_VG5OTI$default"
          "(JJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJJIILjava/lang/Object;)Landroidx/compose/material3/ColorScheme;",
         .areturn]
        ⟨91, [.null, .i32 65535, .i32 4261408503, .i64 inp'.onTertiaryFixedVariant, .i64 inp'.onTertiaryFixed, .i64 inp'.tertiaryFixedDim, .i64 inp'.tertiaryFixed, .i64 inp'.onSecondaryFixedVariant, .i64 inp'.onSecondaryFixed, .i64 inp'.secondaryFixedDim, .i64 inp'.secondaryFixed, .i64 inp'.onPrimaryFixedVariant, .i64 inp'.onPrimaryFixed, .i64 inp'.primaryFixedDim, .i64 inp'.primaryFixed, .i64 inp'.surfaceDim, .i64 inp'.surfaceContainerLowest, .i64 inp'.surfaceContainerLow, .i64 inp'.surfaceContainerHighest, .i64 inp'.surfaceContainerHigh, .i64 inp'.surfaceContainer, .i64 inp'.surfaceBright, .i64 inp'.scrim, .i64 inp'.outlineVariant, .i64 inp'.outline, .i64 inp'.onErrorContainer, .i64 inp'.errorContainer, .i64 inp'.onError, .i64 inp'.error, .i64 inp'.inverseOnSurface, .i64 inp'.inverseSurface, .i64 inp'.surfaceTint, .i64 inp'.onSurfaceVariant, .i64 inp'.surfaceVariant, .i64 inp'.onSurface, .i64 inp'.surface, .i64 inp'.onBackground, .i64 inp'.background, .i64 inp'.onTertiaryContainer, .i64 inp'.tertiaryContainer, .i64 inp'.onTertiary, .i64 inp'.tertiary, .i64 inp'.onSecondaryContainer, .i64 inp'.secondaryContainer, .i64 inp'.onSecondary, .i64 inp'.secondary, .i64 inp'.inversePrimary, .i64 inp'.onPrimaryContainer, .i64 inp'.primaryContainer, .i64 inp'.onPrimary, .i64 inp'.primary], locs1, {}, {}⟩ := by jvm_rfl
  have hfast : runJvmResFast m3csDelegHooks 120 ColorSchemeKt_expressiveLightColorScheme_prog 0
      ColorSchemeKt_expressiveLightColorScheme_prog st0 =
      some (.heapRef 0, ⟨92, [.heapRef 0], locs1, endStDef.jvmHeap, {}⟩) := by
    rw [hpre 29]
    rw [m3cs_runJvmResFast_step m3csDelegHooks (st' := ⟨92, [.heapRef 0], locs1, endStDef.jvmHeap, {}⟩)
      rfl (by intro h; cases h) (m3cs_deleg_lightDefault_step 91 inp' 4261408503 65535 locs1 endStDef hdef) rfl]
    jvm_rfl
  refine ⟨_, runJvmRes_of_runJvmResFast m3csDelegHooks _ _ _ _ _ _ rfl rfl hfast, ?_⟩
  rw [hhp]; exact m3csReadScheme48_of_fields m3csExpressiveLightScheme48

private structure M3csCcfStep where
  bgMeth : String
  onMeth : String
  bgVal : UInt64
  onVal : UInt64

private def m3csCcfProg (pc : Nat) (tail : List JvmInstr) : List M3csCcfStep → List JvmInstr
  | [] => tail
  | st :: rest =>
    .lload 3 :: .aload 0 ::
    .invokevirtual "androidx/compose/material3/ColorScheme" st.bgMeth "()J" ::
    .invokestatic "androidx/compose/ui/graphics/Color" "equals-impl0" "(JJ)Z" ::
    .ifeq (pc + 8) :: .aload 0 ::
    .invokevirtual "androidx/compose/material3/ColorScheme" st.onMeth "()J" ::
    .goto 204 :: m3csCcfProg (pc + 8) tail rest

private def m3csEvalCcfSteps (bg fallback : UInt64) : List M3csCcfStep → UInt64
  | [] => fallback
  | st :: rest => if bg == st.bgVal then st.onVal else m3csEvalCcfSteps bg fallback rest

private theorem m3cs_run_ccf_branches {s : M3csColorScheme48} {bg fallback : UInt64}
    {tail : List JvmInstr} {locs : Nat → JvmVal M3csExt} {hp : M3csHeap}
    (steps : List M3csCcfStep) (pc f : Nat)
    (h0 : locs 0 = .heapRef 0) (h3 : locs 3 = .i64 bg)
    (hdrop : ColorSchemeKt_contentColorFor_prog.drop pc = m3csCcfProg pc tail steps)
    (hsteps : ∀ i (hi : i < steps.length),
      let st := steps[i]
      (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0, .i64 bg], locs, m3csSchemeHeap s, hp⟩
        "androidx/compose/material3/ColorScheme" st.bgMeth "()J" =
        .inl (some ⟨p + 1, [.i64 st.bgVal, .i64 bg], locs, m3csSchemeHeap s, hp⟩)) ∧
      (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
        "androidx/compose/material3/ColorScheme" st.onMeth "()J" =
        .inl (some ⟨p + 1, [.i64 st.onVal], locs, m3csSchemeHeap s, hp⟩)))
    (htail : ∀ f', f' ≥ f →
      runJvmFast m3csBaseHooks f' ColorSchemeKt_contentColorFor_prog (pc + 8 * steps.length) tail
        ⟨pc + 8 * steps.length, [], locs, m3csSchemeHeap s, hp⟩ = some (.i64 fallback)) :
    runJvmFast m3csBaseHooks (f + 10 * steps.length) ColorSchemeKt_contentColorFor_prog pc
      (m3csCcfProg pc tail steps) ⟨pc, [], locs, m3csSchemeHeap s, hp⟩ =
    some (.i64 (m3csEvalCcfSteps bg fallback steps)) := by
  induction steps generalizing pc f with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, m3csCcfProg, m3csEvalCcfSteps] at htail ⊢
    exact htail f (Nat.le_refl f)
  | cons st rest ih =>
    simp only [List.length_cons, m3csEvalCcfSteps] at hsteps htail ⊢
    rcases hsteps 0 (by omega) with ⟨hbg, hon⟩
    rw [show f + 10 * (rest.length + 1) = (f + 10 * rest.length) + 10 by omega]
    unfold m3csCcfProg at hdrop ⊢
    refine m3cs_step_ccf_branch (f := f + 10 * rest.length) (pc := pc) (bgMeth := st.bgMeth)
      (onMeth := st.onMeth) (bgVal := st.bgVal) (onVal := st.onVal) (s := s)
      h0 h3 (hbg (pc + 2)) (hon (pc + 6)) hdrop (fun hdrop' f' hf' => ?_)
    rw [show f' = (f' - 10 * rest.length) + 10 * rest.length by omega]
    refine ih (pc + 8) (f' - 10 * rest.length) hdrop'
      (fun i hi => hsteps (i + 1) (by omega))
      (fun f'' hf'' => by
        rw [show pc + 8 + 8 * rest.length = pc + 8 * (rest.length + 1) by omega]
        exact htail f'' (by omega))

private def m3csCcfTailProg : List JvmInstr := ColorSchemeKt_contentColorFor_prog.drop 202

private def m3csCcfSteps (s : M3csColorScheme48) : List M3csCcfStep :=
  [
    ⟨"getPrimary-0d7_KjU", "getOnPrimary-0d7_KjU", s.primary, s.onPrimary⟩,
    ⟨"getSecondary-0d7_KjU", "getOnSecondary-0d7_KjU", s.secondary, s.onSecondary⟩,
    ⟨"getTertiary-0d7_KjU", "getOnTertiary-0d7_KjU", s.tertiary, s.onTertiary⟩,
    ⟨"getBackground-0d7_KjU", "getOnBackground-0d7_KjU", s.background, s.onBackground⟩,
    ⟨"getError-0d7_KjU", "getOnError-0d7_KjU", s.error, s.onError⟩,
    ⟨"getPrimaryContainer-0d7_KjU", "getOnPrimaryContainer-0d7_KjU", s.primaryContainer, s.onPrimaryContainer⟩,
    ⟨"getSecondaryContainer-0d7_KjU", "getOnSecondaryContainer-0d7_KjU", s.secondaryContainer, s.onSecondaryContainer⟩,
    ⟨"getTertiaryContainer-0d7_KjU", "getOnTertiaryContainer-0d7_KjU", s.tertiaryContainer, s.onTertiaryContainer⟩,
    ⟨"getErrorContainer-0d7_KjU", "getOnErrorContainer-0d7_KjU", s.errorContainer, s.onErrorContainer⟩,
    ⟨"getInverseSurface-0d7_KjU", "getInverseOnSurface-0d7_KjU", s.inverseSurface, s.inverseOnSurface⟩,
    ⟨"getSurface-0d7_KjU", "getOnSurface-0d7_KjU", s.surface, s.onSurface⟩,
    ⟨"getSurfaceVariant-0d7_KjU", "getOnSurfaceVariant-0d7_KjU", s.surfaceVariant, s.onSurfaceVariant⟩,
    ⟨"getSurfaceBright-0d7_KjU", "getOnSurface-0d7_KjU", s.surfaceBright, s.onSurface⟩,
    ⟨"getSurfaceContainer-0d7_KjU", "getOnSurface-0d7_KjU", s.surfaceContainer, s.onSurface⟩,
    ⟨"getSurfaceContainerHigh-0d7_KjU", "getOnSurface-0d7_KjU", s.surfaceContainerHigh, s.onSurface⟩,
    ⟨"getSurfaceContainerHighest-0d7_KjU", "getOnSurface-0d7_KjU", s.surfaceContainerHighest, s.onSurface⟩,
    ⟨"getSurfaceContainerLow-0d7_KjU", "getOnSurface-0d7_KjU", s.surfaceContainerLow, s.onSurface⟩,
    ⟨"getSurfaceContainerLowest-0d7_KjU", "getOnSurface-0d7_KjU", s.surfaceContainerLowest, s.onSurface⟩,
    ⟨"getSurfaceDim-0d7_KjU", "getOnSurface-0d7_KjU", s.surfaceDim, s.onSurface⟩,
    ⟨"getPrimaryFixed-0d7_KjU", "getOnPrimaryFixed-0d7_KjU", s.primaryFixed, s.onPrimaryFixed⟩,
    ⟨"getPrimaryFixedDim-0d7_KjU", "getOnPrimaryFixed-0d7_KjU", s.primaryFixedDim, s.onPrimaryFixed⟩,
    ⟨"getSecondaryFixed-0d7_KjU", "getOnSecondaryFixed-0d7_KjU", s.secondaryFixed, s.onSecondaryFixed⟩,
    ⟨"getSecondaryFixedDim-0d7_KjU", "getOnSecondaryFixed-0d7_KjU", s.secondaryFixedDim, s.onSecondaryFixed⟩,
    ⟨"getTertiaryFixed-0d7_KjU", "getOnTertiaryFixed-0d7_KjU", s.tertiaryFixed, s.onTertiaryFixed⟩,
    ⟨"getTertiaryFixedDim-0d7_KjU", "getOnTertiaryFixed-0d7_KjU", s.tertiaryFixedDim, s.onTertiaryFixed⟩
  ]

private theorem m3cs_ccf_steps_0 (s : M3csColorScheme48) (bg : UInt64) (locs : Nat → JvmVal M3csExt) (hp : M3csHeap) (j : Nat) (hj : j < 13) :
    let st := (m3csCcfSteps s)[0 + j]'(by simp [m3csCcfSteps]; omega)
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0, .i64 bg], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.bgMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.bgVal, .i64 bg], locs, m3csSchemeHeap s, hp⟩)) ∧
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.onMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.onVal], locs, m3csSchemeHeap s, hp⟩)) := by
  match j with | 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 1 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 2 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 3 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 4 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 5 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 6 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 7 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 8 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 9 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 10 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 11 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 12 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | _ + 13 => omega

private theorem m3cs_ccf_steps_1 (s : M3csColorScheme48) (bg : UInt64) (locs : Nat → JvmVal M3csExt) (hp : M3csHeap) (j : Nat) (hj : j < 12) :
    let st := (m3csCcfSteps s)[13 + j]'(by simp [m3csCcfSteps]; omega)
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0, .i64 bg], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.bgMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.bgVal, .i64 bg], locs, m3csSchemeHeap s, hp⟩)) ∧
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.onMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.onVal], locs, m3csSchemeHeap s, hp⟩)) := by
  match j with | 0 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 1 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 2 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 3 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 4 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 5 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 6 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 7 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 8 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 9 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 10 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | 11 => exact ⟨fun _ => rfl, fun _ => rfl⟩ | _ + 12 => omega

private theorem m3cs_contentColorFor_fast_anyHeap (s : M3csColorScheme48) (bg : UInt64) (hp : M3csHeap) :
    runJvmFast m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog 0 ColorSchemeKt_contentColorFor_prog
      (initJvmState [(0, .heapRef 0), (1, .i64 bg)] (.i32 0) hp (m3csSchemeHeap s)) =
      some (.i64 (m3csContentColorFor48 s bg)) := by
  have hstart (k : Nat) :
      runJvmFast m3csBaseHooks (k + 2) ColorSchemeKt_contentColorFor_prog 0 ColorSchemeKt_contentColorFor_prog
        (initJvmState [(0, .heapRef 0), (1, .i64 bg)] (.i32 0) hp (m3csSchemeHeap s)) =
      runJvmFast m3csBaseHooks k ColorSchemeKt_contentColorFor_prog 2 (ColorSchemeKt_contentColorFor_prog.drop 2)
        ⟨2, [], setLocal (initJvmState [(0, .heapRef 0), (1, .i64 bg)] (.i32 0) hp (m3csSchemeHeap s)).locals 3 (.i64 bg),
          m3csSchemeHeap s, hp⟩ := by
    jvm_rfl
  rw [hstart 258]
  let locs := setLocal (initJvmState [(0, .heapRef 0), (1, .i64 bg)] (.i32 0) hp (m3csSchemeHeap s)).locals 3 (.i64 bg)
  have hdrop : ColorSchemeKt_contentColorFor_prog.drop 2 = m3csCcfProg 2 m3csCcfTailProg (m3csCcfSteps s) := by jvm_rfl
  have hsteps : ∀ i (hi : i < (m3csCcfSteps s).length),
      let st := (m3csCcfSteps s)[i]
      (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0, .i64 bg], locs, m3csSchemeHeap s, hp⟩
        "androidx/compose/material3/ColorScheme" st.bgMeth "()J" =
        .inl (some ⟨p + 1, [.i64 st.bgVal, .i64 bg], locs, m3csSchemeHeap s, hp⟩)) ∧
      (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
        "androidx/compose/material3/ColorScheme" st.onMeth "()J" =
        .inl (some ⟨p + 1, [.i64 st.onVal], locs, m3csSchemeHeap s, hp⟩)) := by
    intro i hi
    have hl : (m3csCcfSteps s).length = 25 := rfl
    by_cases h13 : i < 13
    · simpa [Nat.zero_add] using m3cs_ccf_steps_0 s bg locs hp i h13
    · simpa [show 13 + (i - 13) = i by omega] using m3cs_ccf_steps_1 s bg locs hp (i - 13) (by omega)
  have hpc : 2 + 8 * (m3csCcfSteps s).length = 202 := by jvm_rfl
  have hf : 8 + 10 * (m3csCcfSteps s).length = 258 := by jvm_rfl
  have hgo := m3cs_run_ccf_branches (s := s) (bg := bg) (fallback := m3csColorUnspecified) (tail := m3csCcfTailProg)
    (locs := locs) (hp := hp) (m3csCcfSteps s) 2 8 rfl rfl hdrop hsteps (fun f' hf' => by
      rw [hpc]; obtain ⟨k, rfl⟩ : ∃ k, f' = k + 4 := ⟨f' - 4, by omega⟩; jvm_rfl)
  rw [hf, ← hdrop] at hgo
  exact hgo

/-- Full symbolic JVM bytecode equivalence for `ColorSchemeKt.contentColorFor-4WTKRHQ`,
    executing real lifted `ColorScheme.get*` and real lifted `Color.equals-impl0` across all 25 branches! -/
theorem m3_colorSchemeKt_contentColorFor_equiv (s : M3csColorScheme48) (bg : UInt64) :
    runJvm m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog
      (m3csInitState [(0, .heapRef 0), (1, .i64 bg)] (m3csSchemeHeap s)) =
      some (.i64 (m3csContentColorFor48 s bg)) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  exact m3cs_contentColorFor_fast_anyHeap s bg {}

private structure M3csFromTokenStep where
  tokMeth : String
  csMeth : String
  tokId : UInt32
  csVal : UInt64

private def m3csFromTokenProg (pc : Nat) (tail : List JvmInstr) : List M3csFromTokenStep → List JvmInstr
  | [] => tail
  | st :: rest =>
    .iload 2 ::
    .getstatic "androidx/compose/material3/tokens/ColorSchemeKeyTokens" "INSTANCE"
      "Landroidx/compose/material3/tokens/ColorSchemeKeyTokens;" ::
    .invokevirtual "androidx/compose/material3/tokens/ColorSchemeKeyTokens" st.tokMeth "()I" ::
    .invokestatic "androidx/compose/material3/tokens/ColorToken" "equals-impl0" "(II)Z" ::
    .ifeq (pc + 8) :: .aload 0 ::
    .invokevirtual "androidx/compose/material3/ColorScheme" st.csMeth "()J" ::
    .goto 388 :: m3csFromTokenProg (pc + 8) tail rest

private def m3csEvalFromTokenSteps (tok : UInt32) (fallback : UInt64) : List M3csFromTokenStep → UInt64
  | [] => fallback
  | st :: rest => if tok == st.tokId then st.csVal else m3csEvalFromTokenSteps tok fallback rest

private theorem m3cs_run_fromToken_branches {s : M3csColorScheme48} {tok : UInt32} {fallback : UInt64}
    {tail : List JvmInstr} {locs : Nat → JvmVal M3csExt} {hp : M3csHeap}
    (steps : List M3csFromTokenStep) (pc f : Nat)
    (h0 : locs 0 = .heapRef 0) (h2 : locs 2 = .i32 tok)
    (hdrop : ColorSchemeKt_fromToken_prog.drop pc = m3csFromTokenProg pc tail steps)
    (hsteps : ∀ i (hi : i < steps.length),
      let st := steps[i]
      m3csColorSchemeKeyTokenId? st.tokMeth = some st.tokId ∧
      (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
        "androidx/compose/material3/ColorScheme" st.csMeth "()J" =
        .inl (some ⟨p + 1, [.i64 st.csVal], locs, m3csSchemeHeap s, hp⟩)))
    (htail : ∀ f', f' ≥ f →
      runJvmFast m3csBaseHooks f' ColorSchemeKt_fromToken_prog (pc + 8 * steps.length) tail
        ⟨pc + 8 * steps.length, [], locs, m3csSchemeHeap s, hp⟩ = some (.i64 fallback)) :
    runJvmFast m3csBaseHooks (f + 10 * steps.length) ColorSchemeKt_fromToken_prog pc
      (m3csFromTokenProg pc tail steps) ⟨pc, [], locs, m3csSchemeHeap s, hp⟩ =
    some (.i64 (m3csEvalFromTokenSteps tok fallback steps)) := by
  induction steps generalizing pc f with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, m3csFromTokenProg, m3csEvalFromTokenSteps] at htail ⊢
    exact htail f (Nat.le_refl f)
  | cons st rest ih =>
    simp only [List.length_cons, m3csEvalFromTokenSteps] at hsteps htail ⊢
    rcases hsteps 0 (by omega) with ⟨htok, hcs⟩
    rw [show f + 10 * (rest.length + 1) = (f + 10 * rest.length) + 10 by omega]
    unfold m3csFromTokenProg at hdrop ⊢
    refine m3cs_step_fromToken_branch (f := f + 10 * rest.length) (pc := pc) (tokMeth := st.tokMeth)
      (csMeth := st.csMeth) (tokId := st.tokId) (csVal := st.csVal) (s := s)
      h0 h2 htok (hcs (pc + 6)) hdrop (fun hdrop' f' hf' => ?_)
    rw [show f' = (f' - 10 * rest.length) + 10 * rest.length by omega]
    refine ih (pc + 8) (f' - 10 * rest.length) hdrop'
      (fun i hi => hsteps (i + 1) (by omega))
      (fun f'' hf'' => by
        rw [show pc + 8 + 8 * rest.length = pc + 8 * (rest.length + 1) by omega]
        exact htail f'' (by omega))

private def m3csFromTokenSteps (s : M3csColorScheme48) : List M3csFromTokenStep :=
  [
    ⟨"getBackground-NyzneTY", "getBackground-0d7_KjU", 0, s.background⟩,
    ⟨"getError-NyzneTY", "getError-0d7_KjU", 1, s.error⟩,
    ⟨"getErrorContainer-NyzneTY", "getErrorContainer-0d7_KjU", 2, s.errorContainer⟩,
    ⟨"getInverseOnSurface-NyzneTY", "getInverseOnSurface-0d7_KjU", 3, s.inverseOnSurface⟩,
    ⟨"getInversePrimary-NyzneTY", "getInversePrimary-0d7_KjU", 4, s.inversePrimary⟩,
    ⟨"getInverseSurface-NyzneTY", "getInverseSurface-0d7_KjU", 5, s.inverseSurface⟩,
    ⟨"getOnBackground-NyzneTY", "getOnBackground-0d7_KjU", 6, s.onBackground⟩,
    ⟨"getOnError-NyzneTY", "getOnError-0d7_KjU", 7, s.onError⟩,
    ⟨"getOnErrorContainer-NyzneTY", "getOnErrorContainer-0d7_KjU", 8, s.onErrorContainer⟩,
    ⟨"getOnPrimary-NyzneTY", "getOnPrimary-0d7_KjU", 9, s.onPrimary⟩,
    ⟨"getOnPrimaryContainer-NyzneTY", "getOnPrimaryContainer-0d7_KjU", 10, s.onPrimaryContainer⟩,
    ⟨"getOnSecondary-NyzneTY", "getOnSecondary-0d7_KjU", 11, s.onSecondary⟩,
    ⟨"getOnSecondaryContainer-NyzneTY", "getOnSecondaryContainer-0d7_KjU", 12, s.onSecondaryContainer⟩,
    ⟨"getOnSurface-NyzneTY", "getOnSurface-0d7_KjU", 13, s.onSurface⟩,
    ⟨"getOnSurfaceVariant-NyzneTY", "getOnSurfaceVariant-0d7_KjU", 14, s.onSurfaceVariant⟩,
    ⟨"getSurfaceTint-NyzneTY", "getSurfaceTint-0d7_KjU", 15, s.surfaceTint⟩,
    ⟨"getOnTertiary-NyzneTY", "getOnTertiary-0d7_KjU", 16, s.onTertiary⟩,
    ⟨"getOnTertiaryContainer-NyzneTY", "getOnTertiaryContainer-0d7_KjU", 17, s.onTertiaryContainer⟩,
    ⟨"getOutline-NyzneTY", "getOutline-0d7_KjU", 18, s.outline⟩,
    ⟨"getOutlineVariant-NyzneTY", "getOutlineVariant-0d7_KjU", 19, s.outlineVariant⟩,
    ⟨"getPrimary-NyzneTY", "getPrimary-0d7_KjU", 20, s.primary⟩,
    ⟨"getPrimaryContainer-NyzneTY", "getPrimaryContainer-0d7_KjU", 21, s.primaryContainer⟩,
    ⟨"getScrim-NyzneTY", "getScrim-0d7_KjU", 22, s.scrim⟩,
    ⟨"getSecondary-NyzneTY", "getSecondary-0d7_KjU", 23, s.secondary⟩,
    ⟨"getSecondaryContainer-NyzneTY", "getSecondaryContainer-0d7_KjU", 24, s.secondaryContainer⟩,
    ⟨"getSurface-NyzneTY", "getSurface-0d7_KjU", 25, s.surface⟩,
    ⟨"getSurfaceVariant-NyzneTY", "getSurfaceVariant-0d7_KjU", 26, s.surfaceVariant⟩,
    ⟨"getSurfaceBright-NyzneTY", "getSurfaceBright-0d7_KjU", 27, s.surfaceBright⟩,
    ⟨"getSurfaceContainer-NyzneTY", "getSurfaceContainer-0d7_KjU", 28, s.surfaceContainer⟩,
    ⟨"getSurfaceContainerHigh-NyzneTY", "getSurfaceContainerHigh-0d7_KjU", 29, s.surfaceContainerHigh⟩,
    ⟨"getSurfaceContainerHighest-NyzneTY", "getSurfaceContainerHighest-0d7_KjU", 30, s.surfaceContainerHighest⟩,
    ⟨"getSurfaceContainerLow-NyzneTY", "getSurfaceContainerLow-0d7_KjU", 31, s.surfaceContainerLow⟩,
    ⟨"getSurfaceContainerLowest-NyzneTY", "getSurfaceContainerLowest-0d7_KjU", 32, s.surfaceContainerLowest⟩,
    ⟨"getSurfaceDim-NyzneTY", "getSurfaceDim-0d7_KjU", 33, s.surfaceDim⟩,
    ⟨"getTertiary-NyzneTY", "getTertiary-0d7_KjU", 34, s.tertiary⟩,
    ⟨"getTertiaryContainer-NyzneTY", "getTertiaryContainer-0d7_KjU", 35, s.tertiaryContainer⟩,
    ⟨"getPrimaryFixed-NyzneTY", "getPrimaryFixed-0d7_KjU", 36, s.primaryFixed⟩,
    ⟨"getPrimaryFixedDim-NyzneTY", "getPrimaryFixedDim-0d7_KjU", 37, s.primaryFixedDim⟩,
    ⟨"getOnPrimaryFixed-NyzneTY", "getOnPrimaryFixed-0d7_KjU", 38, s.onPrimaryFixed⟩,
    ⟨"getOnPrimaryFixedVariant-NyzneTY", "getOnPrimaryFixedVariant-0d7_KjU", 39, s.onPrimaryFixedVariant⟩,
    ⟨"getSecondaryFixed-NyzneTY", "getSecondaryFixed-0d7_KjU", 40, s.secondaryFixed⟩,
    ⟨"getSecondaryFixedDim-NyzneTY", "getSecondaryFixedDim-0d7_KjU", 41, s.secondaryFixedDim⟩,
    ⟨"getOnSecondaryFixed-NyzneTY", "getOnSecondaryFixed-0d7_KjU", 42, s.onSecondaryFixed⟩,
    ⟨"getOnSecondaryFixedVariant-NyzneTY", "getOnSecondaryFixedVariant-0d7_KjU", 43, s.onSecondaryFixedVariant⟩,
    ⟨"getTertiaryFixed-NyzneTY", "getTertiaryFixed-0d7_KjU", 44, s.tertiaryFixed⟩,
    ⟨"getTertiaryFixedDim-NyzneTY", "getTertiaryFixedDim-0d7_KjU", 45, s.tertiaryFixedDim⟩,
    ⟨"getOnTertiaryFixed-NyzneTY", "getOnTertiaryFixed-0d7_KjU", 46, s.onTertiaryFixed⟩,
    ⟨"getOnTertiaryFixedVariant-NyzneTY", "getOnTertiaryFixedVariant-0d7_KjU", 47, s.onTertiaryFixedVariant⟩
  ]

private theorem m3cs_fromToken_steps_0 (s : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (hp : M3csHeap) (j : Nat) (hj : j < 12) :
    let st := (m3csFromTokenSteps s)[0 + j]'(by simp [m3csFromTokenSteps]; omega)
    m3csColorSchemeKeyTokenId? st.tokMeth = some st.tokId ∧
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.csMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.csVal], locs, m3csSchemeHeap s, hp⟩)) := by
  match j with | 0 => exact ⟨rfl, fun _ => rfl⟩ | 1 => exact ⟨rfl, fun _ => rfl⟩ | 2 => exact ⟨rfl, fun _ => rfl⟩ | 3 => exact ⟨rfl, fun _ => rfl⟩ | 4 => exact ⟨rfl, fun _ => rfl⟩ | 5 => exact ⟨rfl, fun _ => rfl⟩ | 6 => exact ⟨rfl, fun _ => rfl⟩ | 7 => exact ⟨rfl, fun _ => rfl⟩ | 8 => exact ⟨rfl, fun _ => rfl⟩ | 9 => exact ⟨rfl, fun _ => rfl⟩ | 10 => exact ⟨rfl, fun _ => rfl⟩ | 11 => exact ⟨rfl, fun _ => rfl⟩ | _ + 12 => omega

private theorem m3cs_fromToken_steps_1 (s : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (hp : M3csHeap) (j : Nat) (hj : j < 12) :
    let st := (m3csFromTokenSteps s)[12 + j]'(by simp [m3csFromTokenSteps]; omega)
    m3csColorSchemeKeyTokenId? st.tokMeth = some st.tokId ∧
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.csMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.csVal], locs, m3csSchemeHeap s, hp⟩)) := by
  match j with | 0 => exact ⟨rfl, fun _ => rfl⟩ | 1 => exact ⟨rfl, fun _ => rfl⟩ | 2 => exact ⟨rfl, fun _ => rfl⟩ | 3 => exact ⟨rfl, fun _ => rfl⟩ | 4 => exact ⟨rfl, fun _ => rfl⟩ | 5 => exact ⟨rfl, fun _ => rfl⟩ | 6 => exact ⟨rfl, fun _ => rfl⟩ | 7 => exact ⟨rfl, fun _ => rfl⟩ | 8 => exact ⟨rfl, fun _ => rfl⟩ | 9 => exact ⟨rfl, fun _ => rfl⟩ | 10 => exact ⟨rfl, fun _ => rfl⟩ | 11 => exact ⟨rfl, fun _ => rfl⟩ | _ + 12 => omega

private theorem m3cs_fromToken_steps_2 (s : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (hp : M3csHeap) (j : Nat) (hj : j < 12) :
    let st := (m3csFromTokenSteps s)[24 + j]'(by simp [m3csFromTokenSteps]; omega)
    m3csColorSchemeKeyTokenId? st.tokMeth = some st.tokId ∧
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.csMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.csVal], locs, m3csSchemeHeap s, hp⟩)) := by
  match j with | 0 => exact ⟨rfl, fun _ => rfl⟩ | 1 => exact ⟨rfl, fun _ => rfl⟩ | 2 => exact ⟨rfl, fun _ => rfl⟩ | 3 => exact ⟨rfl, fun _ => rfl⟩ | 4 => exact ⟨rfl, fun _ => rfl⟩ | 5 => exact ⟨rfl, fun _ => rfl⟩ | 6 => exact ⟨rfl, fun _ => rfl⟩ | 7 => exact ⟨rfl, fun _ => rfl⟩ | 8 => exact ⟨rfl, fun _ => rfl⟩ | 9 => exact ⟨rfl, fun _ => rfl⟩ | 10 => exact ⟨rfl, fun _ => rfl⟩ | 11 => exact ⟨rfl, fun _ => rfl⟩ | _ + 12 => omega

private theorem m3cs_fromToken_steps_3 (s : M3csColorScheme48) (locs : Nat → JvmVal M3csExt) (hp : M3csHeap) (j : Nat) (hj : j < 12) :
    let st := (m3csFromTokenSteps s)[36 + j]'(by simp [m3csFromTokenSteps]; omega)
    m3csColorSchemeKeyTokenId? st.tokMeth = some st.tokId ∧
    (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
      "androidx/compose/material3/ColorScheme" st.csMeth "()J" =
      .inl (some ⟨p + 1, [.i64 st.csVal], locs, m3csSchemeHeap s, hp⟩)) := by
  match j with | 0 => exact ⟨rfl, fun _ => rfl⟩ | 1 => exact ⟨rfl, fun _ => rfl⟩ | 2 => exact ⟨rfl, fun _ => rfl⟩ | 3 => exact ⟨rfl, fun _ => rfl⟩ | 4 => exact ⟨rfl, fun _ => rfl⟩ | 5 => exact ⟨rfl, fun _ => rfl⟩ | 6 => exact ⟨rfl, fun _ => rfl⟩ | 7 => exact ⟨rfl, fun _ => rfl⟩ | 8 => exact ⟨rfl, fun _ => rfl⟩ | 9 => exact ⟨rfl, fun _ => rfl⟩ | 10 => exact ⟨rfl, fun _ => rfl⟩ | 11 => exact ⟨rfl, fun _ => rfl⟩ | _ + 12 => omega

private theorem m3cs_fromToken_fast_anyHeap (s : M3csColorScheme48) (tok : UInt32) (hp : M3csHeap) :
    runJvmFast m3csBaseHooks 500 ColorSchemeKt_fromToken_prog 0 ColorSchemeKt_fromToken_prog
      (initJvmState [(0, .heapRef 0), (1, .i32 tok)] (.i32 0) hp (m3csSchemeHeap s)) =
      some (.i64 (m3csFromToken48 s tok)) := by
  have hstart (k : Nat) :
      runJvmFast m3csBaseHooks (k + 2) ColorSchemeKt_fromToken_prog 0 ColorSchemeKt_fromToken_prog
        (initJvmState [(0, .heapRef 0), (1, .i32 tok)] (.i32 0) hp (m3csSchemeHeap s)) =
      runJvmFast m3csBaseHooks k ColorSchemeKt_fromToken_prog 2 (ColorSchemeKt_fromToken_prog.drop 2)
        ⟨2, [], setLocal (initJvmState [(0, .heapRef 0), (1, .i32 tok)] (.i32 0) hp (m3csSchemeHeap s)).locals 2 (.i32 tok),
          m3csSchemeHeap s, hp⟩ := by
    jvm_rfl
  rw [hstart 498]
  let locs := setLocal (initJvmState [(0, .heapRef 0), (1, .i32 tok)] (.i32 0) hp (m3csSchemeHeap s)).locals 2 (.i32 tok)
  have hdrop : ColorSchemeKt_fromToken_prog.drop 2 = m3csFromTokenProg 2 m3csCcfTailProg (m3csFromTokenSteps s) := by jvm_rfl
  have hsteps : ∀ i (hi : i < (m3csFromTokenSteps s).length),
      let st := (m3csFromTokenSteps s)[i]
      m3csColorSchemeKeyTokenId? st.tokMeth = some st.tokId ∧
      (∀ p, m3csBaseHooks.stepInvokeVirtual ⟨p, [.heapRef 0], locs, m3csSchemeHeap s, hp⟩
        "androidx/compose/material3/ColorScheme" st.csMeth "()J" =
        .inl (some ⟨p + 1, [.i64 st.csVal], locs, m3csSchemeHeap s, hp⟩)) := by
    intro i hi
    have hl : (m3csFromTokenSteps s).length = 48 := rfl
    by_cases h12 : i < 12
    · simpa [Nat.zero_add] using m3cs_fromToken_steps_0 s locs hp i h12
    · by_cases h24 : i < 24
      · simpa [show 12 + (i - 12) = i by omega] using m3cs_fromToken_steps_1 s locs hp (i - 12) (by omega)
      · by_cases h36 : i < 36
        · simpa [show 24 + (i - 24) = i by omega] using m3cs_fromToken_steps_2 s locs hp (i - 24) (by omega)
        · simpa [show 36 + (i - 36) = i by omega] using m3cs_fromToken_steps_3 s locs hp (i - 36) (by omega)
  have hpc : 2 + 8 * (m3csFromTokenSteps s).length = 386 := by jvm_rfl
  have hf : 18 + 10 * (m3csFromTokenSteps s).length = 498 := by jvm_rfl
  have hgo := m3cs_run_fromToken_branches (s := s) (tok := tok) (fallback := m3csColorUnspecified) (tail := m3csCcfTailProg)
    (locs := locs) (hp := hp) (m3csFromTokenSteps s) 2 18 rfl rfl hdrop hsteps (fun f' hf' => by
      rw [hpc]; obtain ⟨k, rfl⟩ : ∃ k, f' = k + 4 := ⟨f' - 4, by omega⟩; jvm_rfl)
  rw [hf, ← hdrop] at hgo
  exact hgo

/-- Full symbolic JVM bytecode equivalence for `ColorSchemeKt.fromToken-_Htp75A` across all 48 tokens. -/
theorem m3_colorSchemeKt_fromToken_equiv (s : M3csColorScheme48) (tok : UInt32) :
    runJvm m3csBaseHooks 500 ColorSchemeKt_fromToken_prog
      (m3csInitState [(0, .heapRef 0), (1, .i32 tok)] (m3csSchemeHeap s)) =
      some (.i64 (m3csFromToken48 s tok)) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  exact m3cs_fromToken_fast_anyHeap s tok {}

theorem m3_colorSchemeKt_contentColorFor_1_equiv (s : M3csColorScheme48) (bg localFg : UInt64)
    (trace : Bool) (changed : UInt32) :
    let hp : M3csHeap :=
      { traceEnabled := trace, themeSchemeAddr := 0, localContentColor := localFg }
    let ccf := m3csContentColorFor48 s bg
    runJvm m3csTopHooks 100 ColorSchemeKt_contentColorFor_1_prog
      (m3csInitState [(0, .i64 bg), (2, .ext .composer), (3, .i32 changed)] (m3csSchemeHeap s) hp) =
      some (.i64 (if ccf == m3csColorUnspecified then localFg else ccf)) := by
  intro hp ccf
  have hccf := m3cs_contentColorFor_fast_anyHeap s bg hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let locs0 := (m3csInitState [(0, .i64 bg), (2, .ext .composer), (3, .i32 changed)] (m3csSchemeHeap s) hp).locals
  let locs1 := setLocal (setLocal (setLocal (setLocal locs0 8 (.i64 ccf)) 10 (.i32 0)) 11 (.i64 ccf)) 13 (.i32 0)
  cases trace
  · have hstep (k : Nat) : runJvmFast m3csTopHooks (k + 17) ColorSchemeKt_contentColorFor_1_prog 0 ColorSchemeKt_contentColorFor_1_prog
        (m3csInitState [(0, .i64 bg), (2, .ext .composer), (3, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csTopHooks k ColorSchemeKt_contentColorFor_1_prog 22 (ColorSchemeKt_contentColorFor_1_prog.drop 22)
          ⟨22, [.i64 bg, .heapRef 0], locs0, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    have h2 (k : Nat) : runJvmFast m3csTopHooks (k + 10) ColorSchemeKt_contentColorFor_1_prog 23 (ColorSchemeKt_contentColorFor_1_prog.drop 23)
        ⟨23, [.i64 ccf], locs0, m3csSchemeHeap s, hp⟩ =
        runJvmFast m3csTopHooks k ColorSchemeKt_contentColorFor_1_prog 33 (ColorSchemeKt_contentColorFor_1_prog.drop 33)
        ⟨33, [.i32 (if ccf == m3csColorUnspecified then 0 else if ccf.toBitVec.slt m3csColorUnspecified.toBitVec then 4294967295 else 1)],
          locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [hstep 83]
    dsimp only [ColorSchemeKt_contentColorFor_1_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csTopHooks (st' := ⟨23, [.i64 ccf], locs0, m3csSchemeHeap s, hp⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog 0 ColorSchemeKt_contentColorFor_prog
            (initJvmState [(0, .heapRef 0), (1, .i64 bg)] (.i32 0) hp (m3csSchemeHeap s)) with
          | some v => Sum.inl (some (⟨23, [v], locs0, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [hccf]) rfl]
    change runJvmFast m3csTopHooks (72 + 10) ColorSchemeKt_contentColorFor_1_prog 23 (ColorSchemeKt_contentColorFor_1_prog.drop 23) _ = _
    rw [h2 72]
    by_cases hEq : ccf == m3csColorUnspecified
    · simp only [hEq, ↓reduceIte]; jvm_rfl
    · have hEqF : (ccf == m3csColorUnspecified) = false := Bool.eq_false_iff.mpr hEq
      by_cases hlt : ccf.toBitVec.slt m3csColorUnspecified.toBitVec
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hlt]; jvm_rfl
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hlt]; jvm_rfl
  · have hstep (k : Nat) : runJvmFast m3csTopHooks (k + 22) ColorSchemeKt_contentColorFor_1_prog 0 ColorSchemeKt_contentColorFor_1_prog
        (m3csInitState [(0, .i64 bg), (2, .ext .composer), (3, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csTopHooks k ColorSchemeKt_contentColorFor_1_prog 22 (ColorSchemeKt_contentColorFor_1_prog.drop 22)
          ⟨22, [.i64 bg, .heapRef 0], locs0, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    have h2 (k : Nat) : runJvmFast m3csTopHooks (k + 10) ColorSchemeKt_contentColorFor_1_prog 23 (ColorSchemeKt_contentColorFor_1_prog.drop 23)
        ⟨23, [.i64 ccf], locs0, m3csSchemeHeap s, hp⟩ =
        runJvmFast m3csTopHooks k ColorSchemeKt_contentColorFor_1_prog 33 (ColorSchemeKt_contentColorFor_1_prog.drop 33)
        ⟨33, [.i32 (if ccf == m3csColorUnspecified then 0 else if ccf.toBitVec.slt m3csColorUnspecified.toBitVec then 4294967295 else 1)],
          locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [hstep 78]
    dsimp only [ColorSchemeKt_contentColorFor_1_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csTopHooks (st' := ⟨23, [.i64 ccf], locs0, m3csSchemeHeap s, hp⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog 0 ColorSchemeKt_contentColorFor_prog
            (initJvmState [(0, .heapRef 0), (1, .i64 bg)] (.i32 0) hp (m3csSchemeHeap s)) with
          | some v => Sum.inl (some (⟨23, [v], locs0, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [hccf]) rfl]
    change runJvmFast m3csTopHooks (67 + 10) ColorSchemeKt_contentColorFor_1_prog 23 (ColorSchemeKt_contentColorFor_1_prog.drop 23) _ = _
    rw [h2 67]
    by_cases hEq : ccf == m3csColorUnspecified
    · simp only [hEq, ↓reduceIte]; jvm_rfl
    · have hEqF : (ccf == m3csColorUnspecified) = false := Bool.eq_false_iff.mpr hEq
      by_cases hlt : ccf.toBitVec.slt m3csColorUnspecified.toBitVec
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hlt]; jvm_rfl
      · simp only [hEqF, Bool.false_eq_true, ↓reduceIte, hlt]; jvm_rfl

private theorem m3cs_surfaceColorAtElevation_fast (s : M3csColorScheme48) (elev : Float32)
    (hp : M3csHeap) :
    runJvmFast m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
      (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) hp (m3csSchemeHeap s)) =
      some (.i64 (m3csSurfaceColorAtElevation hp s elev)) := by
  unfold m3csSurfaceColorAtElevation
  have h1 (k : Nat) :
      runJvmFast m3csBaseHooks (k + 9) ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
        (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) hp (m3csSchemeHeap s)) =
      runJvmFast m3csBaseHooks k ColorSchemeKt_surfaceColorAtElevation_prog 9 (ColorSchemeKt_surfaceColorAtElevation_prog.drop 9)
        ⟨9, [.i32 (if elev == i32ToFloat32 0 then 1 else 0)],
          setLocal (setLocal (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) hp (m3csSchemeHeap s)).locals
            2 (.i32 0)) 3 (.i32 0),
          m3csSchemeHeap s, hp⟩ := by jvm_rfl
  rw [h1 41]
  cases h0 : (elev == i32ToFloat32 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]; jvm_rfl
  · simp only [↓reduceIte]; jvm_rfl

theorem m3_colorSchemeKt_surfaceColorAtElevation_equiv (s : M3csColorScheme48) (elev : Float32)
    (hp : M3csHeap) :
    runJvm m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog
      (m3csInitState [(0, .heapRef 0), (1, .f32 elev)] (m3csSchemeHeap s) hp) =
      some (.i64 (m3csSurfaceColorAtElevation hp s elev)) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  exact m3cs_surfaceColorAtElevation_fast s elev hp

theorem m3_colorSchemeKt_getValue_equiv (s : M3csColorScheme48) (tok : UInt32) (trace : Bool)
    (changed : UInt32) :
    let hp : M3csHeap := { traceEnabled := trace, themeSchemeAddr := 0 }
    runJvm m3csTopHooks 60 ColorSchemeKt_getValue_prog
      (m3csInitState [(0, .i32 tok), (1, .ext .composer), (2, .i32 changed)] (m3csSchemeHeap s) hp) =
      some (.i64 (m3csFromToken48 s tok)) := by
  intro hp
  have hft := m3cs_fromToken_fast_anyHeap s tok hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let locs0 := (m3csInitState [(0, .i32 tok), (1, .ext .composer), (2, .i32 changed)] (m3csSchemeHeap s) hp).locals
  cases trace
  · have hstep (k : Nat) :
        runJvmFast m3csTopHooks (k + 11) ColorSchemeKt_getValue_prog 0 ColorSchemeKt_getValue_prog
          (m3csInitState [(0, .i32 tok), (1, .ext .composer), (2, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csTopHooks k ColorSchemeKt_getValue_prog 16 (ColorSchemeKt_getValue_prog.drop 16)
          ⟨16, [.i32 tok, .heapRef 0], locs0, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [hstep 49]
    dsimp only [ColorSchemeKt_getValue_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csTopHooks (st' := ⟨17, [.i64 (m3csFromToken48 s tok)], locs0, m3csSchemeHeap s, hp⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3csBaseHooks 500 ColorSchemeKt_fromToken_prog 0 ColorSchemeKt_fromToken_prog
            (initJvmState [(0, .heapRef 0), (1, .i32 tok)] (.i32 0) hp (m3csSchemeHeap s)) with
          | some v => Sum.inl (some (⟨17, [v], locs0, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap))
          | none => Sum.inr none) = _
        rw [hft]) rfl]
    jvm_rfl
  · have hstep (k : Nat) :
        runJvmFast m3csTopHooks (k + 16) ColorSchemeKt_getValue_prog 0 ColorSchemeKt_getValue_prog
          (m3csInitState [(0, .i32 tok), (1, .ext .composer), (2, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csTopHooks k ColorSchemeKt_getValue_prog 16 (ColorSchemeKt_getValue_prog.drop 16)
          ⟨16, [.i32 tok, .heapRef 0], locs0, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [hstep 44]
    dsimp only [ColorSchemeKt_getValue_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csTopHooks (st' := ⟨17, [.i64 (m3csFromToken48 s tok)], locs0, m3csSchemeHeap s, hp⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3csBaseHooks 500 ColorSchemeKt_fromToken_prog 0 ColorSchemeKt_fromToken_prog
            (initJvmState [(0, .heapRef 0), (1, .i32 tok)] (.i32 0) hp (m3csSchemeHeap s)) with
          | some v => Sum.inl (some (⟨17, [v], locs0, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap))
          | none => Sum.inr none) = _
        rw [hft]) rfl]
    jvm_rfl

theorem m3_colorSchemeKt_applyTonalElevation_equiv (s : M3csColorScheme48) (bg : UInt64)
    (elev : Float32) (trace tonalEnabled : Bool) (changed : UInt32) :
    let hp : M3csHeap := { traceEnabled := trace, tonalElevationEnabled := tonalEnabled }
    runJvm m3csHooks 100 ColorSchemeKt_applyTonalElevation_prog
      (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)]
        (m3csSchemeHeap s) hp) =
      some (.i64 (if bg == s.surface && tonalEnabled then m3csSurfaceColorAtElevation hp s elev else bg)) := by
  intro hp
  have hElev := m3cs_surfaceColorAtElevation_fast s elev hp
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl
  let locs0 := (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp).locals
  let locs1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs0
    7 (.ext (.compositionLocal "LocalTonalElevationEnabled"))) 8 (.ext .composer))
    9 (.i32 6)) 10 (.i32 0)) 11 (.boxedBool tonalEnabled)) 6 (.i32 (if tonalEnabled then 1 else 0))
  cases trace <;> cases tonalEnabled <;> cases hEq : (bg == s.surface)
  all_goals
    simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 68]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 68]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 68]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 32) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    have h3 (k : Nat) : runJvmFast m3csHooks (k + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38)
        ⟨38, [.i32 1], locs1, m3csSchemeHeap s, hp⟩ =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 43 (ColorSchemeKt_applyTonalElevation_prog.drop 43)
        ⟨43, [.f32 elev, .heapRef 0], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 68]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    change runJvmFast m3csHooks (62 + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38) _ = _
    rw [h3 62]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨44, [.i64 (m3csSurfaceColorAtElevation hp s elev)], locs1, m3csSchemeHeap s, hp⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
            (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) hp (m3csSchemeHeap s)) with
          | some v => Sum.inl (some (⟨44, [v], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [hElev]) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 63]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 63]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 63]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 0], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    jvm_rfl
  · have h1 (k : Nat) : runJvmFast m3csHooks (k + 37) ColorSchemeKt_applyTonalElevation_prog 0 ColorSchemeKt_applyTonalElevation_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bg), (3, .f32 elev), (4, .ext .composer), (5, .i32 changed)] (m3csSchemeHeap s) hp) =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 37 (ColorSchemeKt_applyTonalElevation_prog.drop 37)
          ⟨37, [.i64 s.surface, .i64 bg], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    have h3 (k : Nat) : runJvmFast m3csHooks (k + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38)
        ⟨38, [.i32 1], locs1, m3csSchemeHeap s, hp⟩ =
        runJvmFast m3csHooks k ColorSchemeKt_applyTonalElevation_prog 43 (ColorSchemeKt_applyTonalElevation_prog.drop 43)
        ⟨43, [.f32 elev, .heapRef 0], locs1, m3csSchemeHeap s, hp⟩ := by jvm_rfl
    rw [h1 63]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨38, [.i32 1], locs1, m3csSchemeHeap s, hp⟩) rfl (by intro h; cases h) (by
      unfold stepInstr stepInvokeStaticGeneric
      change (match m3csExecColorEquals bg s.surface with
        | some eq => Sum.inl (some (⟨38, [.i32 eq], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
      rw [m3cs_execColorEquals_eq, hEq]; rfl) rfl]
    change runJvmFast m3csHooks (57 + 5) ColorSchemeKt_applyTonalElevation_prog 38 (ColorSchemeKt_applyTonalElevation_prog.drop 38) _ = _
    rw [h3 57]; dsimp only [ColorSchemeKt_applyTonalElevation_prog, List.drop]
    rw [m3cs_runJvmFast_step m3csHooks (st' := ⟨44, [.i64 (m3csSurfaceColorAtElevation hp s elev)], locs1, m3csSchemeHeap s, hp⟩)
      rfl (by intro h; cases h) (by
        unfold stepInstr stepInvokeStaticGeneric
        change (match runJvmFast m3csBaseHooks 50 ColorSchemeKt_surfaceColorAtElevation_prog 0 ColorSchemeKt_surfaceColorAtElevation_prog
            (initJvmState [(0, .heapRef 0), (1, .f32 elev)] (.i32 0) hp (m3csSchemeHeap s)) with
          | some v => Sum.inl (some (⟨44, [v], locs1, m3csSchemeHeap s, hp⟩ : JvmState M3csExt M3csHeap)) | none => Sum.inr none) = _
        rw [hElev]) rfl]
    jvm_rfl

theorem m3_colorSchemeKt_getLocalTonalElevationEnabled_equiv :
    runJvm m3csBaseHooks 10 ColorSchemeKt_getLocalTonalElevationEnabled_prog (m3csInitState []) =
      some (.ext (.compositionLocal "LocalTonalElevationEnabled")) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_colorSchemeKt_LocalTonalElevationEnabled_lambda_0_equiv :
    runJvm m3csBaseHooks 10 ColorSchemeKt_LocalTonalElevationEnabled_lambda_0_prog (m3csInitState []) =
      some (.i32 1) := by
  apply m3cs_runJvm_of_fast rfl rfl rfl rfl; jvm_rfl

theorem m3_colorSchemeKt_clinit_equiv :
    ∃ endSt,
      runJvmRes m3csBaseHooks 15 ColorSchemeKt_clinit_prog (m3csInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/material3/ColorSchemeKt" "LocalTonalElevationEnabled" =
        some (.ext (.compositionLocal "LocalTonalElevationEnabled")) := by
  jvm_prove

/-! ### Section H: Critical End-to-End Bridge Theorems Over Real Lifted Bytecode -/

/-- **Critical Bridge Theorem 3**: Executing real lifted `ColorSchemeKt.lightColorScheme-_VG5OTI$default`
    with all 48 defaults (`mask1 = 0xFFFFFFFF`, `mask2 = 0xFFFF`, `handler = null`) produces a real
    heap-allocated `ColorScheme` whose 36 primary fields equal `m3DefaultLightColorScheme`. -/
theorem m3_lightColorScheme_default_bytecode_equiv (inp : M3csColorScheme48) :
    ∃ endSt,
      runJvmRes m3csHooks 1200 ColorSchemeKt_lightColorScheme__VG5OTI_default_prog
        (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 0xFFFFFFFF), (97, .i32 0xFFFF), (98, .null)])) =
        some (.heapRef 0, endSt) ∧
      m3csReadSchemeModel? endSt.jvmHeap (.heapRef 0) = some m3DefaultLightColorScheme := by
  have hd := m3_colorSchemeKt_lightColorScheme_default_equiv inp 0xFFFFFFFF 0xFFFF
  rcases hd with ⟨endSt, hrun, _, hread⟩
  have hMask : m3csApplyFactoryMask48 inp m3csDefaultLightScheme48 0xFFFFFFFF 0xFFFF =
      m3csDefaultLightScheme48 := rfl
  rw [hMask] at hread
  refine ⟨endSt, hrun, ?_⟩
  simp [m3csReadSchemeModel?, hread, m3csDefaultLightScheme48_toModel]

/-- **Critical Bridge Theorem 4**: Executing real lifted `ColorSchemeKt.darkColorScheme-_VG5OTI$default`
    with all 48 defaults (`mask1 = 0xFFFFFFFF`, `mask2 = 0xFFFF`, `handler = null`) produces a real
    heap-allocated `ColorScheme` whose 36 primary fields equal `m3DefaultDarkColorScheme`. -/
theorem m3_darkColorScheme_default_bytecode_equiv (inp : M3csColorScheme48) :
    ∃ endSt,
      runJvmRes m3csHooks 1200 ColorSchemeKt_darkColorScheme__VG5OTI_default_prog
        (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 0xFFFFFFFF), (97, .i32 0xFFFF), (98, .null)])) =
        some (.heapRef 0, endSt) ∧
      m3csReadSchemeModel? endSt.jvmHeap (.heapRef 0) = some m3DefaultDarkColorScheme := by
  have hd := m3_colorSchemeKt_darkColorScheme_default_equiv inp 0xFFFFFFFF 0xFFFF
  rcases hd with ⟨endSt, hrun, _, hread⟩
  have hMask : m3csApplyFactoryMask48 inp m3csDefaultDarkScheme48 0xFFFFFFFF 0xFFFF =
      m3csDefaultDarkScheme48 := rfl
  rw [hMask] at hread
  refine ⟨endSt, hrun, ?_⟩
  simp [m3csReadSchemeModel?, hread, m3csDefaultDarkScheme48_toModel]

private def m3csCcfLookup (s : M3csColorScheme48) (bg fallback : UInt64) :
    List (M3ColorRole × M3ColorRole) → UInt64
  | [] => fallback
  | (r, c) :: rest =>
    if bg == s.toModel.colorOfRole r then s.toModel.colorOfRole c
    else m3csCcfLookup s bg fallback rest

private def m3csCcf19Roles : List (M3ColorRole × M3ColorRole) :=
  [ (.primary, .onPrimary), (.secondary, .onSecondary), (.tertiary, .onTertiary),
    (.background, .onBackground), (.error, .onError),
    (.primaryContainer, .onPrimaryContainer), (.secondaryContainer, .onSecondaryContainer),
    (.tertiaryContainer, .onTertiaryContainer), (.errorContainer, .onErrorContainer),
    (.inverseSurface, .inverseOnSurface), (.surface, .onSurface),
    (.surfaceVariant, .onSurfaceVariant), (.surfaceBright, .onSurface),
    (.surfaceContainer, .onSurface), (.surfaceContainerHigh, .onSurface),
    (.surfaceContainerHighest, .onSurface), (.surfaceContainerLow, .onSurface),
    (.surfaceContainerLowest, .onSurface), (.surfaceDim, .onSurface) ]

private theorem m3csCcf19Roles_sound :
    ∀ p ∈ m3csCcf19Roles, m3ContentRoleFor p.1 = some p.2 := by
  intro p hp
  simp only [m3csCcf19Roles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem m3csCcf19Roles_complete (bg fg : M3ColorRole) (h : m3ContentRoleFor bg = some fg) :
    (bg, fg) ∈ m3csCcf19Roles := by
  cases bg <;> simp only [m3ContentRoleFor] at h <;> try contradiction
  all_goals injection h with hfg; subst hfg; decide

private theorem m3csCcfLookup_mem (s : M3csColorScheme48) (fallback : UInt64)
    (hAgree : ∀ r1 r2 c1 c2 : M3ColorRole,
      m3ContentRoleFor r1 = some c1 → m3ContentRoleFor r2 = some c2 →
      s.toModel.colorOfRole r1 = s.toModel.colorOfRole r2 →
      s.toModel.colorOfRole c1 = s.toModel.colorOfRole c2)
    (bg fg : M3ColorRole) (hRole : m3ContentRoleFor bg = some fg)
    (pairs : List (M3ColorRole × M3ColorRole))
    (hSound : ∀ p ∈ pairs, m3ContentRoleFor p.1 = some p.2)
    (hMem : (bg, fg) ∈ pairs) :
    m3csCcfLookup s (s.toModel.colorOfRole bg) fallback pairs = s.toModel.colorOfRole fg := by
  induction pairs with
  | nil => simp at hMem
  | cons hd tl ih =>
    rcases hd with ⟨r, c⟩
    unfold m3csCcfLookup
    cases heq : (s.toModel.colorOfRole bg == s.toModel.colorOfRole r)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hMem with hhd | htl
      · injection hhd with hr hc
        subst hr
        simp at heq
      · exact ih (fun p hp => hSound p (List.mem_cons_of_mem _ hp)) htl
    · simp only [↓reduceIte]
      exact hAgree r bg c fg (hSound (r, c) (List.mem_cons_self ..)) hRole (beq_iff_eq.mp heq).symm

/-- Pure role-equivalence helper: whenever a scheme assigns compatible `on*` colors to equal
    container colors (trivially satisfied by every distinct-color Material You dynamic scheme AND
    by both M3 Light & Dark default schemes), `m3csContentColorFor48` matches `m3ContentRoleFor`! -/
theorem m3csContentColorFor48_role_equiv
    (s : M3csColorScheme48)
    (hAgree : ∀ r1 r2 c1 c2 : M3ColorRole,
      m3ContentRoleFor r1 = some c1 → m3ContentRoleFor r2 = some c2 →
      s.toModel.colorOfRole r1 = s.toModel.colorOfRole r2 →
      s.toModel.colorOfRole c1 = s.toModel.colorOfRole c2)
    (bg fg : M3ColorRole)
    (hRole : m3ContentRoleFor bg = some fg) :
    m3csContentColorFor48 s (s.toModel.colorOfRole bg) = s.toModel.colorOfRole fg :=
  m3csCcfLookup_mem s _ hAgree bg fg hRole m3csCcf19Roles m3csCcf19Roles_sound
    (m3csCcf19Roles_complete bg fg hRole)

/-- **Critical Bridge Theorem 5**: Executing real lifted `ColorSchemeKt.contentColorFor-4WTKRHQ(scheme, bgColor)`
    on ANY `M3ColorSchemeModel` (including Android Material You dynamic color schemes and both
    default Light & Dark schemes) for any role `bg` with `m3ContentRoleFor bg = some fg` returns
    `scheme.colorOfRole fg`! -/
theorem m3_contentColorFor_bytecode_equiv
    (s : M3csColorScheme48)
    (hAgree : ∀ r1 r2 c1 c2 : M3ColorRole,
      m3ContentRoleFor r1 = some c1 → m3ContentRoleFor r2 = some c2 →
      s.toModel.colorOfRole r1 = s.toModel.colorOfRole r2 →
      s.toModel.colorOfRole c1 = s.toModel.colorOfRole c2)
    (bg fg : M3ColorRole)
    (hRole : m3ContentRoleFor bg = some fg) :
    runJvm m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog
      (m3csInitState [(0, .heapRef 0), (1, .i64 (s.toModel.colorOfRole bg))] (m3csSchemeHeap s)) =
      some (.i64 (s.toModel.colorOfRole fg)) := by
  rw [m3_colorSchemeKt_contentColorFor_equiv s (s.toModel.colorOfRole bg)]
  rw [m3csContentColorFor48_role_equiv s hAgree bg fg hRole]

private def m3csSchemeRolesAgree (m : M3ColorSchemeModel) : Bool :=
  allM3ColorRoles.all fun r1 =>
    allM3ColorRoles.all fun r2 =>
      match m3ContentRoleFor r1, m3ContentRoleFor r2 with
      | some c1, some c2 =>
        if m.colorOfRole r1 == m.colorOfRole r2 then m.colorOfRole c1 == m.colorOfRole c2 else true
      | _, _ => true

private theorem m3csDefaultLight_rolesAgree : m3csSchemeRolesAgree m3DefaultLightColorScheme = true := by
  decide

private theorem m3csDefaultDark_rolesAgree : m3csSchemeRolesAgree m3DefaultDarkColorScheme = true := by
  decide

private theorem m3csSchemeRolesAgree_sound (m : M3ColorSchemeModel)
    (h : m3csSchemeRolesAgree m = true) :
    ∀ r1 r2 c1 c2 : M3ColorRole,
      m3ContentRoleFor r1 = some c1 → m3ContentRoleFor r2 = some c2 →
      m.colorOfRole r1 = m.colorOfRole r2 →
      m.colorOfRole c1 = m.colorOfRole c2 := by
  intro r1 r2 c1 c2 h1 h2 heq
  unfold m3csSchemeRolesAgree at h
  have hr1 := List.all_eq_true.mp h r1 (mem_allM3ColorRoles r1)
  have hr2 := List.all_eq_true.mp hr1 r2 (mem_allM3ColorRoles r2)
  rw [h1, h2] at hr2
  have hbeq : (m.colorOfRole r1 == m.colorOfRole r2) = true := beq_iff_eq.mpr heq
  simp only [hbeq, ↓reduceIte] at hr2
  exact beq_iff_eq.mp hr2

/-- **Critical Bridge Theorem 6 (End-to-End Desktop Light & Dark Bytecode → Exact WCAG 2.1 AA)**:
    For BOTH `darkTheme = false` (Light) and `darkTheme = true` (Dark), executing real lifted
    `ColorSchemeKt.lightColorScheme-_VG5OTI$default` / `darkColorScheme-_VG5OTI$default` to
    construct the real `ColorScheme` on `JvmHeap` and then executing real lifted
    `ColorSchemeKt.contentColorFor-4WTKRHQ` on that exact heap `ColorScheme` for ANY container
    role `bg : M3ColorRole` (`m3ContentRoleFor bg = some fg`) yields a concrete foreground color
    `fgBits` such that `(fgBits, bgBits)` meets exact WCAG 2.1 AA contrast for ALL font sizes
    `fontSizeSp : Nat` and weights `isBold : Bool`! -/
theorem m3_desktop_light_and_dark_bytecode_wcagAA
    (darkTheme : Bool) (inp : M3csColorScheme48)
    (bg fg : M3ColorRole) (hRole : m3ContentRoleFor bg = some fg)
    (fontSizeSp : Nat) (isBold : Bool) :
    let prog := if darkTheme then ColorSchemeKt_darkColorScheme__VG5OTI_default_prog
                else ColorSchemeKt_lightColorScheme__VG5OTI_default_prog
    let bgBits := (m3DefaultColorScheme darkTheme).colorOfRole bg
    ∃ endSt fgBits,
      runJvmRes m3csHooks 1200 prog
        (m3csInitState (m3csFactorySlots48 inp ++ [(96, .i32 0xFFFFFFFF), (97, .i32 0xFFFF), (98, .null)])) =
        some (.heapRef 0, endSt) ∧
      runJvm m3csBaseHooks 260 ColorSchemeKt_contentColorFor_prog
        (m3csInitState [(0, .heapRef 0), (1, .i64 bgBits)] endSt.jvmHeap) =
        some (.i64 fgBits) ∧
      wcagAAMeets (composeColorToRgba fgBits) (composeColorToRgba bgBits) fontSizeSp isBold = true := by
  intro prog bgBits
  cases darkTheme
  · have hBuild := m3_colorSchemeKt_lightColorScheme_default_equiv inp 0xFFFFFFFF 0xFFFF
    rcases hBuild with ⟨endSt, hrun, hHeap, _⟩
    have hMask : m3csApplyFactoryMask48 inp m3csDefaultLightScheme48 0xFFFFFFFF 0xFFFF =
        m3csDefaultLightScheme48 := rfl
    rw [hMask] at hHeap
    refine ⟨endSt, m3DefaultLightColorScheme.colorOfRole fg, hrun, ?_, ?_⟩
    · rw [hHeap]
      exact m3_contentColorFor_bytecode_equiv m3csDefaultLightScheme48
        (m3csSchemeRolesAgree_sound m3DefaultLightColorScheme m3csDefaultLight_rolesAgree)
        bg fg hRole
    · exact m3DefaultColorScheme_roleCompatible_wcagAA false bg fg
        (m3ContentRoleFor_compatible bg fg hRole) fontSizeSp isBold
  · have hBuild := m3_colorSchemeKt_darkColorScheme_default_equiv inp 0xFFFFFFFF 0xFFFF
    rcases hBuild with ⟨endSt, hrun, hHeap, _⟩
    have hMask : m3csApplyFactoryMask48 inp m3csDefaultDarkScheme48 0xFFFFFFFF 0xFFFF =
        m3csDefaultDarkScheme48 := rfl
    rw [hMask] at hHeap
    refine ⟨endSt, m3DefaultDarkColorScheme.colorOfRole fg, hrun, ?_, ?_⟩
    · rw [hHeap]
      exact m3_contentColorFor_bytecode_equiv m3csDefaultDarkScheme48
        (m3csSchemeRolesAgree_sound m3DefaultDarkColorScheme m3csDefaultDark_rolesAgree)
        bg fg hRole
    · exact m3DefaultColorScheme_roleCompatible_wcagAA true bg fg
        (m3ContentRoleFor_compatible bg fg hRole) fontSizeSp isBold

end ExternalDeps.KotlinJvmVerification
