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
import AnchorsSliderJvmSemantics
import KotlinJvmBytecode
import models.SliderAndAnchorsModel
import proofs.KotlinJvmEquiv.LabeledSliderHelpers

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.SliderAndAnchorsModel
open UiMobile.AnchorsSliderJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Flat O(1) prefix local-variable table falling back to `rest` for indices `≥ n`.
    Breaks the nested `Jvm.setLocal` closure chain between execution phases without needing
    any assumption about uninitialized slots `k ≥ n`. -/
def prefixLocals {α : Type} (n : Nat) (f rest : Nat → α) (k : Nat) : α :=
  if k < n then f k else rest k

theorem eq_prefixLocals_of_map_range {α : Type} (n : Nat) (locs f : Nat → α)
    (h : (List.range n).map locs = (List.range n).map f) :
    locs = prefixLocals n f locs := by
  funext k
  unfold prefixLocals
  split
  · rename_i hk
    have h1 := congrArg (fun l => l[k]?) h
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at h1
    exact h1
  · rfl

def labeledSliderGenericInitState
    (label : String) (v rStart rEnd : Float32) (enabled hasOnFinished : Bool) (colorsTag : String)
    (hp : LabeledSliderHeap :=
      { lambdas := [(0, ("onValueChange", [])), (1, (lsLam4Sig, [.str label])), (2, (csLam199Sig, []))],
        nextLambdaId := 3, user := default })
    (jh : Jvm.JvmHeap LabeledSliderExt := {}) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  initComposeState
    [(0, .str label), (1, .ext (.user (.boxedFloat v))), (2, .ext (.lambda "onValueChange" 0 1)),
     (3, .ext (.user (.closedFloatRange rStart rEnd))), (4, .ext (.user .identityBijection)),
     (5, .ext (.modifier [])), (6, .i32 (if enabled then 1 else 0)), (7, .i32 0),
     (8, finArg), (9, .ext .interactionSource), (10, .ext (.user (.sliderColors colorsTag))),
     (11, .ext (.composableLambda 1480122310 lsLam4Sig 1 2)),
     (12, .ext (.composableLambda 1992538633 csLam199Sig 2 2)),
     (13, .ext .composer), (14, .i32 0), (15, .i32 0), (16, .i32 0)]
    hp jh

/-- Flat O(1) local-variable table for slots `0..41` at PC 650 of `LabeledSlider_1_prog`. -/
private def genericLocsAt650 (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) : Nat → LabeledSliderVal
  | 0 => .str label
  | 1 => .ext (.user (.boxedFloat v))
  | 2 => .ext (.lambda "onValueChange" 0 1)
  | 3 => .ext (.user (.closedFloatRange rStart rEnd))
  | 4 => .ext (.user .identityBijection)
  | 5 => .ext (.modifier [])
  | 6 => .i32 (if enabled then 1 else 0)
  | 8 => if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  | 9 => .ext .interactionSource
  | 10 => .ext (.user (.sliderColors colorsTag))
  | 11 => .ext (.composableLambda 1480122310 lsLam4Sig 1 2)
  | 12 => .ext (.composableLambda 1992538633 csLam199Sig 2 2)
  | 13 => .ext .composer
  | 17 => .i32 613566756
  | 18 => .i32 292
  | 19 => .heapRef 1
  | 20 => .f32 v
  | 21 => .ext (.user (.closedFloatRange rStart rEnd))
  | 22 => .ext (.modifier [])
  | 23 => .ext (.arrangement "Top")
  | 24 => .ext (.alignment "Start")
  | 25 => .ext .composer
  | 26 => .i32 4
  | 28 => .ext (.measurePolicy "Column")
  | 29 => .ext (.modifier [])
  | 30 => .ext (.measurePolicy "Column")
  | 31 => .ext .composer
  | 32 => .i32 32
  | 35 => .ext .compositionLocalMap
  | 36 => .ext (.modifier [])
  | 37 => .ext .composeUiNodeConstructor
  | 38 => .ext .composer
  | 41 => .ext .composer
  | _ => .i32 0

private def genericStateAt650 (rest : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  let grpKey : Int32 := -1072020276
  let slots : List LabeledSliderVal :=
    [.str label, .ext (.user (.boxedFloat v)), .ext (.lambda "onValueChange" 0 1),
     .ext (.user (.closedFloatRange rStart rEnd)), .ext (.user .identityBijection),
     .ext (.modifier []), .i32 (if enabled then 1 else 0), .i32 0,
     finArg, .ext .interactionSource, .ext (.user (.sliderColors colorsTag)),
     .ext (.composableLambda 1480122310 lsLam4Sig 1 2),
     .ext (.composableLambda 1992538633 csLam199Sig 2 2),
     .heapRef 1]
  let comp : Compose.ComposerModel LabeledSliderVal :=
    { inserting := true
      groups := [{ path := [(0, grpKey)], key := grpKey, slots := slots }]
      groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                       cursor := 14, nextChildOrdinal := 0, savedCursor := 0, savedNextChildOrdinal := 0,
                       lastReadIdx? := none, inDefaults := false, skipped := false, prevInserting := true }]
      topChildOrdinal := 1 }
  let jh : Jvm.JvmHeap LabeledSliderExt := (allocBoxedFloatList {} []).2
  let hp : LabeledSliderHeap :=
    { composer := comp
      frameStack := [{ kind := "Column", mods := [], children := [], reused := false }]
      lambdas := [(0, ("onValueChange", [])), (1, (lsLam4Sig, [.str label])), (2, (csLam199Sig, []))]
      nextLambdaId := 3
      user := default }
  ⟨650, [], prefixLocals 42 (genericLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag) rest, jh, hp⟩

/-- Flat O(1) local-variable table for slots `0..89` at PC 1062 of `LabeledSlider_1_prog`. -/
private def genericLocsAt1062 (rest : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) : Nat → LabeledSliderVal
  | 42 => rest 42
  | 44 => .ext .composer
  | 46 => .i32 6
  | 47 => .ext .composer
  | 48 => .ext .columnScope
  | 50 => .ext (.alignment "Center")
  | 51 => .ext (.alignment "Center")
  | 53 => .ext .composer
  | 54 => .i32 48
  | 56 => .ext (.modifier [.custom "progressSemantics" [Nat.repr v.toBits.toNat, formatSliderFloatRange rStart rEnd, "0"]])
  | 57 => .ext (.measurePolicy "Box")
  | 58 => .ext (.modifier [.custom "progressSemantics" [Nat.repr v.toBits.toNat, formatSliderFloatRange rStart rEnd, "0"],
                           .clearAndSetSemantics lsLam800Sig])
  | 59 => .ext (.modifier [.custom "progressSemantics" [Nat.repr v.toBits.toNat, formatSliderFloatRange rStart rEnd, "0"],
                           .clearAndSetSemantics lsLam800Sig])
  | 60 => .ext (.measurePolicy "Box")
  | 61 => .ext .composer
  | 65 => .ext .compositionLocalMap
  | 66 => .ext (.modifier [.custom "progressSemantics" [Nat.repr v.toBits.toNat, formatSliderFloatRange rStart rEnd, "0"],
                           .clearAndSetSemantics lsLam800Sig])
  | 67 => .ext .composeUiNodeConstructor
  | 68 => .ext .composer
  | 71 => .ext .composer
  | 74 => .ext .composer
  | 76 => .i32 6
  | 77 => .ext .composer
  | 78 => .ext .boxScope
  | 80 => .ext .composer
  | 81 => .i32 1
  | 83 => .ext .composerEmpty
  | 85 => .f32 v
  | 87 => .ext (.lambda lsLam8100Sig 4 1)
  | 88 => .ext (.lambda lsLam8100Sig 4 1)
  | 89 => .ext (.lambda lsLam8100Sig 4 1)
  | k => genericLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag k

private def genericStateAt1062 (rest rest2 : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  let grpKey : Int32 := -1072020276
  let boxMods : List ModAttr :=
    [.custom "progressSemantics" [Nat.repr v.toBits.toNat, formatSliderFloatRange rStart rEnd, "0"],
     .clearAndSetSemantics lsLam800Sig]
  let slots : List LabeledSliderVal :=
    [.str label, .ext (.user (.boxedFloat v)), .ext (.lambda "onValueChange" 0 1),
     .ext (.user (.closedFloatRange rStart rEnd)), .ext (.user .identityBijection),
     .ext (.modifier []), .i32 (if enabled then 1 else 0), .i32 0,
     finArg, .ext .interactionSource, .ext (.user (.sliderColors colorsTag)),
     .ext (.composableLambda 1480122310 lsLam4Sig 1 2),
     .ext (.composableLambda 1992538633 csLam199Sig 2 2),
     .heapRef 1,
     .ext (.user (.closedFloatRange rStart rEnd)), .heapRef 1, .f32 v,
     .ext (.lambda lsLam800Sig 3 1),
     .ext (.lambda lsLam8100Sig 4 1)]
  let comp : Compose.ComposerModel LabeledSliderVal :=
    { inserting := true
      groups := [{ path := [(0, grpKey)], key := grpKey, slots := slots }]
      groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                       cursor := 19, nextChildOrdinal := 0, savedCursor := 0, savedNextChildOrdinal := 0,
                       lastReadIdx? := none, inDefaults := false, skipped := false, prevInserting := true }]
      topChildOrdinal := 1 }
  let jh : Jvm.JvmHeap LabeledSliderExt := (allocBoxedFloatList {} []).2
  let hp : LabeledSliderHeap :=
    { composer := comp
      frameStack :=
        [{ kind := "Box", mods := boxMods, children := [], reused := false },
         { kind := "Column", mods := [], children := [.text label [.fillMaxWidth none]], reused := false }]
      lambdas :=
        [(4, (lsLam8100Sig, [.ext (.lambda "onValueChange" 0 1), .ext (.user .identityBijection)])),
         (3, (lsLam800Sig, [.str label, .ext (.user (.closedFloatRange rStart rEnd)), .i32 0, .heapRef 1,
                            .f32 v, .ext (.user .identityBijection), .ext (.lambda "onValueChange" 0 1)])),
         (0, ("onValueChange", [])), (1, (lsLam4Sig, [.str label])), (2, (csLam199Sig, []))]
      nextLambdaId := 5
      user := default }
  let stk : List LabeledSliderVal :=
    [.i32 128, .i32 68306944, .ext .composer, .i32 (if enabled then 1 else 0), .null,
     .ext (.user (.sliderColors colorsTag)), .ext .interactionSource, finArg, .i32 0,
     .ext (.user (.closedFloatRange rStart rEnd)), .ext (.lambda lsLam8100Sig 4 1), .f32 v]
  ⟨1062, stk, prefixLocals 90 (genericLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag) rest2, jh, hp⟩

private theorem generic_0_to_650 (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    ∃ rest,
      stepFastUntil labeledSliderGenericHooks 650 1500 LabeledSliderKt_LabeledSlider_1_prog 0
        LabeledSliderKt_LabeledSlider_1_prog
        (labeledSliderGenericInitState label v rStart rEnd enabled hasOnFinished colorsTag) =
      some (1008, LabeledSliderKt_LabeledSlider_1_prog.drop 650,
        genericStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag) := by
  let exp := genericStateAt650 (fun _ => .i32 0) label v rStart rEnd enabled hasOnFinished colorsTag
  have hProj :
      (stepFastUntil labeledSliderGenericHooks 650 1500 LabeledSliderKt_LabeledSlider_1_prog 0
          LabeledSliderKt_LabeledSlider_1_prog
          (labeledSliderGenericInitState label v rStart rEnd enabled hasOnFinished colorsTag)).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          (List.range 42).map p.2.2.locals)) =
      some (1008, LabeledSliderKt_LabeledSlider_1_prog.drop 650, exp.pc, exp.stack, exp.jvmHeap, exp.heap,
        (List.range 42).map (genericLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag)) := rfl
  cases hs : stepFastUntil labeledSliderGenericHooks 650 1500 LabeledSliderKt_LabeledSlider_1_prog 0
      LabeledSliderKt_LabeledSlider_1_prog
      (labeledSliderGenericInitState label v rStart rEnd enabled hasOnFinished colorsTag) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, hpc, hstk, hjh, hhp, hlocs⟩
      have hL := eq_prefixLocals_of_map_range 42 locs
        (genericLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag) hlocs
      refine ⟨locs, ?_⟩
      congr 1; congr 1; congr 1
      cases hpc; cases hstk; cases hjh; cases hhp
      change (⟨650, [], locs, exp.jvmHeap, exp.heap⟩ : Jvm.JvmState LabeledSliderExt LabeledSliderHeap) =
        ⟨650, [], prefixLocals 42 (genericLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag) locs,
          exp.jvmHeap, exp.heap⟩
      rw [← hL]

set_option maxHeartbeats 1200000 in
private theorem generic_650_to_1062 (rest : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    ∃ rest2,
      stepFastUntil labeledSliderGenericHooks 1062 1008 LabeledSliderKt_LabeledSlider_1_prog 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        (genericStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag) =
      some (631, LabeledSliderKt_LabeledSlider_1_prog.drop 1062,
        genericStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag) := by
  let exp := genericStateAt1062 rest rest label v rStart rEnd enabled hasOnFinished colorsTag
  have hProj :
      (stepFastUntil labeledSliderGenericHooks 1062 1008 LabeledSliderKt_LabeledSlider_1_prog 650
          (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
          (genericStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag)).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          (List.range 90).map p.2.2.locals)) =
      some (631, LabeledSliderKt_LabeledSlider_1_prog.drop 1062, exp.pc, exp.stack, exp.jvmHeap, exp.heap,
        (List.range 90).map (genericLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag)) := rfl
  cases hs : stepFastUntil labeledSliderGenericHooks 1062 1008 LabeledSliderKt_LabeledSlider_1_prog 650
      (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
      (genericStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, hpc, hstk, hjh, hhp, hlocs⟩
      have hL := eq_prefixLocals_of_map_range 90 locs
        (genericLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag) hlocs
      refine ⟨locs, ?_⟩
      congr 1; congr 1; congr 1
      cases hpc; cases hstk; cases hjh; cases hhp
      change (⟨1062, exp.stack, locs, exp.jvmHeap, exp.heap⟩ : Jvm.JvmState LabeledSliderExt LabeledSliderHeap) =
        ⟨1062, exp.stack, prefixLocals 90 (genericLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag) locs,
          exp.jvmHeap, exp.heap⟩
      rw [← hL]

private theorem generic_1062_to_end_ff (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32) (colorsTag : String) :
    (Jvm.runJvmResFast labeledSliderGenericHooks 631 LabeledSliderKt_LabeledSlider_1_prog 1062
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
        (genericStateAt1062 rest rest2 label v rStart rEnd false false colorsTag)).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.skipped, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit,
      labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 false false
        lsLam8100Sig lsLam800Sig colorsTag,
      false, true) := rfl

private theorem generic_1062_to_end_ft (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32) (colorsTag : String) :
    (Jvm.runJvmResFast labeledSliderGenericHooks 631 LabeledSliderKt_LabeledSlider_1_prog 1062
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
        (genericStateAt1062 rest rest2 label v rStart rEnd false true colorsTag)).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.skipped, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit,
      labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 false true
        lsLam8100Sig lsLam800Sig colorsTag,
      false, true) := rfl

private theorem generic_1062_to_end_tf (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32) (colorsTag : String) :
    (Jvm.runJvmResFast labeledSliderGenericHooks 631 LabeledSliderKt_LabeledSlider_1_prog 1062
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
        (genericStateAt1062 rest rest2 label v rStart rEnd true false colorsTag)).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.skipped, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit,
      labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 true false
        lsLam8100Sig lsLam800Sig colorsTag,
      false, true) := rfl

private theorem generic_1062_to_end_tt (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32) (colorsTag : String) :
    (Jvm.runJvmResFast labeledSliderGenericHooks 631 LabeledSliderKt_LabeledSlider_1_prog 1062
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
        (genericStateAt1062 rest rest2 label v rStart rEnd true true colorsTag)).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.skipped, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit,
      labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 true true
        lsLam8100Sig lsLam800Sig colorsTag,
      false, true) := rfl

private theorem generic_1062_to_end (rest rest2 : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    (Jvm.runJvmResFast labeledSliderGenericHooks 631 LabeledSliderKt_LabeledSlider_1_prog 1062
        (LabeledSliderKt_LabeledSlider_1_prog.drop 1062)
        (genericStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag)).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.skipped, p.2.heap.updateScopeLambda.isSome)) =
    some (.unit,
      labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 enabled hasOnFinished
        lsLam8100Sig lsLam800Sig colorsTag,
      false, true) := by
  cases enabled with
  | false =>
    cases hasOnFinished with
    | false => exact generic_1062_to_end_ff rest rest2 label v rStart rEnd colorsTag
    | true => exact generic_1062_to_end_ft rest rest2 label v rStart rEnd colorsTag
  | true =>
    cases hasOnFinished with
    | false => exact generic_1062_to_end_tf rest rest2 label v rStart rEnd colorsTag
    | true => exact generic_1062_to_end_tt rest rest2 label v rStart rEnd colorsTag

/-- Generic `LabeledSlider<T>` (`LabeledSlider_1_prog`) emits the exact `labeledSliderUi` tree
    (`Column` -> `Text(label, fillMaxWidth)` + `Box(progressSemantics, clearAndSetSemantics)` ->
    `PlatformSlider` + padded `24.dp` overlay `Box`) universally over symbolic `label`, `v`,
    `rStart`, `rEnd`, `enabled`, `hasOnFinished`, and `colorsTag`, executing real lifted
    `stepsToTickFractions`, `toSlider` (value & range), `lambda$4`, and `ComposableSingletons` overlay. -/
theorem labeledSlider_generic_ui_equiv (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    ∃ endSt,
      Jvm.runJvmRes labeledSliderGenericHooks 1500 LabeledSliderKt_LabeledSlider_1_prog
        (labeledSliderGenericInitState label v rStart rEnd enabled hasOnFinished colorsTag) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 enabled hasOnFinished
          lsLam8100Sig lsLam800Sig colorsTag ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  rcases generic_0_to_650 label v rStart rEnd enabled hasOnFinished colorsTag with ⟨rest, h1⟩
  rcases generic_650_to_1062 rest label v rStart rEnd enabled hasOnFinished colorsTag with ⟨rest2, h2⟩
  have hrun :
      (Jvm.runJvmResFast labeledSliderGenericHooks 1500 LabeledSliderKt_LabeledSlider_1_prog 0
          LabeledSliderKt_LabeledSlider_1_prog
          (labeledSliderGenericInitState label v rStart rEnd enabled hasOnFinished colorsTag)).map
        (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.skipped, p.2.heap.updateScopeLambda.isSome)) =
      some (.unit,
        labeledSliderUi [] [.text label [.fillMaxWidth none]] [] v rStart rEnd 0 enabled hasOnFinished
          lsLam8100Sig lsLam800Sig colorsTag,
        false, true) := by
    rw [runJvmResFast_of_stepFastUntil labeledSliderGenericHooks 650 1500 _ 0 _ _ _ _ _ h1]
    rw [runJvmResFast_of_stepFastUntil labeledSliderGenericHooks 1062 1008 _ 650 _ _ _ _ _ h2]
    exact generic_1062_to_end rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag
  cases hr : Jvm.runJvmResFast labeledSliderGenericHooks 1500 LabeledSliderKt_LabeledSlider_1_prog 0
      LabeledSliderKt_LabeledSlider_1_prog
      (labeledSliderGenericInitState label v rStart rEnd enabled hasOnFinished colorsTag) with
  | none => simp [hr] at hrun
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, hn, _, hu⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hr, hn, hu⟩

end UiMobile.KotlinJvmVerification
