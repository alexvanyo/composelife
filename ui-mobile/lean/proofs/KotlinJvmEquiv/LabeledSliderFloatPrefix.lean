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
import proofs.KotlinJvmEquiv.LabeledSliderUi

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.SliderAndAnchorsModel
open UiMobile.AnchorsSliderJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def labeledSliderFloatInitState
    (label : String) (v rStart rEnd : Float32) (enabled hasOnFinished : Bool) (colorsTag : String)
    (hp : LabeledSliderHeap :=
      { lambdas := [(0, ("onValueChange", [])), (1, (lsLam1Sig, [.str label])), (2, (csLam425Sig, []))],
        nextLambdaId := 3, user := default })
    (jh : Jvm.JvmHeap LabeledSliderExt := {}) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  initComposeState
    [(0, .str label), (1, .f32 v), (2, .ext (.lambda "onValueChange" 0 1)),
     (3, .ext (.modifier [])), (4, .i32 (if enabled then 1 else 0)),
     (5, .ext (.user (.closedFloatRange rStart rEnd))), (6, .ext (.user .identityBijection)),
     (7, .i32 0), (8, finArg), (9, .ext .interactionSource), (10, .ext (.user (.sliderColors colorsTag))),
     (11, .ext (.composableLambda 3006051544 lsLam1Sig 1 2)),
     (12, .ext (.composableLambda 3869198581 csLam425Sig 2 2)),
     (13, .ext .composer), (14, .i32 0), (15, .i32 0), (16, .i32 0)]
    hp jh

def labeledSliderFloatInnerArgs (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) : List LabeledSliderVal :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  [.str label, .ext (.user (.boxedFloat v)), .ext (.lambda "onValueChange" 0 1),
   .ext (.user (.closedFloatRange rStart rEnd)), .ext (.user .identityBijection),
   .ext (.modifier []), .i32 (if enabled then 1 else 0), .i32 0, finArg,
   .ext .interactionSource, .ext (.user (.sliderColors colorsTag)),
   .ext (.composableLambda 3006051544 lsLam1Sig 1 2),
   .ext (.composableLambda 3869198581 csLam425Sig 2 2),
   .ext .composer, .i32 613566756, .i32 292, .i32 0]

def labeledSliderFloatInnerSlots (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) : List (Nat × LabeledSliderVal) :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  [(0, .str label), (1, .ext (.user (.boxedFloat v))), (2, .ext (.lambda "onValueChange" 0 1)),
   (3, .ext (.user (.closedFloatRange rStart rEnd))), (4, .ext (.user .identityBijection)),
   (5, .ext (.modifier [])), (6, .i32 (if enabled then 1 else 0)), (7, .i32 0), (8, finArg),
   (9, .ext .interactionSource), (10, .ext (.user (.sliderColors colorsTag))),
   (11, .ext (.composableLambda 3006051544 lsLam1Sig 1 2)),
   (12, .ext (.composableLambda 3869198581 csLam425Sig 2 2)),
   (13, .ext .composer), (14, .i32 613566756), (15, .i32 292), (16, .i32 0)]

theorem argsToLocalSlots_floatInner (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    argsToLocalSlots (labeledSliderFloatInnerArgs label v rStart rEnd enabled hasOnFinished colorsTag) =
      labeledSliderFloatInnerSlots label v rStart rEnd enabled hasOnFinished colorsTag := by
  cases hasOnFinished <;> rfl

def floatOuterGroup (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) : Compose.GroupEntry LabeledSliderVal :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  let outerKey : Int32 := 319634578
  { path := [(0, outerKey)]
    key := outerKey
    slots :=
      [.str label, .f32 v, .ext (.lambda "onValueChange" 0 1), .ext (.modifier []),
       .i32 (if enabled then 1 else 0), .ext (.user (.closedFloatRange rStart rEnd)),
       .ext (.user .identityBijection), .i32 0, finArg, .ext .interactionSource,
       .ext (.user (.sliderColors colorsTag)),
       .ext (.composableLambda 3006051544 lsLam1Sig 1 2),
       .ext (.composableLambda 3869198581 csLam425Sig 2 2)] }

def floatLocsAt547 (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) : Nat → LabeledSliderVal
  | 0 => .str label
  | 1 => .f32 v
  | 2 => .ext (.lambda "onValueChange" 0 1)
  | 3 => .ext (.modifier [])
  | 4 => .i32 (if enabled then 1 else 0)
  | 5 => .ext (.user (.closedFloatRange rStart rEnd))
  | 6 => .ext (.user .identityBijection)
  | 8 => if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  | 9 => .ext .interactionSource
  | 10 => .ext (.user (.sliderColors colorsTag))
  | 11 => .ext (.composableLambda 3006051544 lsLam1Sig 1 2)
  | 12 => .ext (.composableLambda 3869198581 csLam425Sig 2 2)
  | 13 => .ext .composer
  | 17 => .i32 613566756
  | 18 => .i32 292
  | _ => .i32 0

def floatHeapAt547 (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) : LabeledSliderHeap :=
  let outerKey : Int32 := 319634578
  { composer :=
      { inserting := true
        groups := [floatOuterGroup label v rStart rEnd enabled hasOnFinished colorsTag]
        groupStack := [{ path := [(0, outerKey)], key := outerKey, kind := .restart,
                         cursor := 13, nextChildOrdinal := 0, savedCursor := 0, savedNextChildOrdinal := 0,
                         lastReadIdx? := none, inDefaults := false, skipped := false, prevInserting := true }]
        topChildOrdinal := 1 }
    lambdas := [(0, ("onValueChange", [])), (1, (lsLam1Sig, [.str label])), (2, (csLam425Sig, []))]
    nextLambdaId := 3
    user := default }

def floatStateAt547 (rest0 : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  ⟨547,
   (labeledSliderFloatInnerArgs label v rStart rEnd enabled hasOnFinished colorsTag).reverse,
   prefixLocals 19 (floatLocsAt547 label v rStart rEnd enabled hasOnFinished colorsTag) rest0,
   {},
   floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag⟩

def floatInnerLocsAt650 (label : String) (v rStart rEnd : Float32)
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
  | 11 => .ext (.composableLambda 3006051544 lsLam1Sig 1 2)
  | 12 => .ext (.composableLambda 3869198581 csLam425Sig 2 2)
  | 13 => .ext .composer
  | 14 => .i32 613566756
  | 15 => .i32 292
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

def floatInnerStateAt650 (rest : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  let outerKey : Int32 := 319634578
  let innerKey : Int32 := -1072020276
  let innerPath : Compose.GroupPath := [(0, innerKey), (0, outerKey)]
  let comp : Compose.ComposerModel LabeledSliderVal :=
    { inserting := true
      groups :=
        [floatOuterGroup label v rStart rEnd enabled hasOnFinished colorsTag,
         { path := innerPath, key := innerKey, slots := [.heapRef 1] }]
      groupStack :=
        [{ path := innerPath, key := innerKey, kind := .restart,
           cursor := 1, nextChildOrdinal := 0, savedCursor := 0, savedNextChildOrdinal := 0,
           lastReadIdx? := none, inDefaults := false, skipped := false, prevInserting := true },
         { path := [(0, outerKey)], key := outerKey, kind := .restart,
           cursor := 13, nextChildOrdinal := 1, savedCursor := 0, savedNextChildOrdinal := 0,
           lastReadIdx? := none, inDefaults := false, skipped := false, prevInserting := true }]
      topChildOrdinal := 1 }
  let jh : Jvm.JvmHeap LabeledSliderExt := (allocBoxedFloatList {} []).2
  let hp : LabeledSliderHeap :=
    { composer := comp
      frameStack := [{ kind := "Column", mods := [], children := [], reused := false }]
      lambdas := [(0, ("onValueChange", [])), (1, (lsLam1Sig, [.str label])), (2, (csLam425Sig, []))]
      nextLambdaId := 3
      user := default }
  ⟨650, [], prefixLocals 42 (floatInnerLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag) rest, jh, hp⟩

def floatInnerLocsAt1062 (rest : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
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
  | k => floatInnerLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag k

def floatInnerStateAt1062 (rest rest2 : Nat → LabeledSliderVal) (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    Jvm.JvmState LabeledSliderExt LabeledSliderHeap :=
  let finArg : LabeledSliderVal := if hasOnFinished then .ext (.lambda "onFinished" 0 0) else .null
  let outerKey : Int32 := 319634578
  let innerKey : Int32 := -1072020276
  let innerPath : Compose.GroupPath := [(0, innerKey), (0, outerKey)]
  let boxMods : List ModAttr :=
    [.custom "progressSemantics" [Nat.repr v.toBits.toNat, formatSliderFloatRange rStart rEnd, "0"],
     .clearAndSetSemantics lsLam800Sig]
  let innerSlots : List LabeledSliderVal :=
    [.heapRef 1,
     .ext (.user (.closedFloatRange rStart rEnd)), .heapRef 1, .f32 v,
     .ext (.lambda lsLam800Sig 3 1),
     .ext (.lambda lsLam8100Sig 4 1)]
  let comp : Compose.ComposerModel LabeledSliderVal :=
    { inserting := true
      groups :=
        [floatOuterGroup label v rStart rEnd enabled hasOnFinished colorsTag,
         { path := innerPath, key := innerKey, slots := innerSlots }]
      groupStack :=
        [{ path := innerPath, key := innerKey, kind := .restart,
           cursor := 6, nextChildOrdinal := 0, savedCursor := 0, savedNextChildOrdinal := 0,
           lastReadIdx? := none, inDefaults := false, skipped := false, prevInserting := true },
         { path := [(0, outerKey)], key := outerKey, kind := .restart,
           cursor := 13, nextChildOrdinal := 1, savedCursor := 0, savedNextChildOrdinal := 0,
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
         (0, ("onValueChange", [])), (1, (lsLam1Sig, [.str label])), (2, (csLam425Sig, []))]
      nextLambdaId := 5
      user := default }
  let stk : List LabeledSliderVal :=
    [.i32 128, .i32 68306944, .ext .composer, .i32 (if enabled then 1 else 0), .null,
     .ext (.user (.sliderColors colorsTag)), .ext .interactionSource, finArg, .i32 0,
     .ext (.user (.closedFloatRange rStart rEnd)), .ext (.lambda lsLam8100Sig 4 1), .f32 v]
  ⟨1062, stk, prefixLocals 90 (floatInnerLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag) rest2, jh, hp⟩

theorem float_0_to_547 (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    ∃ rest0,
      stepFastUntil labeledSliderFloatHooks 547 800 LabeledSliderKt_LabeledSlider_prog 0
        LabeledSliderKt_LabeledSlider_prog
        (labeledSliderFloatInitState label v rStart rEnd enabled hasOnFinished colorsTag) =
      some (427, LabeledSliderKt_LabeledSlider_prog.drop 547,
        floatStateAt547 rest0 label v rStart rEnd enabled hasOnFinished colorsTag) := by
  let exp := floatStateAt547 (fun _ => .i32 0) label v rStart rEnd enabled hasOnFinished colorsTag
  have hProj :
      (stepFastUntil labeledSliderFloatHooks 547 800 LabeledSliderKt_LabeledSlider_prog 0
          LabeledSliderKt_LabeledSlider_prog
          (labeledSliderFloatInitState label v rStart rEnd enabled hasOnFinished colorsTag)).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          (List.range 19).map p.2.2.locals)) =
      some (427, LabeledSliderKt_LabeledSlider_prog.drop 547, exp.pc, exp.stack, exp.jvmHeap, exp.heap,
        (List.range 19).map (floatLocsAt547 label v rStart rEnd enabled hasOnFinished colorsTag)) := rfl
  cases hs : stepFastUntil labeledSliderFloatHooks 547 800 LabeledSliderKt_LabeledSlider_prog 0
      LabeledSliderKt_LabeledSlider_prog
      (labeledSliderFloatInitState label v rStart rEnd enabled hasOnFinished colorsTag) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, hpc, hstk, hjh, hhp, hlocs⟩
      have hL := eq_prefixLocals_of_map_range 19 locs
        (floatLocsAt547 label v rStart rEnd enabled hasOnFinished colorsTag) hlocs
      refine ⟨locs, ?_⟩
      congr 1; congr 1; congr 1
      cases hpc; cases hstk; cases hjh; cases hhp
      change (⟨547, exp.stack, locs, exp.jvmHeap, exp.heap⟩ : Jvm.JvmState LabeledSliderExt LabeledSliderHeap) =
        ⟨547, exp.stack, prefixLocals 19 (floatLocsAt547 label v rStart rEnd enabled hasOnFinished colorsTag) locs,
          exp.jvmHeap, exp.heap⟩
      rw [← hL]

theorem float_inner_0_to_650 (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    ∃ rest,
      stepFastUntil labeledSliderGenericHooks 650 1500 LabeledSliderKt_LabeledSlider_1_prog 0
        LabeledSliderKt_LabeledSlider_1_prog
        (Jvm.initJvmState (labeledSliderFloatInnerSlots label v rStart rEnd enabled hasOnFinished colorsTag)
          (.i32 0) (floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag) {}) =
      some (1144, LabeledSliderKt_LabeledSlider_1_prog.drop 650,
        floatInnerStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag) := by
  let exp := floatInnerStateAt650 (fun _ => .i32 0) label v rStart rEnd enabled hasOnFinished colorsTag
  have hProj :
      (stepFastUntil labeledSliderGenericHooks 650 1500 LabeledSliderKt_LabeledSlider_1_prog 0
          LabeledSliderKt_LabeledSlider_1_prog
          (Jvm.initJvmState (labeledSliderFloatInnerSlots label v rStart rEnd enabled hasOnFinished colorsTag)
            (.i32 0) (floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag) {})).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          (List.range 42).map p.2.2.locals)) =
      some (1144, LabeledSliderKt_LabeledSlider_1_prog.drop 650, exp.pc, exp.stack, exp.jvmHeap, exp.heap,
        (List.range 42).map (floatInnerLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag)) := rfl
  cases hs : stepFastUntil labeledSliderGenericHooks 650 1500 LabeledSliderKt_LabeledSlider_1_prog 0
      LabeledSliderKt_LabeledSlider_1_prog
      (Jvm.initJvmState (labeledSliderFloatInnerSlots label v rStart rEnd enabled hasOnFinished colorsTag)
        (.i32 0) (floatHeapAt547 label v rStart rEnd enabled hasOnFinished colorsTag) {}) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, hpc, hstk, hjh, hhp, hlocs⟩
      have hL := eq_prefixLocals_of_map_range 42 locs
        (floatInnerLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag) hlocs
      refine ⟨locs, ?_⟩
      congr 1; congr 1; congr 1
      cases hpc; cases hstk; cases hjh; cases hhp
      change (⟨650, [], locs, exp.jvmHeap, exp.heap⟩ : Jvm.JvmState LabeledSliderExt LabeledSliderHeap) =
        ⟨650, [], prefixLocals 42 (floatInnerLocsAt650 label v rStart rEnd enabled hasOnFinished colorsTag) locs,
          exp.jvmHeap, exp.heap⟩
      rw [← hL]

set_option maxHeartbeats 1200000 in
theorem float_inner_650_to_1062 (rest : Nat → LabeledSliderVal)
    (label : String) (v rStart rEnd : Float32)
    (enabled hasOnFinished : Bool) (colorsTag : String) :
    ∃ rest2,
      stepFastUntil labeledSliderGenericHooks 1062 1144 LabeledSliderKt_LabeledSlider_1_prog 650
        (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
        (floatInnerStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag) =
      some (767, LabeledSliderKt_LabeledSlider_1_prog.drop 1062,
        floatInnerStateAt1062 rest rest2 label v rStart rEnd enabled hasOnFinished colorsTag) := by
  let exp := floatInnerStateAt1062 rest rest label v rStart rEnd enabled hasOnFinished colorsTag
  have hProj :
      (stepFastUntil labeledSliderGenericHooks 1062 1144 LabeledSliderKt_LabeledSlider_1_prog 650
          (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
          (floatInnerStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag)).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          (List.range 90).map p.2.2.locals)) =
      some (767, LabeledSliderKt_LabeledSlider_1_prog.drop 1062, exp.pc, exp.stack, exp.jvmHeap, exp.heap,
        (List.range 90).map (floatInnerLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag)) := rfl
  cases hs : stepFastUntil labeledSliderGenericHooks 1062 1144 LabeledSliderKt_LabeledSlider_1_prog 650
      (LabeledSliderKt_LabeledSlider_1_prog.drop 650)
      (floatInnerStateAt650 rest label v rStart rEnd enabled hasOnFinished colorsTag) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, hpc, hstk, hjh, hhp, hlocs⟩
      have hL := eq_prefixLocals_of_map_range 90 locs
        (floatInnerLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag) hlocs
      refine ⟨locs, ?_⟩
      congr 1; congr 1; congr 1
      cases hpc; cases hstk; cases hjh; cases hhp
      change (⟨1062, exp.stack, locs, exp.jvmHeap, exp.heap⟩ : Jvm.JvmState LabeledSliderExt LabeledSliderHeap) =
        ⟨1062, exp.stack, prefixLocals 90 (floatInnerLocsAt1062 rest label v rStart rEnd enabled hasOnFinished colorsTag) locs,
          exp.jvmHeap, exp.heap⟩
      rw [← hL]

end UiMobile.KotlinJvmVerification
