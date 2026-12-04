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

import proofs.KotlinJvmEquiv.EasingLambda
import proofs.KotlinJvmEquiv.EasingSort

/-!
# `Easing(easing, vararg easings)` (`EasingPiecewiseKt.Easing`)
-/

namespace UiCommon.KotlinJvmVerification

open UiCommon.JvmVerification
open UiCommon.KotlinJvmBytecode
open UiCommon.Model

/-- A `Pair<Float, Easing>` element of the `easings` vararg array. -/
def encodeEasingPair (p : Float32 × UiEasing) : JvmVal :=
  .pair (.ext (.boxedFloat p.1)) (.ext (.easing p.2))

theorem decodePairArray_encode (ps : List (Float32 × UiEasing)) :
    decodePairArray (ps.map encodeEasingPair).toArray = some ps := by
  unfold decodePairArray
  rw [List.toList_toArray]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨k, e⟩
    simp [List.mapM_cons, encodeEasingPair, decodePairElem] at ih ⊢
    rw [ih]
    rfl

theorem float32_ofBits_zero : Float32.ofBits 0 = (0.0 : Float32) := by decide

/-! ### `EasingPiecewiseKt$Easing$$inlined$sortedBy$1` Comparator Bytecode Equivalence -/

theorem sortedBy_init_equiv (resolveProg : String → Option (List JvmInstr))
    (d sf fuel : Nat) (hf : 3 ≤ fuel) (addr : Nat)
    (jh : Jvm.JvmHeap UiExt) (hp : UiHeap) :
    ∃ st',
      Jvm.runJvmRes (mkUiCommonHooks resolveProg d sf) fuel
          EasingPiecewiseKt_Easing__inlined_sortedBy_1_init_prog
          (initUiJvmState [(0, .heapRef addr)] hp jh) =
        some (.unit, st') ∧
      st'.jvmHeap = jh ∧ st'.heap = hp := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  refine ⟨⟨2, [], (initUiJvmState [(0, .heapRef addr)] hp jh).locals, jh, hp⟩, ?_, rfl, rfl⟩
  rw [runJvmRes_eq_runJvmResFast0 _ _ rfl _ _ rfl]
  simp only [initUiJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
  conv => lhs; arg 5; dsimp only [EasingPiecewiseKt_Easing__inlined_sortedBy_1_init_prog]
  ui_step_blk
  rw [Jvm.runJvmResFast_invokespecial_step _ (by cases d <;> rfl)]
  rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ .vreturn _ _ rfl (by simp)]
  rfl

theorem sortedBy_compare_equiv (resolveProg : String → Option (List JvmInstr))
    (d sf fuel : Nat) (hf : 25 ≤ fuel) (thisVal : JvmVal)
    (x y : Float32 × UiEasing) (jh : Jvm.JvmHeap UiExt) (hp : UiHeap) :
    ∃ st',
      Jvm.runJvmRes (mkUiCommonHooks resolveProg d sf) fuel
          EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog
          (initUiJvmState [(0, thisVal), (1, encodeEasingPair x), (2, encodeEasingPair y)] hp jh) =
        some (.i32 (Model.floatCompare x.1 y.1).toUInt32, st') ∧
      st'.jvmHeap = jh ∧ st'.heap = hp := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hccPair : ∀ v1 v2, Jvm.evalCheckCast (mkUiCommonHooks resolveProg d sf) jh "kotlin/Pair" (.pair v1 v2) =
      some (.pair v1 v2) := fun v1 v2 => by
    cases d <;> rfl
  have hccFloat : ∀ f, Jvm.evalCheckCast (mkUiCommonHooks resolveProg d sf) jh "java/lang/Float" (.ext (.boxedFloat f)) =
      some (.ext (.boxedFloat f)) := fun f => by
    cases d <;> rfl
  have hccComp : ∀ f, Jvm.evalCheckCast (mkUiCommonHooks resolveProg d sf) jh "java/lang/Comparable" (.ext (.boxedFloat f)) =
      some (.ext (.boxedFloat f)) := fun f => by
    cases d <;> rfl
  have hCmpStep : ∀ (pc : Nat) (stk : List JvmVal) (locs : Nat → JvmVal),
      Jvm.stepInvokeStaticGeneric (mkUiCommonHooks resolveProg d sf)
        ⟨pc, .ext (.boxedFloat y.1) :: .ext (.boxedFloat x.1) :: stk, locs, jh, hp⟩
        "kotlin/comparisons/ComparisonsKt" "compareValues" "(Ljava/lang/Comparable;Ljava/lang/Comparable;)I" =
      .inl (some ⟨pc + 1, .i32 (Model.floatCompare x.1 y.1).toUInt32 :: stk, locs, jh, hp⟩) := fun pc stk locs => by
    cases d <;> rfl
  let locs0 := (initUiJvmState [(0, thisVal), (1, encodeEasingPair x), (2, encodeEasingPair y)] hp jh).locals
  let locsEnd := setLocal (setLocal (setLocal (setLocal (setLocal locs0 3 (encodeEasingPair x)) 4 (.i32 0))
    3 (encodeEasingPair y)) 5 (.ext (.boxedFloat x.1))) 4 (.i32 0)
  refine ⟨⟨22, [.i32 (Model.floatCompare x.1 y.1).toUInt32], locsEnd, jh, hp⟩, ?_, rfl, rfl⟩
  rw [runJvmRes_eq_runJvmResFast0 _ _ rfl _ _ rfl]
  simp only [initUiJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil, encodeEasingPair]
  conv => lhs; arg 5; dsimp only [EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog]
  ui_step_blk
  rw [Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp)
    (by unfold Jvm.stepInstr; dsimp only; rw [hccPair]) rfl]
  ui_step_blk
  rw [Jvm.runJvmResFast_invokevirtual_step _ (by cases d <;> rfl)]
  rw [Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp)
    (by unfold Jvm.stepInstr; dsimp only; rw [hccFloat]) rfl]
  rw [Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp)
    (by unfold Jvm.stepInstr; dsimp only; rw [hccComp]) rfl]
  ui_step_blk
  rw [Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp)
    (by unfold Jvm.stepInstr; dsimp only; rw [hccPair]) rfl]
  ui_step_blk
  rw [Jvm.runJvmResFast_invokevirtual_step _ (by cases d <;> rfl)]
  rw [Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp)
    (by unfold Jvm.stepInstr; dsimp only; rw [hccFloat]) rfl]
  ui_step_blk
  rw [Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp)
    (by unfold Jvm.stepInstr; dsimp only; rw [hccComp]) rfl]
  rw [Jvm.runJvmResFast_invokestatic_step _ (hCmpStep _ _ _)]
  rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ .ireturn _ _ rfl (by simp)]
  cases d <;> rfl

theorem insertPairSortedWith_eq (cmp : (Float32 × UiEasing) → (Float32 × UiEasing) → Option Int32)
    (hcmp : ∀ x y, cmp x y = some (Model.floatCompare x.1 y.1))
    (x : Float32 × UiEasing) (ys : List (Float32 × UiEasing)) :
    insertPairSortedWith cmp x ys = some (insertPairSorted x ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [insertPairSortedWith, insertPairSorted, hcmp]
    split
    · rfl
    · rw [ih]; rfl

theorem sortPairsWith_eq_sortPairsByKeyframe
    (cmp : (Float32 × UiEasing) → (Float32 × UiEasing) → Option Int32)
    (hcmp : ∀ x y, cmp x y = some (Model.floatCompare x.1 y.1))
    (ps : List (Float32 × UiEasing)) :
    sortPairsWith cmp ps = some (sortPairsByKeyframe ps) := by
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortPairsWith, sortPairsByKeyframe, ih]
    exact insertPairSortedWith_eq cmp hcmp x (sortPairsByKeyframe xs)

section HookSteps
variable {r : String → Option (List JvmInstr)} {d sf f pc pc0 : Nat} {prog rest : List JvmInstr}
  {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap UiExt} {hp : UiHeap}

theorem runFast_sortedWith {cmpAddr addr : Nat} {cls : String} {elems : Array JvmVal}
    {ps : List (Float32 × UiEasing)}
    (hext : ExtendsUiProgs r) (hsf : 25 ≤ sf)
    (hcmpInst : jh.checkInstanceOf "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1"
        cmpAddr isUiCommonSubtypeOf = true)
    (hget : jh.get? addr = some (.objArray cls elems)) (hdec : decodePairArray elems = some ps) :
    Jvm.runJvmResFast (mkUiCommonHooks r (d + 1) sf) (f + 1) prog pc
        (.invokestatic "kotlin/collections/ArraysKt" "sortedWith"
          "([Ljava/lang/Object;Ljava/util/Comparator;)Ljava/util/List;" :: rest)
        ⟨pc0, .heapRef cmpAddr :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r (d + 1) sf) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.pairList (sortPairsByKeyframe ps)) :: stk, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step _ ?_
  have hprog := hext "EasingPiecewiseKt$Easing$$inlined$sortedBy$1.compare"
    EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog rfl
  have ht : Jvm.parseMethodParamTags "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)I" = ['L', 'L', 'L'] := by
    decide
  let cmpFn (x y : Float32 × UiEasing) : Option Int32 :=
    match
      (match Jvm.runJvmRes (mkUiCommonHooks r d sf) sf EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog
          ⟨0, [], List.foldl (fun loc p => setLocal loc p.fst p.snd) (fun _ => Jvm.JvmVal.i32 0)
            (assignParamLocalsAux 0 ['L', 'L', 'L'] [.heapRef cmpAddr,
              .pair (.ext (.boxedFloat x.1)) (.ext (.easing x.2)),
              .pair (.ext (.boxedFloat y.1)) (.ext (.easing y.2))]), jh, hp⟩ with
      | some (res, endSt) =>
        some (res, (⟨pc, .heapRef cmpAddr :: .heapRef addr :: stk, locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
      | none => none) with
    | some (res, _) => res.asI32?.map (fun u => Int32.ofBitVec u.toBitVec)
    | none => none
  have hcmpFn : ∀ x y, cmpFn x y = some (Model.floatCompare x.1 y.1) := fun x y => by
    obtain ⟨st', hrun, _, _⟩ := sortedBy_compare_equiv r d sf sf hsf (.heapRef cmpAddr) x y jh hp
    change (match
      (match Jvm.runJvmRes (mkUiCommonHooks r d sf) sf EasingPiecewiseKt_Easing__inlined_sortedBy_1_compare_prog
          (initUiJvmState [(0, .heapRef cmpAddr), (1, encodeEasingPair x), (2, encodeEasingPair y)] hp jh) with
      | some (res, endSt) =>
        some (res, (⟨pc, .heapRef cmpAddr :: .heapRef addr :: stk, locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
      | none => none) with
    | some (res, _) => res.asI32?.map (fun u => Int32.ofBitVec u.toBitVec)
    | none => none) = some (Model.floatCompare x.1 y.1)
    rw [hrun]
    dsimp only [Jvm.JvmVal.asI32?, Option.map_some]
    cases hfc : Model.floatCompare x.1 y.1
    rfl
  have hsort : sortPairsWith cmpFn ps = some (sortPairsByKeyframe ps) :=
    sortPairsWith_eq_sortPairsByKeyframe cmpFn hcmpFn ps
  have hkey : Jvm.stepInvokeStaticGeneric (mkUiCommonHooks r (d + 1) sf)
      ⟨pc, .heapRef cmpAddr :: .heapRef addr :: stk, locs, jh, hp⟩
      "kotlin/collections/ArraysKt" "sortedWith" "([Ljava/lang/Object;Ljava/util/Comparator;)Ljava/util/List;" =
      if jh.checkInstanceOf "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1"
          cmpAddr isUiCommonSubtypeOf then
        match jh.get? addr with
        | some (.objArray _ elems) =>
          match decodePairArray elems with
          | some pairs =>
            let cmpFn' (x y : Float32 × UiEasing) : Option Int32 :=
              match
                (match r "EasingPiecewiseKt$Easing$$inlined$sortedBy$1.compare" with
                | some prog =>
                  match Jvm.runJvmRes (mkUiCommonHooks r d sf) sf prog
                      ⟨0, [], List.foldl (fun loc (p : Nat × JvmVal) => setLocal loc p.fst p.snd)
                        (fun _ => Jvm.JvmVal.i32 0)
                        (assignParamLocalsAux 0
                          (Jvm.parseMethodParamTags "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)I")
                          [.heapRef cmpAddr, .pair (.ext (.boxedFloat x.1)) (.ext (.easing x.2)),
                            .pair (.ext (.boxedFloat y.1)) (.ext (.easing y.2))]), jh, hp⟩ with
                  | some (res, endSt) =>
                    some (res, (⟨pc, .heapRef cmpAddr :: .heapRef addr :: stk, locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
                  | none => none
                | none => none) with
              | some (res, _) => res.asI32?.map (fun (u : UInt32) => Int32.ofBitVec u.toBitVec)
              | none => none
            match sortPairsWith cmpFn' pairs with
            | some sorted =>
              .inl (some ⟨pc + 1, .ext (.pairList sorted) :: stk, locs, jh, hp⟩)
            | none => .inr none
          | none => .inr none
        | _ => .inr none
      else .inr none := rfl
  rw [hkey, hcmpInst]
  simp only [↓reduceIte, hget, hdec, hprog, ht]
  rw [hsort]

theorem runFast_arraysToList {addr : Nat} {cls : String} {elems : Array JvmVal}
    {ps : List (Float32 × UiEasing)}
    (hget : jh.get? addr = some (.objArray cls elems)) (hdec : decodePairArray elems = some ps) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.invokestatic "kotlin/collections/ArraysKt" "toList" "([Ljava/lang/Object;)Ljava/util/List;" :: rest)
        ⟨pc0, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.pairList ps) :: stk, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step _ ?_
  have key : Jvm.stepInvokeStaticGeneric (mkUiCommonHooks r d sf)
      ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩
      "kotlin/collections/ArraysKt" "toList" "([Ljava/lang/Object;)Ljava/util/List;" =
      match jh.get? addr with
      | some (.objArray _ elems) =>
        match decodePairArray elems with
        | some pairs => .inl (some ⟨pc + 1, .ext (.pairList pairs) :: stk, locs, jh, hp⟩)
        | none => .inr none
      | _ => .inr none := by
    cases d <;> rfl
  rw [key, hget]
  dsimp only
  rw [hdec]

theorem beqUiExt_pairList_refl {jh : Jvm.JvmHeap UiExt} (ps : List (Float32 × UiEasing)) :
    (Jvm.JvmVal.ext (.pairList ps)).equalsModeled jh (fun e => beqUiExt e e) = true := by
  simp only [Jvm.JvmVal.equalsModeled, beqUiExt, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro p hp
  induction ps with
  | nil => simp at hp
  | cons hd tl ih =>
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · simp [Model.floatKeyEq]
    · exact ih hp'

theorem runFast_areEqual {a b : JvmVal}
    (ha : a.equalsModeled jh (fun e => beqUiExt e e) = true)
    (hb : b.equalsModeled jh (fun e => beqUiExt e e) = true) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
        ⟨pc0, b :: a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .bool (Jvm.JvmVal.beqVal beqUiExt a b) :: stk, locs, jh, hp⟩ := by
  have hbeq : (mkUiCommonHooks r d sf).beqExt = beqUiExt := mkUiCommonHooks_beqExt r d sf
  have ha' : a.equalsModeled jh (fun e => (mkUiCommonHooks r d sf).beqExt e e) = true := by
    rw [hbeq]; exact ha
  have hb' : b.equalsModeled jh (fun e => (mkUiCommonHooks r d sf).beqExt e e) = true := by
    rw [hbeq]; exact hb
  have hs := Jvm.stepInstr_areEqual (mkUiCommonHooks r d sf) (pc := pc) (stkRest := stk) (locs := locs)
    (hp := hp) ha' hb'
  rw [hbeq] at hs
  exact Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) hs rfl

theorem runFast_mapPut {fs : Array (JvmVal → Option JvmVal)} {es : Array (Float32 → Float32)}
    {ms : Array (List (Float32 × UiEasing))} {cs : Array (String × List JvmVal)}
    {mid : Nat} {m : List (Float32 × UiEasing)} {k : Float32} {e : UiEasing}
    (hm : ms[mid]? = some m) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.invokeinterface "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" :: rest)
        ⟨pc0, .ext (.easing e) :: .ext (.boxedFloat k) :: .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .null :: stk, locs, jh, ⟨fs, es, ms.set! mid (putKeyMap m k e), cs⟩⟩ := by
  refine Jvm.runJvmResFast_invokeinterface_step _ ?_
  have key : Jvm.stepInvokeInterfaceGeneric (mkUiCommonHooks r d sf)
      ⟨pc, .ext (.easing e) :: .ext (.boxedFloat k) :: .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩
      "java/util/Map" "put" "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" =
      if hMid : mid < ms.size then
        .inl (some ⟨pc + 1, .null :: stk, locs, jh, ⟨fs, es, ms.set mid (putKeyMap ms[mid] k e) hMid, cs⟩⟩)
      else .inr none := by
    cases d <;> rfl
  rw [key]
  by_cases hMid : mid < ms.size
  · simp only [hMid, ↓reduceDIte, Array.getElem?_eq_getElem hMid, Option.some.injEq] at hm ⊢
    rw [hm, Array.set!_eq_setIfInBounds, Array.setIfInBounds_def]
    simp [hMid]
  · simp [hMid] at hm

theorem runFast_putAll {fs : Array (JvmVal → Option JvmVal)} {es : Array (Float32 → Float32)}
    {ms : Array (List (Float32 × UiEasing))} {cs : Array (String × List JvmVal)}
    {addr mid : Nat} {cls : String} {elems : Array JvmVal} {ps m : List (Float32 × UiEasing)}
    (hget : jh.get? addr = some (.objArray cls elems)) (hdec : decodePairArray elems = some ps)
    (hm : ms[mid]? = some m) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.invokestatic "kotlin/collections/MapsKt" "putAll" "(Ljava/util/Map;[Lkotlin/Pair;)V" :: rest)
        ⟨pc0, .heapRef addr :: .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, ⟨fs, es, ms.set! mid (ps.foldl (fun acc (k, e) => putKeyMap acc k e) m), cs⟩⟩ := by
  refine Jvm.runJvmResFast_invokestatic_step _ ?_
  have key : Jvm.stepInvokeStaticGeneric (mkUiCommonHooks r d sf)
      ⟨pc, .heapRef addr :: .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩
      "kotlin/collections/MapsKt" "putAll" "(Ljava/util/Map;[Lkotlin/Pair;)V" =
      if hMid : mid < ms.size then
        match jh.get? addr with
        | some (.objArray _ elems) =>
          match decodePairArray elems with
          | some pairs =>
            .inl (some ⟨pc + 1, stk, locs, jh,
              ⟨fs, es, ms.set mid (pairs.foldl (fun acc (k, e) => putKeyMap acc k e) ms[mid]) hMid, cs⟩⟩)
          | none => .inr none
        | _ => .inr none
      else .inr none := by
    cases d <;> rfl
  rw [key]
  by_cases hMid : mid < ms.size
  · simp only [hMid, ↓reduceDIte, Array.getElem?_eq_getElem hMid, Option.some.injEq] at hm ⊢
    rw [hget]
    dsimp only
    rw [hdec, hm, Array.set!_eq_setIfInBounds, Array.setIfInBounds_def]
    simp [hMid]
  · simp [hMid] at hm

theorem runFast_mapSize {fs : Array (JvmVal → Option JvmVal)} {es : Array (Float32 → Float32)}
    {ms : Array (List (Float32 × UiEasing))} {cs : Array (String × List JvmVal)}
    {mid : Nat} {m : List (Float32 × UiEasing)} (hm : ms[mid]? = some m) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.invokeinterface "java/util/Map" "size" "()I" :: rest)
        ⟨pc0, .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .i32 (UInt32.ofNat m.length) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ := by
  refine Jvm.runJvmResFast_invokeinterface_step _ ?_
  have key : Jvm.stepInvokeInterfaceGeneric (mkUiCommonHooks r d sf)
      ⟨pc, .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ "java/util/Map" "size" "()I" =
      match ms[mid]? with
      | some m => .inl (some ⟨pc + 1, .i32 (UInt32.ofNat m.length) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩)
      | none => .inr none := by
    cases d <;> rfl
  rw [key, hm]

theorem runFast_keySet {fs : Array (JvmVal → Option JvmVal)} {es : Array (Float32 → Float32)}
    {ms : Array (List (Float32 × UiEasing))} {cs : Array (String × List JvmVal)}
    {mid : Nat} {m : List (Float32 × UiEasing)} (hm : ms[mid]? = some m) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.invokeinterface "java/util/Map" "keySet" "()Ljava/util/Set;" :: rest)
        ⟨pc0, .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.floatList (m.map Prod.fst)) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ := by
  refine Jvm.runJvmResFast_invokeinterface_step _ ?_
  have key : Jvm.stepInvokeInterfaceGeneric (mkUiCommonHooks r d sf)
      ⟨pc, .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ "java/util/Map" "keySet" "()Ljava/util/Set;" =
      match ms[mid]? with
      | some m => .inl (some ⟨pc + 1, .ext (.floatList (m.map Prod.fst)) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩)
      | none => .inr none := by
    cases d <;> rfl
  rw [key, hm]

theorem runFast_values {fs : Array (JvmVal → Option JvmVal)} {es : Array (Float32 → Float32)}
    {ms : Array (List (Float32 × UiEasing))} {cs : Array (String × List JvmVal)}
    {mid : Nat} {m : List (Float32 × UiEasing)} (hm : ms[mid]? = some m) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.invokeinterface "java/util/Map" "values" "()Ljava/util/Collection;" :: rest)
        ⟨pc0, .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .ext (.easingList (m.map Prod.snd)) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ := by
  refine Jvm.runJvmResFast_invokeinterface_step _ ?_
  have key : Jvm.stepInvokeInterfaceGeneric (mkUiCommonHooks r d sf)
      ⟨pc, .ext (.mapRef mid) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩ "java/util/Map" "values" "()Ljava/util/Collection;" =
      match ms[mid]? with
      | some m => .inl (some ⟨pc + 1, .ext (.easingList (m.map Prod.snd)) :: stk, locs, jh, ⟨fs, es, ms, cs⟩⟩)
      | none => .inr none := by
    cases d <;> rfl
  rw [key, hm]

theorem runFast_newClass_sortedBy :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.newClass "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1" :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .heapRef jh.objects.size :: stk, locs,
          (jh.alloc (.instance "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1" [])).2,
          hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) ?_ rfl
  unfold Jvm.stepInstr
  simp [mkUiCommonHooks_stepNewClass_sortedBy]
  rfl

theorem runFast_sortedByInit {addr : Nat} (hext : ExtendsUiProgs r) (hsf : 3 ≤ sf) :
    Jvm.runJvmResFast (mkUiCommonHooks r (d + 1) sf) (f + 1) prog pc
        (.invokespecial "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1"
          "<init>" "()V" :: rest)
        ⟨pc0, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r (d + 1) sf) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_invokespecial_step _ ?_
  have hprog := hext "EasingPiecewiseKt$Easing$$inlined$sortedBy$1.<init>"
    EasingPiecewiseKt_Easing__inlined_sortedBy_1_init_prog rfl
  have ht : Jvm.parseMethodParamTags "(Ljava/lang/Object;)V" = ['L'] := by decide
  obtain ⟨st', hrun, hjh, hhp⟩ := sortedBy_init_equiv r d sf sf hsf addr jh hp
  change (mkUiCommonHooks r (d + 1) sf).stepInvokeSpecial
      ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩
      "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1" "<init>" "()V" = _
  conv => lhs; unfold mkUiCommonHooks
  dsimp only [normalizeUiCommonClass]
  simp only [hprog, ht]
  have hinit : (⟨0, [], List.foldl (fun loc x => setLocal loc x.fst x.snd) (fun _ => Jvm.JvmVal.i32 0)
        (assignParamLocalsAux 0 ['L'] [.heapRef addr]), jh, hp⟩ : JvmState) =
      initUiJvmState [(0, .heapRef addr)] hp jh := rfl
  rw [hinit, hrun]
  dsimp only
  rw [hjh, hhp]

theorem runFast_checkcast_comparator {addr : Nat}
    (hinst : jh.checkInstanceOf "java/util/Comparator" addr isUiCommonSubtypeOf = true) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc
        (.checkcast "java/util/Comparator" :: rest)
        ⟨pc0, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .heapRef addr :: stk, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) ?_ rfl
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast
  simp [mkUiCommonHooks_isSubtypeOf, hinst]

theorem runFast_athrow {st : JvmState} :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc (.athrow :: rest) st = none := by
  rw [Jvm.runJvmResFast_step_nonbranch _ f prog pc _ rest _ rfl (by simp)]
  rfl

theorem runFast_newClass_other {cls : String}
    (h0 : cls ≠ "java/lang/StringBuilder")
    (h1 : normalizeUiCommonClass cls ≠ "TargetState$Single")
    (h2 : normalizeUiCommonClass cls ≠ "TargetState$InProgress")
    (h3 : normalizeUiCommonClass cls ≠ "TargetStateKt$not$1")
    (h4 : normalizeUiCommonClass cls ≠ "EasingPiecewiseKt$Easing$$inlined$sortedBy$1") :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc (.newClass cls :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest
        ⟨pc + 1, .allocRef cls :: stk, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) ?_ rfl
  unfold Jvm.stepInstr
  simp [h0, mkUiCommonHooks_stepNewClass_other r d sf ⟨pc, stk, locs, jh, hp⟩ cls h1 h2 h3 h4]

theorem runFast_ifne_bool_branch {target : Nat} {b : Bool} (hb : b = true) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc (.ifne target :: rest)
        ⟨pc, .bool b :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩ := by
  subst hb
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, mkUiCommonHooks_isZero?]

theorem runFast_ifne_bool_fallthrough {target : Nat} {b : Bool} (hb : b = false) :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc (.ifne target :: rest)
        ⟨pc, .bool b :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkUiCommonHooks r d sf) f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  subst hb
  rw [Jvm.runJvmResFast_at_branch_cons _ (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, mkUiCommonHooks_isZero?]

theorem runFast_areturn {v : JvmVal} :
    Jvm.runJvmResFast (mkUiCommonHooks r d sf) (f + 1) prog pc (.areturn :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, hp⟩) := by
  rw [Jvm.runJvmResFast_step_nonbranch _ f prog pc .areturn rest _ rfl (by simp)]
  rfl

end HookSteps

/-- Steps one hook instruction whose result `cases d <;> rfl` computes, then continues with `ui_step_blk`. -/
macro "ui_drfl_step " d:ident : tactic => `(tactic| (
  first
    | rw [Jvm.runJvmResFast_invokestatic_step _ (by cases $d:ident <;> rfl)]
    | rw [Jvm.runJvmResFast_invokeinterface_step _ (by cases $d:ident <;> rfl)]
    | rw [Jvm.runJvmResFast_invokevirtual_step _ (by cases $d:ident <;> rfl)]
    | rw [Jvm.runJvmResFast_invokespecial_step _ (by cases $d:ident <;> rfl)]
    | rw [Jvm.runJvmResFast_step_of_stepInstr _ rfl (by simp) (by cases $d:ident <;> rfl) rfl]
  ui_step_blk))

/-! ### Model-side facts -/

theorem array_push_set {α : Type} (a : Array α) (x y : α) : (a.push x).set! a.size y = a.push y := by
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_def]
  simp [Array.set_push]

theorem putKeyMap_length_le' {E : Type} (m : List (Float32 × E)) (k : Float32) (e : E) :
    (putKeyMap m k e).length ≤ m.length + 1 := by
  induction m with
  | nil => simp [putKeyMap]
  | cons hd tl ih =>
    rcases hd with ⟨k0, e0⟩
    unfold putKeyMap
    split <;> simp <;> omega

theorem foldl_putKeyMap_length_le {E : Type} (acc : List (Float32 × E)) (xs : List (Float32 × E)) :
    (xs.foldl (fun m p => putKeyMap m p.1 p.2) acc).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (putKeyMap acc hd.1 hd.2)
    have h2 := putKeyMap_length_le' acc hd.1 hd.2
    omega

/-- The map the bytecode builds (`put(0f, easing)` then `putAll(easings)`) is `buildKeyframeMap`. -/
theorem bytecode_keyframeMap_eq (e0 : UiEasing) (ps : List (Float32 × UiEasing)) :
    ps.foldl (fun acc (k, e) => putKeyMap acc k e) (putKeyMap [] (Float32.ofBits 0) e0) =
      buildKeyframeMap e0 ps := by
  unfold buildKeyframeMap
  rw [float32_ofBits_zero]
  rfl

theorem u32_ofNat_inj {a b : Nat} (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) (h : UInt32.ofNat a = UInt32.ofNat b) :
    a = b := by
  have := congrArg UInt32.toNat h
  rw [Jvm.ui32_ofNat_toNat_of_lt a ha, Jvm.ui32_ofNat_toNat_of_lt b hb] at this
  exact this

/-! ### `Easing(easing, vararg easings)` -/

/-- Steps `Easing` from its entry up to the `ifne` that tests `sortedBy { it.first } == toList()`. -/
macro "easing_prefix " hext:ident hsf:ident hcmpSelf:ident hcmpIface:ident hget':ident hdec:ident : tactic => `(tactic| (
  conv => lhs; arg 5; dsimp only [EasingPiecewiseKt_Easing_prog]
  ui_step_blk
  ui_rfl_step
  ui_rfl_step
  rw [runFast_newClass_sortedBy]
  ui_step_blk
  rw [runFast_sortedByInit $hext (by omega)]
  rw [runFast_checkcast_comparator $hcmpIface]
  rw [runFast_sortedWith $hext $hsf $hcmpSelf $hget' $hdec]
  ui_step_blk
  rw [runFast_arraysToList $hget' $hdec, runFast_areEqual (beqUiExt_pairList_refl _) (beqUiExt_pairList_refl _)]))

/-- Steps the sorted branch of `Easing` from `createMapBuilder` up to the `if_icmpne` size check. -/
macro "easing_build " d:ident hget:ident hdec:ident hm1:ident hm2:ident hm3:ident : tactic => `(tactic| (
  conv => lhs; arg 5; dsimp only [EasingPiecewiseKt_Easing_prog, List.drop]
  ui_drfl_step $d
  ui_drfl_step $d
  dsimp only
  rw [runFast_mapPut $hm1, array_push_set]
  ui_step_blk
  rw [runFast_putAll $hget $hdec $hm2, array_push_set, bytecode_keyframeMap_eq]
  ui_step_blk
  ui_drfl_step $d
  rw [runFast_mapSize $hm3]
  ui_step_blk
  rw [Jvm.runJvmResFast_arraylength_obj _ $hget]
  ui_step_blk))

/-- Steps a failed `require` (`IllegalArgumentException(message.toString())`) to its `athrow`. -/
macro "easing_throw " d:ident : tactic => `(tactic| (
  ui_step_blk
  rw [runFast_newClass_other (by decide) (by decide) (by decide) (by decide) (by decide)]
  ui_step_blk
  ui_drfl_step $d
  ui_drfl_step $d
  exact runFast_athrow))

set_option maxRecDepth 8192 in
/-- `Easing(easing, vararg easings)` on an array of `Pair<Float, Easing>` allocates the lifted
`EasingPiecewiseKt$Easing$$inlined$sortedBy$1` comparator, executes its lifted `compare` bytecode
inside `ArraysKt.sortedWith`, returns a fresh piecewise easing closure capturing the key and easing
lists of `validateEasingKeyframes` after storing the `buildMap` result in a new map, and traps
exactly when `validateEasingKeyframes` rejects the keyframes (unsorted, or a duplicate key). -/
theorem Easing_equiv (resolveProg : String → Option (List JvmInstr)) (d sf fuel : Nat)
    (hext : ExtendsUiProgs resolveProg) (hsf : 25 ≤ sf)
    (e0 : UiEasing) (ps : List (Float32 × UiEasing)) (arrAddr : Nat) (cls : String)
    (hp : UiHeap) (jh : Jvm.JvmHeap UiExt)
    (hget : jh.get? arrAddr = some (.objArray cls (ps.map encodeEasingPair).toArray))
    (hlen : ps.length < 2 ^ 30) (hf : 90 ≤ fuel) :
    let cmpObj : Jvm.HeapObj UiExt :=
      .instance "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1" []
    (Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel EasingPiecewiseKt_Easing_prog
        (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef arrAddr)] hp jh)).map
      (fun r => (r.1, r.2.jvmHeap, r.2.heap)) =
      (validateEasingKeyframes e0 ps).map (fun ke =>
        (.ext (.easing (.piecewise hp.closures.size)), (jh.alloc cmpObj).2,
          { hp with
            maps := hp.maps.push (buildKeyframeMap e0 ps)
            closures := hp.closures.push
              ("EasingPiecewiseKt.Easing$lambda$3", [.ext (.floatList ke.1), .ext (.easingList ke.2)]) })) := by
  intro cmpObj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  have hdec := decodePairArray_encode ps
  have hbeq : Jvm.JvmVal.beqVal beqUiExt (.ext (.pairList (sortPairsByKeyframe ps))) (.ext (.pairList ps)) =
      isSortedByKeyframe ps := beqUiExt_sortPairs_eq_isSorted ps
  let jh' := (jh.alloc cmpObj).2
  have hgetCmp : jh'.get? jh.objects.size = some cmpObj := Jvm.jvmHeap_get?_alloc_self jh cmpObj
  have hcmpSelf : jh'.checkInstanceOf
      "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1"
      jh.objects.size isUiCommonSubtypeOf = true := by
    simp [Jvm.JvmHeap.checkInstanceOf, hgetCmp, cmpObj, Jvm.HeapObj.matchesType]
  have hcmpIface : jh'.checkInstanceOf "java/util/Comparator" jh.objects.size isUiCommonSubtypeOf = true := by
    simp [Jvm.JvmHeap.checkInstanceOf, hgetCmp, cmpObj, Jvm.HeapObj.matchesType, isUiCommonSubtypeOf,
      normalizeUiCommonClass]
  have hget' : jh'.get? arrAddr = some (.objArray cls (ps.map encodeEasingPair).toArray) := by
    rw [Jvm.jvmHeap_get?_alloc_old jh cmpObj (Jvm.jvmHeap_get?_some_lt hget)]
    exact hget
  rw [runJvmRes_eq_runJvmResFast0 _ _ rfl _ _ rfl]
  simp only [initUiJvmState, Jvm.initJvmState, List.foldl_cons, List.foldl_nil]
  by_cases hs : isSortedByKeyframe ps = false
  · have hm : validateEasingKeyframes e0 ps = none := by simp [validateEasingKeyframes, hs]
    rw [hm, Option.map_none, Option.map_eq_none_iff]
    easing_prefix hext hsf hcmpSelf hcmpIface hget' hdec
    rw [hbeq, runFast_ifne_bool_fallthrough hs]
    easing_throw d
  have hs' : isSortedByKeyframe ps = true := by simpa using hs
  have hmlen := foldl_putKeyMap_length_le [((0.0 : Float32), e0)] ps
  change (buildKeyframeMap e0 ps).length ≤ _ at hmlen
  simp only [List.length_cons, List.length_nil] at hmlen
  have hm1 : (hp.maps.push ([] : List (Float32 × UiEasing)))[hp.maps.size]? = some [] := by simp
  have hm2 : (hp.maps.push (putKeyMap [] (Float32.ofBits 0) e0))[hp.maps.size]? =
      some (putKeyMap [] (Float32.ofBits 0) e0) := by simp
  have hm3 : (hp.maps.push (buildKeyframeMap e0 ps))[hp.maps.size]? = some (buildKeyframeMap e0 ps) := by simp
  by_cases hsz : (buildKeyframeMap e0 ps).length = ps.length + 1
  · have hm : validateEasingKeyframes e0 ps =
        some ((buildKeyframeMap e0 ps).map Prod.fst, (buildKeyframeMap e0 ps).map Prod.snd) := by
      simp [validateEasingKeyframes, hs', hsz]
    have hab : UInt32.ofNat (buildKeyframeMap e0 ps).length =
        UInt32.ofNat (List.map encodeEasingPair ps).toArray.size + 1 := by
      rw [hsz]; simp [UInt32.ofNat_add]
    rw [hm, Option.map_some, Option.map_eq_some_iff]
    apply Exists.intro
    refine ⟨?_, ?_⟩
    · easing_prefix hext hsf hcmpSelf hcmpIface hget' hdec
      rw [hbeq, runFast_ifne_bool_branch hs']
      easing_build d hget' hdec hm1 hm2 hm3
      rw [Jvm.runJvmResFast_if_icmpne_fallthrough _ hab]
      ui_step_blk
      rw [Jvm.runJvmResFast_ifne_branch _ (by decide)]
      conv => lhs; arg 5; dsimp only [EasingPiecewiseKt_Easing_prog, List.drop]
      ui_step_blk
      rw [runFast_keySet hm3]
      ui_drfl_step d
      ui_drfl_step d
      rw [runFast_values hm3]
      ui_drfl_step d
      ui_drfl_step d
      ui_drfl_step d
      rw [runFast_areturn]
    · rfl
  · have hm : validateEasingKeyframes e0 ps = none := by
      simp [validateEasingKeyframes, hs', hsz]
    have hab : UInt32.ofNat (buildKeyframeMap e0 ps).length ≠
        UInt32.ofNat (List.map encodeEasingPair ps).toArray.size + 1 := by
      intro h
      apply hsz
      apply u32_ofNat_inj (by omega) (by omega)
      rw [h]; simp [UInt32.ofNat_add]
    rw [hm, Option.map_none, Option.map_eq_none_iff]
    easing_prefix hext hsf hcmpSelf hcmpIface hget' hdec
    rw [hbeq, runFast_ifne_bool_branch hs']
    easing_build d hget' hdec hm1 hm2 hm3
    rw [Jvm.runJvmResFast_if_icmpne_branch _ hab]
    conv => lhs; arg 5; dsimp only [EasingPiecewiseKt_Easing_prog, List.drop]
    ui_step_blk
    rw [Jvm.runJvmResFast_ifne_fallthrough _ rfl]
    easing_throw d

theorem Easing_some_equiv (resolveProg : String → Option (List JvmInstr)) (d sf fuel : Nat)
    (hext : ExtendsUiProgs resolveProg) (hsf : 25 ≤ sf)
    (e0 : UiEasing) (ps : List (Float32 × UiEasing)) (arrAddr : Nat) (cls : String)
    (hp : UiHeap) (jh : Jvm.JvmHeap UiExt)
    (hget : jh.get? arrAddr = some (.objArray cls (ps.map encodeEasingPair).toArray))
    (hlen : ps.length < 2 ^ 30) (hf : 90 ≤ fuel)
    (ke : List Float32 × List UiEasing) (hval : validateEasingKeyframes e0 ps = some ke) :
    let cmpObj : Jvm.HeapObj UiExt :=
      .instance "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt$Easing$$inlined$sortedBy$1" []
    ∃ st',
      Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel EasingPiecewiseKt_Easing_prog
        (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef arrAddr)] hp jh) =
        some (.ext (.easing (.piecewise hp.closures.size)), st') ∧
      st'.jvmHeap = (jh.alloc cmpObj).2 ∧
      st'.heap = { hp with
        maps := hp.maps.push (buildKeyframeMap e0 ps)
        closures := hp.closures.push
          ("EasingPiecewiseKt.Easing$lambda$3", [.ext (.floatList ke.1), .ext (.easingList ke.2)]) } := by
  have h := Easing_equiv resolveProg d sf fuel hext hsf e0 ps arrAddr cls hp jh hget hlen hf
  rw [hval] at h
  cases hres : Jvm.runJvmRes (mkUiCommonHooks resolveProg (d + 1) sf) fuel EasingPiecewiseKt_Easing_prog
      (initUiJvmState [(0, .ext (.easing e0)), (1, .heapRef arrAddr)] hp jh) with
  | none => simp [hres] at h
  | some p =>
    rcases p with ⟨v, st'⟩
    simp [hres] at h
    rcases h with ⟨rfl, hjh, hhp⟩
    exact ⟨st', rfl, hjh, hhp⟩

end UiCommon.KotlinJvmVerification
