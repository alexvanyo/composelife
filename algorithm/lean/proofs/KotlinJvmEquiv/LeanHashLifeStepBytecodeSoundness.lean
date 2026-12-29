/-
Copyright 2026 The Android Open Source Project

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import proofs.KotlinJvmEquiv.HashLifeStepBytecodeSoundness

/-!
# `LeanHashLifeAlgorithm` Full Recursive Stepping Bytecode Soundness (Audit Remediation C2)

This file formally verifies the **real lifted JVM bytecode** of `LeanHashLifeAlgorithm`'s
recursive stepping, memoization, canonicalization, and per-generation callback execution:

- `LeanHashLifeAlgorithm_computeNextGenerationMemoized_prog` & `leafNodeMap_lambda_0_prog`
- `LeanHashLifeAlgorithm_makeCanonical_prog`, `makeCanonical_default_prog`, `access_makeCanonical_prog`,
  and all 5 canonicalization lambdas (`internLevel4Lambda`, `findExistingCellLambda`,
  `canonicalizeSubnodeLambda`, `internCellLambda`, `internCellLambda$lambda$0$0`,
  `canonicalLevel4NodeMap_lambda_0`, `canonicalCellNodeMap_lambda_0`)
- `LeanHashLifeAlgorithm_computeNextGeneration_prog` (Level4) & `level4NodeMap_lambda_0_prog` &
  `computeLeafMemoizedLambda_lambda_0_prog` & `stepLevel4Lambda_lambda_0_prog`
- `LeanHashLifeAlgorithm_computeNextGeneration_1_prog` (CellNode) & `cellNodeMap_lambda_0_prog` &
  `computeNextGeneration_2_1_init_prog` / `invoke_prog` & `stepCellLambda_lambda_0_prog`
- `LeanHashLifeAlgorithm_stepPreparedLambda_lambda_0_prog`
- `LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` (the real 99-instruction
  `stepOneGen` callback passed to `MacroCellLeanKt.f_Algorithm_computeGenerationStep-KM9mx74`,
  including `access$getStepPreparedLambda$p`, `f_Algorithm_stepHashLifeStateWith`,
  `access$getComputedGenerations$p`, `lconst 1; ladd`, `access$setComputedGenerations$p`, and
  `AutoCloseable.close()`).

Every cache hit/miss path preserves `HlStepCaches.Sound`, and every invocation of
`LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` advances `MacroCell` state
according to `Algorithm.stepHashLifeStateWith · Algorithm.hashLifeStep` while strictly
incrementing `computedGenerations` by `1` and `closedTraceCount` by `1`.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.JvmVerification
open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 2048

/-! ### Section 1: `LeanHashLifeAlgorithm` Stepping Extension, Heap, and Hooks -/

/-- Extension values for executing real lifted `LeanHashLifeAlgorithm` stepping bytecode. -/
inductive LhaStepExt where
  | algo
  | tracer
  | emptyCloseable
  | leafNodeMap
  | level4NodeMap
  | cellNodeMap
  | canonicalLevel4NodeMap
  | canonicalCellNodeMap
  | canonicalCellNodeMapBacking
  | cellNodeQueryWrapper
  | internLevel4Lambda
  | findExistingCellLambda
  | canonicalizeSubnodeLambda
  | internCellLambda
  | internCellLambda00
  | stepLevel4Lambda
  | stepCellLambda
  | computeLeafMemoizedLambda
  | stepPreparedLambda
  | fixedWrapper (m : Algorithm.MacroCell)
  | macroCell (m : Algorithm.MacroCell)
  | stepState (ox oy : Int32) (m : Algorithm.MacroCell)

/-- Heap state for executing `LeanHashLifeAlgorithm` stepping bytecode. -/
structure LhaStepHeap where
  caches : HlStepCaches := {}
  computedGenerations : UInt64 := 0
  closedTraceCount : Nat := 0
  queryWrapper : Option Algorithm.MacroCell := none

abbrev LhaStepVal := Jvm.JvmVal LhaStepExt
abbrev LhaStepState := Jvm.JvmState LhaStepExt LhaStepHeap

/-- Heap monotonicity for `JvmHeap LhaStepExt`: allocated objects & statics are preserved. -/
def LhaHeapExtends (h1 h2 : Jvm.JvmHeap LhaStepExt) : Prop :=
  (∀ addr obj, h1.get? addr = some obj → h2.get? addr = some obj) ∧
  h1.statics = h2.statics

private theorem lhas_heapExtends_refl (h : Jvm.JvmHeap LhaStepExt) : LhaHeapExtends h h :=
  ⟨fun _ _ ha => ha, rfl⟩

private theorem lhas_heapExtends_trans {h1 h2 h3 : Jvm.JvmHeap LhaStepExt}
    (h12 : LhaHeapExtends h1 h2) (h23 : LhaHeapExtends h2 h3) : LhaHeapExtends h1 h3 :=
  ⟨fun a o ha => h23.1 a o (h12.1 a o ha), h12.2.trans h23.2⟩

private theorem lhas_heapExtends_push (objs : Array (Jvm.HeapObj LhaStepExt)) (obj : Jvm.HeapObj LhaStepExt) :
    LhaHeapExtends ⟨objs, []⟩ ⟨objs.push obj, []⟩ := by
  refine ⟨fun addr o ha => ?_, rfl⟩
  unfold Jvm.JvmHeap.get? at ha ⊢
  dsimp only at ha ⊢
  have hmem : objs.toList[addr]? = some o := by simpa using ha
  have hlt : addr < objs.toList.length := (List.getElem?_eq_some_iff.mp hmem).1
  rw [← Array.getElem?_toList, Array.toList_push, List.getElem?_append_left hlt]
  exact hmem

private theorem lhas_get_push (objs : Array (Jvm.HeapObj LhaStepExt)) (obj : Jvm.HeapObj LhaStepExt) :
    (⟨objs.push obj, []⟩ : Jvm.JvmHeap LhaStepExt).get? objs.size = some obj := by
  unfold Jvm.JvmHeap.get?
  dsimp only
  simp

private theorem lhas_allocFast_eq (objs : Array (Jvm.HeapObj LhaStepExt)) (obj : Jvm.HeapObj LhaStepExt) :
    (⟨objs, []⟩ : Jvm.JvmHeap LhaStepExt).allocFast obj = (objs.size, ⟨objs.push obj, []⟩) := by
  unfold Jvm.JvmHeap.allocFast
  cases objs
  simp [Array.size, Array.push, List.concat_eq_append]

private theorem lhas_arr_len_eq (objs : Array (Jvm.HeapObj LhaStepExt)) :
    objs.toList.length = objs.size := rfl

private theorem lhas_arr_push_eq (objs : Array (Jvm.HeapObj LhaStepExt)) (o : Jvm.HeapObj LhaStepExt) :
    Array.mk (objs.toList ++ [o]) = objs.push o := by
  cases objs; simp [Array.push, List.concat_eq_append]

private def lhasIsSubtypeOf (sub sup : String) : Bool :=
  if sub == sup || sup == "java/lang/Object" then true
  else if sub == "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1" then
    sup == "kotlin/jvm/functions/Function0"
  else false

private def lhasExtMatchesType (cls : String) : LhaStepExt → Bool
  | .algo => cls == "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" || cls == "java/lang/Object"
  | .tracer => cls == "androidx/tracing/Tracer" || cls == "java/lang/Object"
  | .emptyCloseable =>
    cls == "androidx/tracing/EmptyCloseable" || cls == "java/lang/AutoCloseable" || cls == "java/lang/Object"
  | .leafNodeMap => cls == "com/alexvanyo/composelife/algorithm/LongIntCache" || cls == "java/lang/Object"
  | .level4NodeMap => cls == "com/alexvanyo/composelife/algorithm/ObjectLongCache" || cls == "java/lang/Object"
  | .cellNodeMap => cls == "com/alexvanyo/composelife/algorithm/Cache" || cls == "java/lang/Object"
  | .canonicalLevel4NodeMap => cls == "com/alexvanyo/composelife/algorithm/Cache" || cls == "java/lang/Object"
  | .canonicalCellNodeMap => cls == "com/alexvanyo/composelife/algorithm/Cache" || cls == "java/lang/Object"
  | .canonicalCellNodeMapBacking => cls == "java/util/Map" || cls == "java/lang/Object"
  | .cellNodeQueryWrapper =>
    cls == "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper" ||
    cls == "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper" || cls == "java/lang/Object"
  | .internLevel4Lambda | .findExistingCellLambda | .canonicalizeSubnodeLambda | .internCellLambda
  | .stepLevel4Lambda | .stepCellLambda | .computeLeafMemoizedLambda | .stepPreparedLambda =>
    cls == "kotlin/jvm/functions/Function1" || cls == "java/lang/Object"
  | .internCellLambda00 => cls == "kotlin/jvm/functions/Function0" || cls == "java/lang/Object"
  | .fixedWrapper _ =>
    cls == "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper" ||
    cls == "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper" || cls == "java/lang/Object"
  | .macroCell m =>
    if cls == "com/alexvanyo/composelife/model/MacroCell" || cls == "java/lang/Object" then true
    else match m with
    | .level4Node .. => cls == "com/alexvanyo/composelife/model/MacroCell$Level4Node"
    | .cellNode .. => cls == "com/alexvanyo/composelife/model/MacroCell$CellNode"
  | .stepState _ _ _ => cls == "com/alexvanyo/composelife/model/HashLifeStepState" || cls == "java/lang/Object"

/-- Build an initial `LhaStepState` with given local bindings, heap, and JVM heap. -/
abbrev lhaStepInitState (bindings : List (Nat × LhaStepVal)) (hp : LhaStepHeap)
    (jh : Jvm.JvmHeap LhaStepExt) : LhaStepState :=
  { (Jvm.initJvmState (Heap := LhaStepHeap) bindings (heap := hp)) with jvmHeap := jh }

/-- Irreducible call barrier for recursive `Jvm.runJvmRes` inside `lhaStepHooksOf`. -/
@[irreducible]
private def lhasCall (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (st : LhaStepState) : Option (LhaStepVal × LhaStepState) :=
  Jvm.runJvmRes sub fuel prog st

private theorem lhasCall_eq (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (st : LhaStepState) :
    lhasCall sub fuel prog st = Jvm.runJvmRes sub fuel prog st := by
  unfold lhasCall; rfl

/-- Irreducible call barrier for recursive `Jvm.runJvmResWithHandlers` inside `lhaStepHooksOf`. -/
@[irreducible]
private def lhasCallH (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap)
    (handlers : List Jvm.JvmExceptionHandler) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (st : LhaStepState) :
    Option (Jvm.JvmExecOutcome LhaStepExt × LhaStepState) :=
  Jvm.runJvmResWithHandlers sub handlers (fun _ _ => none) fuel prog st

private theorem lhasCallH_eq (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap)
    (handlers : List Jvm.JvmExceptionHandler) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (st : LhaStepState) :
    lhasCallH sub handlers fuel prog st =
      Jvm.runJvmResWithHandlers sub handlers (fun _ _ => none) fuel prog st := by
  unfold lhasCallH; rfl

/-- Irreducible wrapper around `Algorithm.stepLevel4Node` so `jvm_auto_step` never unfolds
symbolic 16x16 cellular automaton bit-arithmetic during stepping. -/
@[irreducible]
private def lhasStepL4 (m : Algorithm.MacroCell) : UInt64 :=
  Algorithm.stepLevel4Node m

private theorem lhasStepL4_eq (m : Algorithm.MacroCell) :
    lhasStepL4 m = Algorithm.stepLevel4Node m := by
  unfold lhasStepL4; rfl

/-- Pure helper executing `f_Algorithm_stepLevel4NodeWith` by invoking the real lifted
`computeLeafMemoizedLambda$lambda$0` bytecode 4 times. -/
@[irreducible]
private def lhasRunStepLevel4With (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap)
    (nw ne sw se : UInt64) (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    Option (UInt64 × LhaStepState) :=
  let n00 := Algorithm.centeredSubnodeLevel3BitsUInt nw
  let n01 := Algorithm.centeredHorizontalSubnodeLevel3BitsUInt nw ne
  let n02 := Algorithm.centeredSubnodeLevel3BitsUInt ne
  let n10 := Algorithm.centeredVerticalSubnodeLevel3BitsUInt nw sw
  let n11 := Algorithm.centeredSubSubnodeLevel4BitsUInt nw ne sw se
  let n12 := Algorithm.centeredVerticalSubnodeLevel3BitsUInt ne se
  let n20 := Algorithm.centeredSubnodeLevel3BitsUInt sw
  let n21 := Algorithm.centeredHorizontalSubnodeLevel3BitsUInt sw se
  let n22 := Algorithm.centeredSubnodeLevel3BitsUInt se
  let leafNW := Algorithm.packLeafFrom4x4sUInt n00 n01 n10 n11
  let leafNE := Algorithm.packLeafFrom4x4sUInt n01 n02 n11 n12
  let leafSW := Algorithm.packLeafFrom4x4sUInt n10 n11 n20 n21
  let leafSE := Algorithm.packLeafFrom4x4sUInt n11 n12 n21 n22
  match lhasCall sub 20 LeanHashLifeAlgorithm_computeLeafMemoizedLambda_lambda_0_prog
      (lhaStepInitState [(0, .ext .algo), (1, .boxedULong leafNW)] hp jh) with
  | some (.boxedUInt oNW, s1) =>
    match lhasCall sub 20 LeanHashLifeAlgorithm_computeLeafMemoizedLambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .boxedULong leafNE)] s1.heap s1.jvmHeap) with
    | some (.boxedUInt oNE, s2) =>
      match lhasCall sub 20 LeanHashLifeAlgorithm_computeLeafMemoizedLambda_lambda_0_prog
          (lhaStepInitState [(0, .ext .algo), (1, .boxedULong leafSW)] s2.heap s2.jvmHeap) with
      | some (.boxedUInt oSW, s3) =>
        match lhasCall sub 20 LeanHashLifeAlgorithm_computeLeafMemoizedLambda_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, .boxedULong leafSE)] s3.heap s3.jvmHeap) with
        | some (.boxedUInt oSE, s4) =>
          some (Algorithm.packLeafFrom4x4sUInt oNW oNE oSW oSE, s4)
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Pure helper executing `f_Algorithm_stepCellNodeWith` by invoking the real lifted
`stepLevel4Lambda$lambda$0` (depth 5) or `stepCellLambda$lambda$0` (depth > 5) bytecode 4 times. -/
@[irreducible]
private def lhasRunStepCellWith (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap)
    (m : Algorithm.MacroCell) (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    Option (Algorithm.MacroCell × LhaStepState) :=
  match m with
  | .cellNode _ (.level4Node _ _ _ _ _) (.level4Node _ _ _ _ _)
                (.level4Node _ _ _ _ _) (.level4Node _ _ _ _ _) =>
    let q := Algorithm.stepQuadrants m
    match lhasCall sub 30 LeanHashLifeAlgorithm_stepLevel4Lambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.nw))] hp jh) with
    | some (.boxedULong rNw, s1) =>
      match lhasCall sub 30 LeanHashLifeAlgorithm_stepLevel4Lambda_lambda_0_prog
          (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.ne))] s1.heap s1.jvmHeap) with
      | some (.boxedULong rNe, s2) =>
        match lhasCall sub 30 LeanHashLifeAlgorithm_stepLevel4Lambda_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.sw))] s2.heap s2.jvmHeap) with
        | some (.boxedULong rSw, s3) =>
          match lhasCall sub 30 LeanHashLifeAlgorithm_stepLevel4Lambda_lambda_0_prog
              (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.se))] s3.heap s3.jvmHeap) with
          | some (.boxedULong rSe, s4) =>
            some (Algorithm.makeLevel4Node rNw rNe rSw rSe, s4)
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | .cellNode _ _ _ _ _ =>
    let q := Algorithm.stepQuadrants m
    match lhasCall sub 30 LeanHashLifeAlgorithm_stepCellLambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.nw))] hp jh) with
    | some (.ext (.macroCell rNw), s1) =>
      match lhasCall sub 30 LeanHashLifeAlgorithm_stepCellLambda_lambda_0_prog
          (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.ne))] s1.heap s1.jvmHeap) with
      | some (.ext (.macroCell rNe), s2) =>
        match lhasCall sub 30 LeanHashLifeAlgorithm_stepCellLambda_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.sw))] s2.heap s2.jvmHeap) with
        | some (.ext (.macroCell rSw), s3) =>
          match lhasCall sub 30 LeanHashLifeAlgorithm_stepCellLambda_lambda_0_prog
              (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell q.se))] s3.heap s3.jvmHeap) with
          | some (.ext (.macroCell rSe), s4) =>
            some (Algorithm.makeCellNode rNw rNe rSw rSe, s4)
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Pure helper executing `f_Algorithm_canonicalizeMacroCellWith` by invoking the real lifted
`LeanHashLifeAlgorithm` canonicalization lambdas. -/
@[irreducible]
private def lhasRunCanonicalizeWith (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap)
    (m : Algorithm.MacroCell) (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    Option (Algorithm.MacroCell × LhaStepState) :=
  match m with
  | .level4Node .. =>
    match lhasCall sub 25 LeanHashLifeAlgorithm_internLevel4Lambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) with
    | some (.ext (.macroCell r), s') => some (r, s')
    | _ => none
  | .cellNode _ nw ne sw se =>
    match lhasCall sub 25 LeanHashLifeAlgorithm_findExistingCellLambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) with
    | some (.ext (.macroCell existing), sFind) => some (existing, sFind)
    | some (.null, sFind) =>
      if m.size == 0 then
        match lhasCall sub 25 LeanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell nw))] sFind.heap sFind.jvmHeap) with
        | some (.ext (.macroCell c), s1) =>
          match lhasCall sub 25 LeanHashLifeAlgorithm_internCellLambda_lambda_0_prog
              (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell (Algorithm.makeCellNode c c c c)))]
                s1.heap s1.jvmHeap) with
          | some (.ext (.macroCell r), s2) => some (r, s2)
          | _ => none
        | _ => none
      else
        match lhasCall sub 25 LeanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell nw))] sFind.heap sFind.jvmHeap) with
        | some (.ext (.macroCell cnw), s1) =>
          match lhasCall sub 25 LeanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda_0_prog
              (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell ne))] s1.heap s1.jvmHeap) with
          | some (.ext (.macroCell cne), s2) =>
            match lhasCall sub 25 LeanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda_0_prog
                (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell sw))] s2.heap s2.jvmHeap) with
            | some (.ext (.macroCell csw), s3) =>
              match lhasCall sub 25 LeanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda_0_prog
                  (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell se))] s3.heap s3.jvmHeap) with
              | some (.ext (.macroCell cse), s4) =>
                match lhasCall sub 25 LeanHashLifeAlgorithm_internCellLambda_lambda_0_prog
                    (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell (Algorithm.makeCellNode cnw cne csw cse)))]
                      s4.heap s4.jvmHeap) with
                | some (.ext (.macroCell r), s5) => some (r, s5)
                | _ => none
              | _ => none
            | _ => none
          | _ => none
        | _ => none
    | _ => none

/-- Irreducible helper executing `f_Algorithm_stepHashLifeStateWith` by invoking the real lifted
`stepPreparedLambda$lambda$0` bytecode on `(Algorithm.prepareStep mc).macroCell`. -/
@[irreducible]
private def lhasRunStepHashLifeStateWith (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap)
    (ox oy : Int32) (mc : Algorithm.MacroCell) (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    Option (LhaStepExt × LhaStepState) :=
  let prep := Algorithm.prepareStep mc
  match lhasCall sub 30 LeanHashLifeAlgorithm_stepPreparedLambda_lambda_0_prog
      (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell prep.macroCell))] hp jh) with
  | some (.ext (.macroCell nextMc), endSt) =>
    some (.stepState (ox + prep.offsetDelta) (oy + prep.offsetDelta) nextMc, endSt)
  | _ => none

private abbrev lhasAssocLookup {α β : Type} [BEq α] (k : α) (xs : List (α × β)) : Option β :=
  hlsAssocLookup xs k

private theorem lhas_sound_insertLeaf {c : HlStepCaches} (hs : c.Sound) (w : UInt64) :
    HlStepCaches.Sound { c with leafStep := (w, Algorithm.computeLeafNextGen8x8BranchUInt w) :: c.leafStep } :=
  ⟨hs.canonCell, hs.canonL4, hs.cellStep, hs.l4Step, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · exact hs.leafStep p h⟩

private theorem lhas_sound_insertCanonL4 {c : HlStepCaches} (hs : c.Sound) (m : Algorithm.MacroCell) :
    HlStepCaches.Sound { c with canonL4 := (m, m) :: c.canonL4 } :=
  ⟨hs.canonCell, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · exact hs.canonL4 p h,
   hs.cellStep, hs.l4Step, hs.leafStep⟩

private theorem lhas_sound_insertCanonCell {c : HlStepCaches} (hs : c.Sound) (m : Algorithm.MacroCell) :
    HlStepCaches.Sound { c with canonCell := (m, m) :: c.canonCell } :=
  ⟨fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · exact hs.canonCell p h,
   hs.canonL4, hs.cellStep, hs.l4Step, hs.leafStep⟩

private theorem lhas_sound_insertL4Step {c : HlStepCaches} (hs : c.Sound) (m : Algorithm.MacroCell) :
    HlStepCaches.Sound { c with l4Step := (m, Algorithm.stepLevel4Node m) :: c.l4Step } :=
  ⟨hs.canonCell, hs.canonL4, hs.cellStep, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · exact hs.l4Step p h, hs.leafStep⟩

private theorem lhas_sound_insertCellStep {c : HlStepCaches} (hs : c.Sound) (m : Algorithm.MacroCell) :
    HlStepCaches.Sound { c with cellStep := (m, Algorithm.hashLifeStep m) :: c.cellStep } :=
  ⟨hs.canonCell, hs.canonL4, fun p hp => by
    rcases List.mem_cons.mp hp with rfl | h
    · rfl
    · exact hs.cellStep p h,
   hs.l4Step, hs.leafStep⟩

/-- Step-indexed hooks for executing real lifted `LeanHashLifeAlgorithm` stepping bytecode.
Strictly 2-level `match cls with` dispatch, exact JVM method descriptors throughout. -/
def lhaStepHooksOf (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap) : Jvm.JvmHooks LhaStepExt LhaStepHeap where
  isSubtypeOf := lhasIsSubtypeOf
  checkInstanceOf := fun cls v => match v with | .ext e => lhasExtMatchesType cls e | _ => false
  checkCast := fun cls v => match v with
    | .ext e => if lhasExtMatchesType cls e then some (.ext e) else none
    | _ => none
  resolveStatic := fun _st cls fld _desc =>
    if cls == "androidx/tracing/EmptyCloseable" && fld == "INSTANCE" then some (.ext .emptyCloseable) else none
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepGetField := fun st cls fld _desc =>
    match cls with
    | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
      match fld, st.stack with
      | "tracer", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .tracer :: rest })
      | "leafNodeMap", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .leafNodeMap :: rest })
      | "level4NodeMap", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .level4NodeMap :: rest })
      | "cellNodeMap", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .cellNodeMap :: rest })
      | "canonicalLevel4NodeMap", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .canonicalLevel4NodeMap :: rest })
      | "canonicalCellNodeMap", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .canonicalCellNodeMap :: rest })
      | "cellNodeQueryWrapper", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .cellNodeQueryWrapper :: rest })
      | "internLevel4Lambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .internLevel4Lambda :: rest })
      | "findExistingCellLambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .findExistingCellLambda :: rest })
      | "canonicalizeSubnodeLambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .canonicalizeSubnodeLambda :: rest })
      | "internCellLambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .internCellLambda :: rest })
      | "stepLevel4Lambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .stepLevel4Lambda :: rest })
      | "stepCellLambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .stepCellLambda :: rest })
      | "computeLeafMemoizedLambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .computeLeafMemoizedLambda :: rest })
      | "stepPreparedLambda", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .stepPreparedLambda :: rest })
      | "computedGenerations", .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.computedGenerations :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepPutField := fun st cls fld _desc =>
    match cls with
    | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
      match fld, st.stack with
      | "computedGenerations", .i64 g :: .ext .algo :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with computedGenerations := g } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic := fun st name bsmArg _desc =>
    match name with
    | "LambdaMetafactory" =>
      if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm.internCellLambda$lambda$0$0:(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Equivalence$Wrapper;" then
        match st.stack with
        | .ext .algo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .internCellLambda00 :: rest })
        | _ => .inr none
      else .inr none
    | _ => .inr none
  stepInvokeSpecial := fun st cls method desc =>
    match cls with
    | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
      match method, desc, st.stack with
      | "makeCanonical", "(Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
          useCache :: mc :: self :: rest =>
        match lhasCall sub 40 LeanHashLifeAlgorithm_makeCanonical_prog
            (lhaStepInitState [(0, self), (1, mc), (2, useCache)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "computeNextGenerationMemoized-VKZWuLQ", "(J)I", leaf :: self :: rest =>
        match lhasCall sub 25 LeanHashLifeAlgorithm_computeNextGenerationMemoized_prog
            (lhaStepInitState [(0, self), (1, leaf)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "computeNextGeneration-ZIaKswc", "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)J",
          useCache :: mc :: self :: rest =>
        match lhasCallH sub LeanHashLifeAlgorithm_computeNextGeneration_handlers 120
            LeanHashLifeAlgorithm_computeNextGeneration_prog
            (lhaStepInitState [(0, self), (1, mc), (2, useCache)] st.heap st.jvmHeap) with
        | some (.returned rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | "computeNextGeneration", "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
          useCache :: mc :: self :: rest =>
        match lhasCallH sub LeanHashLifeAlgorithm_computeNextGeneration_1_handlers 140
            LeanHashLifeAlgorithm_computeNextGeneration_1_prog
            (lhaStepInitState [(0, self), (1, mc), (2, useCache)] st.heap st.jvmHeap) with
        | some (.returned rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1" =>
      match method, desc, st.stack with
      | "<init>", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)V", algoVal :: selfVal :: rest =>
        match lhasCall sub 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_init_prog
            (lhaStepInitState [(0, selfVal), (1, algoVal)] st.heap st.jvmHeap) with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls with
    | "kotlin/jvm/internal/Intrinsics" =>
      match method, desc, st.stack with
      | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "checkNotNull", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "kotlin/UInt" =>
      match method, desc, st.stack with
      | "constructor-impl", "(I)I", .i32 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | "box-impl", "(I)Lkotlin/UInt;", .i32 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedUInt v :: rest })
      | _, _, _ => .inr none
    | "kotlin/ULong" =>
      match method, desc, st.stack with
      | "box-impl", "(J)Lkotlin/ULong;", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedULong v :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/HashLifeComputationKt" =>
      match method, desc, st.stack with
      | "computeNextGeneration-VKZWuLQ", "(J)I", .i64 w :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (Algorithm.computeLeafNextGen8x8BranchUInt w) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
      match method, desc, st.stack with
      | "makeCanonical$default", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
          marker :: mask :: useCache :: mc :: self :: rest =>
        match lhasCall sub 25 LeanHashLifeAlgorithm_makeCanonical_default_prog
            (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$makeCanonical", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
          useCache :: mc :: self :: rest =>
        match lhasCall sub 20 LeanHashLifeAlgorithm_access_makeCanonical_prog
            (lhaStepInitState [(0, self), (1, mc), (2, useCache)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$getLevel4NodeMap$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/ObjectLongCache;",
          self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_getLevel4NodeMap_p_prog
            (lhaStepInitState [(0, self)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$getCellNodeMap$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Cache;",
          self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_getCellNodeMap_p_prog
            (lhaStepInitState [(0, self)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$getCellNodeQueryWrapper$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper;",
          self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_getCellNodeQueryWrapper_p_prog
            (lhaStepInitState [(0, self)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$getStepLevel4Lambda$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
          self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_getStepLevel4Lambda_p_prog
            (lhaStepInitState [(0, self)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$getStepCellLambda$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
          self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_getStepCellLambda_p_prog
            (lhaStepInitState [(0, self)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$getStepPreparedLambda$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
          self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_getStepPreparedLambda_p_prog
            (lhaStepInitState [(0, self)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$getComputedGenerations$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)J",
          self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_getComputedGenerations_p_prog
            (lhaStepInitState [(0, self)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "access$setComputedGenerations$p", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;J)V",
          genVal :: self :: rest =>
        match lhasCall sub 10 LeanHashLifeAlgorithm_access_setComputedGenerations_p_prog
            (lhaStepInitState [(0, self), (1, genVal)] st.heap st.jvmHeap) with
        | some (.unit, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | _ => .inr none
      | "computeNextGeneration-ZIaKswc$default", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)J",
          marker :: mask :: useCache :: mc :: self :: rest =>
        match lhasCall sub 25 LeanHashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
            (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "computeNextGeneration$default", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
          marker :: mask :: useCache :: mc :: self :: rest =>
        match lhasCall sub 25 LeanHashLifeAlgorithm_computeNextGeneration_default_prog
            (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/MacroCellLeanKt" =>
      match method, desc, st.stack with
      | "f_Algorithm_canonicalizeMacroCellWith",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/MacroCell;",
          .ext .internCellLambda :: .ext .canonicalizeSubnodeLambda :: .ext .findExistingCellLambda ::
            .ext .internLevel4Lambda :: .ext (.macroCell m) :: rest =>
        match lhasRunCanonicalizeWith sub m st.heap st.jvmHeap with
        | some (r, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell r) :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "f_Algorithm_stepLevel4Node", "(Lcom/alexvanyo/composelife/model/MacroCell;)J",
          .ext (.macroCell m) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (lhasStepL4 m) :: rest })
      | "f_Algorithm_stepLevel4NodeWith", "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;)J",
          .ext .computeLeafMemoizedLambda :: .ext (.macroCell (.level4Node _ nw ne sw se)) :: rest =>
        match lhasRunStepLevel4With sub nw ne sw se st.heap st.jvmHeap with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "f_Algorithm_stepCellNodeWith",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/MacroCell;",
          .ext .stepCellLambda :: .ext .stepLevel4Lambda :: .ext (.macroCell m) :: rest =>
        match lhasRunStepCellWith sub m st.heap st.jvmHeap with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell rv) :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "f_Algorithm_stepHashLifeStateWith",
          "(Lcom/alexvanyo/composelife/model/HashLifeStepState;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/HashLifeStepState;",
          .ext .stepPreparedLambda :: .ext (.stepState ox oy mc) :: rest =>
        match lhasRunStepHashLifeStateWith sub ox oy mc st.heap st.jvmHeap with
        | some (extRes, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext extRes :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls with
    | "androidx/tracing/Tracer" =>
      match method, desc, st.stack with
      | "isCategoryEnabled", "(Ljava/lang/String;)Z", _ :: .ext .tracer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | _, _, _ => .inr none
    | "kotlin/ULong" =>
      match method, desc, st.stack with
      | "unbox-impl", "()J", .boxedULong v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper" =>
      match method, desc, st.stack with
      | "set", "(Ljava/lang/Object;)Lcom/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper;",
          .ext (.macroCell m) :: .ext .cellNodeQueryWrapper :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .cellNodeQueryWrapper :: rest, heap := { st.heap with queryWrapper := some m } })
      | "toPermanentWrapper", "()Lcom/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper;",
          .ext .cellNodeQueryWrapper :: rest =>
        match st.heap.queryWrapper with
        | some m => .inl (some { st with pc := st.pc + 1, stack := .ext (.fixedWrapper m) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper" =>
      match method, desc, st.stack with
      | "getValue", "()Ljava/lang/Object;", .ext (.fixedWrapper m) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell m) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/LongIntCache" =>
      match method, desc, st.stack with
      | "get-VKZWuLQ", "(J)I", .i64 w :: .ext .leafNodeMap :: rest =>
        match lhasAssocLookup w st.heap.caches.leafStep with
        | some v => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | none =>
          match lhasCall sub 15 LeanHashLifeAlgorithm_leafNodeMap_lambda_0_prog
              (lhaStepInitState [(0, .boxedULong w)] st.heap st.jvmHeap) with
          | some (.i32 v, endSt) =>
            let caches' := { endSt.heap.caches with leafStep := (w, v) :: endSt.heap.caches.leafStep }
            .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest, heap := { endSt.heap with caches := caches' }, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/ObjectLongCache" =>
      match method, desc, st.stack with
      | "get-I7RO_PI", "(Ljava/lang/Object;)J", .ext (.macroCell m) :: .ext .level4NodeMap :: rest =>
        match lhasAssocLookup m st.heap.caches.l4Step with
        | some v => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | none =>
          match lhasCall sub 30 LeanHashLifeAlgorithm_level4NodeMap_lambda_0_prog
              (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] st.heap st.jvmHeap) with
          | some (.boxedULong v, endSt) =>
            let caches' := { endSt.heap.caches with l4Step := (m, v) :: endSt.heap.caches.l4Step }
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest, heap := { endSt.heap with caches := caches' }, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/algorithm/Cache" =>
      match method, desc, st.stack with
      | "getMap", "()Ljava/util/Map;", .ext .canonicalCellNodeMap :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .canonicalCellNodeMapBacking :: rest })
      | "get", "(Ljava/lang/Object;)Ljava/lang/Object;",
          .ext (.macroCell m) :: .ext .canonicalLevel4NodeMap :: rest =>
        match lhasAssocLookup m st.heap.caches.canonL4 with
        | some v => .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest })
        | none =>
          match lhasCall sub 15 LeanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
              (lhaStepInitState [(0, .ext (.macroCell m))] st.heap st.jvmHeap) with
          | some (.ext (.macroCell v), endSt) =>
            let caches' := { endSt.heap.caches with canonL4 := (m, v) :: endSt.heap.caches.canonL4 }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest, heap := { endSt.heap with caches := caches' }, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
      | "getWithQuery", "(Ljava/lang/Object;Lkotlin/jvm/functions/Function0;)Ljava/lang/Object;",
          .ext .internCellLambda00 :: .ext .cellNodeQueryWrapper :: .ext .canonicalCellNodeMap :: rest =>
        match st.heap.queryWrapper with
        | some m =>
          match lhasAssocLookup m st.heap.caches.canonCell with
          | some v => .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest })
          | none =>
            match lhasCall sub 15 LeanHashLifeAlgorithm_internCellLambda_lambda_0_0_prog
                (lhaStepInitState [(0, .ext .algo)] st.heap st.jvmHeap) with
            | some (keyVal, sKey) =>
              match lhasCall sub 15 LeanHashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
                  (lhaStepInitState [(0, keyVal)] sKey.heap sKey.jvmHeap) with
              | some (.ext (.macroCell v), endSt) =>
                let caches' := { endSt.heap.caches with canonCell := (m, v) :: endSt.heap.caches.canonCell }
                .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest, heap := { endSt.heap with caches := caches' }, jvmHeap := endSt.jvmHeap })
              | _ => .inr none
            | none => .inr none
        | none => .inr none
      | "getWithQuery", "(Ljava/lang/Object;Lkotlin/jvm/functions/Function0;)Ljava/lang/Object;",
          fn0 :: .ext .cellNodeQueryWrapper :: .ext .cellNodeMap :: rest =>
        match st.heap.queryWrapper with
        | some m =>
          match lhasAssocLookup m st.heap.caches.cellStep with
          | some v => .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest })
          | none =>
            match lhasCall sub 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_prog
                (lhaStepInitState [(0, fn0)] st.heap st.jvmHeap) with
            | some (keyVal, sKey) =>
              match lhasCall sub 30 LeanHashLifeAlgorithm_cellNodeMap_lambda_0_prog
                  (lhaStepInitState [(0, .ext .algo), (1, keyVal)] sKey.heap sKey.jvmHeap) with
              | some (.ext (.macroCell v), endSt) =>
                let caches' := { endSt.heap.caches with cellStep := (m, v) :: endSt.heap.caches.cellStep }
                .inl (some { st with pc := st.pc + 1, stack := .ext (.macroCell v) :: rest, heap := { endSt.heap with caches := caches' }, jvmHeap := endSt.jvmHeap })
              | _ => .inr none
            | none => .inr none
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls with
    | "java/lang/AutoCloseable" =>
      match method, desc, st.stack with
      | "close", "()V", .ext .emptyCloseable :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with closedTraceCount := st.heap.closedTraceCount + 1 } })
      | _, _, _ => .inr none
    | "java/util/Map" =>
      match method, desc, st.stack with
      | "get", "(Ljava/lang/Object;)Ljava/lang/Object;",
          .ext .cellNodeQueryWrapper :: .ext .canonicalCellNodeMapBacking :: rest =>
        match st.heap.queryWrapper with
        | some m =>
          let res : LhaStepVal := match lhasAssocLookup m st.heap.caches.canonCell with
            | some v => .ext (.macroCell v)
            | none => .null
          .inl (some { st with pc := st.pc + 1, stack := res :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | _ => .inr none

/-- Step-indexed recursive hook tower for `LeanHashLifeAlgorithm` stepping. -/
def lhaStepHooks : Nat → Jvm.JvmHooks LhaStepExt LhaStepHeap
  | 0 => {}
  | n + 1 => lhaStepHooksOf (lhaStepHooks n)

/-! ### Section 2: Zero-Unfolding Dispatch Lemmas & Tactics -/

private theorem lhas_assocLookup_sound {K V : Type} [BEq K] [LawfulBEq K]
    {spec : K → V} {entries : List (K × V)} {k : K} {v : V}
    (hs : ∀ e ∈ entries, e.2 = spec e.1) (hl : lhasAssocLookup k entries = some v) :
    v = spec k := by
  unfold lhasAssocLookup hlsAssocLookup at hl
  cases hfind : entries.find? (fun p => p.1 == k) with
  | none => rw [hfind] at hl; cases hl
  | some p =>
    rw [hfind] at hl
    injection hl with hv
    have hmem : p ∈ entries := List.mem_of_find?_eq_some hfind
    have hpred : (p.1 == k) = true := by simpa using List.find?_some hfind
    have hkey : p.1 = k := beq_iff_eq.mp hpred
    rw [← hv, hs p hmem, hkey]

private theorem lhas_runFast_invokestatic {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {rest : List Jvm.JvmInstr} {stk stk' : List (Jvm.JvmVal Ext)}
    {locs locs' : Nat → Jvm.JvmVal Ext} {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    {cls method desc : String}
    (hstep : Jvm.stepInvokeStaticGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokestatic cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ rfl (by simp)]
  dsimp only [Jvm.stepInstr]; rw [hstep]; simp

private theorem lhas_runFast_invokevirtual {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {rest : List Jvm.JvmInstr} {stk stk' : List (Jvm.JvmVal Ext)}
    {locs locs' : Nat → Jvm.JvmVal Ext} {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    {cls method desc : String}
    (hstep : Jvm.stepInvokeVirtualGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokevirtual cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ rfl (by simp)]
  dsimp only [Jvm.stepInstr]; rw [hstep]; simp

private theorem lhas_runFast_invokespecial {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {rest : List Jvm.JvmInstr} {stk stk' : List (Jvm.JvmVal Ext)}
    {locs locs' : Nat → Jvm.JvmVal Ext} {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    {cls method desc : String}
    (hstep : Jvm.stepInvokeSpecialGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokespecial cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc _ rest ⟨pc, stk, locs, jh, hp⟩ rfl (by simp)]
  dsimp only [Jvm.stepInstr]; rw [hstep]; simp

private theorem lhas_runFastH_step_nonbranch {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc : Nat)
    (instr : Jvm.JvmInstr) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (hbr : Jvm.isBranchInstr instr = false) (hno : instr ≠ .athrow)
    (hstep : Jvm.stepInstr hooks instr { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc (instr :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest st' := by
  cases instr <;> simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr] at hbr hno ⊢ <;>
    (rw [hstep]; simp [hpc])

private theorem lhas_runFastH_invokestatic {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc : Nat} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap} {cls method desc : String}
    (hstep : Jvm.stepInvokeStaticGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc
      (.invokestatic cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest
      ⟨pc + 1, stk', locs', jh', hp'⟩ :=
  lhas_runFastH_step_nonbranch hooks handlers fuel prog pc _ rest _ _ rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; exact hstep) rfl

private theorem lhas_runFastH_invokevirtual {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc : Nat} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap} {cls method desc : String}
    (hstep : Jvm.stepInvokeVirtualGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc
      (.invokevirtual cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest
      ⟨pc + 1, stk', locs', jh', hp'⟩ :=
  lhas_runFastH_step_nonbranch hooks handlers fuel prog pc _ rest _ _ rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; exact hstep) rfl

private theorem lhas_runFastH_invokespecial {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {handlers : List Jvm.JvmExceptionHandler}
    {fuel : Nat} {prog : List Jvm.JvmInstr} {pc : Nat} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap} {cls method desc : String}
    (hstep : Jvm.stepInvokeSpecialGeneric hooks ⟨pc, stk, locs, jh, hp⟩ cls method desc =
      .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (fuel + 1) prog pc
      (.invokespecial cls method desc :: rest) ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) fuel prog (pc + 1) rest
      ⟨pc + 1, stk', locs', jh', hp'⟩ :=
  lhas_runFastH_step_nonbranch hooks handlers fuel prog pc _ rest _ _ rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; exact hstep) rfl

private theorem lhas_runFast_step_nonbranch {Ext Heap : Type}
    {hooks : Jvm.JvmHooks Ext Heap} {fuel : Nat} {prog : List Jvm.JvmInstr}
    {pc : Nat} {instr : Jvm.JvmInstr} {rest : List Jvm.JvmInstr}
    {stk stk' : List (Jvm.JvmVal Ext)} {locs locs' : Nat → Jvm.JvmVal Ext}
    {jh jh' : Jvm.JvmHeap Ext} {hp hp' : Heap}
    (hbr : Jvm.isBranchInstr instr = false)
    (hnoI2l : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr hooks instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks fuel prog pc instr rest ⟨pc, stk, locs, jh, hp⟩ hbr hnoI2l]
  rw [hstep]; simp

private theorem lhas_updateField_push (cls fld : String) (v : LhaStepVal) :
    ∀ (l : List (Jvm.HeapObj LhaStepExt)),
      Jvm.updateInstanceFieldInList lhasIsSubtypeOf cls fld v (l ++ [.instance cls []]) l.length =
        .updated (l ++ [.instance cls [(fld, v)]])
  | [] => by simp [Jvm.updateInstanceFieldInList]
  | o :: os => by
    simp only [List.cons_append, List.length_cons, Jvm.updateInstanceFieldInList]
    rw [lhas_updateField_push cls fld v os]

private theorem lhas_step_putfield_fresh {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {objs : Array (Jvm.HeapObj LhaStepExt)} {hp : LhaStepHeap}
    {cls fld desc : String} {v : LhaStepVal} {rest : List LhaStepVal}
    (hnarrow : Jvm.narrowForFieldDesc desc v = v) :
    Jvm.stepInstr (lhaStepHooksOf sub) (.putfield cls fld desc)
      ⟨pc, v :: .heapRef objs.size :: rest, locs, ⟨objs.push (.instance cls []), []⟩, hp⟩ =
    .inl (some ⟨pc + 1, rest, locs, ⟨objs.push (.instance cls [(fld, v)]), []⟩, hp⟩) := by
  cases objs with | mk l =>
  dsimp only [Jvm.stepInstr, lhaStepHooksOf, Array.push, Array.size]
  rw [List.concat_eq_append, hnarrow, lhas_updateField_push]
  simp only [List.concat_eq_append]

private theorem lhas_step_object_init_heap {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {addr : Nat} {cls : String} {fields : List (String × LhaStepVal)} {rest : List LhaStepVal}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInvokeSpecialGeneric (lhaStepHooksOf sub)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ "java/lang/Object" "<init>" "()V" =
    .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInvokeSpecialGeneric
  simp +decide only [hget]

private theorem lhas_step_getfield_heap {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {addr : Nat} {cls fld desc : String} {fields : List (String × LhaStepVal)}
    {v : LhaStepVal} {rest : List LhaStepVal}
    (hget : jh.get? addr = some (.instance cls fields))
    (hf : (fields.find? (fun p => p.1 == fld)).map Prod.snd = some v) :
    Jvm.stepInstr (lhaStepHooksOf sub) (.getfield cls fld desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr; dsimp only [lhaStepHooksOf]; rw [hget]; simp [hf]

private theorem lhas_step_checkcast_heap {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {addr : Nat} {objCls supCls : String} {fields : List (String × LhaStepVal)} {rest : List LhaStepVal}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (objCls == supCls || lhasIsSubtypeOf objCls supCls) = true) :
    Jvm.stepInstr (lhaStepHooksOf sub) (.checkcast supCls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  have hsub' : (supCls = objCls ∨ supCls = "java/lang/Object") ∨ lhasIsSubtypeOf objCls supCls = true := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hsub
    rcases hsub with rfl | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf Jvm.HeapObj.matchesType
  dsimp only [lhaStepHooksOf]; rw [hget]; simp [hsub']

-- Zero-unfolding call dispatch lemmas
private theorem lhas_call_leafMap_hit {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {w : UInt64} {v : UInt32} {rest : List LhaStepVal}
    (hl : lhasAssocLookup w hp.caches.leafStep = some v) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .i64 w :: .ext .leafNodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LongIntCache" "get-VKZWuLQ" "(J)I" =
    .inl (some ⟨pc + 1, .i32 v :: rest, locs, jh, hp⟩) := by
  change ((match lhasAssocLookup w hp.caches.leafStep with
    | some v => .inl (some ⟨pc + 1, .i32 v :: rest, locs, jh, hp⟩)
    | none => match lhasCall sub 15 LeanHashLifeAlgorithm_leafNodeMap_lambda_0_prog
        (lhaStepInitState [(0, .boxedULong w)] hp jh) with
      | some (.i32 v, endSt) =>
        let caches' := { endSt.heap.caches with leafStep := (w, v) :: endSt.heap.caches.leafStep }
        .inl (some ⟨pc + 1, .i32 v :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
      | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hl]

private theorem lhas_call_leafMap_miss {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {w : UInt64} {v : UInt32} {rest : List LhaStepVal}
    (hl : lhasAssocLookup w hp.caches.leafStep = none)
    (hrun : Jvm.runJvmRes sub 15 LeanHashLifeAlgorithm_leafNodeMap_lambda_0_prog
      (lhaStepInitState [(0, .boxedULong w)] hp jh) = some (.i32 v, endSt)) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .i64 w :: .ext .leafNodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LongIntCache" "get-VKZWuLQ" "(J)I" =
    .inl (some ⟨pc + 1, .i32 v :: rest, locs, endSt.jvmHeap,
      { endSt.heap with caches := { endSt.heap.caches with leafStep := (w, v) :: endSt.heap.caches.leafStep } }⟩) := by
  change ((match lhasAssocLookup w hp.caches.leafStep with
    | some v => .inl (some ⟨pc + 1, .i32 v :: rest, locs, jh, hp⟩)
    | none => match lhasCall sub 15 LeanHashLifeAlgorithm_leafNodeMap_lambda_0_prog
        (lhaStepInitState [(0, .boxedULong w)] hp jh) with
      | some (.i32 v, endSt) =>
        let caches' := { endSt.heap.caches with leafStep := (w, v) :: endSt.heap.caches.leafStep }
        .inl (some ⟨pc + 1, .i32 v :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
      | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hl, lhasCall_eq, hrun]

private theorem lhas_call_canonL4_hit {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {m v : Algorithm.MacroCell} {rest : List LhaStepVal}
    (hl : lhasAssocLookup m hp.caches.canonL4 = some v) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext .canonicalLevel4NodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩) := by
  change ((match lhasAssocLookup m hp.caches.canonL4 with
    | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
    | none => match lhasCall sub 15 LeanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
        (lhaStepInitState [(0, .ext (.macroCell m))] hp jh) with
      | some (.ext (.macroCell v), endSt) =>
        let caches' := { endSt.heap.caches with canonL4 := (m, v) :: endSt.heap.caches.canonL4 }
        .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
      | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hl]

private theorem lhas_call_canonL4_miss {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {m v : Algorithm.MacroCell} {rest : List LhaStepVal}
    (hl : lhasAssocLookup m hp.caches.canonL4 = none)
    (hrun : Jvm.runJvmRes sub 15 LeanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
      (lhaStepInitState [(0, .ext (.macroCell m))] hp jh) = some (.ext (.macroCell v), endSt)) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext .canonicalLevel4NodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "get" "(Ljava/lang/Object;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap,
      { endSt.heap with caches := { endSt.heap.caches with canonL4 := (m, v) :: endSt.heap.caches.canonL4 } }⟩) := by
  change ((match lhasAssocLookup m hp.caches.canonL4 with
    | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
    | none => match lhasCall sub 15 LeanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
        (lhaStepInitState [(0, .ext (.macroCell m))] hp jh) with
      | some (.ext (.macroCell v), endSt) =>
        let caches' := { endSt.heap.caches with canonL4 := (m, v) :: endSt.heap.caches.canonL4 }
        .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
      | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hl, lhasCall_eq, hrun]

private theorem lhas_call_canonCell_hit {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {m v : Algorithm.MacroCell} {rest : List LhaStepVal}
    (hq : hp.queryWrapper = some m) (hl : lhasAssocLookup m hp.caches.canonCell = some v) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext .internCellLambda00 :: .ext .cellNodeQueryWrapper :: .ext .canonicalCellNodeMap :: rest,
        locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "getWithQuery"
      "(Ljava/lang/Object;Lkotlin/jvm/functions/Function0;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩) := by
  change ((match hp.queryWrapper with
    | some m => match lhasAssocLookup m hp.caches.canonCell with
      | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
      | none => match lhasCall sub 15 LeanHashLifeAlgorithm_internCellLambda_lambda_0_0_prog
          (lhaStepInitState [(0, .ext .algo)] hp jh) with
        | some (keyVal, sKey) => match lhasCall sub 15 LeanHashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
            (lhaStepInitState [(0, keyVal)] sKey.heap sKey.jvmHeap) with
          | some (.ext (.macroCell v), endSt) =>
            let caches' := { endSt.heap.caches with canonCell := (m, v) :: endSt.heap.caches.canonCell }
            .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
          | _ => .inr none
        | none => .inr none
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hq]; dsimp only; rw [hl]

private theorem lhas_call_canonCell_miss {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {sKey endSt : LhaStepState} {m v : Algorithm.MacroCell} {keyVal : LhaStepVal} {rest : List LhaStepVal}
    (hq : hp.queryWrapper = some m) (hl : lhasAssocLookup m hp.caches.canonCell = none)
    (hkey : Jvm.runJvmRes sub 15 LeanHashLifeAlgorithm_internCellLambda_lambda_0_0_prog
      (lhaStepInitState [(0, .ext .algo)] hp jh) = some (keyVal, sKey))
    (hrun : Jvm.runJvmRes sub 15 LeanHashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
      (lhaStepInitState [(0, keyVal)] sKey.heap sKey.jvmHeap) = some (.ext (.macroCell v), endSt)) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext .internCellLambda00 :: .ext .cellNodeQueryWrapper :: .ext .canonicalCellNodeMap :: rest,
        locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "getWithQuery"
      "(Ljava/lang/Object;Lkotlin/jvm/functions/Function0;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap,
      { endSt.heap with caches := { endSt.heap.caches with canonCell := (m, v) :: endSt.heap.caches.canonCell } }⟩) := by
  change ((match hp.queryWrapper with
    | some m => match lhasAssocLookup m hp.caches.canonCell with
      | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
      | none => match lhasCall sub 15 LeanHashLifeAlgorithm_internCellLambda_lambda_0_0_prog
          (lhaStepInitState [(0, .ext .algo)] hp jh) with
        | some (keyVal, sKey) => match lhasCall sub 15 LeanHashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
            (lhaStepInitState [(0, keyVal)] sKey.heap sKey.jvmHeap) with
          | some (.ext (.macroCell v), endSt) =>
            let caches' := { endSt.heap.caches with canonCell := (m, v) :: endSt.heap.caches.canonCell }
            .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
          | _ => .inr none
        | none => .inr none
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hq]; dsimp only; rw [hl, lhasCall_eq, hkey]; dsimp only; rw [lhasCall_eq, hrun]

private theorem lhas_call_level4Map_hit {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {m : Algorithm.MacroCell} {v : UInt64} {rest : List LhaStepVal}
    (hl : lhasAssocLookup m hp.caches.l4Step = some v) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext .level4NodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/ObjectLongCache" "get-I7RO_PI" "(Ljava/lang/Object;)J" =
    .inl (some ⟨pc + 1, .i64 v :: rest, locs, jh, hp⟩) := by
  change ((match lhasAssocLookup m hp.caches.l4Step with
    | some v => .inl (some ⟨pc + 1, .i64 v :: rest, locs, jh, hp⟩)
    | none => match lhasCall sub 30 LeanHashLifeAlgorithm_level4NodeMap_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) with
      | some (.boxedULong v, endSt) =>
        let caches' := { endSt.heap.caches with l4Step := (m, v) :: endSt.heap.caches.l4Step }
        .inl (some ⟨pc + 1, .i64 v :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
      | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hl]

private theorem lhas_call_level4Map_miss {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {m : Algorithm.MacroCell} {v : UInt64} {rest : List LhaStepVal}
    (hl : lhasAssocLookup m hp.caches.l4Step = none)
    (hrun : Jvm.runJvmRes sub 30 LeanHashLifeAlgorithm_level4NodeMap_lambda_0_prog
      (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) = some (.boxedULong v, endSt)) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: .ext .level4NodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/ObjectLongCache" "get-I7RO_PI" "(Ljava/lang/Object;)J" =
    .inl (some ⟨pc + 1, .i64 v :: rest, locs, endSt.jvmHeap,
      { endSt.heap with caches := { endSt.heap.caches with l4Step := (m, v) :: endSt.heap.caches.l4Step } }⟩) := by
  change ((match lhasAssocLookup m hp.caches.l4Step with
    | some v => .inl (some ⟨pc + 1, .i64 v :: rest, locs, jh, hp⟩)
    | none => match lhasCall sub 30 LeanHashLifeAlgorithm_level4NodeMap_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) with
      | some (.boxedULong v, endSt) =>
        let caches' := { endSt.heap.caches with l4Step := (m, v) :: endSt.heap.caches.l4Step }
        .inl (some ⟨pc + 1, .i64 v :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
      | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hl, lhasCall_eq, hrun]

private theorem lhas_call_cellMap_hit {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {addr : Nat} {m v : Algorithm.MacroCell} {rest : List LhaStepVal}
    (hq : hp.queryWrapper = some m) (hl : lhasAssocLookup m hp.caches.cellStep = some v) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .heapRef addr :: .ext .cellNodeQueryWrapper :: .ext .cellNodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "getWithQuery"
      "(Ljava/lang/Object;Lkotlin/jvm/functions/Function0;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩) := by
  change ((match hp.queryWrapper with
    | some m => match lhasAssocLookup m hp.caches.cellStep with
      | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
      | none => match lhasCall sub 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_prog
          (lhaStepInitState [(0, .heapRef addr)] hp jh) with
        | some (keyVal, sKey) => match lhasCall sub 30 LeanHashLifeAlgorithm_cellNodeMap_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, keyVal)] sKey.heap sKey.jvmHeap) with
          | some (.ext (.macroCell v), endSt) =>
            let caches' := { endSt.heap.caches with cellStep := (m, v) :: endSt.heap.caches.cellStep }
            .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
          | _ => .inr none
        | none => .inr none
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hq]; dsimp only; rw [hl]

private theorem lhas_call_cellMap_miss {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {sKey endSt : LhaStepState} {addr : Nat} {keyVal : LhaStepVal} {m v : Algorithm.MacroCell}
    {rest : List LhaStepVal}
    (hq : hp.queryWrapper = some m) (hl : lhasAssocLookup m hp.caches.cellStep = none)
    (hkey : Jvm.runJvmRes sub 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_prog
      (lhaStepInitState [(0, .heapRef addr)] hp jh) = some (keyVal, sKey))
    (hrun : Jvm.runJvmRes sub 30 LeanHashLifeAlgorithm_cellNodeMap_lambda_0_prog
      (lhaStepInitState [(0, .ext .algo), (1, keyVal)] sKey.heap sKey.jvmHeap) = some (.ext (.macroCell v), endSt)) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .heapRef addr :: .ext .cellNodeQueryWrapper :: .ext .cellNodeMap :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Cache" "getWithQuery"
      "(Ljava/lang/Object;Lkotlin/jvm/functions/Function0;)Ljava/lang/Object;" =
    .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap,
      { endSt.heap with caches := { endSt.heap.caches with cellStep := (m, v) :: endSt.heap.caches.cellStep } }⟩) := by
  change ((match hp.queryWrapper with
    | some m => match lhasAssocLookup m hp.caches.cellStep with
      | some v => .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, jh, hp⟩)
      | none => match lhasCall sub 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_prog
          (lhaStepInitState [(0, .heapRef addr)] hp jh) with
        | some (keyVal, sKey) => match lhasCall sub 30 LeanHashLifeAlgorithm_cellNodeMap_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, keyVal)] sKey.heap sKey.jvmHeap) with
          | some (.ext (.macroCell v), endSt) =>
            let caches' := { endSt.heap.caches with cellStep := (m, v) :: endSt.heap.caches.cellStep }
            .inl (some ⟨pc + 1, .ext (.macroCell v) :: rest, locs, endSt.jvmHeap, { endSt.heap with caches := caches' }⟩)
          | _ => .inr none
        | none => .inr none
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hq]; dsimp only; rw [hl, lhasCall_eq, hkey]; dsimp only; rw [lhasCall_eq, hrun]

private theorem lhas_call_makeCanonical {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self mc useCache rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 40 LeanHashLifeAlgorithm_makeCanonical_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (lhaStepHooksOf sub)
      ⟨pc, useCache :: mc :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "makeCanonical"
      "(Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 40 LeanHashLifeAlgorithm_makeCanonical_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_makeCanonical_default {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self mc useCache mask marker rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 25 LeanHashLifeAlgorithm_makeCanonical_default_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, marker :: mask :: useCache :: mc :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "makeCanonical$default"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 25 LeanHashLifeAlgorithm_makeCanonical_default_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_makeCanonical {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self mc useCache rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 20 LeanHashLifeAlgorithm_access_makeCanonical_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, useCache :: mc :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$makeCanonical"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 20 LeanHashLifeAlgorithm_access_makeCanonical_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_computeNextGenMemo {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self leaf rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 25 LeanHashLifeAlgorithm_computeNextGenerationMemoized_prog
      (lhaStepInitState [(0, self), (1, leaf)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (lhaStepHooksOf sub)
      ⟨pc, leaf :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "computeNextGenerationMemoized-VKZWuLQ" "(J)I" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 25 LeanHashLifeAlgorithm_computeNextGenerationMemoized_prog
      (lhaStepInitState [(0, self), (1, leaf)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_computeNextGen_l4 {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self mc useCache rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmResWithHandlers sub LeanHashLifeAlgorithm_computeNextGeneration_handlers (fun _ _ => none)
      120 LeanHashLifeAlgorithm_computeNextGeneration_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) = some (.returned rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (lhaStepHooksOf sub)
      ⟨pc, useCache :: mc :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "computeNextGeneration-ZIaKswc"
      "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)J" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCallH sub LeanHashLifeAlgorithm_computeNextGeneration_handlers 120
      LeanHashLifeAlgorithm_computeNextGeneration_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) with
    | some (.returned rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCallH_eq, hrun]

private theorem lhas_call_computeNextGen_l4_default {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self mc useCache mask marker rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 25 LeanHashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, marker :: mask :: useCache :: mc :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "computeNextGeneration-ZIaKswc$default"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)J" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 25 LeanHashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_computeNextGen_cell {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self mc useCache rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmResWithHandlers sub LeanHashLifeAlgorithm_computeNextGeneration_1_handlers (fun _ _ => none)
      140 LeanHashLifeAlgorithm_computeNextGeneration_1_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) = some (.returned rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (lhaStepHooksOf sub)
      ⟨pc, useCache :: mc :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "computeNextGeneration"
      "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCallH sub LeanHashLifeAlgorithm_computeNextGeneration_1_handlers 140
      LeanHashLifeAlgorithm_computeNextGeneration_1_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache)] hp jh) with
    | some (.returned rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCallH_eq, hrun]

private theorem lhas_call_computeNextGen_cell_default {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self mc useCache mask marker rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 25 LeanHashLifeAlgorithm_computeNextGeneration_default_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, marker :: mask :: useCache :: mc :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "computeNextGeneration$default"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 25 LeanHashLifeAlgorithm_computeNextGeneration_default_prog
      (lhaStepInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_cng21_init {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {selfVal algoVal : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_init_prog
      (lhaStepInitState [(0, selfVal), (1, algoVal)] hp jh) = some (.unit, endSt)) :
    Jvm.stepInvokeSpecialGeneric (lhaStepHooksOf sub)
      ⟨pc, algoVal :: selfVal :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1" "<init>"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)V" =
    .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_init_prog
      (lhaStepInitState [(0, selfVal), (1, algoVal)] hp jh) with
    | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_getLevel4Map {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_getLevel4NodeMap_p_prog
      (lhaStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$getLevel4NodeMap$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/ObjectLongCache;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_getLevel4NodeMap_p_prog
      (lhaStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_getCellMap {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_getCellNodeMap_p_prog
      (lhaStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$getCellNodeMap$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Cache;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_getCellNodeMap_p_prog
      (lhaStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_getQueryWrapper {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_getCellNodeQueryWrapper_p_prog
      (lhaStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$getCellNodeQueryWrapper$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_getCellNodeQueryWrapper_p_prog
      (lhaStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_getStepL4Lam {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_getStepLevel4Lambda_p_prog
      (lhaStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$getStepLevel4Lambda$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_getStepLevel4Lambda_p_prog
      (lhaStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_getStepCellLam {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_getStepCellLambda_p_prog
      (lhaStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$getStepCellLambda$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_getStepCellLambda_p_prog
      (lhaStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_getStepPrepLam {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_getStepPreparedLambda_p_prog
      (lhaStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$getStepPreparedLambda$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_getStepPreparedLambda_p_prog
      (lhaStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_getCompGens {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self rv : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_getComputedGenerations_p_prog
      (lhaStepInitState [(0, self)] hp jh) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$getComputedGenerations$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)J" =
    .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_getComputedGenerations_p_prog
      (lhaStepInitState [(0, self)] hp jh) with
    | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_access_setCompGens {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {self genVal : LhaStepVal} {rest : List LhaStepVal}
    (hrun : Jvm.runJvmRes sub 10 LeanHashLifeAlgorithm_access_setComputedGenerations_p_prog
      (lhaStepInitState [(0, self), (1, genVal)] hp jh) = some (.unit, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub) ⟨pc, genVal :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "access$setComputedGenerations$p"
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;J)V" =
    .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasCall sub 10 LeanHashLifeAlgorithm_access_setComputedGenerations_p_prog
      (lhaStepInitState [(0, self), (1, genVal)] hp jh) with
    | some (.unit, endSt) => .inl (some ⟨pc + 1, rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | _ => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasCall_eq, hrun]

private theorem lhas_call_canonicalizeWith {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {m r : Algorithm.MacroCell} {rest : List LhaStepVal}
    (hrun : lhasRunCanonicalizeWith sub m hp jh = some (r, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext .internCellLambda :: .ext .canonicalizeSubnodeLambda :: .ext .findExistingCellLambda ::
        .ext .internLevel4Lambda :: .ext (.macroCell m) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_canonicalizeMacroCellWith"
      "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, .ext (.macroCell r) :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasRunCanonicalizeWith sub m hp jh with
    | some (r, endSt) => .inl (some ⟨pc + 1, .ext (.macroCell r) :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hrun]

private theorem lhas_call_toPermanentWrapper {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {m : Algorithm.MacroCell} {rest : List LhaStepVal} (hq : hp.queryWrapper = some m) :
    Jvm.stepInvokeVirtualGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext .cellNodeQueryWrapper :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper" "toPermanentWrapper"
      "()Lcom/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper;" =
    .inl (some ⟨pc + 1, .ext (.fixedWrapper m) :: rest, locs, jh, hp⟩) := by
  change ((match hp.queryWrapper with
    | some m => .inl (some ⟨pc + 1, .ext (.fixedWrapper m) :: rest, locs, jh, hp⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hq]

private theorem lhas_call_stepLevel4Node {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {m : Algorithm.MacroCell} {rest : List LhaStepVal} :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext (.macroCell m) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_stepLevel4Node"
      "(Lcom/alexvanyo/composelife/model/MacroCell;)J" =
    .inl (some ⟨pc + 1, .i64 (Algorithm.stepLevel4Node m) :: rest, locs, jh, hp⟩) := by
  change (.inl (some ⟨pc + 1, .i64 (lhasStepL4 m) :: rest, locs, jh, hp⟩) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [lhasStepL4_eq]

private theorem lhas_call_stepLevel4With {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {hh : UInt32} {nw ne sw se rv : UInt64} {rest : List LhaStepVal}
    (hrun : lhasRunStepLevel4With sub nw ne sw se hp jh = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext .computeLeafMemoizedLambda :: .ext (.macroCell (.level4Node hh nw ne sw se)) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_stepLevel4NodeWith"
      "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;)J" =
    .inl (some ⟨pc + 1, .i64 rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasRunStepLevel4With sub nw ne sw se hp jh with
    | some (rv, endSt) => .inl (some ⟨pc + 1, .i64 rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hrun]

private theorem lhas_call_stepCellWith {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {m rv : Algorithm.MacroCell} {rest : List LhaStepVal}
    (hrun : lhasRunStepCellWith sub m hp jh = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext .stepCellLambda :: .ext .stepLevel4Lambda :: .ext (.macroCell m) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_stepCellNodeWith"
      "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/MacroCell;" =
    .inl (some ⟨pc + 1, .ext (.macroCell rv) :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasRunStepCellWith sub m hp jh with
    | some (rv, endSt) => .inl (some ⟨pc + 1, .ext (.macroCell rv) :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hrun]

private theorem lhas_call_stepHashLifeStateWith {sub : Jvm.JvmHooks LhaStepExt LhaStepHeap} {pc : Nat}
    {locs : Nat → LhaStepVal} {jh : Jvm.JvmHeap LhaStepExt} {hp : LhaStepHeap}
    {endSt : LhaStepState} {ox oy : Int32} {mc : Algorithm.MacroCell} {extRes : LhaStepExt}
    {rest : List LhaStepVal}
    (hrun : lhasRunStepHashLifeStateWith sub ox oy mc hp jh = some (extRes, endSt)) :
    Jvm.stepInvokeStaticGeneric (lhaStepHooksOf sub)
      ⟨pc, .ext .stepPreparedLambda :: .ext (.stepState ox oy mc) :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/model/MacroCellLeanKt" "f_Algorithm_stepHashLifeStateWith"
      "(Lcom/alexvanyo/composelife/model/HashLifeStepState;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/HashLifeStepState;" =
    .inl (some ⟨pc + 1, .ext extRes :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change ((match lhasRunStepHashLifeStateWith sub ox oy mc hp jh with
    | some (extRes, endSt) => .inl (some ⟨pc + 1, .ext extRes :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
    | none => .inr none) : Sum (Option LhaStepState) (Option LhaStepVal)) = _
  rw [hrun]

local macro "lhas_norm" : tactic =>
  `(tactic| (try dsimp only [lhaStepInitState, Jvm.initJvmState, List.foldl]
             try simp +decide only [Jvm.setLocal, lhas_allocFast_eq, lhas_arr_len_eq, lhas_arr_push_eq, ↓reduceIte]))

local macro "lhas_step" : tactic =>
  `(tactic| (jvm_auto_step; try lhas_norm))

/-! ### Section 3: Leaf, Canonicalization, Level-4, and CellNode Soundness -/

private theorem lhas_access_getLevel4Map_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_getLevel4NodeMap_p_prog
        (lhaStepInitState [(0, .ext .algo)] hp jh) = some (.ext .level4NodeMap, s) ∧
      s.heap = hp ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

private theorem lhas_access_getCellMap_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_getCellNodeMap_p_prog
        (lhaStepInitState [(0, .ext .algo)] hp jh) = some (.ext .cellNodeMap, s) ∧
      s.heap = hp ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

private theorem lhas_access_getQueryWrapper_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_getCellNodeQueryWrapper_p_prog
        (lhaStepInitState [(0, .ext .algo)] hp jh) = some (.ext .cellNodeQueryWrapper, s) ∧
      s.heap = hp ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

private theorem lhas_access_getStepL4Lam_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_getStepLevel4Lambda_p_prog
        (lhaStepInitState [(0, .ext .algo)] hp jh) = some (.ext .stepLevel4Lambda, s) ∧
      s.heap = hp ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

private theorem lhas_access_getStepCellLam_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_getStepCellLambda_p_prog
        (lhaStepInitState [(0, .ext .algo)] hp jh) = some (.ext .stepCellLambda, s) ∧
      s.heap = hp ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

private theorem lhas_access_getStepPrepLam_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_getStepPreparedLambda_p_prog
        (lhaStepInitState [(0, .ext .algo)] hp jh) = some (.ext .stepPreparedLambda, s) ∧
      s.heap = hp ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

private theorem lhas_access_getCompGens_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_getComputedGenerations_p_prog
        (lhaStepInitState [(0, .ext .algo)] hp jh) = some (.i64 hp.computedGenerations, s) ∧
      s.heap = hp ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

private theorem lhas_access_setCompGens_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (g : UInt64) (hp : LhaStepHeap) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ s, Jvm.runJvmRes (lhaStepHooks recDepth) 10 LeanHashLifeAlgorithm_access_setComputedGenerations_p_prog
        (lhaStepInitState [(0, .ext .algo), (1, .i64 g)] hp jh) = some (.unit, s) ∧
      s.heap = { hp with computedGenerations := g } ∧ s.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  change ∃ s, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 10 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
  · rfl
  · rfl

/-- Soundness of `LeanHashLifeAlgorithm.computeNextGenerationMemoized-VKZWuLQ` (hit & miss). -/
theorem lhaStep_computeNextGenerationMemoized_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    (w : UInt64) (hp : LhaStepHeap) (hsound : hp.caches.Sound) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 25 LeanHashLifeAlgorithm_computeNextGenerationMemoized_prog
        (lhaStepInitState [(0, .ext .algo), (1, .i64 w)] hp jh) =
        some (.i32 (Algorithm.computeLeafNextGen8x8BranchUInt w), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 1))) 25 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
  cases hlook : lhasAssocLookup w hp.caches.leafStep with
  | some v =>
    have hv := lhas_assocLookup_sound hsound.leafStep hlook
    subst hv
    generalize lhaStepHooks (r + 1) = sub
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFast_invokevirtual (lhas_call_leafMap_hit hlook)]
      lhas_step
    · exact hsound
    · rfl
    · rfl
    · rfl
  | none =>
    have hlam : ∃ s', Jvm.runJvmRes (lhaStepHooks (r + 1)) 15 LeanHashLifeAlgorithm_leafNodeMap_lambda_0_prog
        (lhaStepInitState [(0, .boxedULong w)] hp jh) =
        some (.i32 (Algorithm.computeLeafNextGen8x8BranchUInt w), s') ∧
        s'.heap = hp ∧ s'.jvmHeap = jh := by
      change ∃ s', Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 15 _ _ = _ ∧ _ ∧ _
      generalize lhaStepHooks r = sub0
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
      · rfl
      · rfl
    obtain ⟨s', hs', hsHp, hsJh⟩ := hlam
    generalize lhaStepHooks (r + 1) = sub at hs' ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFast_invokevirtual (lhas_call_leafMap_miss hlook hs')]
      lhas_step
    · rw [hsHp]; exact lhas_sound_insertLeaf hsound w
    · rw [hsHp]
    · rw [hsHp]
    · exact hsJh

private theorem lhas_computeLeafMemoizedLambda_sound (recDepth : Nat) (hrec : 3 ≤ recDepth)
    (w : UInt64) (hp : LhaStepHeap) (hsound : hp.caches.Sound) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 20 LeanHashLifeAlgorithm_computeLeafMemoizedLambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .boxedULong w)] hp jh) =
        some (.boxedUInt (Algorithm.computeLeafNextGen8x8BranchUInt w), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 3 := ⟨recDepth - 3, by omega⟩
  obtain ⟨sM, hsM, hS, hG, hT, hJ⟩ :=
    lhaStep_computeNextGenerationMemoized_sound (r + 2) (by omega) w hp hsound jh
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 2))) 20 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
  generalize lhaStepHooks (r + 2) = sub at hsM ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFast_invokespecial (lhas_call_computeNextGenMemo hsM)]
    lhas_step
  · exact hS
  · exact hG
  · exact hT
  · exact hJ

private theorem lhas_internLevel4Lambda_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 25 LeanHashLifeAlgorithm_internLevel4Lambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
        some (.ext (.macroCell m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  dsimp only
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 1))) 25 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
  cases hlook : lhasAssocLookup (Algorithm.MacroCell.level4Node hh nw ne sw se) hp.caches.canonL4 with
  | some v =>
    have hv := lhas_assocLookup_sound (spec := id) hsound.canonL4 hlook
    subst hv
    generalize lhaStepHooks (r + 1) = sub
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFast_invokevirtual (lhas_call_canonL4_hit hlook)]
      lhas_step
    · exact hsound
    · rfl
    · rfl
    · rfl
  | none =>
    have hlam : ∃ s', Jvm.runJvmRes (lhaStepHooks (r + 1)) 15 LeanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
        (lhaStepInitState [(0, .ext (.macroCell (.level4Node hh nw ne sw se)))] hp jh) =
        some (.ext (.macroCell (.level4Node hh nw ne sw se)), s') ∧
        s'.heap = hp ∧ s'.jvmHeap = jh := by
      change ∃ s', Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 15 _ _ = _ ∧ _ ∧ _
      generalize lhaStepHooks r = sub0
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
      · rfl
      · rfl
    obtain ⟨s', hs', hsHp, hsJh⟩ := hlam
    generalize lhaStepHooks (r + 1) = sub at hs' ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFast_invokevirtual (lhas_call_canonL4_miss hlook hs')]
      lhas_step
    · rw [hsHp]; exact lhas_sound_insertCanonL4 hsound _
    · rw [hsHp]
    · rw [hsHp]
    · exact hsJh

private theorem lhas_findExistingCellLambda_sound (recDepth : Nat) (hrec : 1 ≤ recDepth)
    (hh : UInt32) (nw ne sw se : Algorithm.MacroCell) (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) :
    let m := Algorithm.MacroCell.cellNode hh nw ne sw se
    (lhasAssocLookup m hp.caches.canonCell = some m →
      ∃ endSt,
        Jvm.runJvmRes (lhaStepHooks recDepth) 25 LeanHashLifeAlgorithm_findExistingCellLambda_lambda_0_prog
          (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
          some (.ext (.macroCell m), endSt) ∧
        endSt.heap.caches = hp.caches ∧ endSt.heap.computedGenerations = hp.computedGenerations ∧
        endSt.heap.closedTraceCount = hp.closedTraceCount ∧ endSt.jvmHeap = jh) ∧
    (lhasAssocLookup m hp.caches.canonCell = none →
      ∃ endSt,
        Jvm.runJvmRes (lhaStepHooks recDepth) 25 LeanHashLifeAlgorithm_findExistingCellLambda_lambda_0_prog
          (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
          some (.null, endSt) ∧
        endSt.heap.caches = hp.caches ∧ endSt.heap.computedGenerations = hp.computedGenerations ∧
        endSt.heap.closedTraceCount = hp.closedTraceCount ∧ endSt.jvmHeap = jh) := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  have _ := hsound
  constructor
  · intro hl
    change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 25 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
    generalize lhaStepHooks r = sub
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step; simp only [hl]; lhas_step
    · rfl
    · rfl
    · rfl
    · rfl
  · intro hl
    change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 25 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
    generalize lhaStepHooks r = sub
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step; simp only [hl]; lhas_step
    · rfl
    · rfl
    · rfl
    · rfl

private theorem lhas_internCellLambda_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    (hh : UInt32) (nw ne sw se : Algorithm.MacroCell) (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) :
    let m := Algorithm.MacroCell.cellNode hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 25 LeanHashLifeAlgorithm_internCellLambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
        some (.ext (.macroCell m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  dsimp only
  let m := Algorithm.MacroCell.cellNode hh nw ne sw se
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 1))) 25 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
  cases hlook : lhasAssocLookup m hp.caches.canonCell with
  | some v =>
    have hv := lhas_assocLookup_sound (spec := id) hsound.canonCell hlook
    subst hv
    generalize lhaStepHooks (r + 1) = sub
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFast_invokevirtual (lhas_call_canonCell_hit (hp := { hp with queryWrapper := some m }) rfl hlook)]
      lhas_step
    · exact hsound
    · rfl
    · rfl
    · rfl
  | none =>
    let hpQ : LhaStepHeap := { hp with queryWrapper := some m }
    have hkey : ∃ sK, Jvm.runJvmRes (lhaStepHooks (r + 1)) 15 LeanHashLifeAlgorithm_internCellLambda_lambda_0_0_prog
        (lhaStepInitState [(0, .ext .algo)] hpQ jh) = some (.ext (.fixedWrapper m), sK) ∧
        sK.heap = hpQ ∧ sK.jvmHeap = jh := by
      change ∃ sK, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 15 _ _ = _ ∧ _ ∧ _
      generalize lhaStepHooks r = sub0
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
      · rfl
      · rfl
    obtain ⟨sK, hsK, hsKHp, hsKJh⟩ := hkey
    have hlam : ∃ sL, Jvm.runJvmRes (lhaStepHooks (r + 1)) 15 LeanHashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
        (lhaStepInitState [(0, .ext (.fixedWrapper m))] sK.heap sK.jvmHeap) =
        some (.ext (.macroCell m), sL) ∧ sL.heap = hpQ ∧ sL.jvmHeap = jh := by
      rw [hsKHp, hsKJh]
      change ∃ sL, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 15 _ _ = _ ∧ _ ∧ _
      generalize lhaStepHooks r = sub0
      apply Exists.intro; refine ⟨?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
      · rfl
      · rfl
    obtain ⟨sL, hsL, hsLHp, hsLJh⟩ := hlam
    generalize lhaStepHooks (r + 1) = sub at hsK hsL ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFast_invokevirtual (lhas_call_canonCell_miss (hp := hpQ) rfl hlook hsK hsL)]
      lhas_step
    · rw [hsLHp]; exact lhas_sound_insertCanonCell hsound m
    · rw [hsLHp]
    · rw [hsLHp]
    · exact hsLJh

private theorem lhas_makeCellNode_eq_self {hh : UInt32} {nw ne sw se : Algorithm.MacroCell}
    (hok : Algorithm.HashOK (.cellNode hh nw ne sw se)) :
    Algorithm.makeCellNode nw ne sw se = .cellNode hh nw ne sw se := by
  unfold Algorithm.makeCellNode
  rw [hok.1]

private theorem lhas_macroCell_size_eq_nat : ∀ {d : Nat} {m : Algorithm.MacroCell},
    Algorithm.WFd m d → d ≤ 30 → m.size.toNat = Algorithm.macroCellSize m
  | 0, m, hwf, _ => by cases m <;> (dsimp only [Algorithm.WFd] at hwf; omega)
  | 1, m, hwf, _ => by cases m <;> (dsimp only [Algorithm.WFd] at hwf; omega)
  | 2, m, hwf, _ => by cases m <;> (dsimp only [Algorithm.WFd] at hwf; omega)
  | 3, m, hwf, _ => by cases m <;> (dsimp only [Algorithm.WFd] at hwf; omega)
  | 4, .level4Node _ nw ne sw se, _, _ => by
    dsimp only [Algorithm.MacroCell.size, Algorithm.macroCellSize]
    have hp0 : Algorithm.popcount64 0 = 0 := by
      apply UInt32.toNat_inj.mp; rw [Algorithm.popcount64_eq_cpop]; rfl
    have hle : ∀ x : UInt64, (Algorithm.popcount64 x).toNat ≤ 256 := fun x => by
      have h1 := Algorithm.macroCellSize_le_pow (Algorithm.WFd_makeLevel4Node x 0 0 0)
      dsimp only [Algorithm.makeLevel4Node, Algorithm.macroCellSize] at h1
      rw [hp0] at h1
      simp only [UInt32.add_zero] at h1
      change (Algorithm.popcount64 x).toNat ≤ 256 at h1
      exact h1
    have h1 := hle nw; have h2 := hle ne; have h3 := hle sw; have h4 := hle se
    have ha : ∀ a b : UInt64, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat :=
      fun a b h => by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
    have hp : ∀ x : UInt64, (Algorithm.popcount64 x).toUInt64.toNat = (Algorithm.popcount64 x).toNat :=
      fun x => UInt32.toNat_toUInt64 _
    rw [ha _ _ (by simp [hp]; omega), ha _ _ (by simp [hp]; omega), ha _ _ (by simp [hp]; omega)]
    simp only [hp, UInt32.toNat_add]
    omega
  | 4, .cellNode _ _ _ _ _, hwf, _ => by dsimp only [Algorithm.WFd] at hwf; omega
  | d + 5, .level4Node _ _ _ _ _, hwf, _ => by dsimp only [Algorithm.WFd] at hwf; omega
  | d + 5, .cellNode _ nw ne sw se, hwf, h30 => by
    have ⟨_, h1, h2, h3, h4⟩ := hwf
    have e1 := lhas_macroCell_size_eq_nat h1 (by omega)
    have e2 := lhas_macroCell_size_eq_nat h2 (by omega)
    have e3 := lhas_macroCell_size_eq_nat h3 (by omega)
    have e4 := lhas_macroCell_size_eq_nat h4 (by omega)
    have b1 := Algorithm.macroCellSize_le_pow h1
    have b2 := Algorithm.macroCellSize_le_pow h2
    have b3 := Algorithm.macroCellSize_le_pow h3
    have b4 := Algorithm.macroCellSize_le_pow h4
    have hpow : 4 ^ (d + 5 - 1) ≤ 4 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
    have h29 : 4 ^ 29 < 2 ^ 60 := by decide
    dsimp only [Algorithm.MacroCell.size, Algorithm.macroCellSize]
    have ha : ∀ a b : UInt64, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat :=
      fun a b h => by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
    have hs1 : (nw.size + ne.size).toNat = nw.size.toNat + ne.size.toNat := ha _ _ (by omega)
    have hs2 : (nw.size + ne.size + sw.size).toNat = nw.size.toNat + ne.size.toNat + sw.size.toNat := by
      rw [ha _ _ (by rw [hs1]; omega), hs1]
    rw [ha _ _ (by rw [hs2]; omega), hs2, e1, e2, e3, e4]

private theorem lhas_zero_children_eq {d : Nat} {hh : UInt32} {nw ne sw se : Algorithm.MacroCell}
    (hwf : Algorithm.WFd (.cellNode hh nw ne sw se) (d + 1))
    (hok : Algorithm.HashOK (.cellNode hh nw ne sw se))
    (h30 : d + 1 ≤ 30)
    (hsz0 : (Algorithm.MacroCell.cellNode hh nw ne sw se).size = 0) :
    ne = nw ∧ sw = nw ∧ se = nw := by
  have ⟨_, h1, h2, h3, h4⟩ := hwf
  have ⟨_, ok1, ok2, ok3, ok4⟩ := hok
  have hmsz : Algorithm.macroCellSize (.cellNode hh nw ne sw se) = 0 := by
    rw [← lhas_macroCell_size_eq_nat hwf h30, hsz0]; rfl
  dsimp only [Algorithm.macroCellSize] at hmsz
  have hnw0 := Algorithm.eq_emptyNode_of_size_zero h1 ok1 (by omega)
  have hne0 := Algorithm.eq_emptyNode_of_size_zero h2 ok2 (by omega)
  have hsw0 := Algorithm.eq_emptyNode_of_size_zero h3 ok3 (by omega)
  have hse0 := Algorithm.eq_emptyNode_of_size_zero h4 ok4 (by omega)
  exact ⟨hne0.trans hnw0.symm, hsw0.trans hnw0.symm, hse0.trans hnw0.symm⟩

private theorem lhas_WFd_stepQuadrants {d : Nat} {m : Algorithm.MacroCell}
    (hwf : Algorithm.WFd m (d + 1)) (h5 : 5 ≤ d) (h30 : d + 1 ≤ 30) :
    Algorithm.WFd (Algorithm.stepQuadrants m).nw d ∧
    Algorithm.WFd (Algorithm.stepQuadrants m).ne d ∧
    Algorithm.WFd (Algorithm.stepQuadrants m).sw d ∧
    Algorithm.WFd (Algorithm.stepQuadrants m).se d := by
  cases m with
  | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
  | cellNode hh nw ne sw se =>
    have ⟨_, h1, h2, h3, h4⟩ := hwf
    cases nw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h1; omega | cellNode hnw a1 a2 a3 a4 =>
    cases ne with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | cellNode hne b1 b2 b3 b4 =>
    cases sw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | cellNode hsw c1 c2 c3 c4 =>
    cases se with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | cellNode hse d1 d2 d3 d4 =>
    obtain ⟨k', rfl⟩ : ∃ k', d = k' + 1 := ⟨d - 1, by omega⟩
    have hw00 := (Algorithm.centeredSubnode_spec h1 (by omega) (by omega)).1
    have hw01 := (Algorithm.centeredHorizontalSubnode_spec h1 h2 (by omega) (by omega)).1
    have hw02 := (Algorithm.centeredSubnode_spec h2 (by omega) (by omega)).1
    have hw10 := (Algorithm.centeredVerticalSubnode_spec h1 h3 (by omega) (by omega)).1
    have hw11 := (Algorithm.centeredSubnode_spec (Algorithm.centeredSubnode_spec hwf (by omega) (by omega)).1 (by omega) (by omega)).1
    have hw12 := (Algorithm.centeredVerticalSubnode_spec h2 h4 (by omega) (by omega)).1
    have hw20 := (Algorithm.centeredSubnode_spec h3 (by omega) (by omega)).1
    have hw21 := (Algorithm.centeredHorizontalSubnode_spec h3 h4 (by omega) (by omega)).1
    have hw22 := (Algorithm.centeredSubnode_spec h4 (by omega) (by omega)).1
    exact ⟨Algorithm.WFd_makeCellNode hw00 hw01 hw10 hw11,
           Algorithm.WFd_makeCellNode hw01 hw02 hw11 hw12,
           Algorithm.WFd_makeCellNode hw10 hw11 hw20 hw21,
           Algorithm.WFd_makeCellNode hw11 hw12 hw21 hw22⟩

/-- Soundness of `LeanHashLifeAlgorithm.makeCanonical` for any well-formed `HashOK` `MacroCell`
at depth `4 ≤ d ≤ 30` (both `useCache = false` and `useCache = true`). -/
theorem lhaStep_makeCanonical_sound (d : Nat) (h4 : 4 ≤ d) (h30 : d ≤ 30) :
    ∀ (recDepth : Nat), 3 * d + 4 ≤ recDepth →
      ∀ (m : Algorithm.MacroCell), Algorithm.WFd m d → Algorithm.HashOK m →
      ∀ (useCache : Bool) (hp : LhaStepHeap), hp.caches.Sound → ∀ (jh : Jvm.JvmHeap LhaStepExt),
      ∃ endSt,
        Jvm.runJvmRes (lhaStepHooks recDepth) 40 LeanHashLifeAlgorithm_makeCanonical_prog
          (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
            (2, .i32 (if useCache then 1 else 0))] hp jh) =
          some (.ext (.macroCell m), endSt) ∧
        endSt.heap.caches.Sound ∧
        endSt.heap.computedGenerations = hp.computedGenerations ∧
        endSt.heap.closedTraceCount = hp.closedTraceCount ∧
        endSt.jvmHeap = jh := by
  induction d with
  | zero => omega
  | succ k ih =>
    intro recDepth hrec m hwf hok useCache hp hsound jh
    obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 3 := ⟨recDepth - 3, by omega⟩
    cases useCache with
    | false =>
      change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 2))) 40 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
      generalize lhaStepHooks (r + 2) = sub
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
      · exact hsound
      · rfl
      · rfl
      · rfl
    | true =>
      by_cases hk3 : k = 3
      · subst hk3
        cases m with
        | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
        | level4Node hh nw ne sw se =>
          obtain ⟨sInt, hsInt, hS, hG, hT, hJ⟩ :=
            lhas_internLevel4Lambda_sound (r + 2) (by omega) nw ne sw se hh hp hsound jh
          have hrunCan : lhasRunCanonicalizeWith (lhaStepHooks (r + 2))
              (.level4Node hh nw ne sw se) hp jh = some (.level4Node hh nw ne sw se, sInt) := by
            unfold lhasRunCanonicalizeWith; rw [lhasCall_eq, hsInt]
          change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 2))) 40 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
          generalize lhaStepHooks (r + 2) = sub at hrunCan ⊢
          apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · lhas_norm; jvm_to_fast; lhas_step
            rw [lhas_runFast_invokestatic (lhas_call_canonicalizeWith hrunCan)]
            lhas_step
          · exact hS
          · exact hG
          · exact hT
          · exact hJ
      · have hk4 : 4 ≤ k := by omega
        cases m with
        | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
        | cellNode hh nw ne sw se =>
          let m := Algorithm.MacroCell.cellNode hh nw ne sw se
          have ⟨_, hwf1, hwf2, hwf3, hwf4⟩ := hwf
          have ⟨_, hok1, hok2, hok3, hok4⟩ := hok
          have hfind := lhas_findExistingCellLambda_sound (r + 2) (by omega) hh nw ne sw se hp hsound jh
          cases hlook : lhasAssocLookup m hp.caches.canonCell with
          | some v =>
            have hv := lhas_assocLookup_sound (spec := id) hsound.canonCell hlook
            subst hv
            obtain ⟨sF, hsF, hFC, hFG, hFT, hFJ⟩ := hfind.1 hlook
            have hrunCan : lhasRunCanonicalizeWith (lhaStepHooks (r + 2)) m hp jh = some (m, sF) := by
              dsimp only [m]; unfold lhasRunCanonicalizeWith; dsimp only; rw [lhasCall_eq, hsF]
            change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 2))) 40 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
            generalize lhaStepHooks (r + 2) = sub at hrunCan ⊢
            apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · lhas_norm; jvm_to_fast; lhas_step
              rw [lhas_runFast_invokestatic (lhas_call_canonicalizeWith hrunCan)]
              lhas_step
            · rw [hFC]; exact hsound
            · exact hFG
            · exact hFT
            · exact hFJ
          | none =>
            obtain ⟨sF, hsF, hFC, hFG, hFT, hFJ⟩ := hfind.2 hlook
            have hSF : sF.heap.caches.Sound := by rw [hFC]; exact hsound
            have hsubCan : ∀ (c : Algorithm.MacroCell), Algorithm.WFd c k → Algorithm.HashOK c →
                ∀ (hp' : LhaStepHeap), hp'.caches.Sound → ∀ (jh' : Jvm.JvmHeap LhaStepExt),
                ∃ sC, Jvm.runJvmRes (lhaStepHooks (r + 2)) 25 LeanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda_0_prog
                    (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell c))] hp' jh') =
                    some (.ext (.macroCell c), sC) ∧
                  sC.heap.caches.Sound ∧ sC.heap.computedGenerations = hp'.computedGenerations ∧
                  sC.heap.closedTraceCount = hp'.closedTraceCount ∧ sC.jvmHeap = jh' := by
              intro c hwc hokc hp' hS' jh'
              obtain ⟨sM, hsM, hSM, hGM, hTM, hJM⟩ := ih hk4 (by omega) r (by omega) c hwc hokc true hp' hS' jh'
              simp only [↓reduceIte] at hsM
              have hdef : ∃ sD, Jvm.runJvmRes (lhaStepHooks (r + 1)) 25 LeanHashLifeAlgorithm_makeCanonical_default_prog
                  (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell c)),
                    (2, .i32 0), (3, .i32 1), (4, .null)] hp' jh') =
                  some (.ext (.macroCell c), sD) ∧ sD.heap = sM.heap ∧ sD.jvmHeap = sM.jvmHeap := by
                change ∃ sD, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 25 _ _ = _ ∧ _ ∧ _
                generalize lhaStepHooks r = sub0 at hsM ⊢
                apply Exists.intro; refine ⟨?_, ?_, ?_⟩
                · lhas_norm; jvm_to_fast; lhas_step
                  rw [lhas_runFast_invokespecial (lhas_call_makeCanonical hsM)]
                  lhas_step
                · rfl
                · rfl
              obtain ⟨sD, hsD, hsDHp, hsDJh⟩ := hdef
              change ∃ sC, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 1))) 25 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
              generalize lhaStepHooks (r + 1) = sub1 at hsD ⊢
              apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · lhas_norm; jvm_to_fast; lhas_step
                rw [lhas_runFast_invokestatic (lhas_call_makeCanonical_default hsD)]
                lhas_step
              · rw [hsDHp]; exact hSM
              · rw [hsDHp]; exact hGM
              · rw [hsDHp]; exact hTM
              · rw [hsDJh]; exact hJM
            have hmkEq : Algorithm.makeCellNode nw ne sw se = m := lhas_makeCellNode_eq_self hok
            cases hsz0 : (m.size == 0) with
            | true =>
              have hszEq0 : m.size = 0 := eq_of_beq hsz0
              have ⟨hneEq, hswEq, hseEq⟩ := lhas_zero_children_eq hwf hok h30 hszEq0
              have hmkZero : Algorithm.makeCellNode nw nw nw nw = m := by
                rw [hneEq, hswEq, hseEq] at hmkEq; exact hmkEq
              obtain ⟨s1, hs1, hS1, hG1, hT1, hJ1⟩ := hsubCan nw hwf1 hok1 sF.heap hSF sF.jvmHeap
              obtain ⟨s2, hs2, hS2, hG2, hT2, hJ2⟩ :=
                lhas_internCellLambda_sound (r + 2) (by omega) hh nw ne sw se s1.heap hS1 s1.jvmHeap
              have hrunCan : lhasRunCanonicalizeWith (lhaStepHooks (r + 2)) m hp jh = some (m, s2) := by
                dsimp only [m]
                unfold lhasRunCanonicalizeWith
                dsimp only
                rw [lhasCall_eq, hsF]; dsimp only
                dsimp only [m] at hsz0
                simp only [hsz0, ↓reduceIte]
                rw [lhasCall_eq, hs1]; dsimp only
                rw [hmkZero, lhasCall_eq, hs2]
              change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 2))) 40 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
              generalize lhaStepHooks (r + 2) = sub at hrunCan ⊢
              apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · lhas_norm; jvm_to_fast; lhas_step
                rw [lhas_runFast_invokestatic (lhas_call_canonicalizeWith hrunCan)]
                lhas_step
              · exact hS2
              · rw [hG2, hG1, hFG]
              · rw [hT2, hT1, hFT]
              · rw [hJ2, hJ1, hFJ]
            | false =>
              obtain ⟨s1, hs1, hS1, hG1, hT1, hJ1⟩ := hsubCan nw hwf1 hok1 sF.heap hSF sF.jvmHeap
              obtain ⟨s2, hs2, hS2, hG2, hT2, hJ2⟩ := hsubCan ne hwf2 hok2 s1.heap hS1 s1.jvmHeap
              obtain ⟨s3, hs3, hS3, hG3, hT3, hJ3⟩ := hsubCan sw hwf3 hok3 s2.heap hS2 s2.jvmHeap
              obtain ⟨s4, hs4, hS4, hG4, hT4, hJ4⟩ := hsubCan se hwf4 hok4 s3.heap hS3 s3.jvmHeap
              obtain ⟨s5, hs5, hS5, hG5, hT5, hJ5⟩ :=
                lhas_internCellLambda_sound (r + 2) (by omega) hh nw ne sw se s4.heap hS4 s4.jvmHeap
              have hrunCan : lhasRunCanonicalizeWith (lhaStepHooks (r + 2)) m hp jh = some (m, s5) := by
                dsimp only [m]
                unfold lhasRunCanonicalizeWith
                dsimp only
                rw [lhasCall_eq, hsF]; dsimp only
                dsimp only [m] at hsz0
                simp only [hsz0, Bool.false_eq_true, ↓reduceIte]
                rw [lhasCall_eq, hs1]; dsimp only
                rw [lhasCall_eq, hs2]; dsimp only
                rw [lhasCall_eq, hs3]; dsimp only
                rw [lhasCall_eq, hs4]; dsimp only
                rw [hmkEq, lhasCall_eq, hs5]
              change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 2))) 40 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
              generalize lhaStepHooks (r + 2) = sub at hrunCan ⊢
              apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · lhas_norm; jvm_to_fast; lhas_step
                rw [lhas_runFast_invokestatic (lhas_call_canonicalizeWith hrunCan)]
                lhas_step
              · exact hS5
              · rw [hG5, hG4, hG3, hG2, hG1, hFG]
              · rw [hT5, hT4, hT3, hT2, hT1, hFT]
              · rw [hJ5, hJ4, hJ3, hJ2, hJ1, hFJ]

private theorem lhas_access_makeCanonical_sound (d : Nat) (h4 : 4 ≤ d) (h30 : d ≤ 30)
    (recDepth : Nat) (hrec : 3 * d + 5 ≤ recDepth)
    (m : Algorithm.MacroCell) (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m)
    (useCache : Bool) (hp : LhaStepHeap) (hsound : hp.caches.Sound) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 20 LeanHashLifeAlgorithm_access_makeCanonical_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
          (2, .i32 (if useCache then 1 else 0))] hp jh) =
        some (.ext (.macroCell m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  obtain ⟨sM, hsM, hS, hG, hT, hJ⟩ :=
    lhaStep_makeCanonical_sound d h4 h30 r (by omega) m hwf hok useCache hp hsound jh
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 20 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub at hsM ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFast_invokespecial (lhas_call_makeCanonical hsM)]
    lhas_step
  · exact hS
  · exact hG
  · exact hT
  · exact hJ

private theorem lhas_makeCanonical_default_sound (d : Nat) (h4 : 4 ≤ d) (h30 : d ≤ 30)
    (recDepth : Nat) (hrec : 3 * d + 5 ≤ recDepth)
    (m : Algorithm.MacroCell) (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m)
    (hp : LhaStepHeap) (hsound : hp.caches.Sound) (jh : Jvm.JvmHeap LhaStepExt) :
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 25 LeanHashLifeAlgorithm_makeCanonical_default_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
          (2, .i32 0), (3, .i32 1), (4, .null)] hp jh) =
        some (.ext (.macroCell m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  obtain ⟨sM, hsM, hS, hG, hT, hJ⟩ :=
    lhaStep_makeCanonical_sound d h4 h30 r (by omega) m hwf hok true hp hsound jh
  simp only [↓reduceIte] at hsM
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 25 _ _ = _ ∧ _ ∧ _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub at hsM ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFast_invokespecial (lhas_call_makeCanonical hsM)]
    lhas_step
  · exact hS
  · exact hG
  · exact hT
  · exact hJ

/-- Soundness of `LeanHashLifeAlgorithm.computeNextGeneration-ZIaKswc` (Level4, cached & uncached). -/
theorem lhaStep_computeNextGeneration_l4_sound (recDepth : Nat) (hrec : 18 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (hok : Algorithm.HashOK (.level4Node hh nw ne sw se))
    (useCache : Bool) (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) (hstat : jh.statics = []) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmResWithHandlers (lhaStepHooks recDepth) LeanHashLifeAlgorithm_computeNextGeneration_handlers
        (fun _ _ => none) 120 LeanHashLifeAlgorithm_computeNextGeneration_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
          (2, .i32 (if useCache then 1 else 0))] hp jh) =
        some (.returned (.i64 (Algorithm.stepLevel4Node m)), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.jvmHeap = jh := by
  obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 18 := ⟨recDepth - 18, by omega⟩
  dsimp only
  let m := Algorithm.MacroCell.level4Node hh nw ne sw se
  obtain ⟨sC, hsC, hSC, hGC, _, hJC⟩ :=
    lhas_access_makeCanonical_sound 4 (by omega) (by omega) (r + 17) (by omega) m rfl hok useCache hp hsound ⟨objs, []⟩
  cases useCache with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hsC ⊢
    change ∃ endSt, Jvm.runJvmResWithHandlers (lhaStepHooksOf (lhaStepHooks (r + 17))) _ _ 120 _ _ = _ ∧ _ ∧ _ ∧ _
    generalize lhaStepHooks (r + 17) = sub at hsC ⊢
    rw [← lhasStepL4_eq m]
    apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFastH_invokestatic (lhas_call_access_makeCanonical hsC)]
      lhas_step
    · exact hSC
    · exact hGC
    · exact hJC
  | true =>
    simp only [↓reduceIte] at hsC ⊢
    obtain ⟨sMap, hsMap, hsMapHp, hsMapJh⟩ := lhas_access_getLevel4Map_sound (r + 17) (by omega) sC.heap sC.jvmHeap
    cases hlook : lhasAssocLookup m sC.heap.caches.l4Step with
    | some v =>
      have hv := lhas_assocLookup_sound hSC.l4Step hlook
      subst hv
      change ∃ endSt, Jvm.runJvmResWithHandlers (lhaStepHooksOf (lhaStepHooks (r + 17))) _ _ 120 _ _ = _ ∧ _ ∧ _ ∧ _
      generalize lhaStepHooks (r + 17) = sub at hsC hsMap ⊢
      generalize Algorithm.stepLevel4Node m = resL4 at hlook ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
        rw [lhas_runFastH_invokestatic (lhas_call_access_makeCanonical hsC)]
        lhas_step
        rw [lhas_runFastH_invokestatic (lhas_call_access_getLevel4Map hsMap), hsMapHp]
        lhas_step
        rw [lhas_runFastH_invokevirtual (lhas_call_level4Map_hit hlook)]
        lhas_step
      · exact hSC
      · exact hGC
      · rw [hsMapJh, hJC]
    | none =>
      let n00 := Algorithm.centeredSubnodeLevel3BitsUInt nw
      let n01 := Algorithm.centeredHorizontalSubnodeLevel3BitsUInt nw ne
      let n02 := Algorithm.centeredSubnodeLevel3BitsUInt ne
      let n10 := Algorithm.centeredVerticalSubnodeLevel3BitsUInt nw sw
      let n11 := Algorithm.centeredSubSubnodeLevel4BitsUInt nw ne sw se
      let n12 := Algorithm.centeredVerticalSubnodeLevel3BitsUInt ne se
      let n20 := Algorithm.centeredSubnodeLevel3BitsUInt sw
      let n21 := Algorithm.centeredHorizontalSubnodeLevel3BitsUInt sw se
      let n22 := Algorithm.centeredSubnodeLevel3BitsUInt se
      let leafNW := Algorithm.packLeafFrom4x4sUInt n00 n01 n10 n11
      let leafNE := Algorithm.packLeafFrom4x4sUInt n01 n02 n11 n12
      let leafSW := Algorithm.packLeafFrom4x4sUInt n10 n11 n20 n21
      let leafSE := Algorithm.packLeafFrom4x4sUInt n11 n12 n21 n22
      obtain ⟨sl1, hsl1, hS1, hG1, _, hJ1⟩ :=
        lhas_computeLeafMemoizedLambda_sound (r + 16) (by omega) leafNW sC.heap hSC sC.jvmHeap
      obtain ⟨sl2, hsl2, hS2, hG2, _, hJ2⟩ :=
        lhas_computeLeafMemoizedLambda_sound (r + 16) (by omega) leafNE sl1.heap hS1 sl1.jvmHeap
      obtain ⟨sl3, hsl3, hS3, hG3, _, hJ3⟩ :=
        lhas_computeLeafMemoizedLambda_sound (r + 16) (by omega) leafSW sl2.heap hS2 sl2.jvmHeap
      obtain ⟨sl4, hsl4, hS4, hG4, _, hJ4⟩ :=
        lhas_computeLeafMemoizedLambda_sound (r + 16) (by omega) leafSE sl3.heap hS3 sl3.jvmHeap
      have hmodel : Algorithm.packLeafFrom4x4sUInt
          (Algorithm.computeLeafNextGen8x8BranchUInt leafNW)
          (Algorithm.computeLeafNextGen8x8BranchUInt leafNE)
          (Algorithm.computeLeafNextGen8x8BranchUInt leafSW)
          (Algorithm.computeLeafNextGen8x8BranchUInt leafSE) = Algorithm.stepLevel4Node m := by
        unfold Algorithm.stepLevel4Node Algorithm.computeLevel4NextGen16x16UInt Algorithm.computeLevel4NextGen16x16WithUInt
        rfl
      have hrunL4W : lhasRunStepLevel4With (lhaStepHooks (r + 16)) nw ne sw se sC.heap sC.jvmHeap =
          some (Algorithm.stepLevel4Node m, sl4) := by
        unfold lhasRunStepLevel4With
        dsimp only
        generalize Algorithm.computeLeafNextGen8x8BranchUInt leafNW = oNW at hsl1 hmodel
        generalize Algorithm.computeLeafNextGen8x8BranchUInt leafNE = oNE at hsl2 hmodel
        generalize Algorithm.computeLeafNextGen8x8BranchUInt leafSW = oSW at hsl3 hmodel
        generalize Algorithm.computeLeafNextGen8x8BranchUInt leafSE = oSE at hsl4 hmodel
        rw [lhasCall_eq, hsl1]; dsimp only
        rw [lhasCall_eq, hsl2]; dsimp only
        rw [lhasCall_eq, hsl3]; dsimp only
        rw [lhasCall_eq, hsl4]; dsimp only
        rw [hmodel]
      have hmiss : ∃ sL, Jvm.runJvmRes (lhaStepHooks (r + 17)) 30 LeanHashLifeAlgorithm_level4NodeMap_lambda_0_prog
          (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] sC.heap sC.jvmHeap) =
          some (.boxedULong (Algorithm.stepLevel4Node m), sL) ∧ sL.heap = sl4.heap ∧ sL.jvmHeap = sl4.jvmHeap := by
        change ∃ sL, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 16))) 30 _ _ = _ ∧ _ ∧ _
        generalize lhaStepHooks (r + 16) = sub0 at hrunL4W ⊢
        generalize Algorithm.stepLevel4Node m = resL4 at hrunL4W ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_⟩
        · lhas_norm; jvm_to_fast; lhas_step
          rw [lhas_runFast_invokestatic (lhas_call_stepLevel4With hrunL4W)]
          lhas_step
        · rfl
        · rfl
      obtain ⟨sL, hsL, hsLHp, hsLJh⟩ := hmiss
      change ∃ endSt, Jvm.runJvmResWithHandlers (lhaStepHooksOf (lhaStepHooks (r + 17))) _ _ 120 _ _ = _ ∧ _ ∧ _ ∧ _
      generalize lhaStepHooks (r + 17) = sub at hsC hsMap hsL ⊢
      generalize hresEq : Algorithm.stepLevel4Node m = resL4 at hsL ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
        rw [lhas_runFastH_invokestatic (lhas_call_access_makeCanonical hsC)]
        lhas_step
        rw [lhas_runFastH_invokestatic (lhas_call_access_getLevel4Map hsMap), hsMapHp, hsMapJh]
        lhas_step
        rw [lhas_runFastH_invokevirtual (lhas_call_level4Map_miss hlook hsL)]
        lhas_step
      · dsimp only; rw [hsLHp, ← hresEq]; exact lhas_sound_insertL4Step hS4 m
      · dsimp only; rw [hsLHp, hG4, hG3, hG2, hG1, hGC]
      · dsimp only; rw [hsLJh, hJ4, hJ3, hJ2, hJ1, hJC]

private theorem lhas_stepLevel4Lambda_sound (recDepth : Nat) (hrec : 20 ≤ recDepth)
    (nw ne sw se : UInt64) (hh : UInt32) (hok : Algorithm.HashOK (.level4Node hh nw ne sw se))
    (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) (hstat : jh.statics = []) :
    let m := Algorithm.MacroCell.level4Node hh nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 30 LeanHashLifeAlgorithm_stepLevel4Lambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
        some (.boxedULong (Algorithm.stepLevel4Node m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 20 := ⟨recDepth - 20, by omega⟩
  dsimp only
  let m := Algorithm.MacroCell.level4Node hh nw ne sw se
  obtain ⟨s4, hs4, hS, hG, hJ⟩ :=
    lhaStep_computeNextGeneration_l4_sound (r + 18) (by omega) nw ne sw se hh hok true hp hsound jh hstat
  simp only [↓reduceIte] at hs4
  have hdef : ∃ sD, Jvm.runJvmRes (lhaStepHooks (r + 19)) 25 LeanHashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
      (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
        (2, .i32 0), (3, .i32 1), (4, .null)] hp jh) =
      some (.i64 (Algorithm.stepLevel4Node m), sD) ∧ sD.heap = s4.heap ∧ sD.jvmHeap = s4.jvmHeap := by
    change ∃ sD, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 18))) 25 _ _ = _ ∧ _ ∧ _
    generalize lhaStepHooks (r + 18) = sub0 at hs4 ⊢
    generalize Algorithm.stepLevel4Node m = resL4 at hs4 ⊢
    apply Exists.intro; refine ⟨?_, ?_, ?_⟩
    · lhas_norm; jvm_to_fast; lhas_step
      rw [lhas_runFast_invokespecial (lhas_call_computeNextGen_l4 hs4)]
      lhas_step
    · rfl
    · rfl
  obtain ⟨sD, hsD, hsDHp, hsDJh⟩ := hdef
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 19))) 30 _ _ = _ ∧ _ ∧ _ ∧ _
  generalize lhaStepHooks (r + 19) = sub at hsD ⊢
  generalize Algorithm.stepLevel4Node m = resL4 at hsD ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFast_invokestatic (lhas_call_computeNextGen_l4_default hsD)]
    lhas_step
  · rw [hsDHp]; exact hS
  · rw [hsDHp]; exact hG
  · rw [hsDJh]; exact hJ

private theorem lhas_stepLevel4Lambda_makeL4 (recDepth : Nat) (hrec : 20 ≤ recDepth)
    (a b c d : UInt64) (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) (hstat : jh.statics = []) :
    let m := Algorithm.makeLevel4Node a b c d
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 30 LeanHashLifeAlgorithm_stepLevel4Lambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
        some (.boxedULong (Algorithm.stepLevel4Node m), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      endSt.jvmHeap = jh := by
  dsimp only [Algorithm.makeLevel4Node]
  exact lhas_stepLevel4Lambda_sound recDepth hrec a b c d _
    (Algorithm.HashOK_makeLevel4Node a b c d) hp hsound jh hstat

private theorem lhas_cng21_init_sound (sub : Jvm.JvmHooks LhaStepExt LhaStepHeap)
    (objs : Array (Jvm.HeapObj LhaStepExt)) (hp : LhaStepHeap) :
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooksOf sub) 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_init_prog
        (lhaStepInitState [(0, .heapRef objs.size), (1, .ext .algo)] hp
          ⟨objs.push (.instance "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1" []), []⟩) =
        some (.unit, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = ⟨objs.push (.instance "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1"
        [("this$0", .ext .algo)]), []⟩ := by
  let cls := "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1"
  have hget : (⟨objs.push (.instance cls [("this$0", .ext .algo)]), []⟩ : Jvm.JvmHeap LhaStepExt).get? objs.size =
      some (.instance cls [("this$0", .ext .algo)]) := lhas_get_push objs _
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFast_step_nonbranch rfl (by simp) (lhas_step_putfield_fresh rfl)]
    lhas_step
    rw [lhas_runFast_invokespecial (lhas_step_object_init_heap hget)]
    lhas_step
  · rfl
  · rfl

private theorem lhas_cng21_invoke_sound (recDepth : Nat) (hrec : 2 ≤ recDepth)
    (addr : Nat) (m : Algorithm.MacroCell) (hp : LhaStepHeap) (hq : hp.queryWrapper = some m)
    (jh : Jvm.JvmHeap LhaStepExt)
    (hget : jh.get? addr = some (.instance "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1"
      [("this$0", .ext .algo)])) :
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_prog
        (lhaStepInitState [(0, .heapRef addr)] hp jh) =
        some (.ext (.fixedWrapper m), endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 2 := ⟨recDepth - 2, by omega⟩
  obtain ⟨sQ, hsQ, hsQHp, hsQJh⟩ := lhas_access_getQueryWrapper_sound (r + 1) (by omega) hp jh
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 1))) 15 _ _ = _ ∧ _ ∧ _
  generalize lhaStepHooks (r + 1) = sub at hsQ ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFast_step_nonbranch rfl (by simp) (lhas_step_getfield_heap hget rfl)]
    rw [lhas_runFast_invokestatic (lhas_call_access_getQueryWrapper hsQ), hsQHp]
    rw [lhas_runFast_invokevirtual (lhas_call_toPermanentWrapper hq)]
    lhas_step
  · dsimp only
  · dsimp only; exact hsQJh

/-- Soundness of `LeanHashLifeAlgorithm.computeNextGeneration` on `CellNode` for any
depth `5 ≤ d ≤ 30`, both `useCache = false` and `useCache = true` (cache hit & cache miss). -/
theorem lhaStep_computeNextGeneration_cell_sound (d : Nat) (h5 : 5 ≤ d) (h30 : d ≤ 30) :
    ∀ (recDepth : Nat), 10 * d + 10 ≤ recDepth →
      ∀ (m : Algorithm.MacroCell), Algorithm.WFd m d → Algorithm.HashOK m →
      ∀ (useCache : Bool) (hp : LhaStepHeap), hp.caches.Sound →
      ∀ (jh : Jvm.JvmHeap LhaStepExt), jh.statics = [] →
      ∃ endSt,
        Jvm.runJvmResWithHandlers (lhaStepHooks recDepth) LeanHashLifeAlgorithm_computeNextGeneration_1_handlers
          (fun _ _ => none) 140 LeanHashLifeAlgorithm_computeNextGeneration_1_prog
          (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m)),
            (2, .i32 (if useCache then 1 else 0))] hp jh) =
          some (.returned (.ext (.macroCell (Algorithm.hashLifeStep m))), endSt) ∧
        endSt.heap.caches.Sound ∧
        endSt.heap.computedGenerations = hp.computedGenerations ∧
        LhaHeapExtends jh endSt.jvmHeap := by
  induction d with
  | zero => omega
  | succ k ih =>
    intro recDepth hrec m hwf hok useCache hp hsound jh hstat
    obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
    have hcell : ∃ hh nw ne sw se, m = .cellNode hh nw ne sw se := by
      cases m with
      | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
      | cellNode hh nw ne sw se => exact ⟨hh, nw, ne, sw, se, rfl⟩
    obtain ⟨hh, nw, ne, sw, se, rfl⟩ := hcell
    let mc := Algorithm.MacroCell.cellNode hh nw ne sw se
    -- Helper: uncached (`useCache = false`) stepCellNodeWith execution
    have hnocache : ∀ (rec0 : Nat), 10 * (k + 1) + 4 ≤ rec0 →
        ∀ (hp0 : LhaStepHeap), hp0.caches.Sound → ∀ (objs0 : Array (Jvm.HeapObj LhaStepExt)),
        ∃ endSt,
          Jvm.runJvmResWithHandlers (lhaStepHooks rec0) LeanHashLifeAlgorithm_computeNextGeneration_1_handlers
            (fun _ _ => none) 140 LeanHashLifeAlgorithm_computeNextGeneration_1_prog
            (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell mc)), (2, .i32 0)] hp0 ⟨objs0, []⟩) =
            some (.returned (.ext (.macroCell (Algorithm.hashLifeStep mc))), endSt) ∧
          endSt.heap.caches.Sound ∧
          endSt.heap.computedGenerations = hp0.computedGenerations ∧
          LhaHeapExtends ⟨objs0, []⟩ endSt.jvmHeap := by
      intro rec0 hrec0 hp0 hS0 objs0
      obtain ⟨r, rfl⟩ : ∃ r, rec0 = r + 3 := ⟨rec0 - 3, by omega⟩
      obtain ⟨sC, hsC, hSC, hGC, _, hJC⟩ :=
        lhas_access_makeCanonical_sound (k + 1) (by omega) h30 (r + 2) (by omega) mc hwf hok false hp0 hS0 ⟨objs0, []⟩
      simp only [Bool.false_eq_true, ↓reduceIte] at hsC
      obtain ⟨sL4, hsL4, hsL4Hp, hsL4Jh⟩ := lhas_access_getStepL4Lam_sound (r + 2) (by omega) sC.heap sC.jvmHeap
      obtain ⟨sCL, hsCL, hsCLHp, hsCLJh⟩ := lhas_access_getStepCellLam_sound (r + 2) (by omega) sL4.heap sL4.jvmHeap
      have hstepEq : Algorithm.hashLifeStep mc = Algorithm.hashLifeStepRecursiveAux (k + 1) mc :=
        Algorithm.hashLifeStep_eq_aux_of_WFd hwf
      let q := Algorithm.stepQuadrants mc
      have hrunCellW : ∃ sW, lhasRunStepCellWith (lhaStepHooks (r + 2)) mc sC.heap sC.jvmHeap =
          some (Algorithm.hashLifeStep mc, sW) ∧ sW.heap.caches.Sound ∧
          sW.heap.computedGenerations = sC.heap.computedGenerations ∧
          LhaHeapExtends sC.jvmHeap sW.jvmHeap := by
        by_cases hk4 : k = 4
        · subst hk4
          have ⟨_, h1, h2, h3, h4⟩ := hwf
          cases nw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h1; omega | level4Node hnw nw1 ne1 sw1 se1 =>
          cases ne with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | level4Node hne nw2 ne2 sw2 se2 =>
          cases sw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | level4Node hsw nw3 ne3 sw3 se3 =>
          cases se with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | level4Node hse nw4 ne4 sw4 se4 =>
          have hstep5 : Algorithm.hashLifeStep (.cellNode hh
              (.level4Node hnw nw1 ne1 sw1 se1) (.level4Node hne nw2 ne2 sw2 se2)
              (.level4Node hsw nw3 ne3 sw3 se3) (.level4Node hse nw4 ne4 sw4 se4)) =
              Algorithm.makeLevel4Node
                (Algorithm.stepLevel4Node q.nw) (Algorithm.stepLevel4Node q.ne)
                (Algorithm.stepLevel4Node q.sw) (Algorithm.stepLevel4Node q.se) := by
            rw [hstepEq]
            unfold Algorithm.hashLifeStepRecursiveAux
            dsimp only [q, Algorithm.stepQuadrants]
          have hstatC : sC.jvmHeap.statics = [] := by rw [hJC]
          let n00 := Algorithm.centeredSubnodeLevel4 nw1 ne1 sw1 se1
          let n01 := Algorithm.centeredSubnodeLevel4 ne1 nw2 se1 sw2
          let n02 := Algorithm.centeredSubnodeLevel4 nw2 ne2 sw2 se2
          let n10 := Algorithm.centeredSubnodeLevel4 sw1 se1 nw3 ne3
          let n11 := Algorithm.centeredSubnodeLevel4 se1 sw2 ne3 nw4
          let n12 := Algorithm.centeredSubnodeLevel4 sw2 se2 nw4 ne4
          let n20 := Algorithm.centeredSubnodeLevel4 nw3 ne3 sw3 se3
          let n21 := Algorithm.centeredSubnodeLevel4 ne3 nw4 se3 sw4
          let n22 := Algorithm.centeredSubnodeLevel4 nw4 ne4 sw4 se4
          obtain ⟨s1, hs1, hS1, hG1, hJ1⟩ :=
            lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n00 n01 n10 n11 sC.heap hSC sC.jvmHeap hstatC
          obtain ⟨s2, hs2, hS2, hG2, hJ2⟩ :=
            lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n01 n02 n11 n12 s1.heap hS1 s1.jvmHeap (by rw [hJ1, hJC])
          obtain ⟨s3, hs3, hS3, hG3, hJ3⟩ :=
            lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n10 n11 n20 n21 s2.heap hS2 s2.jvmHeap (by rw [hJ2, hJ1, hJC])
          obtain ⟨s4, hs4, hS4, hG4, hJ4⟩ :=
            lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n11 n12 n21 n22 s3.heap hS3 s3.jvmHeap (by rw [hJ3, hJ2, hJ1, hJC])
          refine ⟨s4, ?_, hS4, by rw [hG4, hG3, hG2, hG1], by rw [hJ4, hJ3, hJ2, hJ1]; exact lhas_heapExtends_refl _⟩
          dsimp only [mc]
          rw [hstep5]
          dsimp only [q, Algorithm.stepQuadrants] at hs1 hs2 hs3 hs4 ⊢
          generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n00 n01 n10 n11) = r1 at hs1 ⊢
          generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n01 n02 n11 n12) = r2 at hs2 ⊢
          generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n10 n11 n20 n21) = r3 at hs3 ⊢
          generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n11 n12 n21 n22) = r4 at hs4 ⊢
          unfold lhasRunStepCellWith
          dsimp only [Algorithm.stepQuadrants]
          rw [lhasCall_eq, hs1]; dsimp only
          rw [lhasCall_eq, hs2]; dsimp only
          rw [lhasCall_eq, hs3]; dsimp only
          rw [lhasCall_eq, hs4]
        · have hk5 : 5 ≤ k := by omega
          have hqOk := Algorithm.HashOK_stepQuadrants hwf (by omega) (by omega) hok
          have hqWf := lhas_WFd_stepQuadrants hwf hk5 h30
          have ⟨_, h1, h2, h3, h4⟩ := hwf
          cases nw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h1; omega | cellNode hnw a1 a2 a3 a4 =>
          cases ne with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | cellNode hne b1 b2 b3 b4 =>
          cases sw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | cellNode hsw c1 c2 c3 c4 =>
          cases se with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | cellNode hse d1 d2 d3 d4 =>
          have hstepGt5 : Algorithm.hashLifeStep (.cellNode hh
              (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4)
              (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)) =
              Algorithm.makeCellNode
                (Algorithm.hashLifeStep q.nw) (Algorithm.hashLifeStep q.ne)
                (Algorithm.hashLifeStep q.sw) (Algorithm.hashLifeStep q.se) := by
            rw [hstepEq]
            have hqEq : ∀ c : Algorithm.MacroCell, Algorithm.WFd c k →
                Algorithm.hashLifeStep c = Algorithm.hashLifeStepRecursiveAux k c :=
              fun c hc => Algorithm.hashLifeStep_eq_aux_of_WFd hc
            rw [hqEq q.nw hqWf.1, hqEq q.ne hqWf.2.1, hqEq q.sw hqWf.2.2.1, hqEq q.se hqWf.2.2.2]
            rw [Algorithm.hashLifeStepRecursiveAux.eq_def]
          have hstepLam : ∀ (c : Algorithm.MacroCell), Algorithm.WFd c k → Algorithm.HashOK c →
              ∀ (hp' : LhaStepHeap), hp'.caches.Sound →
              ∀ (jh' : Jvm.JvmHeap LhaStepExt), jh'.statics = [] →
              ∃ sL, Jvm.runJvmRes (lhaStepHooks (r + 2)) 30 LeanHashLifeAlgorithm_stepCellLambda_lambda_0_prog
                  (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell c))] hp' jh') =
                  some (.ext (.macroCell (Algorithm.hashLifeStep c)), sL) ∧
                sL.heap.caches.Sound ∧ sL.heap.computedGenerations = hp'.computedGenerations ∧
                LhaHeapExtends jh' sL.jvmHeap := by
            intro c hwc hokc hp' hS' jh' hst'
            have hcellC : ∃ hh' x1 x2 x3 x4, c = .cellNode hh' x1 x2 x3 x4 := by
              cases c with
              | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwc; omega
              | cellNode hh' x1 x2 x3 x4 => exact ⟨hh', x1, x2, x3, x4, rfl⟩
            obtain ⟨hh', x1, x2, x3, x4, rfl⟩ := hcellC
            obtain ⟨sCell, hsCell, hSCell, hGCell, hECell⟩ :=
              ih hk5 (by omega) r (by omega) (.cellNode hh' x1 x2 x3 x4) hwc hokc true hp' hS' jh' hst'
            simp only [↓reduceIte] at hsCell
            have hdef : ∃ sD, Jvm.runJvmRes (lhaStepHooks (r + 1)) 25 LeanHashLifeAlgorithm_computeNextGeneration_default_prog
                (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh' x1 x2 x3 x4))),
                  (2, .i32 0), (3, .i32 1), (4, .null)] hp' jh') =
                some (.ext (.macroCell (Algorithm.hashLifeStep (.cellNode hh' x1 x2 x3 x4))), sD) ∧
                sD.heap = sCell.heap ∧ sD.jvmHeap = sCell.jvmHeap := by
              change ∃ sD, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 25 _ _ = _ ∧ _ ∧ _
              generalize lhaStepHooks r = sub0 at hsCell ⊢
              generalize Algorithm.hashLifeStep (.cellNode hh' x1 x2 x3 x4) = resC at hsCell ⊢
              apply Exists.intro; refine ⟨?_, ?_, ?_⟩
              · lhas_norm; jvm_to_fast; lhas_step
                rw [lhas_runFast_invokespecial (lhas_call_computeNextGen_cell hsCell)]
                lhas_step
              · rfl
              · rfl
            obtain ⟨sD, hsD, hsDHp, hsDJh⟩ := hdef
            change ∃ sL, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 1))) 30 _ _ = _ ∧ _ ∧ _ ∧ _
            generalize lhaStepHooks (r + 1) = sub1 at hsD ⊢
            generalize Algorithm.hashLifeStep (.cellNode hh' x1 x2 x3 x4) = resC at hsD ⊢
            apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
            · lhas_norm; jvm_to_fast; lhas_step
              rw [lhas_runFast_invokestatic (lhas_call_computeNextGen_cell_default hsD)]
              lhas_step
            · dsimp only; rw [hsDHp]; exact hSCell
            · dsimp only; rw [hsDHp]; exact hGCell
            · dsimp only; rw [hsDJh]; exact hECell
          have hstC : sC.jvmHeap.statics = [] := by rw [hJC]
          obtain ⟨s1, hs1, hS1, hG1, hE1⟩ := hstepLam q.nw hqWf.1 hqOk.1 sC.heap hSC sC.jvmHeap hstC
          obtain ⟨s2, hs2, hS2, hG2, hE2⟩ := hstepLam q.ne hqWf.2.1 hqOk.2.1 s1.heap hS1 s1.jvmHeap (by rw [← hE1.2, hstC])
          obtain ⟨s3, hs3, hS3, hG3, hE3⟩ := hstepLam q.sw hqWf.2.2.1 hqOk.2.2.1 s2.heap hS2 s2.jvmHeap (by rw [← hE2.2, ← hE1.2, hstC])
          obtain ⟨s4, hs4, hS4, hG4, hE4⟩ := hstepLam q.se hqWf.2.2.2 hqOk.2.2.2 s3.heap hS3 s3.jvmHeap (by rw [← hE3.2, ← hE2.2, ← hE1.2, hstC])
          refine ⟨s4, ?_, hS4, by rw [hG4, hG3, hG2, hG1],
            lhas_heapExtends_trans hE1 (lhas_heapExtends_trans hE2 (lhas_heapExtends_trans hE3 hE4))⟩
          dsimp only [mc]
          rw [hstepGt5]
          generalize Algorithm.hashLifeStep q.nw = r1 at hs1 ⊢
          generalize Algorithm.hashLifeStep q.ne = r2 at hs2 ⊢
          generalize Algorithm.hashLifeStep q.sw = r3 at hs3 ⊢
          generalize Algorithm.hashLifeStep q.se = r4 at hs4 ⊢
          unfold lhasRunStepCellWith
          dsimp only
          rw [lhasCall_eq, hs1]; dsimp only
          rw [lhasCall_eq, hs2]; dsimp only
          rw [lhasCall_eq, hs3]; dsimp only
          rw [lhasCall_eq, hs4]
      obtain ⟨sW, hsW, hSW, hGW, hEW⟩ := hrunCellW
      change ∃ endSt, Jvm.runJvmResWithHandlers (lhaStepHooksOf (lhaStepHooks (r + 2))) _ _ 140 _ _ = _ ∧ _ ∧ _ ∧ _
      generalize lhaStepHooks (r + 2) = sub at hsC hsL4 hsCL hsW ⊢
      generalize Algorithm.hashLifeStep mc = resM at hsW ⊢
      apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
      · lhas_norm; jvm_to_fast; lhas_step
        rw [lhas_runFastH_invokestatic (lhas_call_access_makeCanonical hsC)]
        lhas_step
        rw [lhas_runFastH_invokestatic (lhas_call_access_getStepL4Lam hsL4)]
        lhas_step
        rw [lhas_runFastH_invokestatic (lhas_call_access_getStepCellLam hsCL), hsCLHp, hsL4Hp, hsCLJh, hsL4Jh]
        rw [lhas_runFastH_invokestatic (lhas_call_stepCellWith hsW)]
        lhas_step
      · dsimp only; exact hSW
      · dsimp only; rw [hGW, hGC]
      · dsimp only; rw [← hJC]; exact hEW
    cases useCache with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hnocache recDepth (by omega) hp hsound objs
    | true =>
      simp only [↓reduceIte]
      obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 10 * (k + 1) + 10 := ⟨recDepth - (10 * (k + 1) + 10), by omega⟩
      obtain ⟨sC, hsC, hSC, hGC, _, hJC⟩ :=
        lhas_access_makeCanonical_sound (k + 1) (by omega) h30 (r + 10 * (k + 1) + 9) (by omega)
          mc hwf hok true hp hsound ⟨objs, []⟩
      simp only [↓reduceIte] at hsC
      obtain ⟨sMap, hsMap, hsMapHp, hsMapJh⟩ := lhas_access_getCellMap_sound (r + 10 * (k + 1) + 9) (by omega) sC.heap sC.jvmHeap
      obtain ⟨sQW, hsQW, hsQWHp, hsQWJh⟩ := lhas_access_getQueryWrapper_sound (r + 10 * (k + 1) + 9) (by omega) sMap.heap sMap.jvmHeap
      let hpQ : LhaStepHeap := { sC.heap with queryWrapper := some mc }
      let cls21 := "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1"
      obtain ⟨sInit, hsInit, hsInitHp, hsInitJh⟩ := lhas_cng21_init_sound (lhaStepHooks (r + 10 * (k + 1) + 8)) objs hpQ
      let jh1 : Jvm.JvmHeap LhaStepExt := ⟨objs.push (.instance cls21 [("this$0", .ext .algo)]), []⟩
      have hget1 : jh1.get? objs.size = some (.instance cls21 [("this$0", .ext .algo)]) := lhas_get_push objs _
      have hsInit' : Jvm.runJvmRes (lhaStepHooks (r + 10 * (k + 1) + 9)) 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_init_prog
          (lhaStepInitState [(0, .heapRef objs.size), (1, .ext .algo)] hpQ ⟨objs.push (.instance cls21 []), []⟩) =
          some (.unit, sInit) := hsInit
      cases hlook : lhasAssocLookup mc sC.heap.caches.cellStep with
      | some v =>
        have hv := lhas_assocLookup_sound hSC.cellStep hlook
        subst hv
        change ∃ endSt, Jvm.runJvmResWithHandlers (lhaStepHooksOf (lhaStepHooks (r + 10 * (k + 1) + 9))) _ _ 140 _ _ = _ ∧ _ ∧ _ ∧ _
        generalize lhaStepHooks (r + 10 * (k + 1) + 9) = sub at hsC hsMap hsQW hsInit' ⊢
        generalize Algorithm.hashLifeStep mc = resM at hlook ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
        · lhas_norm; jvm_to_fast; lhas_step
          rw [lhas_runFastH_invokestatic (lhas_call_access_makeCanonical hsC)]
          lhas_step
          rw [lhas_runFastH_invokestatic (lhas_call_access_getCellMap hsMap)]
          lhas_step
          rw [lhas_runFastH_invokestatic (lhas_call_access_getQueryWrapper hsQW), hsQWHp, hsMapHp, hsQWJh, hsMapJh, hJC]
          lhas_step
          rw [lhas_runFastH_invokespecial (lhas_call_cng21_init hsInit'), hsInitHp, hsInitJh]
          rw [lhas_runFastH_step_nonbranch _ _ _ _ _ _ _ _ _ rfl (by simp) (lhas_step_checkcast_heap hget1 rfl) rfl]
          dsimp only
          rw [lhas_runFastH_invokevirtual (lhas_call_cellMap_hit (hp := hpQ) rfl hlook)]
          lhas_step
        · dsimp only; exact hSC
        · dsimp only; exact hGC
        · dsimp only; exact lhas_heapExtends_push objs _
      | none =>
        obtain ⟨sKey, hsKey, hsKeyHp, hsKeyJh⟩ :=
          lhas_cng21_invoke_sound (r + 10 * (k + 1) + 9) (by omega) objs.size mc hpQ rfl jh1 hget1
        obtain ⟨sNc, hsNc, hSNc, hGNc, hENc⟩ :=
          hnocache (r + 10 * (k + 1) + 8) (by omega) hpQ hSC (objs.push (.instance cls21 [("this$0", .ext .algo)]))
        have hlam : ∃ sL, Jvm.runJvmRes (lhaStepHooks (r + 10 * (k + 1) + 9)) 30 LeanHashLifeAlgorithm_cellNodeMap_lambda_0_prog
            (lhaStepInitState [(0, .ext .algo), (1, .ext (.fixedWrapper mc))] sKey.heap sKey.jvmHeap) =
            some (.ext (.macroCell (Algorithm.hashLifeStep mc)), sL) ∧
            sL.heap = sNc.heap ∧ sL.jvmHeap = sNc.jvmHeap := by
          rw [hsKeyHp, hsKeyJh]
          change ∃ sL, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 10 * (k + 1) + 8))) 30 _ _ = _ ∧ _ ∧ _
          generalize lhaStepHooks (r + 10 * (k + 1) + 8) = sub0 at hsNc ⊢
          generalize Algorithm.hashLifeStep mc = resM at hsNc ⊢
          apply Exists.intro; refine ⟨?_, ?_, ?_⟩
          · lhas_norm; jvm_to_fast; lhas_step
            rw [lhas_runFast_invokespecial (lhas_call_computeNextGen_cell hsNc)]
            lhas_step
          · rfl
          · rfl
        obtain ⟨sL, hsL, hsLHp, hsLJh⟩ := hlam
        change ∃ endSt, Jvm.runJvmResWithHandlers (lhaStepHooksOf (lhaStepHooks (r + 10 * (k + 1) + 9))) _ _ 140 _ _ = _ ∧ _ ∧ _ ∧ _
        generalize lhaStepHooks (r + 10 * (k + 1) + 9) = sub at hsC hsMap hsQW hsInit' hsKey hsL ⊢
        generalize hresEq : Algorithm.hashLifeStep mc = resM at hsL ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
        · lhas_norm; jvm_to_fast; lhas_step
          rw [lhas_runFastH_invokestatic (lhas_call_access_makeCanonical hsC)]
          lhas_step
          rw [lhas_runFastH_invokestatic (lhas_call_access_getCellMap hsMap)]
          lhas_step
          rw [lhas_runFastH_invokestatic (lhas_call_access_getQueryWrapper hsQW), hsQWHp, hsMapHp, hsQWJh, hsMapJh, hJC]
          lhas_step
          rw [lhas_runFastH_invokespecial (lhas_call_cng21_init hsInit'), hsInitHp, hsInitJh]
          rw [lhas_runFastH_step_nonbranch _ _ _ _ _ _ _ _ _ rfl (by simp) (lhas_step_checkcast_heap hget1 rfl) rfl]
          dsimp only
          rw [lhas_runFastH_invokevirtual (lhas_call_cellMap_miss (hp := hpQ) rfl hlook hsKey hsL)]
          lhas_step
        · dsimp only; rw [hsLHp, ← hresEq]; exact lhas_sound_insertCellStep hSNc mc
        · dsimp only; rw [hsLHp, hGNc]; exact hGC
        · dsimp only; rw [hsLJh]; exact lhas_heapExtends_trans (lhas_heapExtends_push objs _) hENc

/-! ### Section 4: `stepPreparedLambda` & `computeGenerationWithStepImpl$lambda$0` Master Theorems -/

/-- Soundness of `LeanHashLifeAlgorithm_stepPreparedLambda_lambda_0_prog`:
runs `f_Algorithm_stepCellNodeWith` followed by `makeCanonical$default` on any prepared
(depth `5 ≤ d ≤ 30`) `MacroCell`, preserving `HlStepCaches.Sound` and `computedGenerations`. -/
theorem lhaStep_stepPreparedLambda_sound (recDepth : Nat) {d : Nat}
    (h5 : 5 ≤ d) (h30 : d ≤ 30) (hrec : 10 * d + 12 ≤ recDepth)
    (m : Algorithm.MacroCell) (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m)
    (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) (hstat : jh.statics = []) :
    ∃ endSt,
      Jvm.runJvmRes (lhaStepHooks recDepth) 30 LeanHashLifeAlgorithm_stepPreparedLambda_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell m))] hp jh) =
        some (.ext (.macroCell (Algorithm.hashLifeStep m)), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations ∧
      LhaHeapExtends jh endSt.jvmHeap := by
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 3 := ⟨recDepth - 3, by omega⟩
  have hcell : ∃ hh nw ne sw se, m = .cellNode hh nw ne sw se := by
    cases m with
    | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwf; omega
    | cellNode hh nw ne sw se => exact ⟨hh, nw, ne, sw, se, rfl⟩
  obtain ⟨hh, nw, ne, sw, se, rfl⟩ := hcell
  let mc := Algorithm.MacroCell.cellNode hh nw ne sw se
  have hstepEq : Algorithm.hashLifeStep mc = Algorithm.hashLifeStepRecursiveAux d mc :=
    Algorithm.hashLifeStep_eq_aux_of_WFd hwf
  let q := Algorithm.stepQuadrants mc
  have hrunCellW : ∃ sW, lhasRunStepCellWith (lhaStepHooks (r + 2)) mc hp jh =
      some (Algorithm.hashLifeStep mc, sW) ∧ sW.heap.caches.Sound ∧
      sW.heap.computedGenerations = hp.computedGenerations ∧
      LhaHeapExtends jh sW.jvmHeap := by
    by_cases hd5 : d = 5
    · subst hd5
      have ⟨_, h1, h2, h3, h4⟩ := hwf
      cases nw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h1; omega | level4Node hnw nw1 ne1 sw1 se1 =>
      cases ne with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | level4Node hne nw2 ne2 sw2 se2 =>
      cases sw with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | level4Node hsw nw3 ne3 sw3 se3 =>
      cases se with | cellNode _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | level4Node hse nw4 ne4 sw4 se4 =>
      have hstep5 : Algorithm.hashLifeStep (.cellNode hh
          (.level4Node hnw nw1 ne1 sw1 se1) (.level4Node hne nw2 ne2 sw2 se2)
          (.level4Node hsw nw3 ne3 sw3 se3) (.level4Node hse nw4 ne4 sw4 se4)) =
          Algorithm.makeLevel4Node
            (Algorithm.stepLevel4Node q.nw) (Algorithm.stepLevel4Node q.ne)
            (Algorithm.stepLevel4Node q.sw) (Algorithm.stepLevel4Node q.se) := by
        rw [hstepEq]
        unfold Algorithm.hashLifeStepRecursiveAux
        dsimp only [q, Algorithm.stepQuadrants]
      let n00 := Algorithm.centeredSubnodeLevel4 nw1 ne1 sw1 se1
      let n01 := Algorithm.centeredSubnodeLevel4 ne1 nw2 se1 sw2
      let n02 := Algorithm.centeredSubnodeLevel4 nw2 ne2 sw2 se2
      let n10 := Algorithm.centeredSubnodeLevel4 sw1 se1 nw3 ne3
      let n11 := Algorithm.centeredSubnodeLevel4 se1 sw2 ne3 nw4
      let n12 := Algorithm.centeredSubnodeLevel4 sw2 se2 nw4 ne4
      let n20 := Algorithm.centeredSubnodeLevel4 nw3 ne3 sw3 se3
      let n21 := Algorithm.centeredSubnodeLevel4 ne3 nw4 se3 sw4
      let n22 := Algorithm.centeredSubnodeLevel4 nw4 ne4 sw4 se4
      obtain ⟨s1, hs1, hS1, hG1, hJ1⟩ :=
        lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n00 n01 n10 n11 hp hsound jh hstat
      obtain ⟨s2, hs2, hS2, hG2, hJ2⟩ :=
        lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n01 n02 n11 n12 s1.heap hS1 s1.jvmHeap (by rw [hJ1, hstat])
      obtain ⟨s3, hs3, hS3, hG3, hJ3⟩ :=
        lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n10 n11 n20 n21 s2.heap hS2 s2.jvmHeap (by rw [hJ2, hJ1, hstat])
      obtain ⟨s4, hs4, hS4, hG4, hJ4⟩ :=
        lhas_stepLevel4Lambda_makeL4 (r + 2) (by omega) n11 n12 n21 n22 s3.heap hS3 s3.jvmHeap (by rw [hJ3, hJ2, hJ1, hstat])
      refine ⟨s4, ?_, hS4, by rw [hG4, hG3, hG2, hG1], by rw [hJ4, hJ3, hJ2, hJ1]; exact lhas_heapExtends_refl _⟩
      dsimp only [mc]
      rw [hstep5]
      dsimp only [q, Algorithm.stepQuadrants] at hs1 hs2 hs3 hs4 ⊢
      generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n00 n01 n10 n11) = r1 at hs1 ⊢
      generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n01 n02 n11 n12) = r2 at hs2 ⊢
      generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n10 n11 n20 n21) = r3 at hs3 ⊢
      generalize Algorithm.stepLevel4Node (Algorithm.makeLevel4Node n11 n12 n21 n22) = r4 at hs4 ⊢
      unfold lhasRunStepCellWith
      dsimp only [Algorithm.stepQuadrants]
      rw [lhasCall_eq, hs1]; dsimp only
      rw [lhasCall_eq, hs2]; dsimp only
      rw [lhasCall_eq, hs3]; dsimp only
      rw [lhasCall_eq, hs4]
    · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      have hk5 : 5 ≤ k := by omega
      have hqOk := Algorithm.HashOK_stepQuadrants hwf (by omega) (by omega) hok
      have hqWf := lhas_WFd_stepQuadrants hwf hk5 h30
      have ⟨_, h1, h2, h3, h4⟩ := hwf
      cases nw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h1; omega | cellNode hnw a1 a2 a3 a4 =>
      cases ne with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h2; omega | cellNode hne b1 b2 b3 b4 =>
      cases sw with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h3; omega | cellNode hsw c1 c2 c3 c4 =>
      cases se with | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at h4; omega | cellNode hse d1 d2 d3 d4 =>
      have hstepGt5 : Algorithm.hashLifeStep (.cellNode hh
          (.cellNode hnw a1 a2 a3 a4) (.cellNode hne b1 b2 b3 b4)
          (.cellNode hsw c1 c2 c3 c4) (.cellNode hse d1 d2 d3 d4)) =
          Algorithm.makeCellNode
            (Algorithm.hashLifeStep q.nw) (Algorithm.hashLifeStep q.ne)
            (Algorithm.hashLifeStep q.sw) (Algorithm.hashLifeStep q.se) := by
        rw [hstepEq]
        have hqEq : ∀ c : Algorithm.MacroCell, Algorithm.WFd c k →
            Algorithm.hashLifeStep c = Algorithm.hashLifeStepRecursiveAux k c :=
          fun c hc => Algorithm.hashLifeStep_eq_aux_of_WFd hc
        rw [hqEq q.nw hqWf.1, hqEq q.ne hqWf.2.1, hqEq q.sw hqWf.2.2.1, hqEq q.se hqWf.2.2.2]
        rw [Algorithm.hashLifeStepRecursiveAux.eq_def]
      have hstepLam : ∀ (c : Algorithm.MacroCell), Algorithm.WFd c k → Algorithm.HashOK c →
          ∀ (hp' : LhaStepHeap), hp'.caches.Sound →
          ∀ (jh' : Jvm.JvmHeap LhaStepExt), jh'.statics = [] →
          ∃ sL, Jvm.runJvmRes (lhaStepHooks (r + 2)) 30 LeanHashLifeAlgorithm_stepCellLambda_lambda_0_prog
              (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell c))] hp' jh') =
              some (.ext (.macroCell (Algorithm.hashLifeStep c)), sL) ∧
            sL.heap.caches.Sound ∧ sL.heap.computedGenerations = hp'.computedGenerations ∧
            LhaHeapExtends jh' sL.jvmHeap := by
        intro c hwc hokc hp' hS' jh' hst'
        have hcellC : ∃ hh' x1 x2 x3 x4, c = .cellNode hh' x1 x2 x3 x4 := by
          cases c with
          | level4Node _ _ _ _ _ => dsimp only [Algorithm.WFd] at hwc; omega
          | cellNode hh' x1 x2 x3 x4 => exact ⟨hh', x1, x2, x3, x4, rfl⟩
        obtain ⟨hh', x1, x2, x3, x4, rfl⟩ := hcellC
        obtain ⟨sCell, hsCell, hSCell, hGCell, hECell⟩ :=
          lhaStep_computeNextGeneration_cell_sound k hk5 (by omega) r (by omega)
            (.cellNode hh' x1 x2 x3 x4) hwc hokc true hp' hS' jh' hst'
        simp only [↓reduceIte] at hsCell
        have hdef : ∃ sD, Jvm.runJvmRes (lhaStepHooks (r + 1)) 25 LeanHashLifeAlgorithm_computeNextGeneration_default_prog
            (lhaStepInitState [(0, .ext .algo), (1, .ext (.macroCell (.cellNode hh' x1 x2 x3 x4))),
              (2, .i32 0), (3, .i32 1), (4, .null)] hp' jh') =
            some (.ext (.macroCell (Algorithm.hashLifeStep (.cellNode hh' x1 x2 x3 x4))), sD) ∧
            sD.heap = sCell.heap ∧ sD.jvmHeap = sCell.jvmHeap := by
          change ∃ sD, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks r)) 25 _ _ = _ ∧ _ ∧ _
          generalize lhaStepHooks r = sub0 at hsCell ⊢
          generalize Algorithm.hashLifeStep (.cellNode hh' x1 x2 x3 x4) = resC at hsCell ⊢
          apply Exists.intro; refine ⟨?_, ?_, ?_⟩
          · lhas_norm; jvm_to_fast; lhas_step
            rw [lhas_runFast_invokespecial (lhas_call_computeNextGen_cell hsCell)]
            lhas_step
          · rfl
          · rfl
        obtain ⟨sD, hsD, hsDHp, hsDJh⟩ := hdef
        change ∃ sL, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 1))) 30 _ _ = _ ∧ _ ∧ _ ∧ _
        generalize lhaStepHooks (r + 1) = sub1 at hsD ⊢
        generalize Algorithm.hashLifeStep (.cellNode hh' x1 x2 x3 x4) = resC at hsD ⊢
        apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
        · lhas_norm; jvm_to_fast; lhas_step
          rw [lhas_runFast_invokestatic (lhas_call_computeNextGen_cell_default hsD)]
          lhas_step
        · dsimp only; rw [hsDHp]; exact hSCell
        · dsimp only; rw [hsDHp]; exact hGCell
        · dsimp only; rw [hsDJh]; exact hECell
      obtain ⟨s1, hs1, hS1, hG1, hE1⟩ := hstepLam q.nw hqWf.1 hqOk.1 hp hsound jh hstat
      obtain ⟨s2, hs2, hS2, hG2, hE2⟩ := hstepLam q.ne hqWf.2.1 hqOk.2.1 s1.heap hS1 s1.jvmHeap (by rw [← hE1.2, hstat])
      obtain ⟨s3, hs3, hS3, hG3, hE3⟩ := hstepLam q.sw hqWf.2.2.1 hqOk.2.2.1 s2.heap hS2 s2.jvmHeap (by rw [← hE2.2, ← hE1.2, hstat])
      obtain ⟨s4, hs4, hS4, hG4, hE4⟩ := hstepLam q.se hqWf.2.2.2 hqOk.2.2.2 s3.heap hS3 s3.jvmHeap (by rw [← hE3.2, ← hE2.2, ← hE1.2, hstat])
      refine ⟨s4, ?_, hS4, by rw [hG4, hG3, hG2, hG1],
        lhas_heapExtends_trans hE1 (lhas_heapExtends_trans hE2 (lhas_heapExtends_trans hE3 hE4))⟩
      dsimp only [mc]
      rw [hstepGt5]
      generalize Algorithm.hashLifeStep q.nw = r1 at hs1 ⊢
      generalize Algorithm.hashLifeStep q.ne = r2 at hs2 ⊢
      generalize Algorithm.hashLifeStep q.sw = r3 at hs3 ⊢
      generalize Algorithm.hashLifeStep q.se = r4 at hs4 ⊢
      unfold lhasRunStepCellWith
      dsimp only
      rw [lhasCall_eq, hs1]; dsimp only
      rw [lhasCall_eq, hs2]; dsimp only
      rw [lhasCall_eq, hs3]; dsimp only
      rw [lhasCall_eq, hs4]
  obtain ⟨sW, hsW, hSW, hGW, hEW⟩ := hrunCellW
  have hresWf : Algorithm.WFd (Algorithm.hashLifeStep mc) (d - 1) := by
    rw [hstepEq]; exact (Algorithm.hashLifeStepRecursiveAux_spec d hwf (by omega) (by omega) (by omega)).1
  have hresOk : Algorithm.HashOK (Algorithm.hashLifeStep mc) := Algorithm.HashOK_hashLifeStep mc
  obtain ⟨sCan, hsCan, hSCan, hGCan, _, hJCan⟩ :=
    lhas_makeCanonical_default_sound (d - 1) (by omega) (by omega) (r + 2) (by omega)
      (Algorithm.hashLifeStep mc) hresWf hresOk sW.heap hSW sW.jvmHeap
  change ∃ endSt, Jvm.runJvmRes (lhaStepHooksOf (lhaStepHooks (r + 2))) 30 _ _ = _ ∧ _ ∧ _ ∧ _
  generalize lhaStepHooks (r + 2) = sub at hsW hsCan ⊢
  generalize Algorithm.hashLifeStep mc = resM at hsW hsCan ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFast_invokestatic (lhas_call_stepCellWith hsW)]
    lhas_step
    rw [lhas_runFast_invokestatic (lhas_call_makeCanonical_default hsCan)]
    lhas_step
  · dsimp only; exact hSCan
  · dsimp only; rw [hGCan, hGW]
  · dsimp only; rw [hJCan]; exact hEW

/-- **C2 Single-Generation Callback Theorem**:
Executing the real lifted 99-instruction JVM bytecode of
`LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` on `HashLifeStepState(ox, oy, m)`
with `4 ≤ d ≤ 28`, `WFd m d`, `HashOK m`, and sound caches:
1. Returns `HashLifeStepState` equal to `Algorithm.stepHashLifeStateWith ⟨ox, oy, m⟩ Algorithm.hashLifeStep`,
2. Preserves `HlStepCaches.Sound`,
3. **Increments `computedGenerations` by exactly `1`** via `access$getComputedGenerations$p`, `ladd`,
   and `access$setComputedGenerations$p`,
4. Closes the trace section via `AutoCloseable.close()`. -/
theorem lhaStep_lambda0_sound (recDepth : Nat) {d : Nat}
    (h4 : 4 ≤ d) (h28 : d ≤ 28) (hrec : 10 * (d + 2) + 14 ≤ recDepth)
    (ox oy : Int32) (m : Algorithm.MacroCell) (hwf : Algorithm.WFd m d) (hok : Algorithm.HashOK m)
    (hp : LhaStepHeap) (hsound : hp.caches.Sound)
    (jh : Jvm.JvmHeap LhaStepExt) (hstat : jh.statics = []) :
    let nextSt := Algorithm.stepHashLifeStateWith ⟨ox, oy, m⟩ Algorithm.hashLifeStep
    ∃ endSt,
      Jvm.runJvmResWithHandlers (lhaStepHooks recDepth)
        LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_handlers (fun _ _ => none)
        120 LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.stepState ox oy m))] hp jh) =
        some (.returned (.ext (.stepState nextSt.offsetX nextSt.offsetY nextSt.macroCell)), endSt) ∧
      endSt.heap.caches.Sound ∧
      endSt.heap.computedGenerations = hp.computedGenerations + 1 ∧
      LhaHeapExtends jh endSt.jvmHeap := by
  obtain ⟨objs, rfl⟩ : ∃ objs, jh = ⟨objs, []⟩ := ⟨jh.objects, by cases jh; simp_all⟩
  obtain ⟨r, rfl⟩ : ∃ r, recDepth = r + 1 := ⟨recDepth - 1, by omega⟩
  dsimp only [Algorithm.stepHashLifeStateWith]
  let prep := Algorithm.prepareStep m
  have hprepProps : ∃ dPrep, 5 ≤ dPrep ∧ dPrep ≤ d + 2 ∧ Algorithm.WFd prep.macroCell dPrep ∧
      Algorithm.HashOK prep.macroCell := by
    dsimp only [prep, Algorithm.prepareStep]
    cases hneed : Algorithm.needToExpand m with
    | false =>
      have hlev := Algorithm.level_eq_of_WFd hwf (by omega)
      have h5 : 5 ≤ d := by
        unfold Algorithm.needToExpand at hneed
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hneed
        rw [hlev, UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)] at hneed
        change ¬ (d ≤ 4) ∧ _ at hneed; omega
      exact ⟨d, h5, by omega, hwf, hok⟩
    | true =>
      obtain ⟨hwE, _⟩ := Algorithm.expandCentered_spec hwf (by omega)
      exact ⟨d + 2, by omega, by omega, hwE, Algorithm.HashOK_expandCentered hok⟩
  obtain ⟨dPrep, hdPrep5, hdPrepLe, hwfPrep, hokPrep⟩ := hprepProps
  obtain ⟨sPL, hsPL, hsPLHp, hsPLJh⟩ := lhas_access_getStepPrepLam_sound r (by omega) hp ⟨objs, []⟩
  obtain ⟨sStep, hsStep, hSStep, hGStep, hEStep⟩ :=
    lhaStep_stepPreparedLambda_sound r hdPrep5 (by omega) (by omega)
      prep.macroCell hwfPrep hokPrep hp hsound ⟨objs, []⟩ rfl
  have hrunStateW : lhasRunStepHashLifeStateWith (lhaStepHooks r) ox oy m hp ⟨objs, []⟩ =
      some (.stepState (ox + prep.offsetDelta) (oy + prep.offsetDelta) (Algorithm.hashLifeStep prep.macroCell), sStep) := by
    unfold lhasRunStepHashLifeStateWith
    dsimp only [prep]
    rw [lhasCall_eq, hsStep]
  obtain ⟨sGetG, hsGetG, hsGetGHp, hsGetGJh⟩ :=
    lhas_access_getCompGens_sound r (by omega) sStep.heap sStep.jvmHeap
  obtain ⟨sSetG, hsSetG, hsSetGHp, hsSetGJh⟩ :=
    lhas_access_setCompGens_sound r (by omega) (sStep.heap.computedGenerations + 1) sGetG.heap sGetG.jvmHeap
  change ∃ endSt, Jvm.runJvmResWithHandlers (lhaStepHooksOf (lhaStepHooks r)) _ _ 120 _ _ =
      some (.returned (.ext (.stepState (ox + prep.offsetDelta) (oy + prep.offsetDelta)
        (Algorithm.hashLifeStep prep.macroCell))), endSt) ∧ _ ∧ _ ∧ _
  generalize lhaStepHooks r = sub at hsPL hrunStateW hsGetG hsSetG ⊢
  generalize (LhaStepExt.stepState (ox + prep.offsetDelta) (oy + prep.offsetDelta)
      (Algorithm.hashLifeStep prep.macroCell)) = extRes at hrunStateW ⊢
  apply Exists.intro; refine ⟨?_, ?_, ?_, ?_⟩
  · lhas_norm; jvm_to_fast; lhas_step
    rw [lhas_runFastH_invokestatic (lhas_call_access_getStepPrepLam hsPL), hsPLHp, hsPLJh]
    rw [lhas_runFastH_invokestatic (lhas_call_stepHashLifeStateWith hrunStateW)]
    lhas_step
    rw [lhas_runFastH_invokestatic (lhas_call_access_getCompGens hsGetG)]
    lhas_step
    rw [lhas_runFastH_invokestatic (lhas_call_access_setCompGens hsSetG)]
    lhas_step
  · dsimp only; rw [hsSetGHp, hsGetGHp]; exact hSStep
  · dsimp only; rw [hsSetGHp, hGStep]
  · dsimp only; rw [hsSetGJh, hsGetGJh]; exact hEStep

/-- Recursive multi-generation runner that invokes the real lifted 99-instruction
`LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` `n` times sequentially,
threading `(caches, computedGenerations, closedTraceCount, jvmHeap)`. -/
def lhaStepIterLambda0 (recDepth : Nat) : Nat → Algorithm.HashLifeStepState → LhaStepHeap →
    Jvm.JvmHeap LhaStepExt → Option (Algorithm.HashLifeStepState × LhaStepHeap × Jvm.JvmHeap LhaStepExt)
  | 0, st, hp, jh => some (st, hp, jh)
  | n + 1, st, hp, jh =>
    match Jvm.runJvmResWithHandlers (lhaStepHooks recDepth)
        LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_handlers (fun _ _ => none)
        120 LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog
        (lhaStepInitState [(0, .ext .algo), (1, .ext (.stepState st.offsetX st.offsetY st.macroCell))] hp jh) with
    | some (.returned (.ext (.stepState ox' oy' mc')), endSt) =>
      lhaStepIterLambda0 recDepth n ⟨ox', oy', mc'⟩ endSt.heap endSt.jvmHeap
    | _ => none

private theorem lhas_stepNGenerationsWith_succ (k : Nat) (hk : k + 1 < 4294967296)
    (st : Algorithm.HashLifeStepState) (f : Algorithm.HashLifeStepState → Algorithm.HashLifeStepState) :
    Algorithm.stepNGenerationsWith (k + 1).toUInt32 st f =
      Algorithm.stepNGenerationsWith k.toUInt32 (f st) f := by
  have hne : (k + 1).toUInt32 ≠ 0 := by
    intro h
    have := congrArg UInt32.toNat h
    rw [UInt32.toNat_ofNat_of_lt' hk] at this
    change k + 1 = 0 at this; omega
  have hsub : (k + 1).toUInt32 - 1 = k.toUInt32 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((k + 1).toUInt32 - 1).toNat = k.toUInt32.toNat
    rw [UInt32.toNat_sub_of_le]
    · rw [UInt32.toNat_ofNat_of_lt' hk, UInt32.toNat_ofNat_of_lt' (by change k < 4294967296; omega)]; rfl
    · rw [UInt32.le_iff_toNat_le, UInt32.toNat_ofNat_of_lt' hk]; change 1 ≤ k + 1; omega
  rw [Algorithm.stepNGenerationsWith.eq_def]
  simp only [hne, ↓reduceDIte, hsub]

/-- **C2 Master Multi-Generation Bytecode Theorem**:
Executing `lhaStepIterLambda0` (running the real lifted 99-instruction
`LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog` `step.toNat` times)
from any well-formed `HashOK` `MacroCell` of depth `4 ≤ d` with `d + step.toNat ≤ 29`
and sound caches:
1. Produces the exact `Algorithm.stepNGenerationsWith step st (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)`,
2. Preserves `HlStepCaches.Sound`,
3. Increments `computedGenerations` by **exactly `step.toUInt64`** (`+1` per generation!). -/
theorem lhaStep_iter_lambda0_sound (recDepth : Nat) (hrec : 320 ≤ recDepth) :
    ∀ (n : Nat) (d : Nat), 4 ≤ d → d + n ≤ 29 →
      ∀ (st : Algorithm.HashLifeStepState),
      Algorithm.WFd st.macroCell d → Algorithm.HashOK st.macroCell →
      ∀ (hp : LhaStepHeap), hp.caches.Sound →
      ∀ (jh : Jvm.JvmHeap LhaStepExt), jh.statics = [] →
      ∃ hp' jh',
        lhaStepIterLambda0 recDepth n st hp jh =
          some (Algorithm.stepNGenerationsWith n.toUInt32 st
            (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep), hp', jh') ∧
        hp'.caches.Sound ∧
        hp'.computedGenerations = hp.computedGenerations + n.toUInt64 ∧
        LhaHeapExtends jh jh' := by
  intro n
  induction n with
  | zero =>
    intro d _ _ st _ _ hp hsound jh _
    refine ⟨hp, jh, ?_, hsound, by simp, lhas_heapExtends_refl jh⟩
    unfold lhaStepIterLambda0
    rw [Algorithm.stepNGenerationsWith.eq_def]
    simp
  | succ k ih =>
    intro d h4 h29 st hwf hok hp hsound jh hstat
    have h28 : d ≤ 28 := by omega
    obtain ⟨endSt, hrun, hS1, hG1, hE1⟩ :=
      lhaStep_lambda0_sound recDepth h4 h28 (by omega)
        st.offsetX st.offsetY st.macroCell hwf hok hp hsound jh hstat
    let st1 := Algorithm.stepHashLifeStateWith st Algorithm.hashLifeStep
    have hst1Props : ∃ d1, 4 ≤ d1 ∧ d1 ≤ d + 1 ∧ Algorithm.WFd st1.macroCell d1 ∧
        Algorithm.HashOK st1.macroCell := by
      dsimp only [st1, Algorithm.stepHashLifeStateWith, Algorithm.prepareStep]
      cases hneed : Algorithm.needToExpand st.macroCell with
      | false =>
        have hlev := Algorithm.level_eq_of_WFd hwf (by omega)
        have h5 : 5 ≤ d := by
          unfold Algorithm.needToExpand at hneed
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt32.le_iff_toNat_le] at hneed
          rw [hlev, UInt32.toNat_ofNat_of_lt' (by change d < 4294967296; omega)] at hneed
          change ¬ (d ≤ 4) ∧ _ at hneed; omega
        have hwf1 : Algorithm.WFd (Algorithm.hashLifeStep st.macroCell) (d - 1) := by
          rw [Algorithm.hashLifeStep_eq_aux_of_WFd hwf]
          exact (Algorithm.hashLifeStepRecursiveAux_spec d hwf (by omega) (by omega) (by omega)).1
        exact ⟨d - 1, by omega, by omega, hwf1, Algorithm.HashOK_hashLifeStep _⟩
      | true =>
        obtain ⟨hwE, _⟩ := Algorithm.expandCentered_spec hwf (by omega)
        have hwf1 : Algorithm.WFd (Algorithm.hashLifeStep (Algorithm.expandCentered st.macroCell)) (d + 1) := by
          rw [Algorithm.hashLifeStep_eq_aux_of_WFd hwE]
          exact (Algorithm.hashLifeStepRecursiveAux_spec (d + 2) hwE (by omega) (by omega) (by omega)).1
        exact ⟨d + 1, by omega, by omega, hwf1, Algorithm.HashOK_hashLifeStep _⟩
    obtain ⟨d1, hd1_4, hd1_le, hwf1, hok1⟩ := hst1Props
    obtain ⟨hp', jh', hiter, hS2, hG2, hE2⟩ :=
      ih d1 hd1_4 (by omega) st1 hwf1 hok1 endSt.heap hS1 endSt.jvmHeap (by rw [← hE1.2, hstat])
    refine ⟨hp', jh', ?_, hS2, ?_, lhas_heapExtends_trans hE1 hE2⟩
    · unfold lhaStepIterLambda0
      rw [hrun]
      have hsucc := lhas_stepNGenerationsWith_succ k (by omega) st
        (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)
      rw [hsucc]
      exact hiter
    · rw [hG2, hG1]
      have hadd : (k + 1 : Nat).toUInt64 = 1 + k.toUInt64 := by
        apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (k + 1 : Nat).toUInt64.toNat = (1 + k.toUInt64).toNat
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by change k + 1 < 2 ^ 64; omega),
          UInt64.toNat_ofNat_of_lt' (by change k < 2 ^ 64; omega)]
        change k + 1 = (1 + k) % 2 ^ 64
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hadd, UInt64.add_assoc]

end Algorithm.KotlinJvmVerification
