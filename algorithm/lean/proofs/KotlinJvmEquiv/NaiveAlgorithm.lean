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
import KotlinJvmBytecode
import models.NaiveAlgorithmModel
import theorems.NaiveAlgorithmModelTheorems
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 4000

/-- Extension values for `NaiveGameOfLifeAlgorithm` and `GameOfLifeState` JVM bytecode proofs. -/
inductive NaiveExt where
  | cellState (cells : List UInt64)
  | offsetSet (cells : List UInt64)
  | boxedOffset (packed : UInt64)
  | iter (id : Nat)
  | dispatchers (id : Nat)
  | coroutineCtx (id : Nat)
  | continuation (id : Nat)
  | flow (id : Nat)
  | mutableState (cellState : List UInt64)
  | mutGameOfLifeState (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state for `NaiveGameOfLifeAlgorithm` and `GameOfLifeState` proofs. -/
structure NaiveHeap where
  iters : List (Nat × List UInt64) := []
  lists : List (Nat × List UInt64) := []
  nextIterId : Nat := 0
  nextListId : Nat := 0
  mutStateVal : List UInt64 := []
  nextGenFn : List UInt64 → List UInt64 := id
  mooreFn : UInt64 → List UInt64 := fun _ => []
  withCellFn : List UInt64 → UInt64 → Bool → List UInt64 := fun s _ _ => s
  withContextFn : Nat → List UInt64 → UInt32 → List UInt64 := fun _ cells _ => cells
  deriving Inhabited

abbrev NaiveVal := Jvm.JvmVal NaiveExt
abbrev NaiveState := Jvm.JvmState NaiveExt NaiveHeap

def initNaiveState (slots : List (Nat × NaiveVal)) (hp : NaiveHeap := {})
    (jh : Jvm.JvmHeap NaiveExt := {}) : NaiveState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def naiveCls : String := "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
private def immStateCls : String := "com/alexvanyo/composelife/model/ImmutableGameOfLifeState"
private def mutStateImplCls : String := "com/alexvanyo/composelife/model/MutableGameOfLifeStateImpl"

private def naiveIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == immStateCls && sup == "com/alexvanyo/composelife/model/GameOfLifeState") ||
  (sub == mutStateImplCls && sup == "com/alexvanyo/composelife/model/MutableGameOfLifeState") ||
  (sub == mutStateImplCls && sup == "com/alexvanyo/composelife/model/GameOfLifeState") ||
  ((sub == "java/util/ArrayList" || sub == "NaiveArrayList") &&
    (sup == "java/util/List" || sup == "java/util/Collection" || sup == "java/lang/Iterable")) ||
  (sub == "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2" &&
    sup == "kotlin/jvm/functions/Function2") ||
  sup == "java/lang/Object"

private def naiveGetField? (jh : Jvm.JvmHeap NaiveExt) (addr : Nat) (field : String) : Option NaiveVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def getListElems (hp : NaiveHeap) (id : Nat) : List UInt64 :=
  match hp.lists.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def setListElems (hp : NaiveHeap) (id : Nat) (xs : List UInt64) : NaiveHeap :=
  { hp with lists := (id, xs) :: hp.lists.filter (fun p => p.1 != id) }

private def getIterElems (hp : NaiveHeap) (id : Nat) : List UInt64 :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def setIterElems (hp : NaiveHeap) (id : Nat) (xs : List UInt64) : NaiveHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

private def naiveIterHasNextStep (jh : Jvm.JvmHeap NaiveExt) (hp : NaiveHeap) (id : Nat) :
    Option (Option NaiveVal × Jvm.JvmHeap NaiveExt × NaiveHeap) :=
  let rem := getIterElems hp id
  some (some (.i32 (if rem.isEmpty then 0 else 1)), jh, hp)

private def naiveIterNextStep (jh : Jvm.JvmHeap NaiveExt) (hp : NaiveHeap) (id : Nat) :
    Option (Option NaiveVal × Jvm.JvmHeap NaiveExt × NaiveHeap) :=
  match getIterElems hp id with
  | x :: rest => some (some (.ext (.boxedOffset x)), jh, setIterElems hp id rest)
  | [] => none

private def naiveListAddStep (jh : Jvm.JvmHeap NaiveExt) (hp : NaiveHeap) (addr : Nat) (x : UInt64) :
    Option (Option NaiveVal × Jvm.JvmHeap NaiveExt × NaiveHeap) :=
  match naiveGetField? jh addr "listId" with
  | some (.i32 id) =>
    let cur := getListElems hp id.toNat
    some (some (.i32 1), jh, setListElems hp id.toNat (cur ++ [x]))
  | _ => none

private def naiveAddAllStep (jh : Jvm.JvmHeap NaiveExt) (hp : NaiveHeap) (addr : Nat) (xs : List UInt64) :
    Option (Option NaiveVal × Jvm.JvmHeap NaiveExt × NaiveHeap) :=
  match naiveGetField? jh addr "listId" with
  | some (.i32 id) =>
    let cur := getListElems hp id.toNat
    some (some (.i32 (if xs.isEmpty then 0 else 1)), jh, setListElems hp id.toNat (cur ++ xs))
  | _ => none

private def naiveToSetStep (jh : Jvm.JvmHeap NaiveExt) (hp : NaiveHeap) (addr : Nat) :
    Option (Option NaiveVal × Jvm.JvmHeap NaiveExt × NaiveHeap) :=
  match naiveGetField? jh addr "listId" with
  | some (.i32 id) =>
    some (some (.ext (.offsetSet (dedupU64 (getListElems hp id.toNat)))), jh, hp)
  | _ => none

def naiveBaseHooks : Jvm.JvmHooks NaiveExt NaiveHeap :=
  mkSimpleHooks
    (isSubtypeOf := naiveIsSubtype)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset" => some (.ext e)
      | .offsetSet _, "java/util/Set"
      | .offsetSet _, "java/util/Collection"
      | .offsetSet _, "java/lang/Iterable" => some (.ext e)
      | .cellState _, "com/alexvanyo/composelife/model/CellState" => some (.ext e)
      | .mutableState _, "androidx/compose/runtime/State" => some (.ext e)
      | .coroutineCtx _, "kotlin/coroutines/CoroutineContext" => some (.ext e)
      | _, _ => none)
    (invokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/model/CellState", "getAliveCells", [.ext (.cellState cells)] =>
        some (some (.ext (.offsetSet cells)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellState", "withCell-ar5cAso",
          [.ext (.cellState cells), .i64 coord, .i32 b] =>
        some (some (.ext (.cellState (st.heap.withCellFn cells coord (b != 0)))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", [.ext (.boxedOffset packed)] =>
        some (some (.i64 packed), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (invokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", "getDefault", [.ext (.dispatchers d)] =>
        some (some (.ext (.coroutineCtx d)), st.jvmHeap, st.heap)
      | "java/lang/Iterable", "iterator", [.ext (.offsetSet cells)] =>
        let id := st.heap.nextIterId
        let hp' := { st.heap with
          iters := (id, cells) :: st.heap.iters
          nextIterId := id + 1 }
        some (some (.ext (.iter id)), st.jvmHeap, hp')
      | "java/util/Iterator", "hasNext", [.ext (.iter id)] =>
        naiveIterHasNextStep st.jvmHeap st.heap id
      | "java/util/Iterator", "next", [.ext (.iter id)] =>
        naiveIterNextStep st.jvmHeap st.heap id
      | "java/util/Collection", "size", [.ext (.offsetSet cells)] =>
        some (some (.i32 (UInt32.ofNat cells.length)), st.jvmHeap, st.heap)
      | "java/util/Set", "contains", [.ext (.offsetSet cells), .ext (.boxedOffset x)] =>
        some (some (.i32 (if cells.contains x then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Collection", "add", [.heapRef addr, .ext (.boxedOffset x)] =>
        naiveListAddStep st.jvmHeap st.heap addr x
      | "com/alexvanyo/composelife/model/MutableGameOfLifeState", "getCellState",
          [.ext (.mutGameOfLifeState _)] =>
        some (some (.ext (.cellState st.heap.mutStateVal)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MutableGameOfLifeState", "setCellState",
          [.ext (.mutGameOfLifeState _), .ext (.cellState cs)] =>
        some (none, st.jvmHeap, { st.heap with mutStateVal := cs })
      | "androidx/compose/runtime/State", "getValue", [.ext (.mutableState _)] =>
        some (some (.ext (.cellState st.heap.mutStateVal)), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/MutableState", "setValue",
          [.ext (.mutableState _), .ext (.cellState cs)] =>
        some (none, st.jvmHeap, { st.heap with mutStateVal := cs })
      | _, _, _ => none)
    (invokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "java/util/ArrayList", "<init>", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance "java/util/ArrayList" _) =>
          let id := st.heap.nextListId
          let hp' := { st.heap with lists := (id, []) :: st.heap.lists, nextListId := id + 1 }
          let jh' := st.jvmHeap.set addr (.instance "NaiveArrayList" [("listId", .i32 (UInt32.ofNat id))])
          some (none, jh', hp')
        | _ => none
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm", "computeNextGeneration",
          [_, .ext (.cellState cells)] =>
        some (some (.ext (.cellState (st.heap.nextGenFn cells))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", "computeGenerationsWithStep",
          [_, _, .i32 step] =>
        some (some (.ext (.flow step.toNat)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
          "<init>", [.heapRef addr, algo, cs, step, _] =>
        let jh' := st.jvmHeap.set addr
          (.instance "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2"
            [("this$0", algo), ("$cellState", cs), ("$step", step)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/ImmutableGameOfLifeState", "<init>", [.heapRef addr, cs] =>
        let jh' := st.jvmHeap.set addr (.instance immStateCls [("cellState", cs)])
        some (none, jh', st.heap)
      | "com/alexvanyo/composelife/model/MutableGameOfLifeStateImpl", "<init>", [.heapRef addr, .ext (.cellState cs)] =>
        let jh' := st.jvmHeap.set addr (.instance mutStateImplCls [("cellState$delegate", .ext (.mutableState cs))])
        some (none, jh', { st.heap with mutStateVal := cs })
      | _, _, _ => none)
    (invokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/geometry/GeometryExtensionsKt", "getMooreNeighbors--gyyYBs", [.i64 x] =>
        some (some (.ext (.offsetSet (st.heap.mooreFn x))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "box-impl", [.i64 x] =>
        some (some (.ext (.boxedOffset x)), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "addAll", [.heapRef addr, .ext (.offsetSet xs)] =>
        naiveAddAllStep st.jvmHeap st.heap addr xs
      | "kotlin/collections/CollectionsKt", "toSet", [.heapRef addr] =>
        naiveToSetStep st.jvmHeap st.heap addr
      | "kotlin/collections/CollectionsKt", "union", [.ext (.offsetSet a), .ext (.offsetSet b)] =>
        some (some (.ext (.offsetSet (dedupU64 (a ++ b)))), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "intersect", [.ext (.offsetSet a), .ext (.offsetSet b)] =>
        some (some (.ext (.offsetSet (dedupU64 (a.filter (fun c => b.contains c))))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellStateKt", "CellState", [.ext (.offsetSet cells)] =>
        some (some (.ext (.cellState cells)), st.jvmHeap, st.heap)
      | "kotlinx/coroutines/BuildersKt", "withContext",
          [.ext (.coroutineCtx ctxId), .heapRef fnAddr, .ext (.continuation _)] =>
        match naiveGetField? st.jvmHeap fnAddr "this$0",
              naiveGetField? st.jvmHeap fnAddr "$cellState",
              naiveGetField? st.jvmHeap fnAddr "$step" with
        | some _, some (.ext (.cellState cells)), some (.i32 step) =>
          some (some (.ext (.cellState (st.heap.withContextFn ctxId cells step))), st.jvmHeap, st.heap)
        | _, _, _ => none
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default", [.ext (.cellState cs), _, _, _] =>
        some (some (.ext (.mutableState cs)), st.jvmHeap, { st.heap with mutStateVal := cs })
      | _, _, _ => none)

/-- Signed non-negative iteration count for `step : UInt32` (0 when signed `step ≤ 0`). -/
def naiveSignedStepCount (step : UInt32) : Nat :=
  if step.toInt32 ≤ 0 then 0 else step.toNat

/-- Alias of `naiveBaseHooks` for loop execution. -/
abbrev naiveLoopHooks : Jvm.JvmHooks NaiveExt NaiveHeap := naiveBaseHooks

/-- Variant of `naiveBaseHooks` that delegates `BuildersKt.withContext` to the lifted
`computeGenerationWithStepImpl` bytecode (with signed `step ≤ 0` executing `0` iterations). -/
def naiveWithContextHooks (fuel : Nat) : Jvm.JvmHooks NaiveExt NaiveHeap :=
  { naiveBaseHooks with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, st.stack with
      | "kotlinx/coroutines/BuildersKt", "withContext",
          .ext (.continuation _) :: .heapRef fnAddr :: .ext (.coroutineCtx _) :: rest =>
        match naiveGetField? st.jvmHeap fnAddr "this$0",
              naiveGetField? st.jvmHeap fnAddr "$cellState",
              naiveGetField? st.jvmHeap fnAddr "$step" with
        | some self, some (.ext (.cellState cells)), some (.i32 step) =>
          let effStep : UInt32 := if step.toInt32 ≤ 0 then 0 else step
          match Jvm.runJvm naiveBaseHooks fuel NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              (initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 effStep)]
                st.heap st.jvmHeap) with
          | some res => .inl (some { st with pc := st.pc + 1, stack := res :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | _, _, _ => naiveBaseHooks.stepInvokeStatic st cls method desc }

/-- Variant of `naiveBaseHooks` that delegates `access$computeGenerationWithStepImpl` to the lifted loop. -/
def naiveAccessHooks (fuel : Nat) : Jvm.JvmHooks NaiveExt NaiveHeap :=
  { naiveBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm", "computeGenerationWithStepImpl",
          step :: cs :: self :: rest =>
        match Jvm.runJvm naiveBaseHooks fuel NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            (initNaiveState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
        | some res =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest })
        | none => .inr none
      | _, _, _ => naiveBaseHooks.stepInvokeSpecial st cls method desc }

theorem naiveAlgo_init_equiv (d : Nat) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc (.instance naiveCls [])
    ∃ endSt,
      Jvm.runJvmRes naiveBaseHooks 15 NaiveGameOfLifeAlgorithm_init_prog
        (initNaiveState [(0, .heapRef selfAddr), (1, .ext (.dispatchers d))] hp jh) =
        some (.unit, endSt) ∧
      naiveGetField? endSt.jvmHeap selfAddr "dispatchers" = some (.ext (.dispatchers d)) :=
  ⟨_, rfl, rfl⟩

theorem naiveAlgo_clinit_equiv (hp : NaiveHeap) :
    ∃ endSt,
      Jvm.runJvmRes naiveBaseHooks 10 NaiveGameOfLifeAlgorithm_clinit_prog
        (initNaiveState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? naiveCls "$stable" = some (.i32 8) :=
  ⟨_, rfl, rfl⟩

theorem naiveAlgo_computeGenerationWithStep_dispatch_equiv
    (d : Nat) (cells : List UInt64) (step : UInt32) (cont : Nat) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc
      (.instance naiveCls [("dispatchers", .ext (.dispatchers d))])
    Jvm.runJvm naiveBaseHooks 20 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
      (initNaiveState
        [(0, .heapRef selfAddr), (1, .ext (.cellState cells)), (2, .i32 step), (3, .ext (.continuation cont))]
        hp jh) =
    some (.ext (.cellState (hp.withContextFn d cells step))) := rfl

theorem naiveAlgo_computeGenerationsWithStep_equiv
    (cells : List UInt64) (step : UInt32) (hp : NaiveHeap) (jh : Jvm.JvmHeap NaiveExt) :
    Jvm.runJvm naiveBaseHooks 10 NaiveGameOfLifeAlgorithm_computeGenerationsWithStep_prog
      (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState cells)), (2, .i32 step)] hp jh) =
    some (.ext (.flow step.toNat)) := rfl

private theorem naiveStepImpl_loop_equiv :
    ∀ (n extra : Nat) (self : NaiveVal) (cells : List UInt64) (locs : Nat → NaiveVal)
      (hp : NaiveHeap) (jh : Jvm.JvmHeap NaiveExt),
      n < 4294967296 →
      locs 1 = .ext (.cellState cells) →
      locs 2 = .i32 (UInt32.ofNat n) →
      locs 3 = self →
      Jvm.runJvm naiveBaseHooks (20 * n + 10 + extra) NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
        { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
      some (.ext (.cellState (naiveStepN hp.nextGenFn n cells)))
  | 0, extra, _, cells, locs, hp, jh, _, h1, h2, _ => by
    have hf : 20 * 0 + 10 + extra = (extra + 9) + 1 := by omega
    rw [hf, Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h2]
    have hf2 : extra + 9 = (extra + 8) + 1 := by omega
    rw [hf2, Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, naiveBaseHooks, mkSimpleHooks, Jvm.JvmVal.asI32?]
    rw [Jvm.defaultIteVal_eq_if]
    have hz : (UInt32.ofNat 0 == 0) = true := rfl
    rw [hz]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hf3 : extra + 8 = (extra + 7) + 1 := by omega
    rw [hf3, Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h1]
    rfl
  | n + 1, extra, self, cells, locs, hp, jh, hlt, h1, h2, h3 => by
    have hnz : (UInt32.ofNat (n + 1) == 0) = false := by
      have hne : UInt32.ofNat (n + 1) ≠ 0 := by
        intro h
        have hv : (UInt32.ofNat (n + 1)).toNat = 0 := congrArg UInt32.toNat h
        have hmod : (n + 1) % 4294967296 = 0 := by simpa [UInt32.toNat_ofNat'] using hv
        omega
      exact beq_false_of_ne hne
    have hsub : UInt32.ofNat (n + 1) - 1 = UInt32.ofNat n := by
      apply UInt32.eq_of_toBitVec_eq
      simp [UInt32.ofNat, BitVec.ofNat_add]
    have hfuel : 20 * (n + 1) + 10 + extra = (20 * n + 10 + (extra + 1)) + 19 := by omega
    rw [hfuel, Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h2]
    have hite : ∀ (j f : Option NaiveVal),
        naiveBaseHooks.iteNonZero? (.i32 (UInt32.ofNat (n + 1))) j f = j := by
      intro j f
      dsimp only [naiveBaseHooks, mkSimpleHooks, Jvm.JvmVal.asI32?]
      rw [Jvm.defaultIteVal_eq_if, hnz]
      rfl
    rw [Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [hite]
    rw [Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h3]
    rw [Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
    rw [Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
    rw [h3]
    rw [Jvm.runJvm]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
    rw [h1]
    have htail :
        Jvm.runJvm naiveBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 10, stack := [.ext (.cellState cells), self],
            locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp } =
        Jvm.runJvm naiveBaseHooks (20 * n + 10 + (extra + 1))
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 2, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 4 self)
              5 (.ext (.cellState (hp.nextGenFn cells)))) 6 (.i32 (UInt32.ofNat (n + 1) - 1)))
              3 self) 1 (.ext (.cellState (hp.nextGenFn cells)))) 2 (.i32 (UInt32.ofNat (n + 1) - 1)),
            jvmHeap := jh, heap := hp } := by
      have hmid :
          Jvm.runJvm naiveBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [.ext (.cellState cells), self],
              locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp } =
          Jvm.runJvm naiveBaseHooks ((20 * n + 10 + (extra + 1)) + 11)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 12, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (hp.nextGenFn cells))),
              jvmHeap := jh, heap := hp } := rfl
      rw [hmid, Jvm.runJvm]
      dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.setLocal]
      rw [h2]
      rfl
    exact htail.trans (by
      rw [hsub]
      exact naiveStepImpl_loop_equiv n (extra + 1) self (hp.nextGenFn cells) _ hp jh (by omega) rfl rfl rfl)

theorem naiveAlgo_computeGenerationWithStepImpl_equiv
    (n : Nat) (hlt : n < 4294967296) (self : NaiveVal) (cells : List UInt64)
    (hp : NaiveHeap) (jh : Jvm.JvmHeap NaiveExt) :
    Jvm.runJvm naiveBaseHooks (20 * n + 15) NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
      (initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh) =
    some (.ext (.cellState (naiveStepN hp.nextGenFn n cells))) := by
  have hinit :
      Jvm.runJvm naiveBaseHooks (20 * n + 15) NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
        (initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh) =
      Jvm.runJvm naiveBaseHooks (20 * n + 10 + 3) NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
        { pc := 2, stack := [],
          locals := Jvm.setLocal
            (initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh).locals
            3 self,
          jvmHeap := jh, heap := hp } := rfl
  rw [hinit]
  exact naiveStepImpl_loop_equiv n 3 self cells _ hp jh hlt rfl rfl rfl

theorem naiveAlgo_access_computeGenerationWithStepImpl_equiv
    (n : Nat) (hlt : n < 4294967296) (self : NaiveVal) (cells : List UInt64)
    (hp : NaiveHeap) (jh : Jvm.JvmHeap NaiveExt) :
    Jvm.runJvm (naiveAccessHooks (20 * n + 15)) 10
      NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
      (initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh) =
    some (.ext (.cellState (naiveStepN hp.nextGenFn n cells))) := by
  have hstep :
      Jvm.runJvm (naiveAccessHooks (20 * n + 15)) 10
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh) =
      Jvm.runJvm (naiveAccessHooks (20 * n + 15)) 7
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh with
          pc := 3, stack := [.i32 (UInt32.ofNat n), .ext (.cellState cells), self] } := rfl
  rw [hstep, Jvm.runJvm]
  dsimp only [NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hstep3 :
      Jvm.stepInstr (naiveAccessHooks (20 * n + 15))
        (.invokespecial "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
          "computeGenerationWithStepImpl"
          "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;")
        { initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh with
          pc := 3, stack := [.i32 (UInt32.ofNat n), .ext (.cellState cells), self] } =
      match Jvm.runJvm naiveBaseHooks (20 * n + 15)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          (initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh) with
      | some res =>
        .inl (some { initNaiveState [(0, self), (1, .ext (.cellState cells)), (2, .i32 (UInt32.ofNat n))] hp jh with
          pc := 4, stack := [res] })
      | none => .inr none := rfl
  rw [hstep3, naiveAlgo_computeGenerationWithStepImpl_equiv n hlt self cells hp jh]
  rfl

theorem naiveAlgo_computeGenerationWithStep_equiv
    (d : Nat) (cells : List UInt64) (step : UInt32) (cont : Nat) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc
      (.instance naiveCls [("dispatchers", .ext (.dispatchers d))])
    Jvm.runJvm (naiveWithContextHooks (20 * naiveSignedStepCount step + 15)) 20
      NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
      (initNaiveState
        [(0, .heapRef selfAddr), (1, .ext (.cellState cells)), (2, .i32 step), (3, .ext (.continuation cont))]
        hp jh) =
    some (.ext (.cellState (naiveStepN hp.nextGenFn (if step.toInt32 ≤ 0 then 0 else step.toNat) cells))) := by
  dsimp only
  let jh0 : Jvm.JvmHeap NaiveExt := { objects := #[.instance naiveCls [("dispatchers", .ext (.dispatchers d))]] }
  let jh1 : Jvm.JvmHeap NaiveExt :=
    { objects := #[.instance naiveCls [("dispatchers", .ext (.dispatchers d))],
                   .instance "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2"
                     [("this$0", .heapRef 0), ("$cellState", .ext (.cellState cells)), ("$step", .i32 step)]] }
  let st0 := initNaiveState
    [(0, .heapRef 0), (1, .ext (.cellState cells)), (2, .i32 step), (3, .ext (.continuation cont))] hp jh0
  have hpre :
      Jvm.runJvm (naiveWithContextHooks (20 * naiveSignedStepCount step + 15)) 20
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog st0 =
      Jvm.runJvm (naiveWithContextHooks (20 * naiveSignedStepCount step + 15)) 8
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
        { st0 with
          pc := 12
          stack := [.ext (.continuation cont), .heapRef 1, .ext (.coroutineCtx d)]
          jvmHeap := jh1 } := rfl
  change Jvm.runJvm (naiveWithContextHooks (20 * naiveSignedStepCount step + 15)) 20
      NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog st0 = _
  rw [hpre, Jvm.runJvm]
  dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog,
    List.getElem?_cons_zero, List.getElem?_cons_succ]
  have hstep12 :
      Jvm.stepInstr (naiveWithContextHooks (20 * naiveSignedStepCount step + 15))
        (.invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
          "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { st0 with
          pc := 12
          stack := [.ext (.continuation cont), .heapRef 1, .ext (.coroutineCtx d)]
          jvmHeap := jh1 } =
      match Jvm.runJvm naiveBaseHooks (20 * naiveSignedStepCount step + 15)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState cells)),
            (2, .i32 (if step.toInt32 ≤ 0 then 0 else step))] hp jh1) with
      | some res => .inl (some { st0 with pc := 13, stack := [res], jvmHeap := jh1 })
      | none => .inr none := rfl
  rw [hstep12]
  by_cases hneg : step.toInt32 ≤ 0
  · have hcnt : naiveSignedStepCount step = 0 := by unfold naiveSignedStepCount; simp [hneg]
    simp only [hneg, ↓reduceIte, hcnt]
    have heval := naiveAlgo_computeGenerationWithStepImpl_equiv 0 (by omega) (.heapRef 0) cells hp jh1
    have h0eq : (UInt32.ofNat 0 : UInt32) = 0 := rfl
    rw [h0eq] at heval
    rw [heval]; rfl
  · have hcnt : naiveSignedStepCount step = step.toNat := by unfold naiveSignedStepCount; simp [hneg]
    simp only [hneg, ↓reduceIte, hcnt]
    have hlt : step.toNat < 4294967296 := step.toBitVec.isLt
    have hof : UInt32.ofNat step.toNat = step := UInt32.ofNat_toNat
    have heval := naiveAlgo_computeGenerationWithStepImpl_equiv step.toNat hlt (.heapRef 0) cells hp jh1
    rw [hof] at heval
    rw [heval]; rfl

theorem naiveAlgo_computeGenerationWithStep_negative_equiv
    (d : Nat) (cells : List UInt64) (step : UInt32) (hneg : step.toInt32 ≤ 0) (cont : Nat) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc
      (.instance naiveCls [("dispatchers", .ext (.dispatchers d))])
    Jvm.runJvm (naiveWithContextHooks 15) 20
      NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
      (initNaiveState
        [(0, .heapRef selfAddr), (1, .ext (.cellState cells)), (2, .i32 step), (3, .ext (.continuation cont))]
        hp jh) =
    some (.ext (.cellState cells)) := by
  have h := naiveAlgo_computeGenerationWithStep_equiv d cells step cont hp
  have hcnt : naiveSignedStepCount step = 0 := by unfold naiveSignedStepCount; simp [hneg]
  simp only [hneg, ↓reduceIte, hcnt, naiveStepN] at h
  exact h

private theorem naive_iteZero (v : NaiveVal) (t e : Option NaiveVal) :
    naiveBaseHooks.iteZero? v t e =
      match naiveBaseHooks.isZero? v with | some true => t | some false => e | none => none := by
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (iv == 0) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  cases v.asI32? with
  | none => rfl
  | some iv => dsimp only [Option.map]; rw [Jvm.defaultIteVal_eq_if]; cases (iv == 0) <;> rfl

private theorem naive_run_nonbranch {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : NaiveState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr) (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr naiveBaseHooks instr st = Sum.inl (some st')) :
    Jvm.runJvm naiveBaseHooks (fuel + 1) prog st = Jvm.runJvm naiveBaseHooks fuel prog st' := by
  rw [Jvm.runJvm_nonbranch naiveBaseHooks fuel prog st instr hget hnbr, hstep]

private theorem naive_step_aload {pc slot : Nat} {stk : List NaiveVal} {locs : Nat → NaiveVal}
    {jh : Jvm.JvmHeap NaiveExt} {hp : NaiveHeap} {v : NaiveVal} (hv : locs slot = v) :
    Jvm.stepInstr naiveBaseHooks (.aload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

private theorem naive_run_ifeq_zero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : NaiveState}
    {v : NaiveVal} {rest : List NaiveVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hz : naiveBaseHooks.isZero? v = some true) :
    Jvm.runJvm naiveBaseHooks (fuel + 1) prog st =
      Jvm.runJvm naiveBaseHooks fuel prog { st with pc := target, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [naive_iteZero, hz]

private theorem naive_run_ifeq_nonzero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : NaiveState}
    {v : NaiveVal} {rest : List NaiveVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hnz : naiveBaseHooks.isZero? v = some false) :
    Jvm.runJvm naiveBaseHooks (fuel + 1) prog st =
      Jvm.runJvm naiveBaseHooks fuel prog { st with pc := st.pc + 1, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [naive_iteZero, hnz]

private theorem naive_step_hasNext {pc id : Nat} {xs : List UInt64} {locs : Nat → NaiveVal}
    {jh : Jvm.JvmHeap NaiveExt} {hp : NaiveHeap} (hiter : getIterElems hp id = xs) :
    Jvm.stepInstr naiveBaseHooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
      ⟨pc, [.ext (.iter id)], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.i32 (if xs.isEmpty then 0 else 1)], locs, jh, hp⟩) := by
  change naiveBaseHooks.stepInvokeInterface ⟨pc, [.ext (.iter id)], locs, jh, hp⟩
    "java/util/Iterator" "hasNext" "()Z" = _
  unfold naiveBaseHooks
  apply mkSimpleHooks_stepInvokeInterface_some (args := [.ext (NaiveExt.iter id)]) (rest := [])
    (ret := .i32 (if xs.isEmpty then 0 else 1))
  · rfl
  · change naiveIterHasNextStep jh hp id = _
    unfold naiveIterHasNextStep; rw [hiter]

private theorem naive_step_next {pc id : Nat} {x : UInt64} {rest : List UInt64} {locs : Nat → NaiveVal}
    {jh : Jvm.JvmHeap NaiveExt} {hp : NaiveHeap} (hiter : getIterElems hp id = x :: rest) :
    Jvm.stepInstr naiveBaseHooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
      ⟨pc, [.ext (.iter id)], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.ext (.boxedOffset x)], locs, jh, setIterElems hp id rest⟩) := by
  change naiveBaseHooks.stepInvokeInterface ⟨pc, [.ext (.iter id)], locs, jh, hp⟩
    "java/util/Iterator" "next" "()Ljava/lang/Object;" = _
  unfold naiveBaseHooks
  apply mkSimpleHooks_stepInvokeInterface_some (args := [.ext (NaiveExt.iter id)]) (rest := [])
    (ret := .ext (NaiveExt.boxedOffset x))
  · rfl
  · change naiveIterNextStep jh hp id = _
    unfold naiveIterNextStep; rw [hiter]

private def naiveLoop1Heap : Jvm.JvmHeap NaiveExt :=
  { objects := #[.instance "NaiveArrayList" [("listId", .i32 0)]] }

private def naiveLoop2Heap : Jvm.JvmHeap NaiveExt :=
  { objects := #[.instance "NaiveArrayList" [("listId", .i32 0)],
                 .instance "NaiveArrayList" [("listId", .i32 1)]] }

private theorem naive_step_addAll {pc : Nat} {xs cur : List UInt64} {locs : Nat → NaiveVal}
    {hp : NaiveHeap} (hcur : getListElems hp 0 = cur) :
    Jvm.stepInstr naiveBaseHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "addAll" "(Ljava/util/Collection;Ljava/lang/Iterable;)Z")
      ⟨pc, [.ext (.offsetSet xs), .heapRef 0], locs, naiveLoop1Heap, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.i32 (if xs.isEmpty then 0 else 1)], locs, naiveLoop1Heap, setListElems hp 0 (cur ++ xs)⟩) := by
  change naiveBaseHooks.stepInvokeStatic ⟨pc, [.ext (.offsetSet xs), .heapRef 0], locs, naiveLoop1Heap, hp⟩
    "kotlin/collections/CollectionsKt" "addAll" "(Ljava/util/Collection;Ljava/lang/Iterable;)Z" = _
  unfold naiveBaseHooks
  apply mkSimpleHooks_stepInvokeStatic_some
    (args := [.heapRef 0, .ext (NaiveExt.offsetSet xs)]) (rest := [])
    (ret := .i32 (if xs.isEmpty then 0 else 1))
  · rfl
  · change some (some (Jvm.JvmVal.i32 (if xs.isEmpty then 0 else 1)), naiveLoop1Heap,
      setListElems hp 0 (getListElems hp 0 ++ xs)) = _
    rw [hcur]

private theorem naive_step_listAdd {pc : Nat} {x : UInt64} {cur : List UInt64} {locs : Nat → NaiveVal}
    {hp : NaiveHeap} (hcur : getListElems hp 1 = cur) :
    Jvm.stepInstr naiveBaseHooks
      (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z")
      ⟨pc, [.ext (.boxedOffset x), .heapRef 1], locs, naiveLoop2Heap, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.i32 1], locs, naiveLoop2Heap, setListElems hp 1 (cur ++ [x])⟩) := by
  change naiveBaseHooks.stepInvokeInterface ⟨pc, [.ext (.boxedOffset x), .heapRef 1], locs, naiveLoop2Heap, hp⟩
    "java/util/Collection" "add" "(Ljava/lang/Object;)Z" = _
  unfold naiveBaseHooks
  apply mkSimpleHooks_stepInvokeInterface_some
    (args := [.heapRef 1, .ext (NaiveExt.boxedOffset x)]) (rest := []) (ret := .i32 1)
  · rfl
  · change some (some (Jvm.JvmVal.i32 1), naiveLoop2Heap, setListElems hp 1 (getListElems hp 1 ++ [x])) = _
    rw [hcur]

private theorem naive_step_toSet0 {pc : Nat} {cur : List UInt64} {locs : Nat → NaiveVal}
    {hp : NaiveHeap} (hcur : getListElems hp 0 = cur) :
    Jvm.stepInstr naiveBaseHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
      ⟨pc, [.heapRef 0], locs, naiveLoop1Heap, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.ext (.offsetSet (dedupU64 cur))], locs, naiveLoop1Heap, hp⟩) := by
  change naiveBaseHooks.stepInvokeStatic ⟨pc, [.heapRef 0], locs, naiveLoop1Heap, hp⟩
    "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;" = _
  unfold naiveBaseHooks
  apply mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef 0]) (rest := [])
    (ret := .ext (NaiveExt.offsetSet (dedupU64 cur)))
  · rfl
  · change some (some (Jvm.JvmVal.ext (NaiveExt.offsetSet (dedupU64 (getListElems hp 0)))), naiveLoop1Heap, hp) = _
    rw [hcur]

private theorem naive_step_toSet1 {pc : Nat} {cur : List UInt64} {locs : Nat → NaiveVal}
    {hp : NaiveHeap} (hcur : getListElems hp 1 = cur) :
    Jvm.stepInstr naiveBaseHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
      ⟨pc, [.heapRef 1], locs, naiveLoop2Heap, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.ext (.offsetSet (dedupU64 cur))], locs, naiveLoop2Heap, hp⟩) := by
  change naiveBaseHooks.stepInvokeStatic ⟨pc, [.heapRef 1], locs, naiveLoop2Heap, hp⟩
    "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;" = _
  unfold naiveBaseHooks
  apply mkSimpleHooks_stepInvokeStatic_some (args := [.heapRef 1]) (rest := [])
    (ret := .ext (NaiveExt.offsetSet (dedupU64 cur)))
  · rfl
  · change some (some (Jvm.JvmVal.ext (NaiveExt.offsetSet (dedupU64 (getListElems hp 1)))), naiveLoop2Heap, hp) = _
    rw [hcur]

private theorem dedupU64_foldl_eq_of_nodup :
    ∀ (xs acc : List UInt64), xs.Nodup → (∀ x ∈ xs, ¬ acc.contains x) →
      xs.foldl (fun a y => if a.contains y then a else a ++ [y]) acc = acc ++ xs
  | [], acc, _, _ => by simp
  | x :: rest, acc, hnd, hdisj => by
    simp only [List.nodup_cons] at hnd
    have hxNotInAcc : acc.contains x = false := Bool.eq_false_iff.mpr (hdisj x (by simp))
    simp only [List.foldl_cons, hxNotInAcc, Bool.false_eq_true, ↓reduceIte]
    have hdisj' : ∀ y ∈ rest, ¬ (acc ++ [x]).contains y := by
      intro y hy hmem
      simp only [List.contains_iff_mem, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hInAcc | rfl
      · exact hdisj y (by simp [hy]) (List.contains_iff_mem.mpr hInAcc)
      · exact hnd.1 hy
    rw [dedupU64_foldl_eq_of_nodup rest (acc ++ [x]) hnd.2 hdisj']
    simp [List.append_assoc]

private theorem dedupU64_eq_self_of_nodup {xs : List UInt64} (hnd : xs.Nodup) :
    dedupU64 xs = xs := by
  unfold dedupU64
  rw [dedupU64_foldl_eq_of_nodup xs [] hnd (by simp)]
  rfl

private theorem naiveNextGen_loop1 :
    ∀ (rem acc : List UInt64) (moore : UInt64 → List UInt64)
      (locs : Nat → NaiveVal) (hp : NaiveHeap),
      locs 5 = .heapRef 0 →
      locs 7 = .ext (.iter 0) →
      getIterElems hp 0 = rem →
      getListElems hp 0 = acc →
      hp.mooreFn = moore →
      ∃ hpEnd locsEnd,
        (∀ f, Jvm.runJvm naiveBaseHooks (21 * rem.length + 3 + f)
            NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨19, [], locs, naiveLoop1Heap, hp⟩ =
          Jvm.runJvm naiveBaseHooks f
            NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨40, [], locsEnd, naiveLoop1Heap, hpEnd⟩) ∧
        locsEnd 1 = locs 1 ∧
        locsEnd 5 = .heapRef 0 ∧
        getListElems hpEnd 0 = acc ++ rem.flatMap moore ∧
        hpEnd.mooreFn = moore ∧
        hpEnd.nextIterId = hp.nextIterId ∧
        hpEnd.nextListId = hp.nextListId
  | [], acc, moore, locs, hp, h5, h7, hiter, hlist, hmoore => by
    refine ⟨hp, locs, fun f => ?_, rfl, h5, by simp [hlist], hmoore, rfl, rfl⟩
    dsimp only [List.length]
    rw [show 21 * 0 + 3 + f = f + 3 by omega]
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload h7)]
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_hasNext hiter)]
    rw [naive_run_ifeq_zero (by rfl) rfl rfl]
  | c :: rest, acc, moore, locs, hp, h5, h7, hiter, hlist, hmoore => by
    let hp1 := setIterElems hp 0 rest
    let hp2 := setListElems hp1 0 (acc ++ moore c)
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      8 (.ext (.boxedOffset c))) 9 (.i64 c)) 11 (.i32 0)) 12 (.ext (.offsetSet (moore c)))
    have hstep1 : ∀ f,
        Jvm.runJvm naiveBaseHooks (f + 21) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨19, [], locs, naiveLoop1Heap, hp⟩ =
        Jvm.runJvm naiveBaseHooks f NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨19, [], locs', naiveLoop1Heap, hp2⟩ := by
      intro f
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload h7)]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_hasNext hiter)]
      dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
      rw [naive_run_ifeq_nonzero (by rfl) rfl rfl]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload h7)]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_next hiter)]
      have h24_35 :
          Jvm.runJvm naiveBaseHooks (f + 16) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨24, [.ext (.boxedOffset c)], locs, naiveLoop1Heap, hp1⟩ =
          Jvm.runJvm naiveBaseHooks (f + 5) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨35, [], locs', naiveLoop1Heap, hp1⟩ := by
        have hmoore1 : hp1.mooreFn = moore := hmoore
        change Jvm.runJvm naiveBaseHooks (f + 16) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨24, [.ext (.boxedOffset c)], locs, naiveLoop1Heap, hp1⟩ =
          Jvm.runJvm naiveBaseHooks (f + 5) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨35, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
              8 (.ext (.boxedOffset c))) 9 (.i64 c)) 11 (.i32 0)) 12 (.ext (.offsetSet (moore c))),
              naiveLoop1Heap, hp1⟩
        rw [← hmoore1]; rfl
      rw [h24_35]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload (v := .heapRef 0) (by simp [locs', Jvm.setLocal, h5]))]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload (v := .ext (.offsetSet (moore c))) (by simp [locs', Jvm.setLocal]))]
      have hlist1 : getListElems hp1 0 = acc := hlist
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_addAll hlist1)]
      rfl
    have hiter2 : getIterElems hp2 0 = rest := by
      simp [hp2, hp1, getIterElems, setIterElems, setListElems]
    have hlist2 : getListElems hp2 0 = acc ++ moore c := by
      simp [hp2, getListElems, setListElems]
    obtain ⟨hpEnd, locsEnd, hrun, hl1, hl5, hlistEnd, hmEnd, hni, hnl⟩ :=
      naiveNextGen_loop1 rest (acc ++ moore c) moore locs' hp2
        (by simp [locs', Jvm.setLocal, h5]) (by simp [locs', Jvm.setLocal, h7])
        hiter2 hlist2 hmoore
    refine ⟨hpEnd, locsEnd, fun f => ?_, ?_, hl5, ?_, hmEnd, hni, hnl⟩
    · rw [show 21 * (c :: rest).length + 3 + f = (21 * rest.length + 3 + f) + 21 by simp; omega]
      rw [hstep1, hrun]
    · rw [hl1]; simp [locs', Jvm.setLocal]
    · rw [hlistEnd]; simp [List.flatMap_cons, List.append_assoc]

private theorem u32_ofNat_beq_const (n k : Nat) (hn : n < 4294967296) (hk : k < 4294967296) :
    (UInt32.ofNat n == UInt32.ofNat k) = (n == k) := by
  by_cases h : n = k
  · subst h; simp
  · have hne : UInt32.ofNat n ≠ UInt32.ofNat k := by
      intro heq
      have ht := congrArg UInt32.toNat heq
      rw [UInt32.toNat_ofNat_of_lt' hn, UInt32.toNat_ofNat_of_lt' hk] at ht
      exact h ht
    rw [beq_false_of_ne hne, beq_false_of_ne h]

private theorem naiveNextGen_loop2 :
    ∀ (rem acc : List UInt64) (extra : Nat) (cells : List UInt64) (moore : UInt64 → List UInt64)
      (locs : Nat → NaiveVal) (hp : NaiveHeap),
      cells.Nodup →
      cells.length < 4294967296 →
      locs 1 = .ext (.cellState cells) →
      locs 5 = .heapRef 1 →
      locs 7 = .ext (.iter 1) →
      getIterElems hp 1 = rem →
      getListElems hp 1 = acc →
      hp.mooreFn = moore →
      Jvm.runJvm naiveBaseHooks (44 * rem.length + 15 + extra)
          NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨67, [], locs, naiveLoop2Heap, hp⟩ =
        some (.ext (.cellState (dedupU64 (acc ++ rem.filter fun cell =>
          let count := (cells.filter (fun c => (moore cell).contains c)).length
          naiveNextCellAlive (cells.contains cell) count))))
  | [], acc, extra, _, _, locs, hp, _, _, _, h5, h7, hiter, hlist, _ => by
    dsimp only [List.length, List.filter_nil, List.append_nil]
    rw [show 44 * 0 + 15 + extra = (extra + 12) + 3 by omega]
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload h7)]
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_hasNext hiter)]
    rw [naive_run_ifeq_zero (by rfl) rfl rfl]
    rw [show extra + 12 = (extra + 8) + 4 by omega]
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload h5)]
    have h111_114 :
        Jvm.runJvm naiveBaseHooks (extra + 8 + 3) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨111, [.heapRef 1], locs, naiveLoop2Heap, hp⟩ =
        Jvm.runJvm naiveBaseHooks (extra + 8) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨114, [.heapRef 1], locs, naiveLoop2Heap, hp⟩ := rfl
    rw [h111_114]
    rw [show extra + 8 = (extra + 7) + 1 by omega]
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_toSet1 hlist)]
    rw [List.append_nil]; rfl
  | cell :: rest, acc, extra, cells, moore, locs, hp, hnd, hlen, h1, h5, h7, hiter, hlist, hmoore => by
    let hp1 := setIterElems hp 1 rest
    let inter := cells.filter (fun c => (moore cell).contains c)
    have hndInter : inter.Nodup := hnd.filter _
    have hdedupInter : dedupU64 inter = inter := dedupU64_eq_self_of_nodup hndInter
    have hlenInter : inter.length < 4294967296 :=
      Nat.lt_of_le_of_lt (List.length_filter_le _ _) hlen
    let cnt := UInt32.ofNat inter.length
    let locs89 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      8 (.ext (.boxedOffset cell))) 9 (.i64 cell)) 11 (.i32 0)) 12 (.i32 cnt)
    have h67_89 : ∀ f,
        Jvm.runJvm naiveBaseHooks (f + 22) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨67, [], locs, naiveLoop2Heap, hp⟩ =
        Jvm.runJvm naiveBaseHooks f NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨89, [], locs89, naiveLoop2Heap, hp1⟩ := by
      intro f
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload h7)]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_hasNext hiter)]
      dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
      rw [naive_run_ifeq_nonzero (by rfl) rfl rfl]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload h7)]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_next hiter)]
      have h72_79 :
          Jvm.runJvm naiveBaseHooks (f + 17) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨72, [.ext (.boxedOffset cell)], locs, naiveLoop2Heap, hp1⟩ =
          Jvm.runJvm naiveBaseHooks (f + 10) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨79, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
              8 (.ext (.boxedOffset cell))) 9 (.i64 cell)) 11 (.i32 0), naiveLoop2Heap, hp1⟩ := rfl
      rw [h72_79]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload (v := .ext (.cellState cells)) (by simp [Jvm.setLocal, h1]))]
      have hmoore1 : hp1.mooreFn = moore := hmoore
      have h80_89 :
          Jvm.runJvm naiveBaseHooks (f + 9) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨80, [.ext (.cellState cells)],
              Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
                8 (.ext (.boxedOffset cell))) 9 (.i64 cell)) 11 (.i32 0),
              naiveLoop2Heap, hp1⟩ =
          Jvm.runJvm naiveBaseHooks f NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨89, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
              8 (.ext (.boxedOffset cell))) 9 (.i64 cell)) 11 (.i32 0))
              12 (.i32 (UInt32.ofNat (dedupU64 (cells.filter (fun c => (hp1.mooreFn cell).contains c))).length)),
              naiveLoop2Heap, hp1⟩ := rfl
      rw [h80_89, hmoore1]
      change Jvm.runJvm naiveBaseHooks f NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨89, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
            8 (.ext (.boxedOffset cell))) 9 (.i64 cell)) 11 (.i32 0))
            12 (.i32 (UInt32.ofNat (dedupU64 inter).length)), naiveLoop2Heap, hp1⟩ = _
      rw [hdedupInter]
    have hcnt3 : (cnt == 3) = (inter.length == 3) := u32_ofNat_beq_const inter.length 3 hlenInter (by omega)
    have hcnt2 : (cnt == 2) = (inter.length == 2) := u32_ofNat_beq_const inter.length 2 hlenInter (by omega)
    have h89_104 : ∀ f,
        Jvm.runJvm naiveBaseHooks (f + 16) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨89, [], locs89, naiveLoop2Heap, hp1⟩ =
        Jvm.runJvm naiveBaseHooks
          (if inter.length == 3 then f + 11
           else if inter.length == 2 then
             if cells.contains cell then f + 2 else f + 3
           else f + 9)
          NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨104, [.i32 (if naiveNextCellAlive (cells.contains cell) inter.length then 1 else 0)],
            locs89, naiveLoop2Heap, hp1⟩ := by
      intro f
      have h89_91 :
          Jvm.runJvm naiveBaseHooks (f + 16) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨89, [], locs89, naiveLoop2Heap, hp1⟩ =
          Jvm.runJvm naiveBaseHooks (f + 14) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨91, [.i32 3, .i32 cnt], locs89, naiveLoop2Heap, hp1⟩ := rfl
      rw [h89_91, Jvm.runJvm]
      dsimp only [NaiveGameOfLifeAlgorithm_computeNextGeneration_prog, Jvm.stepInstr,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
      rw [hcnt3]
      cases h3 : (inter.length == 3)
      · simp only [Bool.false_eq_true, ↓reduceIte, naiveNextCellAlive, h3, Bool.false_or]
        change Jvm.runJvm naiveBaseHooks (f + 13) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨92, [], locs89, naiveLoop2Heap, hp1⟩ = _
        have h92_94 :
            Jvm.runJvm naiveBaseHooks (f + 13) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
              ⟨92, [], locs89, naiveLoop2Heap, hp1⟩ =
            Jvm.runJvm naiveBaseHooks (f + 11) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
              ⟨94, [.i32 2, .i32 cnt], locs89, naiveLoop2Heap, hp1⟩ := rfl
        rw [h92_94, Jvm.runJvm]
        dsimp only [NaiveGameOfLifeAlgorithm_computeNextGeneration_prog, Jvm.stepInstr,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Jvm.JvmVal.asI32?]
        rw [hcnt2]
        cases h2 : (inter.length == 2)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.false_and]; rfl
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.true_and]
          change Jvm.runJvm naiveBaseHooks (f + 10) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
              ⟨95, [], locs89, naiveLoop2Heap, hp1⟩ = _
          rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload (v := .ext (.cellState cells)) (by simp [locs89, Jvm.setLocal, h1]))]
          have h96_100 :
              Jvm.runJvm naiveBaseHooks (f + 9) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
                ⟨96, [.ext (.cellState cells)], locs89, naiveLoop2Heap, hp1⟩ =
              Jvm.runJvm naiveBaseHooks (f + 5) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
                ⟨100, [.i32 (if cells.contains cell then 1 else 0)], locs89, naiveLoop2Heap, hp1⟩ := rfl
          rw [h96_100]
          cases hc : cells.contains cell
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [naive_run_ifeq_zero (by rfl) rfl rfl]; rfl
          · simp only [↓reduceIte]
            rw [naive_run_ifeq_nonzero (by rfl) rfl rfl]; rfl
      · simp only [↓reduceIte, naiveNextCellAlive, h3, Bool.true_or]; rfl
    let delta : Nat :=
      if inter.length == 3 then 11
      else if inter.length == 2 then
        if cells.contains cell then 2 else 3
      else 9
    have hiter1 : getIterElems hp1 1 = rest := by simp [hp1, getIterElems, setIterElems]
    have hlist1 : getListElems hp1 1 = acc := hlist
    have hFuel : 44 * (cell :: rest).length + 15 + extra =
        (44 * rest.length + 15 + (extra + 6)) + 38 := by simp [List.length]; omega
    rw [hFuel, show 44 * rest.length + 15 + (extra + 6) + 38 =
          (44 * rest.length + 15 + (extra + 6) + 16) + 22 by omega, h67_89]
    rw [h89_104 (44 * rest.length + 15 + (extra + 6))]
    rw [List.filter_cons]
    cases halive : naiveNextCellAlive (cells.contains cell) inter.length
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hf104 : (if inter.length == 3 then 44 * rest.length + 15 + (extra + 6) + 11
                    else if inter.length == 2 then
                      if cells.contains cell then 44 * rest.length + 15 + (extra + 6) + 2
                      else 44 * rest.length + 15 + (extra + 6) + 3
                    else 44 * rest.length + 15 + (extra + 6) + 9) =
          (44 * rest.length + 15 + (extra + 5 + delta)) + 1 := by
        dsimp only [delta]
        cases (inter.length == 3) <;> cases (inter.length == 2) <;> cases (cells.contains cell) <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      rw [hf104, naive_run_ifeq_zero (by rfl) rfl rfl]
      have hres := naiveNextGen_loop2 rest acc (extra + 5 + delta) cells moore locs89 hp1 hnd hlen
        (by simp [locs89, Jvm.setLocal, h1]) (by simp [locs89, Jvm.setLocal, h5])
        (by simp [locs89, Jvm.setLocal, h7]) hiter1 hlist1 hmoore
      simpa [inter, halive] using hres
    · simp only [↓reduceIte]
      have hf104 : (if inter.length == 3 then 44 * rest.length + 15 + (extra + 6) + 11
                    else if inter.length == 2 then
                      if cells.contains cell then 44 * rest.length + 15 + (extra + 6) + 2
                      else 44 * rest.length + 15 + (extra + 6) + 3
                    else 44 * rest.length + 15 + (extra + 6) + 9) =
          (44 * rest.length + 15 + (extra + delta)) + 6 := by
        dsimp only [delta]
        cases (inter.length == 3) <;> cases (inter.length == 2) <;> cases (cells.contains cell) <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      rw [hf104, naive_run_ifeq_nonzero (by rfl) rfl rfl]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload (v := .heapRef 1) (by simp [locs89, Jvm.setLocal, h5]))]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload (v := .ext (.boxedOffset cell)) (by simp [locs89, Jvm.setLocal]))]
      rw [naive_run_nonbranch (by rfl) rfl (naive_step_listAdd hlist1)]
      have h108_67 :
          Jvm.runJvm naiveBaseHooks (44 * rest.length + 15 + (extra + delta) + 2)
            NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨108, [.i32 1], locs89, naiveLoop2Heap, setListElems hp1 1 (acc ++ [cell])⟩ =
          Jvm.runJvm naiveBaseHooks (44 * rest.length + 15 + (extra + delta))
            NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            ⟨67, [], locs89, naiveLoop2Heap, setListElems hp1 1 (acc ++ [cell])⟩ := rfl
      rw [h108_67]
      have hres := naiveNextGen_loop2 rest (acc ++ [cell]) (extra + delta) cells moore locs89
        (setListElems hp1 1 (acc ++ [cell])) hnd hlen
        (by simp [locs89, Jvm.setLocal, h1]) (by simp [locs89, Jvm.setLocal, h5])
        (by simp [locs89, Jvm.setLocal, h7])
        (by simp [hp1, getIterElems, setIterElems, setListElems])
        (by simp [getListElems, setListElems]) hmoore
      simpa [List.append_assoc, inter, halive] using hres

theorem naiveAlgo_computeNextGeneration_equiv_extra
    (moore : UInt64 → List UInt64) (cells : List UInt64) (extra : Nat)
    (hnd : cells.Nodup) (hlen : cells.length < 4294967296) :
    let cands := dedupU64 (dedupU64 (cells.flatMap moore) ++ cells)
    Jvm.runJvm naiveLoopHooks (21 * cells.length + 44 * cands.length + 70 + extra)
      NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
      (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState cells))] { mooreFn := moore } {}) =
    some (.ext (.cellState (naiveNextGenerationModel moore cells))) := by
  dsimp only
  let cands := dedupU64 (dedupU64 (cells.flatMap moore) ++ cells)
  let initSt := initNaiveState [(0, .heapRef 0), (1, .ext (.cellState cells))] { mooreFn := moore } {}
  let locs19 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    initSt.locals 2 (.ext (.offsetSet cells))) 3 (.i32 0)) 4 (.ext (.offsetSet cells)))
    5 (.heapRef 0)) 6 (.i32 0)) 7 (.ext (.iter 0))
  let hp19 : NaiveHeap := { iters := [(0, cells)], lists := [(0, [])], nextIterId := 1, nextListId := 1, mooreFn := moore }
  have h0_19 : ∀ f,
      Jvm.runJvm naiveBaseHooks (f + 19) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog initSt =
      Jvm.runJvm naiveBaseHooks f NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
        ⟨19, [], locs19, naiveLoop1Heap, hp19⟩ := fun _ => rfl
  obtain ⟨hp40, locs40, hloop1, hl1_40, hl5_40, hlist40, hmoore40, hni40, hnl40⟩ :=
    naiveNextGen_loop1 cells [] moore locs19 hp19 rfl rfl (by simp [hp19, getIterElems]) (by simp [hp19, getListElems]) rfl
  have h40_67 : ∀ f,
      Jvm.runJvm naiveBaseHooks (f + 27) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
        ⟨40, [], locs40, naiveLoop1Heap, hp40⟩ =
      Jvm.runJvm naiveBaseHooks f NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
        ⟨67, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            locs40 2 (.ext (.offsetSet cands))) 3 (.i32 0)) 4 (.ext (.offsetSet cands)))
            5 (.heapRef 1)) 6 (.i32 0)) 7 (.ext (.iter 1)),
          naiveLoop2Heap,
          { hp40 with
            iters := (1, cands) :: hp40.iters
            lists := (1, []) :: hp40.lists
            nextIterId := 2
            nextListId := 2 }⟩ := by
    intro f
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload hl5_40)]
    have h41_44 :
        Jvm.runJvm naiveBaseHooks (f + 26) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨41, [.heapRef 0], locs40, naiveLoop1Heap, hp40⟩ =
        Jvm.runJvm naiveBaseHooks (f + 23) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨44, [.heapRef 0], locs40, naiveLoop1Heap, hp40⟩ := rfl
    rw [h41_44]
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_toSet0 hlist40)]
    dsimp only [List.nil_append]
    have h45_46 :
        Jvm.runJvm naiveBaseHooks (f + 22) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨45, [.ext (.offsetSet (dedupU64 (cells.flatMap moore)))], locs40, naiveLoop1Heap, hp40⟩ =
        Jvm.runJvm naiveBaseHooks (f + 21) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨46, [.ext (.offsetSet (dedupU64 (cells.flatMap moore)))], locs40, naiveLoop1Heap, hp40⟩ := rfl
    rw [h45_46]
    have hl1' : locs40 1 = .ext (.cellState cells) := by rw [hl1_40]; rfl
    rw [naive_run_nonbranch (by rfl) rfl (naive_step_aload hl1')]
    have h47_67 :
        Jvm.runJvm naiveBaseHooks (f + 20) NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨47, [.ext (.cellState cells), .ext (.offsetSet (dedupU64 (cells.flatMap moore)))],
            locs40, naiveLoop1Heap, hp40⟩ =
        Jvm.runJvm naiveBaseHooks f NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
          ⟨67, [],
            Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              locs40 2 (.ext (.offsetSet cands))) 3 (.i32 0)) 4 (.ext (.offsetSet cands)))
              5 (.heapRef 1)) 6 (.i32 0)) 7 (.ext (.iter hp40.nextIterId)),
            { objects := #[.instance "NaiveArrayList" [("listId", .i32 0)],
                           .instance "NaiveArrayList" [("listId", .i32 (UInt32.ofNat hp40.nextListId))]] },
            { hp40 with
              iters := (hp40.nextIterId, cands) :: hp40.iters
              lists := (hp40.nextListId, []) :: hp40.lists
              nextIterId := hp40.nextIterId + 1
              nextListId := hp40.nextListId + 1 }⟩ := rfl
    rw [h47_67, hni40, hnl40]; rfl
  change Jvm.runJvm naiveBaseHooks (21 * cells.length + 44 * cands.length + 70 + extra)
      NaiveGameOfLifeAlgorithm_computeNextGeneration_prog initSt = _
  rw [show 21 * cells.length + 44 * cands.length + 70 + extra =
        (21 * cells.length + 3 + (44 * cands.length + 15 + (6 + extra) + 27)) + 19 by omega, h0_19]
  rw [hloop1, h40_67]
  let locs67 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    locs40 2 (.ext (.offsetSet cands))) 3 (.i32 0)) 4 (.ext (.offsetSet cands)))
    5 (.heapRef 1)) 6 (.i32 0)) 7 (.ext (.iter 1))
  let hp67 : NaiveHeap :=
    { hp40 with iters := (1, cands) :: hp40.iters, lists := (1, []) :: hp40.lists, nextIterId := 2, nextListId := 2 }
  have h2 := naiveNextGen_loop2 cands [] (6 + extra) cells moore locs67 hp67 hnd hlen
    (by simp [locs67, Jvm.setLocal, hl1_40]; rfl) rfl rfl rfl rfl hmoore40
  simpa [naiveNextGenerationModel, cands] using h2

theorem naiveAlgo_computeNextGeneration_equiv
    (moore : UInt64 → List UInt64) (cells : List UInt64)
    (hnd : cells.Nodup) (hlen : cells.length < 4294967296) :
    let cands := dedupU64 (dedupU64 (cells.flatMap moore) ++ cells)
    Jvm.runJvm naiveLoopHooks (21 * cells.length + 44 * cands.length + 70)
      NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
      (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState cells))] { mooreFn := moore } {}) =
    some (.ext (.cellState (naiveNextGenerationModel moore cells))) :=
  naiveAlgo_computeNextGeneration_equiv_extra moore cells 0 hnd hlen

theorem naiveAlgo_computeNextGeneration_empty_equiv (moore : UInt64 → List UInt64) :
    Jvm.runJvm naiveLoopHooks 120 NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
      (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState []))] { mooreFn := moore } {}) =
    some (.ext (.cellState (naiveNextGenerationModel moore []))) := rfl

theorem naiveAlgo_computeNextGeneration_blinker_equiv :
    let moore : UInt64 → List UInt64 := fun c =>
      if c == 1 then [0, 2, 10, 11, 12]
      else if c == 11 then [0, 1, 2, 10, 12, 20, 21, 22]
      else if c == 21 then [10, 11, 12, 20, 22]
      else if c == 10 then [0, 1, 11, 20, 21]
      else if c == 12 then [1, 2, 11, 21, 22]
      else []
    let blinkerV : List UInt64 := [1, 11, 21]
    Jvm.runJvm naiveLoopHooks 4000 NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
      (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState blinkerV))] { mooreFn := moore } {}) =
    some (.ext (.cellState (naiveNextGenerationModel moore blinkerV))) := by
  dsimp only
  let moore : UInt64 → List UInt64 := fun c =>
    if c == 1 then [0, 2, 10, 11, 12]
    else if c == 11 then [0, 1, 2, 10, 12, 20, 21, 22]
    else if c == 21 then [10, 11, 12, 20, 22]
    else if c == 10 then [0, 1, 11, 20, 21]
    else if c == 12 then [1, 2, 11, 21, 22]
    else []
  let blinkerV : List UInt64 := [1, 11, 21]
  have hnd : blinkerV.Nodup := by decide
  have hlen : blinkerV.length < 4294967296 := by decide
  have hlenC : (dedupU64 (dedupU64 (blinkerV.flatMap moore) ++ blinkerV)).length = 9 := rfl
  have h := naiveAlgo_computeNextGeneration_equiv_extra moore blinkerV 3471 hnd hlen
  dsimp only at h
  rw [hlenC] at h
  exact h

theorem gameOfLifeState_factory_equiv (cells : List UInt64) (hp : NaiveHeap) :
    ∃ addr endSt,
      Jvm.runJvmRes naiveBaseHooks 15 GameOfLifeStateKt_GameOfLifeState_prog
        (initNaiveState [(0, .ext (.cellState cells))] hp {}) =
        some (.heapRef addr, endSt) ∧
      naiveGetField? endSt.jvmHeap addr "cellState" = some (.ext (.cellState cells)) :=
  ⟨0, _, rfl, rfl⟩

theorem mutableGameOfLifeState_factory_equiv (cells : List UInt64) (hp : NaiveHeap) :
    ∃ addr endSt,
      Jvm.runJvmRes naiveBaseHooks 15 GameOfLifeStateKt_MutableGameOfLifeState_prog
        (initNaiveState [(0, .ext (.cellState cells))] hp {}) =
        some (.heapRef addr, endSt) ∧
      endSt.heap.mutStateVal = cells :=
  ⟨0, _, rfl, rfl⟩

theorem gameOfLifeState_setCellState_equiv
    (id : Nat) (coord : UInt64) (isAlive : Bool) (hp : NaiveHeap) (jh : Jvm.JvmHeap NaiveExt) :
    ∃ endSt,
      Jvm.runJvmRes naiveBaseHooks 20 GameOfLifeStateKt_setCellState_prog
        (initNaiveState
          [(0, .ext (.mutGameOfLifeState id)), (1, .i64 coord), (3, .i32 (if isAlive then 1 else 0))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.mutStateVal = setCellStateModel hp.withCellFn hp.mutStateVal coord isAlive := by
  cases isAlive <;> exact ⟨_, rfl, rfl⟩

theorem immutableGameOfLifeState_init_equiv (cells : List UInt64) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc (.instance immStateCls [])
    ∃ endSt,
      Jvm.runJvmRes naiveBaseHooks 15 ImmutableGameOfLifeState_init_prog
        (initNaiveState [(0, .heapRef selfAddr), (1, .ext (.cellState cells))] hp jh) =
        some (.unit, endSt) ∧
      naiveGetField? endSt.jvmHeap selfAddr "cellState" = some (.ext (.cellState cells)) :=
  ⟨_, rfl, rfl⟩

theorem immutableGameOfLifeState_getCellState_equiv (cells : List UInt64) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc
      (.instance immStateCls [("cellState", .ext (.cellState cells))])
    Jvm.runJvm naiveBaseHooks 10 ImmutableGameOfLifeState_getCellState_prog
      (initNaiveState [(0, .heapRef selfAddr)] hp jh) =
    some (.ext (.cellState cells)) := rfl

theorem mutableGameOfLifeStateImpl_init_equiv (cells : List UInt64) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc (.instance mutStateImplCls [])
    ∃ endSt,
      Jvm.runJvmRes naiveBaseHooks 20 MutableGameOfLifeStateImpl_init_prog
        (initNaiveState [(0, .heapRef selfAddr), (1, .ext (.cellState cells))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.mutStateVal = cells :=
  ⟨_, rfl, rfl⟩

theorem mutableGameOfLifeStateImpl_getCellState_equiv (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc
      (.instance mutStateImplCls [("cellState$delegate", .ext (.mutableState hp.mutStateVal))])
    Jvm.runJvm naiveBaseHooks 20 MutableGameOfLifeStateImpl_getCellState_prog
      (initNaiveState [(0, .heapRef selfAddr)] hp jh) =
    some (.ext (.cellState hp.mutStateVal)) := rfl

theorem mutableGameOfLifeStateImpl_setCellState_equiv (newCells : List UInt64) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc
      (.instance mutStateImplCls [("cellState$delegate", .ext (.mutableState hp.mutStateVal))])
    ∃ endSt,
      Jvm.runJvmRes naiveBaseHooks 25 MutableGameOfLifeStateImpl_setCellState_prog
        (initNaiveState [(0, .heapRef selfAddr), (1, .ext (.cellState newCells))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.mutStateVal = newCells :=
  ⟨_, rfl, rfl⟩

end Algorithm.KotlinJvmVerification
