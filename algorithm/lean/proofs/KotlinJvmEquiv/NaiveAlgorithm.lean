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
        let rem := getIterElems st.heap id
        some (some (.i32 (if rem.isEmpty then 0 else 1)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "next", [.ext (.iter id)] =>
        match getIterElems st.heap id with
        | x :: rest =>
          some (some (.ext (.boxedOffset x)), st.jvmHeap, setIterElems st.heap id rest)
        | [] => none
      | "java/util/Collection", "size", [.ext (.offsetSet cells)] =>
        some (some (.i32 (UInt32.ofNat cells.length)), st.jvmHeap, st.heap)
      | "java/util/Set", "contains", [.ext (.offsetSet cells), .ext (.boxedOffset x)] =>
        some (some (.i32 (if cells.contains x then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Collection", "add", [.heapRef addr, .ext (.boxedOffset x)] =>
        match naiveGetField? st.jvmHeap addr "listId" with
        | some (.i32 id) =>
          let cur := getListElems st.heap id.toNat
          some (some (.i32 1), st.jvmHeap, setListElems st.heap id.toNat (cur ++ [x]))
        | _ => none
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
        let id := st.heap.nextListId
        let hp' := { st.heap with lists := (id, []) :: st.heap.lists, nextListId := id + 1 }
        let jh' := st.jvmHeap.set addr (.instance "NaiveArrayList" [("listId", .i32 (UInt32.ofNat id))])
        some (none, jh', hp')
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
        match naiveGetField? st.jvmHeap addr "listId" with
        | some (.i32 id) =>
          let cur := getListElems st.heap id.toNat
          some (some (.i32 1), st.jvmHeap, setListElems st.heap id.toNat (cur ++ xs))
        | _ => none
      | "kotlin/collections/CollectionsKt", "toSet", [.heapRef addr] =>
        match naiveGetField? st.jvmHeap addr "listId" with
        | some (.i32 id) =>
          some (some (.ext (.offsetSet (dedupU64 (getListElems st.heap id.toNat)))), st.jvmHeap, st.heap)
        | _ => none
      | "kotlin/collections/CollectionsKt", "union", [.ext (.offsetSet a), .ext (.offsetSet b)] =>
        some (some (.ext (.offsetSet (dedupU64 (a ++ b)))), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "intersect", [.ext (.offsetSet a), .ext (.offsetSet b)] =>
        some (some (.ext (.offsetSet (a.filter (fun c => b.contains c)))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellStateKt", "CellState", [.ext (.offsetSet cells)] =>
        some (some (.ext (.cellState cells)), st.jvmHeap, st.heap)
      | "kotlinx/coroutines/BuildersKt", "withContext", [_, .heapRef fnAddr, _] =>
        match naiveGetField? st.jvmHeap fnAddr "$cellState", naiveGetField? st.jvmHeap fnAddr "$step" with
        | some (.ext (.cellState cells)), some (.i32 step) =>
          some (some (.ext (.cellState (naiveStepN st.heap.nextGenFn step.toNat cells))), st.jvmHeap, st.heap)
        | _, _ => none
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default", [.ext (.cellState cs), _, _, _] =>
        some (some (.ext (.mutableState cs)), st.jvmHeap, { st.heap with mutStateVal := cs })
      | _, _, _ => none)

/-- Alias of `naiveBaseHooks` for loop execution. -/
abbrev naiveLoopHooks : Jvm.JvmHooks NaiveExt NaiveHeap := naiveBaseHooks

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

theorem naiveAlgo_computeGenerationWithStep_equiv
    (d : Nat) (cells : List UInt64) (step : UInt32) (cont : Nat) (hp : NaiveHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap NaiveExt).alloc
      (.instance naiveCls [("dispatchers", .ext (.dispatchers d))])
    Jvm.runJvm naiveBaseHooks 20 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
      (initNaiveState
        [(0, .heapRef selfAddr), (1, .ext (.cellState cells)), (2, .i32 step), (3, .ext (.continuation cont))]
        hp jh) =
    some (.ext (.cellState (naiveStepN hp.nextGenFn step.toNat cells))) := rfl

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
    some (.ext (.cellState (naiveNextGenerationModel moore blinkerV))) := rfl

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
