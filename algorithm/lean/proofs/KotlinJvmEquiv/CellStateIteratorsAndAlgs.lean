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
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Constants, Extension Values, Heap State, and Hooks -/

private def csiaClsGameOfLifeSteps1 : String :=
  "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1"

private def csiaClsNaiveStep2 : String :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2"

private def csiaClsCellStateCompanion : String :=
  "com/alexvanyo/composelife/model/CellState$Companion"

private def csiaClsFlatAliveCells1 : String :=
  "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1"

private def csiaClsFlatWindowIter1 : String :=
  "com/alexvanyo/composelife/model/FlatHashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1"

private def csiaClsHashAliveCells1 : String :=
  "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1"

private def csiaClsHashWindowIter1 : String :=
  "com/alexvanyo/composelife/model/HashLifeCellState$getAliveCellsInWindow-buPXSGY$$inlined$Iterable$1"

private def csiaClsMacroIter1 : String :=
  "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1"

private def csiaClsMacroYieldLeaf1 : String :=
  "com/alexvanyo/composelife/model/MacroCell_jbKt$yieldLeafNode$1"

private def csiaClsAllCellsIter : String :=
  "com/alexvanyo/composelife/model/AllCellsIterator"

private def csiaClsWindowCellsIter : String :=
  "com/alexvanyo/composelife/model/WindowCellsIterator"

/-- Extension values for `CellStateIteratorsAndAlgs` JVM bytecode proofs. -/
private inductive CsiaExt where
  | obj (id : Nat) (hash : UInt32)
  | cellState (id : Nat)
  | algo (id : Nat)
  | naiveAlgo (id : Nat)
  | flow (id : Nat)
  | flowCollector (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | coroutineCtx (id : Nat)
  | suspended
  | unitObj
  | serializer
  | intOffsetCompanion
  | boxedOffset (packed : UInt64)
  | intRect (l t r b : UInt32)
  | arena (id : Nat)
  | cursor (id : Nat)
  | flatCellState (arenaId : Nat) (rootNodeId : UInt32) (offset : UInt64) (pop : UInt64)
  | hashCellState (macroCellId : Nat) (offset : UInt64)
  | macroCellLevel4 (id : Nat) (pop : UInt64) (nw ne sw se : UInt64)
  | macroCellNode (id : Nat) (level : UInt32) (pop : UInt64) (nw ne sw se : Nat)
  | macroCellOther (id : Nat) (pop : UInt64)
  | offsetColl (elems : List UInt64)
  | offsetIter (id : Nat)
  | macroIter (mcId : Nat) (offset : UInt64) (l t r b : UInt32)
  | intOffsetList
  | seqScope (id : Nat)
  | objArray (id : Nat)
  | opaqueVal (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary heap state for `CellStateIteratorsAndAlgs` proofs. -/
private structure CsiaHeap where
  flowFn : Nat → UInt32 → Nat := fun cs _ => cs
  activeSteps : Nat := 0
  nextGenFn : Nat → UInt32 → Nat := fun cs _ => cs
  emitted : List Nat := []
  suspendOnCompute : Bool := false
  suspendOnEmit : Bool := false
  naiveStepFn : Nat → Nat → UInt32 → Nat := fun _ cs _ => cs
  flatContainsFn : Nat → UInt64 → Bool := fun _ _ => false
  macroContainsFn : Nat → UInt32 → UInt32 → Bool := fun _ _ _ => false
  macroContainsAllFn : Nat → List UInt64 → Bool := fun _ _ => false
  iters : List (Nat × List UInt64) := []
  nextIterId : Nat := 0
  lists : List (Nat × List UInt64) := []
  toArray0Fn : Nat → Nat := id
  toArray1Fn : Nat → Nat → Nat := fun _ arrId => arrId
  cursorStartFn : Nat → UInt32 → UInt32 → UInt32 → Nat := fun a _ _ _ => a
  allCellsIterInit : Option (Nat × Nat × UInt64) := none
  windowCellsIterInit : Option (Nat × Nat × UInt32 × UInt32 × UInt32 × UInt32) := none
  yieldedOffsets : List UInt64 := []
  yieldedIters : List (Nat × UInt64 × UInt32 × UInt32 × UInt32 × UInt32) := []
  suspendOnYield : Bool := false
  suspendOnYieldAll : Bool := false
  yieldLeafNodeFn : Nat → Nat := id
  macroCellLookup : Nat → CsiaExt := fun id => .macroCellOther id 0
  intOffsetListFn : UInt32 → UInt64 := fun _ => 0
  invokeSuspendFn : Nat → Nat := id
  invokeFn : Nat → Nat := id
  deriving Inhabited

private abbrev CsiaVal := Jvm.JvmVal CsiaExt
private abbrev CsiaState := Jvm.JvmState CsiaExt CsiaHeap

private def csiaInitState (slots : List (Nat × CsiaVal)) (hp : CsiaHeap := {})
    (jh : Jvm.JvmHeap CsiaExt := {}) : CsiaState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def csiaGetField? (jh : Jvm.JvmHeap CsiaExt) (addr : Nat) (field : String) :
    Option CsiaVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def csiaPackOffset (x y : UInt32) : UInt64 :=
  (x.toUInt64 <<< 32) ||| y.toUInt64

private def csiaOffsetPlus (a b : UInt64) : UInt64 :=
  csiaPackOffset ((a >>> 32).toUInt32 + (b >>> 32).toUInt32) (a.toUInt32 + b.toUInt32)

private def csiaOffsetMinus (a b : UInt64) : UInt64 :=
  csiaPackOffset ((a >>> 32).toUInt32 - (b >>> 32).toUInt32) (a.toUInt32 - b.toUInt32)

private def csiaOffsetNeg (a : UInt64) : UInt64 :=
  csiaPackOffset ((0 : UInt32) - (a >>> 32).toUInt32) ((0 : UInt32) - a.toUInt32)

private def csiaMacroId : CsiaExt → Nat
  | .macroCellLevel4 id _ _ _ _ _ => id
  | .macroCellNode id _ _ _ _ _ _ => id
  | .macroCellOther id _ => id
  | _ => 0

private def csiaMacroPop : CsiaExt → UInt64
  | .macroCellLevel4 _ pop _ _ _ _ => pop
  | .macroCellNode _ _ pop _ _ _ _ => pop
  | .macroCellOther _ pop => pop
  | _ => 0

private def csiaMacroLevel : CsiaExt → UInt32
  | .macroCellLevel4 _ _ _ _ _ _ => 4
  | .macroCellNode _ lvl _ _ _ _ _ => lvl
  | _ => 0

private def csiaGetIterElems (hp : CsiaHeap) (id : Nat) : List UInt64 :=
  match hp.iters.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def csiaSetIterElems (hp : CsiaHeap) (id : Nat) (xs : List UInt64) : CsiaHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

private def csiaGetListElems (hp : CsiaHeap) (id : Nat) : List UInt64 :=
  match hp.lists.find? (fun p => p.1 == id) with
  | some (_, xs) => xs
  | none => []

private def csiaSetListElems (hp : CsiaHeap) (id : Nat) (xs : List UInt64) : CsiaHeap :=
  { hp with lists := (id, xs) :: hp.lists.filter (fun p => p.1 != id) }

private def csiaIterStepN (f : Nat → UInt32 → Nat) (step : UInt32) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, cur =>
    let nxt := f cur step
    nxt :: csiaIterStepN f step n nxt

private def csiaIsSubtype (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" ||
  match sub, sup with
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1",
    "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
    "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1",
    "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda"
  | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/MacroCell_jbKt$yieldLeafNode$1",
    "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/model/MacroCell_jbKt$yieldLeafNode$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "java/util/Set"
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "java/util/Collection"
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "java/lang/Iterable"
  | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "java/util/Set"
  | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "java/util/Collection"
  | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "java/lang/Iterable"
  | "com/alexvanyo/composelife/model/AllCellsIterator", "java/util/Iterator"
  | "com/alexvanyo/composelife/model/WindowCellsIterator", "java/util/Iterator"
  | "java/util/ArrayList", "java/util/List"
  | "java/util/ArrayList", "java/util/Collection"
  | "java/util/ArrayList", "java/lang/Iterable"
  | "com/alexvanyo/composelife/model/JsonCellStateSerialization",
    "kotlinx/serialization/KSerializer"
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node",
    "com/alexvanyo/composelife/model/MacroCell"
  | "com/alexvanyo/composelife/model/MacroCell$CellNode",
    "com/alexvanyo/composelife/model/MacroCell"
  | "java/lang/UnsupportedOperationException", "java/lang/RuntimeException"
  | "java/lang/UnsupportedOperationException", "java/lang/Exception"
  | "java/lang/UnsupportedOperationException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/NoWhenBranchMatchedException", "java/lang/RuntimeException"
  | "kotlin/NoWhenBranchMatchedException", "java/lang/Exception"
  | "kotlin/NoWhenBranchMatchedException", "java/lang/Throwable" => true
  | _, _ => false

private def csiaIsActiveStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) :
    Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  match hp.activeSteps with
  | 0 => some (some (.i32 0), jh, hp)
  | k + 1 => some (some (.i32 1), jh, { hp with activeSteps := k })

private def csiaComputeStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) (cid : Nat) (step : UInt32) :
    Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  if hp.suspendOnCompute then
    some (some (.ext .suspended), jh, hp)
  else
    some (some (.ext (.cellState (hp.nextGenFn cid step))), jh, hp)

private def csiaEmitStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) (cid : Nat) :
    Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  if hp.suspendOnEmit then
    some (some (.ext .suspended), jh, hp)
  else
    some (some (.ext .unitObj), jh, { hp with emitted := hp.emitted ++ [cid] })

private def csiaMkIterStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) (xs : List UInt64) :
    Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  let id := hp.nextIterId
  let hp' := { hp with iters := (id, xs) :: hp.iters, nextIterId := id + 1 }
  some (some (.ext (.offsetIter id)), jh, hp')

private def csiaIterHasNextStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) (id : Nat) :
    Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  let rem := csiaGetIterElems hp id
  some (some (.i32 (if rem.isEmpty then 0 else 1)), jh, hp)

private def csiaIterNextStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) (id : Nat) :
    Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  match csiaGetIterElems hp id with
  | x :: rest => some (some (.ext (.boxedOffset x)), jh, csiaSetIterElems hp id rest)
  | [] => none

private def csiaListAddStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) (addr : Nat) (x : UInt64) :
    Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  let cur := csiaGetListElems hp addr
  some (some (.i32 1), jh, csiaSetListElems hp addr (cur ++ [x]))

private def csiaContainsAllStep (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap) (mc : CsiaExt)
    (listAddr : Nat) : Option (Option CsiaVal × Jvm.JvmHeap CsiaExt × CsiaHeap) :=
  let xs := csiaGetListElems hp listAddr
  some (some (.i32 (if hp.macroContainsAllFn (csiaMacroId mc) xs then 1 else 0)), jh, hp)

private def csiaHooks : Jvm.JvmHooks CsiaExt CsiaHeap :=
  mkSimpleHooks
    (isSubtypeOf := csiaIsSubtype)
    (beqRefExt := fun a b => some (a == b))
    (instanceOfExt := fun e cls =>
      match e, cls with
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset" => true
      | .macroCellLevel4 _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node" => true
      | .macroCellNode _ _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode" => true
      | _, _ => false)
    (checkCastExt := fun cls e =>
      match e, cls with
      | .flowCollector _, "kotlinx/coroutines/flow/FlowCollector"
      | .coroutineScope _, "kotlinx/coroutines/CoroutineScope"
      | .continuation _, "kotlin/coroutines/Continuation"
      | .seqScope _, "kotlin/sequences/SequenceScope"
      | .cellState _, "com/alexvanyo/composelife/model/CellState"
      | .serializer, "kotlinx/serialization/KSerializer"
      | .boxedOffset _, "androidx/compose/ui/unit/IntOffset"
      | .intRect _ _ _ _, "androidx/compose/ui/unit/IntRect"
      | .offsetColl _, "java/lang/Iterable"
      | .offsetColl _, "java/util/Collection"
      | .offsetColl _, "java/util/List"
      | .macroCellLevel4 _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$Level4Node"
      | .macroCellNode _ _ _ _ _ _ _, "com/alexvanyo/composelife/model/MacroCell$CellNode"
      | .macroIter _ _ _ _ _ _, "java/util/Iterator" => some (.ext e)
      | _, _ => none)
    (getStatic := fun st cls field _ =>
      match cls, field with
      | "androidx/compose/ui/unit/IntOffset", "Companion" => some (.ext .intOffsetCompanion)
      | "com/alexvanyo/composelife/model/JsonCellStateSerialization", "INSTANCE" => some (.ext .serializer)
      | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
      | _, _ => st.jvmHeap.getStatic? cls field)
    (invokeVirtual := fun st cls method desc args =>
      match cls, method, desc, args with
      | "java/lang/Object", "hashCode", "()I", [.ext (.obj _ h)] =>
        some (some (.i32 h), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", [.ext (.boxedOffset x)] =>
        some (some (.i64 x), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset$Companion", "getZero-nOcc-ac", "()J",
          [.ext .intOffsetCompanion] =>
        some (some (.i64 0), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "cellCursorStart-OzbTU-A",
          "(III)Ljava/lang/Object;", [.ext (.arena aid), .i32 rootId, .i32 ox, .i32 oy] =>
        some (some (.ext (.cursor (st.heap.cursorStartFn aid rootId ox oy))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1",
          "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          [.heapRef selfAddr, arg1, _] =>
        match st.jvmHeap.get? selfAddr with
        | some (.instance c fields) =>
          if c == csiaClsGameOfLifeSteps1 then
            let (newAddr, jh') := st.jvmHeap.alloc
              (.instance csiaClsGameOfLifeSteps1 (("L$0", arg1) :: fields.filter (fun p => p.1 != "L$0")))
            some (some (.heapRef newAddr), jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", [.heapRef selfAddr, _] =>
        some (some (.ext (.opaqueVal (st.heap.invokeSuspendFn selfAddr))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1",
          "invoke", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [.heapRef selfAddr, _, _] =>
        some (some (.ext (.opaqueVal (st.heap.invokeFn selfAddr))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
          "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          [.heapRef selfAddr, _, _] =>
        match st.jvmHeap.get? selfAddr with
        | some (.instance c fields) =>
          if c == csiaClsNaiveStep2 then
            let (newAddr, jh') := st.jvmHeap.alloc (.instance csiaClsNaiveStep2 fields)
            some (some (.heapRef newAddr), jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", [.heapRef selfAddr, _] =>
        some (some (.ext (.opaqueVal (st.heap.invokeSuspendFn selfAddr))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
          "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [.heapRef selfAddr, _, _] =>
        some (some (.ext (.opaqueVal (st.heap.invokeFn selfAddr))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "getArena",
          "()Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
          [.ext (.flatCellState aid _ _ _)] =>
        some (some (.ext (.arena aid)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "getRootNodeId-pVg5ArA",
          "()I", [.ext (.flatCellState _ rootId _ _)] =>
        some (some (.i32 rootId), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "getOffset-nOcc-ac",
          "()J", [.ext (.flatCellState _ _ off _)] =>
        some (some (.i64 off), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "getSize",
          "()I", [.heapRef addr] =>
        match csiaGetField? st.jvmHeap addr "size" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "size",
          "()I", [.heapRef addr] =>
        match csiaGetField? st.jvmHeap addr "size" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState$aliveCells$1", "contains--gyyYBs",
          "(J)Z", [.heapRef addr, .i64 coord] =>
        match csiaGetField? st.jvmHeap addr "this$0" with
        | some (.ext (.flatCellState aid _ _ _)) =>
          some (some (.i32 (if st.heap.flatContainsFn aid coord then 1 else 0)), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getMacroCell",
          "()Lcom/alexvanyo/composelife/model/MacroCell;", [.ext (.hashCellState mcId _)] =>
        some (some (.ext (st.heap.macroCellLookup mcId)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState", "getOffset-nOcc-ac",
          "()J", [.ext (.hashCellState _ off)] =>
        some (some (.i64 off), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "getSize",
          "()I", [.heapRef addr] =>
        match csiaGetField? st.jvmHeap addr "size" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "size",
          "()I", [.heapRef addr] =>
        match csiaGetField? st.jvmHeap addr "size" with
        | some v => some (some v, st.jvmHeap, st.heap)
        | none => none
      | "com/alexvanyo/composelife/model/HashLifeCellState$aliveCells$1", "contains--gyyYBs",
          "(J)Z", [.heapRef addr, .i64 coord] =>
        match csiaGetField? st.jvmHeap addr "this$0" with
        | some (.ext (.hashCellState mcId off)) =>
          let d := csiaOffsetMinus coord off
          let res := st.heap.macroContainsFn mcId (d >>> 32).toUInt32 d.toUInt32
          some (some (.i32 (if res then 1 else 0)), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/model/MacroCell", "level-pVg5ArA", "()I", [.ext mc] =>
        some (some (.i32 (csiaMacroLevel mc)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell", "size-s-VKNKU", "()J", [.ext mc] =>
        some (some (.i64 (csiaMacroPop mc)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNw",
          "()Lcom/alexvanyo/composelife/model/MacroCell;",
          [.ext (.macroCellNode _ _ _ nw _ _ _)] =>
        some (some (.ext (st.heap.macroCellLookup nw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getNe",
          "()Lcom/alexvanyo/composelife/model/MacroCell;",
          [.ext (.macroCellNode _ _ _ _ ne _ _)] =>
        some (some (.ext (st.heap.macroCellLookup ne)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSw",
          "()Lcom/alexvanyo/composelife/model/MacroCell;",
          [.ext (.macroCellNode _ _ _ _ _ sw _)] =>
        some (some (.ext (st.heap.macroCellLookup sw)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$CellNode", "getSe",
          "()Lcom/alexvanyo/composelife/model/MacroCell;",
          [.ext (.macroCellNode _ _ _ _ _ _ se)] =>
        some (some (.ext (st.heap.macroCellLookup se)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNw-s-VKNKU", "()J",
          [.ext (.macroCellLevel4 _ _ nw _ _ _)] =>
        some (some (.i64 nw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getNe-s-VKNKU", "()J",
          [.ext (.macroCellLevel4 _ _ _ ne _ _)] =>
        some (some (.i64 ne), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSw-s-VKNKU", "()J",
          [.ext (.macroCellLevel4 _ _ _ _ sw _)] =>
        some (some (.i64 sw), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell$Level4Node", "getSe-s-VKNKU", "()J",
          [.ext (.macroCellLevel4 _ _ _ _ _ se)] =>
        some (some (.i64 se), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1", "create",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          [.heapRef selfAddr, arg1, _] =>
        match st.jvmHeap.get? selfAddr with
        | some (.instance c fields) =>
          if c == csiaClsMacroIter1 then
            let (newAddr, jh') := st.jvmHeap.alloc
              (.instance csiaClsMacroIter1 (("L$0", arg1) :: fields.filter (fun p => p.1 != "L$0")))
            some (some (.heapRef newAddr), jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1", "invokeSuspend",
          "(Ljava/lang/Object;)Ljava/lang/Object;", [.heapRef selfAddr, _] =>
        some (some (.ext (.opaqueVal (st.heap.invokeSuspendFn selfAddr))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1", "invoke",
          "(Lkotlin/sequences/SequenceScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [.heapRef selfAddr, _, _] =>
        some (some (.ext (.opaqueVal (st.heap.invokeFn selfAddr))), st.jvmHeap, st.heap)
      | "kotlin/sequences/SequenceScope", "yield",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [_, .ext (.boxedOffset x), _] =>
        if st.heap.suspendOnYield then
          some (some (.ext .suspended), st.jvmHeap, st.heap)
        else
          some (some (.ext .unitObj), st.jvmHeap,
            { st.heap with yieldedOffsets := st.heap.yieldedOffsets ++ [x] })
      | "kotlin/sequences/SequenceScope", "yieldAll",
          "(Ljava/util/Iterator;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [_, .ext (.macroIter mcId off l t r b), _] =>
        if st.heap.suspendOnYieldAll then
          some (some (.ext .suspended), st.jvmHeap, st.heap)
        else
          some (some (.ext .unitObj), st.jvmHeap,
            { st.heap with yieldedIters := st.heap.yieldedIters ++ [(mcId, off, l, t, r, b)] })
      | _, _, _, _ => none)
    (invokeInterface := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", "computeGenerationWithStep",
          "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [_, .ext (.cellState cid), .i32 step, _] =>
        csiaComputeStep st.jvmHeap st.heap cid step
      | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", [.ext (.offsetColl xs)] =>
        csiaMkIterStep st.jvmHeap st.heap xs
      | "java/util/Collection", "add", "(Ljava/lang/Object;)Z",
          [.heapRef addr, .ext (.boxedOffset x)] =>
        csiaListAddStep st.jvmHeap st.heap addr x
      | "java/util/Collection", "isEmpty", "()Z", [.ext (.offsetColl xs)] =>
        some (some (.i32 (if xs.isEmpty then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "hasNext", "()Z", [.ext (.offsetIter id)] =>
        csiaIterHasNextStep st.jvmHeap st.heap id
      | "java/util/Iterator", "next", "()Ljava/lang/Object;", [.ext (.offsetIter id)] =>
        csiaIterNextStep st.jvmHeap st.heap id
      | "java/util/List", "get", "(I)Ljava/lang/Object;", [.ext .intOffsetList, .i32 idx] =>
        some (some (.ext (.boxedOffset (st.heap.intOffsetListFn idx))), st.jvmHeap, st.heap)
      | "kotlin/coroutines/Continuation", "getContext", "()Lkotlin/coroutines/CoroutineContext;",
          [.heapRef _] =>
        some (some (.ext (.coroutineCtx 0)), st.jvmHeap, st.heap)
      | "kotlinx/coroutines/flow/FlowCollector", "emit",
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [_, .ext (.cellState cid), _] =>
        csiaEmitStep st.jvmHeap st.heap cid
      | _, _, _, _ => none)
    (invokeSpecial := fun st cls method desc args =>
      match cls, method, desc, args with
      | "com/alexvanyo/composelife/algorithm/Equivalence", "hash", "(Ljava/lang/Object;)I",
          [_, arg] =>
        match arg with
        | .null => some (some (.i32 0), st.jvmHeap, st.heap)
        | .ext (.obj _ h) => some (some (.i32 h), st.jvmHeap, st.heap)
        | _ => none
      | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", "computeGenerationsWithStep",
          "(Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
          [_, .ext (.cellState cid), .i32 step] =>
        some (some (.ext (.flow (st.heap.flowFn cid step))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm$computeGenerationsWithStep$1",
          "<init>",
          "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;ILkotlin/coroutines/Continuation;)V",
          [.heapRef addr, cs, alg, step, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if c == csiaClsGameOfLifeSteps1 then
            let jh' := st.jvmHeap.set addr
              (.instance csiaClsGameOfLifeSteps1
                [("$originalCellState", cs), ("this$0", alg), ("$step", step), ("label", .i32 0)])
            some (none, jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
          "<init>",
          "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
          [.heapRef addr, alg, cs, step, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if c == csiaClsNaiveStep2 then
            let jh' := st.jvmHeap.set addr
              (.instance csiaClsNaiveStep2
                [("this$0", alg), ("$cellState", cs), ("$step", step), ("label", .i32 0)])
            some (none, jh', st.heap)
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/AllCellsIterator", "<init>",
          "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Ljava/lang/Object;JLkotlin/jvm/internal/DefaultConstructorMarker;)V",
          [.heapRef addr, .ext (.arena aid), .ext (.cursor cid), .i64 pop, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if c == csiaClsAllCellsIter then
            some (none, st.jvmHeap, { st.heap with allCellsIterInit := some (aid, cid, pop) })
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/WindowCellsIterator", "<init>",
          "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Ljava/lang/Object;Landroidx/compose/ui/unit/IntRect;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
          [.heapRef addr, .ext (.arena aid), .ext (.cursor cid), .ext (.intRect l t r b), _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if c == csiaClsWindowCellsIter then
            some (none, st.jvmHeap, { st.heap with windowCellsIterInit := some (aid, cid, l, t, r, b) })
          else none
        | _ => none
      | "com/alexvanyo/composelife/model/CellState$Companion", "<init>", "()V", [.heapRef addr] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if c == csiaClsCellStateCompanion then some (none, st.jvmHeap, st.heap) else none
        | _ => none
      | "com/alexvanyo/composelife/model/MacroCell_jbKt$iterator$1", "<init>",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Landroidx/compose/ui/unit/IntRect;ILcom/alexvanyo/composelife/model/MacroCell;JILkotlin/coroutines/Continuation;)V",
          [.heapRef addr, thisIter, cw, intLvl, mc, off, offDiff, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if c == csiaClsMacroIter1 then
            let jh' := st.jvmHeap.set addr
              (.instance csiaClsMacroIter1
                [("$this_iterator", thisIter), ("$cellWindow", cw), ("$intLevel", intLvl),
                 ("$macroCell", mc), ("$offset", off), ("$offsetDiff", offDiff), ("label", .i32 0)])
            some (none, jh', st.heap)
          else none
        | _ => none
      | "java/util/ArrayList", "<init>", "(I)V", [.heapRef addr, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance "java/util/ArrayList" _) =>
          some (none, st.jvmHeap, csiaSetListElems st.heap addr [])
        | _ => none
      | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>",
          "(Lkotlin/coroutines/Continuation;)V", [.heapRef addr, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if csiaIsSubtype c "kotlin/coroutines/jvm/internal/ContinuationImpl" then
            some (none, st.jvmHeap, st.heap)
          else none
        | _ => none
      | "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda", "<init>",
          "(ILkotlin/coroutines/Continuation;)V", [.heapRef addr, _, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if csiaIsSubtype c "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda" then
            some (none, st.jvmHeap, st.heap)
          else none
        | _ => none
      | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>",
          "(ILkotlin/coroutines/Continuation;)V", [.heapRef addr, _, _] =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if csiaIsSubtype c "kotlin/coroutines/jvm/internal/SuspendLambda" then
            some (none, st.jvmHeap, st.heap)
          else none
        | _ => none
      | _, _, _, _ => none)
    (invokeStatic := fun st cls method desc args =>
      match cls, method, desc, args with
      | "androidx/compose/ui/unit/IntOffset", "box-impl",
          "(J)Landroidx/compose/ui/unit/IntOffset;", [.i64 x] =>
        some (some (.ext (.boxedOffset x)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", [.i64 x] =>
        some (some (.i64 x), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", [.i64 x] =>
        some (some (.i32 (x >>> 32).toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", [.i64 x] =>
        some (some (.i32 x.toUInt32), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "minus-qkQi6aY", "(JJ)J", [.i64 a, .i64 b] =>
        some (some (.i64 (csiaOffsetMinus a b)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", "(JJ)J", [.i64 a, .i64 b] =>
        some (some (.i64 (csiaOffsetPlus a b)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntOffset", "unaryMinus-nOcc-ac", "(J)J", [.i64 a] =>
        some (some (.i64 (csiaOffsetNeg a)), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntRectKt", "IntRect-VbeCjmY",
          "(JJ)Landroidx/compose/ui/unit/IntRect;", [.i64 tl, .i64 sz] =>
        let l := (tl >>> 32).toUInt32
        let t := tl.toUInt32
        let w := (sz >>> 32).toUInt32
        let h := sz.toUInt32
        some (some (.ext (.intRect l t (l + w) (t + h))), st.jvmHeap, st.heap)
      | "androidx/compose/ui/unit/IntSize", "constructor-impl", "(J)J", [.i64 x] =>
        some (some (.i64 x), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm",
          "access$computeGenerationWithStepImpl",
          "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;",
          [.ext (.naiveAlgo aid), .ext (.cellState cid), .i32 step] =>
        some (some (.ext (.cellState (st.heap.naiveStepFn aid cid step))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "constructor-impl",
          "(Landroidx/compose/ui/unit/IntRect;)Landroidx/compose/ui/unit/IntRect;", [r] =>
        some (some r, st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getLeft-impl",
          "(Landroidx/compose/ui/unit/IntRect;)I", [.ext (.intRect l _ _ _)] =>
        some (some (.i32 l), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getTop-impl",
          "(Landroidx/compose/ui/unit/IntRect;)I", [.ext (.intRect _ t _ _)] =>
        some (some (.i32 t), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getRight-impl",
          "(Landroidx/compose/ui/unit/IntRect;)I", [.ext (.intRect _ _ r _)] =>
        some (some (.i32 r), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "getBottom-impl",
          "(Landroidx/compose/ui/unit/IntRect;)I", [.ext (.intRect _ _ _ b)] =>
        some (some (.i32 b), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/CellWindow", "translate-RUbSdm4",
          "(Landroidx/compose/ui/unit/IntRect;J)Landroidx/compose/ui/unit/IntRect;",
          [.ext (.intRect l t r b), .i64 off] =>
        let dx := (off >>> 32).toUInt32
        let dy := off.toUInt32
        some (some (.ext (.intRect (l + dx) (t + dy) (r + dx) (b + dy))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "access$containsOffset--gyyYBs",
          "(Lcom/alexvanyo/composelife/model/FlatHashLifeCellState;J)Z",
          [.ext (.flatCellState aid _ _ _), .i64 coord] =>
        some (some (.i32 (if st.heap.flatContainsFn aid coord then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/FlatHashLifeCellState", "access$getPopulation$p",
          "(Lcom/alexvanyo/composelife/model/FlatHashLifeCellState;)J",
          [.ext (.flatCellState _ _ _ pop)] =>
        some (some (.i64 pop), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellKt", "contains",
          "(Lcom/alexvanyo/composelife/model/MacroCell;II)Z", [.ext mc, .i32 x, .i32 y] =>
        some (some (.i32 (if st.heap.macroContainsFn (csiaMacroId mc) x y then 1 else 0)),
          st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCellKt", "getIntOffsetList",
          "()Ljava/util/List;", [] =>
        some (some (.ext .intOffsetList), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt", "containsAll",
          "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z",
          [.ext mc, .heapRef listAddr] =>
        csiaContainsAllStep st.jvmHeap st.heap mc listAddr
      | "com/alexvanyo/composelife/model/MacroCell_jbKt", "iterator-K-siMqc",
          "(Lcom/alexvanyo/composelife/model/MacroCell;JLandroidx/compose/ui/unit/IntRect;)Ljava/util/Iterator;",
          [.ext mc, .i64 off, .ext (.intRect l t r b)] =>
        some (some (.ext (.macroIter (csiaMacroId mc) off l t r b)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/model/MacroCell_jbKt", "yieldLeafNode-wTtEPe8",
          "(Lkotlin/sequences/SequenceScope;JJLandroidx/compose/ui/unit/IntRect;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          [_, _, _, _, .heapRef contAddr] =>
        some (some (.ext (.opaqueVal (st.heap.yieldLeafNodeFn contAddr))), st.jvmHeap, st.heap)
      | "java/lang/Long", "compareUnsigned", "(JJ)I", [.i64 a, .i64 b] =>
        some (some (.i32 (if a < b then 0xFFFFFFFF else if a == b then 0 else 1)),
          st.jvmHeap, st.heap)
      | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", [_] =>
        some (none, st.jvmHeap, st.heap)
      | "kotlin/ULong", "constructor-impl", "(J)J", [.i64 x] =>
        some (some (.i64 x), st.jvmHeap, st.heap)
      | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault",
          "(Ljava/lang/Iterable;I)I", [.ext (.offsetColl xs), .i32 _] =>
        some (some (.i32 (UInt32.ofNat xs.length)), st.jvmHeap, st.heap)
      | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED",
          "()Ljava/lang/Object;", [] =>
        some (some (.ext .suspended), st.jvmHeap, st.heap)
      | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable",
          "(Ljava/lang/Object;)Ljava/lang/Object;", [_] =>
        some (some .null, st.jvmHeap, st.heap)
      | "kotlin/jvm/internal/CollectionToArray", "toArray",
          "(Ljava/util/Collection;)[Ljava/lang/Object;", [.heapRef addr] =>
        some (some (.ext (.objArray (st.heap.toArray0Fn addr))), st.jvmHeap, st.heap)
      | "kotlin/jvm/internal/CollectionToArray", "toArray",
          "(Ljava/util/Collection;[Ljava/lang/Object;)[Ljava/lang/Object;",
          [.heapRef addr, .ext (.objArray arrId)] =>
        some (some (.ext (.objArray (st.heap.toArray1Fn addr arrId))), st.jvmHeap, st.heap)
      | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter",
          "(Ljava/lang/Object;Ljava/lang/String;)V", [v, _] =>
        match v with
        | .null => none
        | _ => some (none, st.jvmHeap, st.heap)
      | "kotlin/ranges/URangesKt", "coerceAtMost-eb3DHEI", "(JJ)J", [.i64 a, .i64 b] =>
        some (some (.i64 (if a ≤ b then a else b)), st.jvmHeap, st.heap)
      | "kotlinx/coroutines/JobKt", "isActive", "(Lkotlin/coroutines/CoroutineContext;)Z",
          [.ext (.coroutineCtx _)] =>
        csiaIsActiveStep st.jvmHeap st.heap
      | "kotlinx/coroutines/flow/FlowKt", "flow",
          "(Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;",
          [.heapRef fnAddr] =>
        some (some (.ext (.flow fnAddr)), st.jvmHeap, st.heap)
      | _, _, _, _ => none)

/-! ### Reusable Stepping Helpers -/

private theorem csia_iteZero (v : CsiaVal) (t e : Option CsiaVal) :
    csiaHooks.iteZero? v t e =
      match csiaHooks.isZero? v with | some true => t | some false => e | none => none := by
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (iv == 0) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  cases v.asI32? with
  | none => rfl
  | some iv => dsimp only [Option.map]; rw [Jvm.defaultIteVal_eq_if]; cases (iv == 0) <;> rfl

private theorem csia_iteNonZero (v : CsiaVal) (t e : Option CsiaVal) :
    csiaHooks.iteNonZero? v t e =
      match csiaHooks.isZero? v with | some true => e | some false => t | none => none := by
  change (match v.asI32? with | some iv => Jvm.defaultIteVal (!(iv == 0)) t e | none => none) =
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  cases v.asI32? with
  | none => rfl
  | some iv => dsimp only [Option.map]; rw [Jvm.defaultIteVal_eq_if]; cases (iv == 0) <;> rfl

private theorem csia_run_nonbranch {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : CsiaState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr)
    (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr csiaHooks instr st = Sum.inl (some st')) :
    Jvm.runJvm csiaHooks (fuel + 1) prog st = Jvm.runJvm csiaHooks fuel prog st' := by
  rw [Jvm.runJvm_nonbranch csiaHooks fuel prog st instr hget hnbr, hstep]

private theorem csia_runRes_nonbranch {fuel : Nat} {prog : List Jvm.JvmInstr} {st st' : CsiaState}
    {instr : Jvm.JvmInstr} (hget : prog[st.pc]? = some instr)
    (hnbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr csiaHooks instr st = Sum.inl (some st')) :
    Jvm.runJvmRes csiaHooks (fuel + 1) prog st = Jvm.runJvmRes csiaHooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch csiaHooks fuel prog st instr hget hnbr, hstep]

private theorem csia_step_aload {pc slot : Nat} {stk : List CsiaVal} {locs : Nat → CsiaVal}
    {jh : Jvm.JvmHeap CsiaExt} {hp : CsiaHeap} {v : CsiaVal} (hv : locs slot = v) :
    Jvm.stepInstr csiaHooks (.aload slot) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by
  cases hv; rfl

private theorem csia_run_ifeq_zero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : CsiaState}
    {v : CsiaVal} {rest : List CsiaVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hz : csiaHooks.isZero? v = some true) :
    Jvm.runJvm csiaHooks (fuel + 1) prog st =
      Jvm.runJvm csiaHooks fuel prog { st with pc := target, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [csia_iteZero, hz]

private theorem csia_run_ifeq_nonzero {fuel target : Nat} {prog : List Jvm.JvmInstr}
    {st : CsiaState} {v : CsiaVal} {rest : List CsiaVal}
    (hget : prog[st.pc]? = some (.ifeq target)) (hstk : st.stack = v :: rest)
    (hnz : csiaHooks.isZero? v = some false) :
    Jvm.runJvm csiaHooks (fuel + 1) prog st =
      Jvm.runJvm csiaHooks fuel prog { st with pc := st.pc + 1, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [csia_iteZero, hnz]

private theorem csia_run_ifne_zero {fuel target : Nat} {prog : List Jvm.JvmInstr} {st : CsiaState}
    {v : CsiaVal} {rest : List CsiaVal}
    (hget : prog[st.pc]? = some (.ifne target)) (hstk : st.stack = v :: rest)
    (hz : csiaHooks.isZero? v = some true) :
    Jvm.runJvm csiaHooks (fuel + 1) prog st =
      Jvm.runJvm csiaHooks fuel prog { st with pc := st.pc + 1, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [csia_iteNonZero, hz]

private theorem csia_run_ifne_nonzero {fuel target : Nat} {prog : List Jvm.JvmInstr}
    {st : CsiaState} {v : CsiaVal} {rest : List CsiaVal}
    (hget : prog[st.pc]? = some (.ifne target)) (hstk : st.stack = v :: rest)
    (hnz : csiaHooks.isZero? v = some false) :
    Jvm.runJvm csiaHooks (fuel + 1) prog st =
      Jvm.runJvm csiaHooks fuel prog { st with pc := target, stack := rest } := by
  rw [Jvm.runJvm, hget, hstk]; dsimp only; rw [csia_iteNonZero, hnz]

private theorem csia_isZero_i32 (v : UInt32) :
    csiaHooks.isZero? (.i32 v) = some (v == 0) := rfl

private theorem csia_step_hasNext {pc id : Nat} {xs : List UInt64} {locs : Nat → CsiaVal}
    {jh : Jvm.JvmHeap CsiaExt} {hp : CsiaHeap} (hiter : csiaGetIterElems hp id = xs) :
    Jvm.stepInstr csiaHooks (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
      ⟨pc, [.ext (.offsetIter id)], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.i32 (if xs.isEmpty then 0 else 1)], locs, jh, hp⟩) := by
  change csiaHooks.stepInvokeInterface ⟨pc, [.ext (.offsetIter id)], locs, jh, hp⟩
    "java/util/Iterator" "hasNext" "()Z" = _
  unfold csiaHooks
  apply mkSimpleHooks_stepInvokeInterface_some (args := [.ext (CsiaExt.offsetIter id)]) (rest := [])
    (ret := .i32 (if xs.isEmpty then 0 else 1))
  · rfl
  · change csiaIterHasNextStep jh hp id = _
    unfold csiaIterHasNextStep; rw [hiter]

private theorem csia_step_next {pc id : Nat} {x : UInt64} {rest : List UInt64}
    {locs : Nat → CsiaVal} {jh : Jvm.JvmHeap CsiaExt} {hp : CsiaHeap}
    (hiter : csiaGetIterElems hp id = x :: rest) :
    Jvm.stepInstr csiaHooks (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
      ⟨pc, [.ext (.offsetIter id)], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.ext (.boxedOffset x)], locs, jh, csiaSetIterElems hp id rest⟩) := by
  change csiaHooks.stepInvokeInterface ⟨pc, [.ext (.offsetIter id)], locs, jh, hp⟩
    "java/util/Iterator" "next" "()Ljava/lang/Object;" = _
  unfold csiaHooks
  apply mkSimpleHooks_stepInvokeInterface_some (args := [.ext (CsiaExt.offsetIter id)]) (rest := [])
    (ret := .ext (CsiaExt.boxedOffset x))
  · rfl
  · change csiaIterNextStep jh hp id = _
    unfold csiaIterNextStep; rw [hiter]

private def csiaHashContainsAllHeap (mcId : Nat) (off : UInt64) : Jvm.JvmHeap CsiaExt :=
  { objects := #[.instance csiaClsHashAliveCells1 [("this$0", .ext (.hashCellState mcId off))],
                 .instance "java/util/ArrayList" []] }

private theorem csia_step_listAdd {pc mcId : Nat} {off x : UInt64} {cur : List UInt64}
    {locs : Nat → CsiaVal} {hp : CsiaHeap}
    (hcur : csiaGetListElems hp 1 = cur) :
    Jvm.stepInstr csiaHooks (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z")
      ⟨pc, [.ext (.boxedOffset x), .heapRef 1], locs, csiaHashContainsAllHeap mcId off, hp⟩ =
      Sum.inl (some ⟨pc + 1, [.i32 1], locs, csiaHashContainsAllHeap mcId off,
        csiaSetListElems hp 1 (cur ++ [x])⟩) := by
  change csiaHooks.stepInvokeInterface
    ⟨pc, [.ext (.boxedOffset x), .heapRef 1], locs, csiaHashContainsAllHeap mcId off, hp⟩
    "java/util/Collection" "add" "(Ljava/lang/Object;)Z" = _
  unfold csiaHooks
  apply mkSimpleHooks_stepInvokeInterface_some
    (args := [.heapRef 1, .ext (CsiaExt.boxedOffset x)]) (rest := []) (ret := .i32 1)
  · rfl
  · change csiaListAddStep (csiaHashContainsAllHeap mcId off) hp 1 x = _
    unfold csiaListAddStep; rw [hcur]

private theorem csia_u64_shl32_hi (x : UInt32) :
    ((x.toUInt64 <<< 32) >>> 32).toUInt32 = x := by
  cases x with | ofBitVec xb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, show i < 64 by omega,
    BitVec.getLsbD_eq_getElem hi]

private theorem csia_u64_pack_hi (x y : UInt32) :
    (((x.toUInt64 <<< 32) ||| y.toUInt64) >>> 32).toUInt32 = x := by
  cases x with | ofBitVec xb =>
  cases y with | ofBitVec yb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp [show 32 + i < 64 by omega, show ¬ (32 + i < 32) by omega, show i < 64 by omega,
    BitVec.getLsbD_eq_getElem hi]

private theorem csia_u64_pack_lo (x y : UInt32) :
    ((x.toUInt64 <<< 32) ||| y.toUInt64).toUInt32 = y := by
  cases x with | ofBitVec xb =>
  cases y with | ofBitVec yb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp

private theorem csia_u64_toUInt32 (x : UInt32) : x.toUInt64.toUInt32 = x := by
  cases x with | ofBitVec xb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp

private theorem csia_u64_or_zero (x : UInt64) : (x ||| 0) = x := by
  cases x with | ofBitVec xb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp

private theorem csia_u64_zero_or (x : UInt64) : (0 ||| x) = x := by
  cases x with | ofBitVec xb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  simp

private def csiaUnsupportedOpProg : List Jvm.JvmInstr :=
  [.newClass "java/lang/UnsupportedOperationException", .dup,
   .ldcStr "Operation is not supported for read-only collection",
   .invokespecial "java/lang/UnsupportedOperationException" "<init>" "(Ljava/lang/String;)V",
   .athrow]

private theorem csia_unsupportedOp_throws (slots : List (Nat × CsiaVal)) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10 csiaUnsupportedOpProg
        (csiaInitState slots hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  ⟨0, _, rfl, rfl⟩

/-! ### Group 1: `Equivalence` (2 programs) -/

theorem csia_equivalence_hash_null_equiv (self : CsiaVal) (hp : CsiaHeap)
    (jh : Jvm.JvmHeap CsiaExt) :
    Jvm.runJvm csiaHooks 15 Equivalence_hash_prog
      (csiaInitState [(0, self), (1, .null)] hp jh) =
    some (.i32 0) := rfl

theorem csia_equivalence_hash_nonnull_equiv (self : CsiaVal) (id : Nat) (h : UInt32)
    (hp : CsiaHeap) (jh : Jvm.JvmHeap CsiaExt) :
    Jvm.runJvm csiaHooks 15 Equivalence_hash_prog
      (csiaInitState [(0, self), (1, .ext (.obj id h))] hp jh) =
    some (.i32 h) := rfl

theorem csia_equivalence_access_hash_null_equiv (self : CsiaVal) (hp : CsiaHeap)
    (jh : Jvm.JvmHeap CsiaExt) :
    Jvm.runJvm csiaHooks 10 Equivalence_access_hash_jd_prog
      (csiaInitState [(0, self), (1, .null)] hp jh) =
    some (.i32 0) := rfl

theorem csia_equivalence_access_hash_nonnull_equiv (self : CsiaVal) (id : Nat) (h : UInt32)
    (hp : CsiaHeap) (jh : Jvm.JvmHeap CsiaExt) :
    Jvm.runJvm csiaHooks 10 Equivalence_access_hash_jd_prog
      (csiaInitState [(0, self), (1, .ext (.obj id h))] hp jh) =
    some (.i32 h) := rfl

/-! ### Group 2: `GameOfLifeAlgorithm` and `$computeGenerationsWithStep$1` (6 programs) -/

theorem csia_gameOfLifeAlgorithm_computeGenerationsWithStep_equiv
    (algId csId : Nat) (step : UInt32) (hp : CsiaHeap) :
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 25 GameOfLifeAlgorithm_computeGenerationsWithStep_prog
        (csiaInitState [(0, .ext (.algo algId)), (1, .ext (.cellState csId)), (2, .i32 step)] hp {}) =
        some (.ext (.flow 0), endSt) ∧
      csiaGetField? endSt.jvmHeap 0 "$originalCellState" = some (.ext (.cellState csId)) ∧
      csiaGetField? endSt.jvmHeap 0 "this$0" = some (.ext (.algo algId)) ∧
      csiaGetField? endSt.jvmHeap 0 "$step" = some (.i32 step) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem csia_gameOfLifeAlgorithm_access_computeGenerationsWithStep_equiv
    (self : CsiaVal) (csId : Nat) (step : UInt32) (hp : CsiaHeap) (jh : Jvm.JvmHeap CsiaExt) :
    Jvm.runJvm csiaHooks 10 GameOfLifeAlgorithm_access_computeGenerationsWithStep_jd_prog
      (csiaInitState [(0, self), (1, .ext (.cellState csId)), (2, .i32 step)] hp jh) =
    some (.ext (.flow (hp.flowFn csId step))) := rfl

theorem csia_gameOfLifeAlgorithm_computeGenerationsWithStep_1_init_equiv
    (csId algId contId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsGameOfLifeSteps1 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 20 GameOfLifeAlgorithm_computeGenerationsWithStep_1_init_prog
        (csiaInitState
          [(0, .heapRef selfAddr), (1, .ext (.cellState csId)), (2, .ext (.algo algId)),
           (3, .i32 step), (4, .ext (.continuation contId))] hp jh) =
        some (.unit, endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$originalCellState" = some (.ext (.cellState csId)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "this$0" = some (.ext (.algo algId)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$step" = some (.i32 step) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

private def csiaSteps1Heap (origCs algId : Nat) (step : UInt32) (l0 l1 : CsiaVal)
    (lbl : UInt32) : Jvm.JvmHeap CsiaExt :=
  { objects := #[.instance csiaClsGameOfLifeSteps1
      [("label", .i32 lbl), ("L$1", l1), ("L$0", l0),
       ("$originalCellState", .ext (.cellState origCs)),
       ("this$0", .ext (.algo algId)), ("$step", .i32 step)]] }

private theorem csia_steps1_invokeSuspend_loop :
    ∀ (n extra : Nat) (fcId origCs curCs algId : Nat) (step : UInt32)
      (emitted : List Nat) (f : Nat → UInt32 → Nat)
      (locs : Nat → CsiaVal) (l1 : CsiaVal) (lbl : UInt32) (hp : CsiaHeap),
      locs 0 = .heapRef 0 →
      locs 2 = .ext (.flowCollector fcId) →
      locs 3 = .ext (.cellState curCs) →
      locs 5 = .ext .suspended →
      hp.activeSteps = n →
      hp.emitted = emitted →
      hp.nextGenFn = f →
      hp.suspendOnCompute = false →
      hp.suspendOnEmit = false →
      ∃ endSt,
        Jvm.runJvmRes csiaHooks (52 * n + 10 + extra)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨14, [], locs, csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) l1 lbl, hp⟩ =
          some (.ext .unitObj, endSt) ∧
        endSt.heap.emitted = emitted ++ csiaIterStepN f step n curCs
  | 0, extra, fcId, origCs, curCs, algId, step, emitted, f, locs, l1, lbl, hp,
      h0, _, _, _, hact, hem, _, _, _ => by
    let jh0 := csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) l1 lbl
    have hfuel : 52 * 0 + 10 + extra = extra + 10 := by omega
    rw [hfuel]
    have h14_16 :
        Jvm.runJvmRes csiaHooks (extra + 10)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨14, [], locs, jh0, hp⟩ =
        Jvm.runJvmRes csiaHooks (extra + 8)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨16, [], Jvm.setLocal locs 4 (.i32 0), jh0, hp⟩ := rfl
    rw [h14_16]
    let locs1 := Jvm.setLocal locs 4 (.i32 0)
    have hl0 : locs1 0 = .heapRef 0 := by simp [locs1, Jvm.setLocal, h0]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    have h17_19 :
        Jvm.runJvmRes csiaHooks (extra + 7)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨17, [.heapRef 0], locs1, jh0, hp⟩ =
        Jvm.runJvmRes csiaHooks (extra + 5)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨19, [.ext (.coroutineCtx 0)], locs1, jh0, hp⟩ := rfl
    rw [h17_19]
    have hisActive :
        Jvm.stepInstr csiaHooks
          (.invokestatic "kotlinx/coroutines/JobKt" "isActive" "(Lkotlin/coroutines/CoroutineContext;)Z")
          ⟨19, [.ext (.coroutineCtx 0)], locs1, jh0, hp⟩ =
        Sum.inl (some ⟨20, [.i32 0], locs1, jh0, hp⟩) := by
      change csiaHooks.stepInvokeStatic ⟨19, [.ext (.coroutineCtx 0)], locs1, jh0, hp⟩
        "kotlinx/coroutines/JobKt" "isActive" "(Lkotlin/coroutines/CoroutineContext;)Z" = _
      unfold csiaHooks
      apply mkSimpleHooks_stepInvokeStatic_some (args := [.ext (CsiaExt.coroutineCtx 0)]) (rest := [])
        (ret := .i32 0)
      · rfl
      · change csiaIsActiveStep jh0 hp = _
        unfold csiaIsActiveStep; rw [hact]
    rw [csia_runRes_nonbranch (by rfl) rfl hisActive]
    have hf2 : extra + 4 = (extra + 1) + 3 := by omega
    rw [hf2]
    refine ⟨_, rfl, ?_⟩
    simp [hem, csiaIterStepN]
  | n + 1, extra, fcId, origCs, curCs, algId, step, emitted, f, locs, l1, lbl, hp,
      h0, h2, h3, h5, hact, hem, hfn, hsc, hse => by
    let jh0 := csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) l1 lbl
    have hfuel : 52 * (n + 1) + 10 + extra = (52 * n + 10 + (extra + 1)) + 51 := by omega
    rw [hfuel]
    let locs1 := Jvm.setLocal locs 4 (.i32 0)
    have hl0 : locs1 0 = .heapRef 0 := by simp [locs1, Jvm.setLocal, h0]
    have hl2 : locs1 2 = .ext (.flowCollector fcId) := by simp [locs1, Jvm.setLocal, h2]
    have hl3 : locs1 3 = .ext (.cellState curCs) := by simp [locs1, Jvm.setLocal, h3]
    have hl5 : locs1 5 = .ext .suspended := by simp [locs1, Jvm.setLocal, h5]
    have h14_16 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 51)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨14, [], locs, jh0, hp⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 49)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨16, [], locs1, jh0, hp⟩ := rfl
    rw [h14_16]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    have h17_19 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 48)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨17, [.heapRef 0], locs1, jh0, hp⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 46)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨19, [.ext (.coroutineCtx 0)], locs1, jh0, hp⟩ := rfl
    rw [h17_19]
    let hp1 : CsiaHeap := { hp with activeSteps := n }
    have hisActive :
        Jvm.stepInstr csiaHooks
          (.invokestatic "kotlinx/coroutines/JobKt" "isActive" "(Lkotlin/coroutines/CoroutineContext;)Z")
          ⟨19, [.ext (.coroutineCtx 0)], locs1, jh0, hp⟩ =
        Sum.inl (some ⟨20, [.i32 1], locs1, jh0, hp1⟩) := by
      change csiaHooks.stepInvokeStatic ⟨19, [.ext (.coroutineCtx 0)], locs1, jh0, hp⟩
        "kotlinx/coroutines/JobKt" "isActive" "(Lkotlin/coroutines/CoroutineContext;)Z" = _
      unfold csiaHooks
      apply mkSimpleHooks_stepInvokeStatic_some (args := [.ext (CsiaExt.coroutineCtx 0)]) (rest := [])
        (ret := .i32 1)
      · rfl
      · change csiaIsActiveStep jh0 hp = _
        unfold csiaIsActiveStep; rw [hact]
    rw [csia_runRes_nonbranch (by rfl) rfl hisActive]
    have h20_21 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 45)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨20, [.i32 1], locs1, jh0, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 44)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨21, [], locs1, jh0, hp1⟩ := rfl
    rw [h20_21]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    have h22_23 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 43)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨22, [.heapRef 0], locs1, jh0, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 42)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨23, [.ext (.algo algId)], locs1, jh0, hp1⟩ := rfl
    rw [h22_23]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl3)]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    have h25_26 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 40)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨25, [.heapRef 0, .ext (.cellState curCs), .ext (.algo algId)], locs1, jh0, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 39)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨26, [.i32 step, .ext (.cellState curCs), .ext (.algo algId)], locs1, jh0, hp1⟩ := rfl
    rw [h25_26]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    have h27_28 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 38)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨27, [.heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)], locs1, jh0, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 37)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨28, [.heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)], locs1, jh0, hp1⟩ := rfl
    rw [h27_28]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2)]
    let jh0a : Jvm.JvmHeap CsiaExt :=
      { objects := #[.instance csiaClsGameOfLifeSteps1
          [("L$0", .ext (.flowCollector fcId)), ("label", .i32 lbl), ("L$1", l1),
           ("$originalCellState", .ext (.cellState origCs)),
           ("this$0", .ext (.algo algId)), ("$step", .i32 step)]] }
    have h30_31 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 35)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨30, [.ext (.flowCollector fcId), .heapRef 0, .heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)],
            locs1, jh0, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 34)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨31, [.heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)],
            locs1, jh0a, hp1⟩ := rfl
    rw [h30_31]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl3)]
    let jh0b : Jvm.JvmHeap CsiaExt :=
      { objects := #[.instance csiaClsGameOfLifeSteps1
          [("L$1", .null), ("L$0", .ext (.flowCollector fcId)), ("label", .i32 lbl),
           ("$originalCellState", .ext (.cellState origCs)),
           ("this$0", .ext (.algo algId)), ("$step", .i32 step)]] }
    let jh1 := csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) .null 1
    have h33_35 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 32)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨33, [.ext (.cellState curCs), .heapRef 0, .heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)],
            locs1, jh0a, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 30)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨35, [.heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)],
            locs1, jh0b, hp1⟩ := rfl
    rw [h33_35]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl0)]
    have h36_38 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 29)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨36, [.heapRef 0, .heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)],
            locs1, jh0b, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 27)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨38, [.heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)],
            locs1, jh1, hp1⟩ := rfl
    rw [h36_38]
    let nxtCs := f curCs step
    have hcompute :
        Jvm.stepInstr csiaHooks
          (.invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
            "computeGenerationWithStep"
            "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          ⟨38, [.heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)], locs1, jh1, hp1⟩ =
        Sum.inl (some ⟨39, [.ext (.cellState nxtCs)], locs1, jh1, hp1⟩) := by
      change csiaHooks.stepInvokeInterface
        ⟨38, [.heapRef 0, .i32 step, .ext (.cellState curCs), .ext (.algo algId)], locs1, jh1, hp1⟩
        "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm" "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
      unfold csiaHooks
      apply mkSimpleHooks_stepInvokeInterface_some
        (args := [.ext (CsiaExt.algo algId), .ext (CsiaExt.cellState curCs), .i32 step, .heapRef 0])
        (rest := []) (ret := .ext (CsiaExt.cellState nxtCs))
      · rfl
      · change csiaComputeStep jh1 hp1 curCs step = _
        unfold csiaComputeStep
        have hsc1 : hp1.suspendOnCompute = false := hsc
        have hfn1 : hp1.nextGenFn = f := hfn
        rw [hsc1, hfn1]; rfl
    rw [csia_runRes_nonbranch (by rfl) rfl hcompute]
    have h39_40 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 26)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨39, [.ext (.cellState nxtCs)], locs1, jh1, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 25)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨40, [.ext (.cellState nxtCs), .ext (.cellState nxtCs)], locs1, jh1, hp1⟩ := rfl
    rw [h39_40]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl5)]
    let locs2 := Jvm.setLocal locs1 3 (.ext (.cellState nxtCs))
    have h41_51 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 24)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨41, [.ext .suspended, .ext (.cellState nxtCs), .ext (.cellState nxtCs)], locs1, jh1, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 21)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨51, [], locs2, jh1, hp1⟩ := rfl
    rw [h41_51]
    have hl2_0 : locs2 0 = .heapRef 0 := by simp [locs2, Jvm.setLocal, hl0]
    have hl2_2 : locs2 2 = .ext (.flowCollector fcId) := by simp [locs2, Jvm.setLocal, hl2]
    have hl2_3 : locs2 3 = .ext (.cellState nxtCs) := by simp [locs2, Jvm.setLocal]
    have hl2_5 : locs2 5 = .ext .suspended := by simp [locs2, Jvm.setLocal, hl5]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_2)]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_3)]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_0)]
    have h54_55 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 18)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨54, [.heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)], locs2, jh1, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 17)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨55, [.heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)], locs2, jh1, hp1⟩ := rfl
    rw [h54_55]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_0)]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_2)]
    let jh1a : Jvm.JvmHeap CsiaExt :=
      { objects := #[.instance csiaClsGameOfLifeSteps1
          [("L$0", .ext (.flowCollector fcId)), ("label", .i32 1), ("L$1", .null),
           ("$originalCellState", .ext (.cellState origCs)),
           ("this$0", .ext (.algo algId)), ("$step", .i32 step)]] }
    have h57_58 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 15)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨57, [.ext (.flowCollector fcId), .heapRef 0, .heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)],
            locs2, jh1, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 14)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨58, [.heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)],
            locs2, jh1a, hp1⟩ := rfl
    rw [h57_58]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_0)]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_3)]
    let jh1b : Jvm.JvmHeap CsiaExt :=
      { objects := #[.instance csiaClsGameOfLifeSteps1
          [("L$1", .ext (.cellState nxtCs)), ("L$0", .ext (.flowCollector fcId)), ("label", .i32 1),
           ("$originalCellState", .ext (.cellState origCs)),
           ("this$0", .ext (.algo algId)), ("$step", .i32 step)]] }
    let jh2 := csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) (.ext (.cellState nxtCs)) 2
    have h60_61 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 12)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨60, [.ext (.cellState nxtCs), .heapRef 0, .heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)],
            locs2, jh1a, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 11)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨61, [.heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)],
            locs2, jh1b, hp1⟩ := rfl
    rw [h60_61]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_0)]
    have h62_64 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 10)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨62, [.heapRef 0, .heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)],
            locs2, jh1b, hp1⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 8)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨64, [.heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)],
            locs2, jh2, hp1⟩ := rfl
    rw [h62_64]
    let hp2 : CsiaHeap := { hp1 with emitted := emitted ++ [nxtCs] }
    have hemit :
        Jvm.stepInstr csiaHooks
          (.invokeinterface "kotlinx/coroutines/flow/FlowCollector" "emit"
            "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          ⟨64, [.heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)], locs2, jh2, hp1⟩ =
        Sum.inl (some ⟨65, [.ext .unitObj], locs2, jh2, hp2⟩) := by
      change csiaHooks.stepInvokeInterface
        ⟨64, [.heapRef 0, .ext (.cellState nxtCs), .ext (.flowCollector fcId)], locs2, jh2, hp1⟩
        "kotlinx/coroutines/flow/FlowCollector" "emit"
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
      unfold csiaHooks
      apply mkSimpleHooks_stepInvokeInterface_some
        (args := [.ext (CsiaExt.flowCollector fcId), .ext (CsiaExt.cellState nxtCs), .heapRef 0])
        (rest := []) (ret := .ext CsiaExt.unitObj)
      · rfl
      · change csiaEmitStep jh2 hp1 nxtCs = _
        unfold csiaEmitStep
        have hse1 : hp1.suspendOnEmit = false := hse
        have hem1 : hp1.emitted = emitted := hem
        simp only [hse1, hem1, Bool.false_eq_true, ↓reduceIte, hp2]
    rw [csia_runRes_nonbranch (by rfl) rfl hemit]
    have h65_66 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 7)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨65, [.ext .unitObj], locs2, jh2, hp2⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 6)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨66, [.ext .unitObj, .ext .unitObj], locs2, jh2, hp2⟩ := rfl
    rw [h65_66]
    rw [csia_runRes_nonbranch (by rfl) rfl (csia_step_aload hl2_5)]
    have h67_14 :
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 5)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨67, [.ext .suspended, .ext .unitObj, .ext .unitObj], locs2, jh2, hp2⟩ =
        Jvm.runJvmRes csiaHooks ((52 * n + 10 + (extra + 1)) + 2)
          GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          ⟨14, [], locs2, jh2, hp2⟩ := rfl
    rw [h67_14]
    have hfuel' : (52 * n + 10 + (extra + 1)) + 2 = 52 * n + 10 + (extra + 3) := by omega
    rw [hfuel']
    obtain ⟨endSt, hrun, hemEnd⟩ :=
      csia_steps1_invokeSuspend_loop n (extra + 3) fcId origCs nxtCs algId step
        (emitted ++ [nxtCs]) f locs2 (.ext (.cellState nxtCs)) 2 hp2
        hl2_0 hl2_2 hl2_3 hl2_5 rfl rfl hfn hsc hse
    refine ⟨endSt, hrun, ?_⟩
    rw [hemEnd]
    simp [csiaIterStepN, nxtCs, List.append_assoc]

theorem csia_gameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_equiv
    (n fcId origCs algId : Nat) (step : UInt32) (hp : CsiaHeap)
    (hact : hp.activeSteps = n) (hem : hp.emitted = [])
    (hsc : hp.suspendOnCompute = false) (hse : hp.suspendOnEmit = false) :
    ∃ endSt,
      Jvm.runJvmRes csiaHooks (52 * n + 25)
        GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
        (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp
          (csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) .null 0)) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emitted = csiaIterStepN hp.nextGenFn step n origCs := by
  let jh0 := csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) .null 0
  let st0 := csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh0
  let locs0 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.ext (.flowCollector fcId)))
    5 (.ext .suspended)) 3 (.ext (.cellState origCs))
  have hfuel : 52 * n + 25 = (52 * n + 10 + 1) + 14 := by omega
  change ∃ endSt, Jvm.runJvmRes csiaHooks (52 * n + 25)
    GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog st0 = _ ∧ _
  rw [hfuel]
  have hpre :
      Jvm.runJvmRes csiaHooks ((52 * n + 10 + 1) + 14)
        GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog st0 =
      Jvm.runJvmRes csiaHooks (52 * n + 10 + 1)
        GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
        ⟨14, [], locs0, jh0, hp⟩ := rfl
  rw [hpre]
  obtain ⟨endSt, hrun, hemEnd⟩ :=
    csia_steps1_invokeSuspend_loop n 1 fcId origCs origCs algId step [] hp.nextGenFn locs0 .null 0 hp
      rfl rfl rfl rfl hact hem rfl hsc hse
  exact ⟨endSt, hrun, by simpa using hemEnd⟩

theorem csia_gameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_invalidLabel_throws
    (fcId origCs algId : Nat) (step : UInt32) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 20
        GameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
        (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp
          (csiaSteps1Heap origCs algId step (.ext (.flowCollector fcId)) .null 3)) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/IllegalStateException" []) :=
  ⟨1, _, rfl, rfl⟩

theorem csia_gameOfLifeAlgorithm_computeGenerationsWithStep_1_create_equiv
    (csId algId fcId contId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsGameOfLifeSteps1
        [("$originalCellState", .ext (.cellState csId)),
         ("this$0", .ext (.algo algId)), ("$step", .i32 step)])
    ∃ newAddr endSt,
      Jvm.runJvmRes csiaHooks 25 GameOfLifeAlgorithm_computeGenerationsWithStep_1_create_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.flowCollector fcId)),
          (2, .ext (.continuation contId))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      csiaGetField? endSt.jvmHeap newAddr "L$0" = some (.ext (.flowCollector fcId)) ∧
      csiaGetField? endSt.jvmHeap newAddr "$originalCellState" = some (.ext (.cellState csId)) ∧
      csiaGetField? endSt.jvmHeap newAddr "this$0" = some (.ext (.algo algId)) ∧
      csiaGetField? endSt.jvmHeap newAddr "$step" = some (.i32 step) :=
  ⟨1, _, rfl, rfl, rfl, rfl, rfl⟩

theorem csia_gameOfLifeAlgorithm_computeGenerationsWithStep_1_invoke_equiv
    (csId algId fcId contId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsGameOfLifeSteps1
        [("$originalCellState", .ext (.cellState csId)),
         ("this$0", .ext (.algo algId)), ("$step", .i32 step)])
    Jvm.runJvm csiaHooks 15 GameOfLifeAlgorithm_computeGenerationsWithStep_1_invoke_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.flowCollector fcId)),
        (2, .ext (.continuation contId))] hp jh) =
    some (.ext (.opaqueVal (hp.invokeSuspendFn 1))) := rfl

theorem csia_gameOfLifeAlgorithm_computeGenerationsWithStep_1_invoke_1_equiv
    (fcId contId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsGameOfLifeSteps1 [])
    Jvm.runJvm csiaHooks 15 GameOfLifeAlgorithm_computeGenerationsWithStep_1_invoke_1_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.flowCollector fcId)),
        (2, .ext (.continuation contId))] hp jh) =
    some (.ext (.opaqueVal (hp.invokeFn selfAddr))) := rfl

/-! ### Group 3: `NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2` (5 programs) -/

theorem csia_naiveAlgorithm_computeGenerationWithStep_2_init_equiv
    (algId csId contId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsNaiveStep2 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 20 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_init_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.naiveAlgo algId)),
          (2, .ext (.cellState csId)), (3, .i32 step), (4, .ext (.continuation contId))] hp jh) =
        some (.unit, endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "this$0" = some (.ext (.naiveAlgo algId)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$cellState" = some (.ext (.cellState csId)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$step" = some (.i32 step) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem csia_naiveAlgorithm_computeGenerationWithStep_2_invokeSuspend_equiv
    (algId csId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsNaiveStep2
        [("label", .i32 0), ("this$0", .ext (.naiveAlgo algId)),
         ("$cellState", .ext (.cellState csId)), ("$step", .i32 step)])
    Jvm.runJvm csiaHooks 20 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext .unitObj)] hp jh) =
    some (.ext (.cellState (hp.naiveStepFn algId csId step))) := rfl

theorem csia_naiveAlgorithm_computeGenerationWithStep_2_invokeSuspend_invalidLabel_throws
    (algId csId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsNaiveStep2
        [("label", .i32 1), ("this$0", .ext (.naiveAlgo algId)),
         ("$cellState", .ext (.cellState csId)), ("$step", .i32 step)])
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 20
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext .unitObj)] hp jh) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/IllegalStateException" []) :=
  ⟨1, _, rfl, rfl⟩

theorem csia_naiveAlgorithm_computeGenerationWithStep_2_create_equiv
    (algId csId scopeId contId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsNaiveStep2
        [("this$0", .ext (.naiveAlgo algId)),
         ("$cellState", .ext (.cellState csId)), ("$step", .i32 step)])
    ∃ newAddr endSt,
      Jvm.runJvmRes csiaHooks 20 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_create_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      csiaGetField? endSt.jvmHeap newAddr "this$0" = some (.ext (.naiveAlgo algId)) ∧
      csiaGetField? endSt.jvmHeap newAddr "$cellState" = some (.ext (.cellState csId)) ∧
      csiaGetField? endSt.jvmHeap newAddr "$step" = some (.i32 step) :=
  ⟨1, _, rfl, rfl, rfl, rfl⟩

theorem csia_naiveAlgorithm_computeGenerationWithStep_2_invoke_equiv
    (algId csId scopeId contId : Nat) (step : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsNaiveStep2
        [("this$0", .ext (.naiveAlgo algId)),
         ("$cellState", .ext (.cellState csId)), ("$step", .i32 step)])
    Jvm.runJvm csiaHooks 15 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invoke_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh) =
    some (.ext (.opaqueVal (hp.invokeSuspendFn 1))) := rfl

theorem csia_naiveAlgorithm_computeGenerationWithStep_2_invoke_1_equiv
    (scopeId contId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsNaiveStep2 [])
    Jvm.runJvm csiaHooks 15 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invoke_1_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] hp jh) =
    some (.ext (.opaqueVal (hp.invokeFn selfAddr))) := rfl

/-! ### Group 4: `CellState$Companion` (3 programs) -/

theorem csia_cellState_companion_init_equiv (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsCellStateCompanion [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 10 CellState_Companion_init_prog
        (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
        some (.unit, endSt) :=
  ⟨_, rfl⟩

theorem csia_cellState_companion_serializer_equiv (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsCellStateCompanion [])
    Jvm.runJvm csiaHooks 10 CellState_Companion_serializer_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.ext .serializer) := rfl

theorem csia_cellState_companion_init_1_equiv (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsCellStateCompanion [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 10 CellState_Companion_init_1_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .null)] hp jh) =
        some (.unit, endSt) :=
  ⟨_, rfl⟩

/-! ### Group 5: `FlatHashLifeCellState$aliveCells$1` & `getAliveCellsInWindow$$inlined$Iterable$1` (19 programs) -/

theorem csia_flatAliveCells_1_init_equiv (aid : Nat) (rootId : UInt32) (off pop : UInt64)
    (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsFlatAliveCells1 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 20 FlatHashLifeCellState_aliveCells_1_init_prog
        (csiaInitState [(0, .heapRef selfAddr),
          (1, .ext (.flatCellState aid rootId off pop))] hp jh) =
        some (.unit, endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "this$0" =
        some (.ext (.flatCellState aid rootId off pop)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "size" =
        some (.i32 (if pop ≤ 2147483647 then pop else 2147483647).toUInt32) :=
  ⟨_, rfl, rfl, rfl⟩

theorem csia_flatAliveCells_1_getSize_equiv (sz : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatAliveCells1 [("size", .i32 sz)])
    Jvm.runJvm csiaHooks 10 FlatHashLifeCellState_aliveCells_1_getSize_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.i32 sz) := rfl

theorem csia_flatAliveCells_1_contains_equiv (aid : Nat) (rootId : UInt32) (off pop coord : UInt64)
    (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatAliveCells1 [("this$0", .ext (.flatCellState aid rootId off pop))])
    Jvm.runJvm csiaHooks 10 FlatHashLifeCellState_aliveCells_1_contains_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .i64 coord)] hp jh) =
    some (.i32 (if hp.flatContainsFn aid coord then 1 else 0)) := rfl

private theorem csia_flatAliveCells_1_containsAll_loop :
    ∀ (rem : List UInt64) (extra aid : Nat) (rootId : UInt32) (off pop : UInt64)
      (locs : Nat → CsiaVal) (jh : Jvm.JvmHeap CsiaExt) (hp : CsiaHeap),
      locs 3 = .ext (.flatCellState aid rootId off pop) →
      locs 5 = .ext (.offsetIter 0) →
      csiaGetIterElems hp 0 = rem →
      Jvm.runJvm csiaHooks (18 * rem.length + 10 + extra)
        FlatHashLifeCellState_aliveCells_1_containsAll_prog
        ⟨20, [], locs, jh, hp⟩ =
      some (.i32 (if rem.all (hp.flatContainsFn aid) then 1 else 0))
  | [], extra, aid, _, _, _, locs, jh, hp, _, h5, hiter => by
    dsimp only [List.length, List.all_nil]
    have hf : 18 * 0 + 10 + extra = (extra + 7) + 3 := by omega
    rw [hf]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h5)]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_hasNext hiter)]
    rw [csia_run_ifeq_zero (by rfl) rfl rfl]
    rw [show extra + 7 = (extra + 5) + 2 by omega]
    rfl
  | x :: rest, extra, aid, rootId, off, pop, locs, jh, hp, h3, h5, hiter => by
    have hf : 18 * (x :: rest).length + 10 + extra = (18 * rest.length + 10 + (extra + 2)) + 16 := by
      simp; omega
    rw [hf]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h5)]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_hasNext hiter)]
    dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    rw [csia_run_ifeq_nonzero (by rfl) rfl rfl]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h5)]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_next hiter)]
    let hp1 := csiaSetIterElems hp 0 rest
    let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 6 (.ext (.boxedOffset x))) 7 (.i64 x)) 9 (.i32 0)
    have h25_32 :
        Jvm.runJvm csiaHooks ((18 * rest.length + 10 + (extra + 2)) + 11)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨25, [.ext (.boxedOffset x)], locs, jh, hp1⟩ =
        Jvm.runJvm csiaHooks ((18 * rest.length + 10 + (extra + 2)) + 4)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨32, [], locs1, jh, hp1⟩ := rfl
    rw [h25_32]
    have hl3 : locs1 3 = .ext (.flatCellState aid rootId off pop) := by
      simp [locs1, Jvm.setLocal, h3]
    have hl5 : locs1 5 = .ext (.offsetIter 0) := by
      simp [locs1, Jvm.setLocal, h5]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload hl3)]
    have h33_35 :
        Jvm.runJvm csiaHooks ((18 * rest.length + 10 + (extra + 2)) + 3)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨33, [.ext (.flatCellState aid rootId off pop)], locs1, jh, hp1⟩ =
        Jvm.runJvm csiaHooks ((18 * rest.length + 10 + (extra + 2)) + 1)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨35, [.i32 (if hp.flatContainsFn aid x then 1 else 0)], locs1, jh, hp1⟩ := rfl
    rw [h33_35]
    cases hc : hp.flatContainsFn aid x with
    | false =>
      simp only [List.all_cons, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [csia_run_ifne_zero (by rfl) rfl rfl]
      dsimp only
      rw [show 18 * rest.length + 10 + (extra + 2) = (18 * rest.length + 9 + extra) + 3 by omega]
      rfl
    | true =>
      simp only [List.all_cons, hc, Bool.true_and, ↓reduceIte]
      rw [csia_run_ifne_nonzero (by rfl) rfl rfl]
      dsimp only
      have hiter1 : csiaGetIterElems hp1 0 = rest := by
        simp [hp1, csiaGetIterElems, csiaSetIterElems]
      simpa [hp1, csiaSetIterElems] using
        csia_flatAliveCells_1_containsAll_loop rest (extra + 2) aid rootId off pop locs1 jh hp1
          hl3 hl5 hiter1

theorem csia_flatAliveCells_1_containsAll_equiv (aid : Nat) (rootId : UInt32) (off pop : UInt64)
    (elems : List UInt64) (hp : CsiaHeap) (hni : hp.nextIterId = 0) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatAliveCells1 [("this$0", .ext (.flatCellState aid rootId off pop))])
    Jvm.runJvm csiaHooks (18 * elems.length + 35) FlatHashLifeCellState_aliveCells_1_containsAll_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.offsetColl elems))] hp jh) =
    some (.i32 (if elems.all (hp.flatContainsFn aid) then 1 else 0)) := by
  dsimp only
  let jh0 : Jvm.JvmHeap CsiaExt :=
    { objects := #[.instance csiaClsFlatAliveCells1
        [("this$0", .ext (.flatCellState aid rootId off pop))]] }
  cases elems with
  | nil =>
    let st0 := csiaInitState [(0, .heapRef 0), (1, .ext (.offsetColl []))] hp jh0
    let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.ext (.offsetColl [])))
      3 (.ext (.flatCellState aid rootId off pop))) 4 (.i32 0)
    change Jvm.runJvm csiaHooks (18 * [].length + 35)
      FlatHashLifeCellState_aliveCells_1_containsAll_prog st0 = _
    dsimp only [List.length, List.all_nil]
    have hpre :
        Jvm.runJvm csiaHooks (18 * 0 + 35)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog st0 =
        Jvm.runJvm csiaHooks 21
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨14, [.i32 1], locs1, jh0, hp⟩ := rfl
    rw [hpre]
    rw [csia_run_ifeq_nonzero (by rfl) rfl rfl]
    rfl
  | cons x rest =>
    let st0 := csiaInitState [(0, .heapRef 0), (1, .ext (.offsetColl (x :: rest)))] hp jh0
    let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.ext (.offsetColl (x :: rest))))
      3 (.ext (.flatCellState aid rootId off pop))) 4 (.i32 0)
    have hfuel : 18 * (x :: rest).length + 35 = (18 * (x :: rest).length + 10 + 7) + 18 := by
      omega
    change Jvm.runJvm csiaHooks (18 * (x :: rest).length + 35)
      FlatHashLifeCellState_aliveCells_1_containsAll_prog st0 = _
    rw [hfuel]
    have hpre :
        Jvm.runJvm csiaHooks ((18 * (x :: rest).length + 10 + 7) + 18)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog st0 =
        Jvm.runJvm csiaHooks ((18 * (x :: rest).length + 10 + 7) + 4)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨14, [.i32 0], locs1, jh0, hp⟩ := rfl
    rw [hpre]
    rw [csia_run_ifeq_zero (by rfl) rfl rfl]
    dsimp only
    have h17_18 :
        Jvm.runJvm csiaHooks ((18 * (x :: rest).length + 10 + 7) + 3)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨17, [], locs1, jh0, hp⟩ =
        Jvm.runJvm csiaHooks ((18 * (x :: rest).length + 10 + 7) + 2)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨18, [.ext (.offsetColl (x :: rest))], locs1, jh0, hp⟩ := rfl
    rw [h17_18]
    let hp1 : CsiaHeap := { hp with iters := (0, x :: rest) :: hp.iters, nextIterId := 1 }
    have hmkIter :
        Jvm.stepInstr csiaHooks
          (.invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;")
          ⟨18, [.ext (.offsetColl (x :: rest))], locs1, jh0, hp⟩ =
        Sum.inl (some ⟨19, [.ext (.offsetIter 0)], locs1, jh0, hp1⟩) := by
      change csiaHooks.stepInvokeInterface ⟨18, [.ext (.offsetColl (x :: rest))], locs1, jh0, hp⟩
        "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" = _
      unfold csiaHooks
      apply mkSimpleHooks_stepInvokeInterface_some (args := [.ext (CsiaExt.offsetColl (x :: rest))])
        (rest := []) (ret := .ext (CsiaExt.offsetIter 0))
      · rfl
      · change csiaMkIterStep jh0 hp (x :: rest) = _
        unfold csiaMkIterStep; rw [hni]
    rw [csia_run_nonbranch (by rfl) rfl hmkIter]
    have h19_20 :
        Jvm.runJvm csiaHooks ((18 * (x :: rest).length + 10 + 7) + 1)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨19, [.ext (.offsetIter 0)], locs1, jh0, hp1⟩ =
        Jvm.runJvm csiaHooks (18 * (x :: rest).length + 10 + 7)
          FlatHashLifeCellState_aliveCells_1_containsAll_prog
          ⟨20, [], Jvm.setLocal locs1 5 (.ext (.offsetIter 0)), jh0, hp1⟩ := rfl
    rw [h19_20]
    exact csia_flatAliveCells_1_containsAll_loop (x :: rest) 7 aid rootId off pop
      (Jvm.setLocal locs1 5 (.ext (.offsetIter 0))) jh0 hp1
      rfl rfl (by simp [hp1, csiaGetIterElems])

theorem csia_flatAliveCells_1_isEmpty_equiv (sz : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatAliveCells1 [("size", .i32 sz)])
    Jvm.runJvm csiaHooks 15 FlatHashLifeCellState_aliveCells_1_isEmpty_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.i32 (if sz == 0 then 1 else 0)) := by
  dsimp only
  let jh0 : Jvm.JvmHeap CsiaExt :=
    { objects := #[.instance csiaClsFlatAliveCells1 [("size", .i32 sz)]] }
  let st0 := csiaInitState [(0, .heapRef 0)] hp jh0
  have h02 :
      Jvm.runJvm csiaHooks 15 FlatHashLifeCellState_aliveCells_1_isEmpty_prog st0 =
      Jvm.runJvm csiaHooks 13 FlatHashLifeCellState_aliveCells_1_isEmpty_prog
        { st0 with pc := 2, stack := [.i32 sz] } := rfl
  change Jvm.runJvm csiaHooks 15 FlatHashLifeCellState_aliveCells_1_isEmpty_prog st0 = _
  rw [h02]
  cases hz : (sz == 0) with
  | true =>
    rw [csia_run_ifne_zero (by rfl) rfl (by rw [csia_isZero_i32, hz])]
    rfl
  | false =>
    rw [csia_run_ifne_nonzero (by rfl) rfl (by rw [csia_isZero_i32, hz])]
    rfl

theorem csia_flatAliveCells_1_iterator_equiv (aid : Nat) (rootId : UInt32) (off pop : UInt64)
    (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatAliveCells1 [("this$0", .ext (.flatCellState aid rootId off pop))])
    ∃ iterAddr endSt,
      Jvm.runJvmRes csiaHooks 35 FlatHashLifeCellState_aliveCells_1_iterator_prog
        (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
        some (.heapRef iterAddr, endSt) ∧
      endSt.jvmHeap.get? iterAddr = some (.instance csiaClsAllCellsIter []) ∧
      endSt.heap.allCellsIterInit =
        some (aid, hp.cursorStartFn aid rootId (off >>> 32).toUInt32 off.toUInt32, pop) :=
  ⟨1, _, rfl, rfl, rfl⟩

theorem csia_flatAliveCells_1_add_throws (self : CsiaVal) (x : UInt64) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        FlatHashLifeCellState_aliveCells_1_add_prog
        (csiaInitState [(0, self), (1, .i64 x)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, .i64 x)] hp

theorem csia_flatAliveCells_1_remove_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        FlatHashLifeCellState_aliveCells_1_remove_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_flatAliveCells_1_addAll_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        FlatHashLifeCellState_aliveCells_1_addAll_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_flatAliveCells_1_removeAll_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        FlatHashLifeCellState_aliveCells_1_removeAll_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_flatAliveCells_1_retainAll_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        FlatHashLifeCellState_aliveCells_1_retainAll_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_flatAliveCells_1_clear_throws (self : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        FlatHashLifeCellState_aliveCells_1_clear_prog
        (csiaInitState [(0, self)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self)] hp

theorem csia_flatAliveCells_1_size_equiv (sz : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatAliveCells1 [("size", .i32 sz)])
    Jvm.runJvm csiaHooks 10 FlatHashLifeCellState_aliveCells_1_size_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.i32 sz) := rfl

theorem csia_flatAliveCells_1_contains_1_nonOffset_equiv (id : Nat) (h : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsFlatAliveCells1 [])
    Jvm.runJvm csiaHooks 15 FlatHashLifeCellState_aliveCells_1_contains_1_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.obj id h))] hp jh) =
    some (.i32 0) := rfl

theorem csia_flatAliveCells_1_contains_1_offset_equiv (aid : Nat) (rootId : UInt32)
    (off pop coord : UInt64) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatAliveCells1 [("this$0", .ext (.flatCellState aid rootId off pop))])
    Jvm.runJvm csiaHooks 15 FlatHashLifeCellState_aliveCells_1_contains_1_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.boxedOffset coord))] hp jh) =
    some (.i32 (if hp.flatContainsFn aid coord then 1 else 0)) := rfl

theorem csia_flatAliveCells_1_add_1_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        FlatHashLifeCellState_aliveCells_1_add_1_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_flatAliveCells_1_toArray_equiv (arrId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsFlatAliveCells1 [])
    Jvm.runJvm csiaHooks 15 FlatHashLifeCellState_aliveCells_1_toArray_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.objArray arrId))] hp jh) =
    some (.ext (.objArray (hp.toArray1Fn selfAddr arrId))) := rfl

theorem csia_flatAliveCells_1_toArray_1_equiv (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsFlatAliveCells1 [])
    Jvm.runJvm csiaHooks 10 FlatHashLifeCellState_aliveCells_1_toArray_1_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.ext (.objArray (hp.toArray0Fn selfAddr))) := rfl

theorem csia_flatWindowIter_1_init_equiv (aid : Nat) (rootId : UInt32) (off pop : UInt64)
    (l t r b : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsFlatWindowIter1 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 15
        FlatHashLifeCellState_getAliveCellsInWindow_buPXSGY__inlined_Iterable_1_init_prog
        (csiaInitState [(0, .heapRef selfAddr),
          (1, .ext (.flatCellState aid rootId off pop)),
          (2, .ext (.intRect l t r b))] hp jh) =
        some (.unit, endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "this$0" =
        some (.ext (.flatCellState aid rootId off pop)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$cellWindow$inlined" =
        some (.ext (.intRect l t r b)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem csia_flatWindowIter_1_iterator_equiv (aid : Nat) (rootId : UInt32) (off pop : UInt64)
    (l t r b : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsFlatWindowIter1
        [("this$0", .ext (.flatCellState aid rootId off pop)),
         ("$cellWindow$inlined", .ext (.intRect l t r b))])
    ∃ iterAddr endSt,
      Jvm.runJvmRes csiaHooks 35
        FlatHashLifeCellState_getAliveCellsInWindow_buPXSGY__inlined_Iterable_1_iterator_prog
        (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
        some (.heapRef iterAddr, endSt) ∧
      endSt.jvmHeap.get? iterAddr = some (.instance csiaClsWindowCellsIter []) ∧
      endSt.heap.windowCellsIterInit =
        some (aid, hp.cursorStartFn aid rootId (off >>> 32).toUInt32 off.toUInt32, l, t, r, b) :=
  ⟨1, _, rfl, rfl, rfl⟩

/-! ### Group 6: `HashLifeCellState$aliveCells$1` & `getAliveCellsInWindow$$inlined$Iterable$1` (19 programs) -/

theorem csia_hashAliveCells_1_init_equiv (mcId : Nat) (off : UInt64) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsHashAliveCells1 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 20 HashLifeCellState_aliveCells_1_init_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.hashCellState mcId off))] hp jh) =
        some (.unit, endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "this$0" = some (.ext (.hashCellState mcId off)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "size" =
        some (.i32 (csiaMacroPop (hp.macroCellLookup mcId)).toUInt32) :=
  ⟨_, rfl, rfl, rfl⟩

theorem csia_hashAliveCells_1_getSize_equiv (sz : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashAliveCells1 [("size", .i32 sz)])
    Jvm.runJvm csiaHooks 10 HashLifeCellState_aliveCells_1_getSize_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.i32 sz) := rfl

theorem csia_hashAliveCells_1_contains_equiv (mcId : Nat) (off coord : UInt64) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashAliveCells1 [("this$0", .ext (.hashCellState mcId off))])
    let d := csiaOffsetMinus coord off
    Jvm.runJvm csiaHooks 25 HashLifeCellState_aliveCells_1_contains_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .i64 coord)] hp jh) =
    some (.i32 (if hp.macroContainsFn (csiaMacroId (hp.macroCellLookup mcId))
      (d >>> 32).toUInt32 d.toUInt32 then 1 else 0)) := rfl

private theorem csia_hashAliveCells_1_containsAll_loop :
    ∀ (rem acc : List UInt64) (extra mcId : Nat) (off : UInt64)
      (mc : CsiaExt) (locs : Nat → CsiaVal) (hp : CsiaHeap),
      locs 3 = .ext (.hashCellState mcId off) →
      locs 6 = .heapRef 1 →
      locs 8 = .ext (.offsetIter 0) →
      locs 13 = .ext mc →
      csiaGetIterElems hp 0 = rem →
      csiaGetListElems hp 1 = acc →
      Jvm.runJvm csiaHooks (25 * rem.length + 15 + extra)
        HashLifeCellState_aliveCells_1_containsAll_prog
        ⟨30, [], locs, csiaHashContainsAllHeap mcId off, hp⟩ =
      some (.i32 (if hp.macroContainsAllFn (csiaMacroId mc)
        (acc ++ rem.map (fun x => csiaOffsetMinus x off)) then 1 else 0))
  | [], acc, extra, mcId, off, mc, locs, hp, _, h6, h8, h13, hiter, hlist => by
    let jh := csiaHashContainsAllHeap mcId off
    dsimp only [List.length, List.map_nil, List.append_nil]
    have hf : 25 * 0 + 15 + extra = (extra + 12) + 3 := by omega
    rw [hf]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h8)]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_hasNext hiter)]
    rw [csia_run_ifeq_zero (by rfl) rfl rfl]
    dsimp only
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h6)]
    have h55_57 :
        Jvm.runJvm csiaHooks (extra + 11) HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨55, [.heapRef 1], locs, jh, hp⟩ =
        Jvm.runJvm csiaHooks (extra + 9) HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨57, [.heapRef 1], locs, jh, hp⟩ := rfl
    rw [h55_57]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h13)]
    have h58_60 :
        Jvm.runJvm csiaHooks (extra + 8) HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨58, [.ext mc, .heapRef 1], locs, jh, hp⟩ =
        Jvm.runJvm csiaHooks (extra + 6) HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨60, [.heapRef 1, .ext mc], locs, jh, hp⟩ := rfl
    rw [h58_60]
    have hcall :
        Jvm.stepInstr csiaHooks
          (.invokestatic "com/alexvanyo/composelife/model/MacroCell_jbKt" "containsAll"
            "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z")
          ⟨60, [.heapRef 1, .ext mc], locs, jh, hp⟩ =
        Sum.inl (some ⟨61, [.i32 (if hp.macroContainsAllFn (csiaMacroId mc) acc then 1 else 0)],
          locs, jh, hp⟩) := by
      change csiaHooks.stepInvokeStatic ⟨60, [.heapRef 1, .ext mc], locs, jh, hp⟩
        "com/alexvanyo/composelife/model/MacroCell_jbKt" "containsAll"
        "(Lcom/alexvanyo/composelife/model/MacroCell;Ljava/util/Collection;)Z" = _
      unfold csiaHooks
      apply mkSimpleHooks_stepInvokeStatic_some (args := [.ext mc, .heapRef 1]) (rest := [])
        (ret := .i32 (if hp.macroContainsAllFn (csiaMacroId mc) acc then 1 else 0))
      · rfl
      · change csiaContainsAllStep jh hp mc 1 = _
        unfold csiaContainsAllStep; rw [hlist]
    rw [csia_run_nonbranch (by rfl) rfl hcall]
    simp only [List.map_nil, List.append_nil]
    rfl
  | x :: rest, acc, extra, mcId, off, mc, locs, hp, h3, h6, h8, h13, hiter, hlist => by
    let jh := csiaHashContainsAllHeap mcId off
    have hf : 25 * (x :: rest).length + 15 + extra = (25 * rest.length + 15 + (extra + 1)) + 24 := by
      simp; omega
    rw [hf]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h8)]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_hasNext hiter)]
    dsimp only [List.isEmpty, Bool.false_eq_true, ↓reduceIte]
    rw [csia_run_ifeq_nonzero (by rfl) rfl rfl]
    dsimp only
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload h8)]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_next hiter)]
    let hp1 := csiaSetIterElems hp 0 rest
    let locs1 := Jvm.setLocal locs 9 (.ext (.boxedOffset x))
    have h35_36 :
        Jvm.runJvm csiaHooks ((25 * rest.length + 15 + (extra + 1)) + 19)
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨35, [.ext (.boxedOffset x)], locs, jh, hp1⟩ =
        Jvm.runJvm csiaHooks ((25 * rest.length + 15 + (extra + 1)) + 18)
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨36, [], locs1, jh, hp1⟩ := rfl
    rw [h35_36]
    have hl1_3 : locs1 3 = .ext (.hashCellState mcId off) := by simp [locs1, Jvm.setLocal, h3]
    have hl1_6 : locs1 6 = .heapRef 1 := by simp [locs1, Jvm.setLocal, h6]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload hl1_6)]
    let locs2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 10 (.i64 x)) 14 (.heapRef 1)) 12 (.i32 0)
    have h37_45 :
        Jvm.runJvm csiaHooks ((25 * rest.length + 15 + (extra + 1)) + 17)
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨37, [.heapRef 1], locs1, jh, hp1⟩ =
        Jvm.runJvm csiaHooks ((25 * rest.length + 15 + (extra + 1)) + 9)
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨45, [.i64 x], locs2, jh, hp1⟩ := rfl
    rw [h37_45]
    have hl2_3 : locs2 3 = .ext (.hashCellState mcId off) := by simp [locs2, Jvm.setLocal, hl1_3]
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_aload hl2_3)]
    have h46_51 :
        Jvm.runJvm csiaHooks ((25 * rest.length + 15 + (extra + 1)) + 8)
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨46, [.ext (.hashCellState mcId off), .i64 x], locs2, jh, hp1⟩ =
        Jvm.runJvm csiaHooks ((25 * rest.length + 15 + (extra + 1)) + 3)
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨51, [.ext (.boxedOffset (csiaOffsetMinus x off)), .heapRef 1], locs2, jh, hp1⟩ := rfl
    rw [h46_51]
    have hlist1 : csiaGetListElems hp1 1 = acc := hlist
    rw [csia_run_nonbranch (by rfl) rfl (csia_step_listAdd hlist1)]
    let hp2 := csiaSetListElems hp1 1 (acc ++ [csiaOffsetMinus x off])
    have h52_30 :
        Jvm.runJvm csiaHooks ((25 * rest.length + 15 + (extra + 1)) + 2)
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨52, [.i32 1], locs2, jh, hp2⟩ =
        Jvm.runJvm csiaHooks (25 * rest.length + 15 + (extra + 1))
          HashLifeCellState_aliveCells_1_containsAll_prog
          ⟨30, [], locs2, jh, hp2⟩ := rfl
    rw [h52_30]
    have hiter2 : csiaGetIterElems hp2 0 = rest := by
      simp [hp2, hp1, csiaGetIterElems, csiaSetIterElems, csiaSetListElems]
    have hlist2 : csiaGetListElems hp2 1 = acc ++ [csiaOffsetMinus x off] := by
      simp [hp2, csiaGetListElems, csiaSetListElems]
    have hrec := csia_hashAliveCells_1_containsAll_loop rest (acc ++ [csiaOffsetMinus x off])
      (extra + 1) mcId off mc locs2 hp2
      hl2_3 (by simp [locs2, locs1, Jvm.setLocal, h6])
      (by simp [locs2, locs1, Jvm.setLocal, h8]) (by simp [locs2, locs1, Jvm.setLocal, h13])
      hiter2 hlist2
    simpa [hp2, hp1, csiaSetListElems, csiaSetIterElems, List.map_cons, List.append_assoc] using hrec

theorem csia_hashAliveCells_1_containsAll_equiv (mcId : Nat) (off : UInt64)
    (elems : List UInt64) (hp : CsiaHeap) (hni : hp.nextIterId = 0) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashAliveCells1 [("this$0", .ext (.hashCellState mcId off))])
    Jvm.runJvm csiaHooks (25 * elems.length + 50) HashLifeCellState_aliveCells_1_containsAll_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.offsetColl elems))] hp jh) =
    some (.i32 (if hp.macroContainsAllFn (csiaMacroId (hp.macroCellLookup mcId))
      (elems.map (fun x => csiaOffsetMinus x off)) then 1 else 0)) := by
  dsimp only
  let jh0 : Jvm.JvmHeap CsiaExt :=
    { objects := #[.instance csiaClsHashAliveCells1 [("this$0", .ext (.hashCellState mcId off))]] }
  let jh1 := csiaHashContainsAllHeap mcId off
  let st0 := csiaInitState [(0, .heapRef 0), (1, .ext (.offsetColl elems))] hp jh0
  let hp1 := csiaSetListElems hp 1 []
  let hp2 : CsiaHeap := { hp1 with iters := (0, elems) :: hp1.iters, nextIterId := 1 }
  have hfuel : 25 * elems.length + 50 = (25 * elems.length + 15 + 5) + 30 := by omega
  change Jvm.runJvm csiaHooks (25 * elems.length + 50)
    HashLifeCellState_aliveCells_1_containsAll_prog st0 = _
  rw [hfuel]
  let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal st0.locals 2 (.ext (.offsetColl elems)))
      3 (.ext (.hashCellState mcId off))) 13 (.ext (hp.macroCellLookup mcId)))
    4 (.i32 0)) 5 (.ext (.offsetColl elems))) 6 (.heapRef 1)) 7 (.i32 0)
  have hpre :
      Jvm.runJvm csiaHooks ((25 * elems.length + 15 + 5) + 30)
        HashLifeCellState_aliveCells_1_containsAll_prog st0 =
      Jvm.runJvm csiaHooks ((25 * elems.length + 15 + 5) + 2)
        HashLifeCellState_aliveCells_1_containsAll_prog
        ⟨28, [.ext (.offsetColl elems)], locs1, jh1, hp1⟩ := rfl
  rw [hpre]
  have hmkIter :
      Jvm.stepInstr csiaHooks
        (.invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;")
        ⟨28, [.ext (.offsetColl elems)], locs1, jh1, hp1⟩ =
      Sum.inl (some ⟨29, [.ext (.offsetIter 0)], locs1, jh1, hp2⟩) := by
    change csiaHooks.stepInvokeInterface ⟨28, [.ext (.offsetColl elems)], locs1, jh1, hp1⟩
      "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" = _
    unfold csiaHooks
    apply mkSimpleHooks_stepInvokeInterface_some (args := [.ext (CsiaExt.offsetColl elems)])
      (rest := []) (ret := .ext (CsiaExt.offsetIter 0))
    · rfl
    · change csiaMkIterStep jh1 hp1 elems = _
      unfold csiaMkIterStep
      have hni1 : hp1.nextIterId = 0 := hni
      rw [hni1]
  rw [csia_run_nonbranch (by rfl) rfl hmkIter]
  have h29_30 :
      Jvm.runJvm csiaHooks ((25 * elems.length + 15 + 5) + 1)
        HashLifeCellState_aliveCells_1_containsAll_prog
        ⟨29, [.ext (.offsetIter 0)], locs1, jh1, hp2⟩ =
      Jvm.runJvm csiaHooks (25 * elems.length + 15 + 5)
        HashLifeCellState_aliveCells_1_containsAll_prog
        ⟨30, [], Jvm.setLocal locs1 8 (.ext (.offsetIter 0)), jh1, hp2⟩ := rfl
  rw [h29_30]
  have hres := csia_hashAliveCells_1_containsAll_loop elems [] 5 mcId off (hp.macroCellLookup mcId)
    (Jvm.setLocal locs1 8 (.ext (.offsetIter 0))) hp2 rfl rfl rfl rfl
    (by simp [hp2, csiaGetIterElems])
    (by simp [hp2, hp1, csiaGetListElems, csiaSetListElems])
  simpa [hp2, hp1, csiaSetListElems] using hres

theorem csia_hashAliveCells_1_isEmpty_equiv (sz : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashAliveCells1 [("size", .i32 sz)])
    Jvm.runJvm csiaHooks 15 HashLifeCellState_aliveCells_1_isEmpty_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.i32 (if sz == 0 then 1 else 0)) := by
  dsimp only
  let jh0 : Jvm.JvmHeap CsiaExt :=
    { objects := #[.instance csiaClsHashAliveCells1 [("size", .i32 sz)]] }
  let st0 := csiaInitState [(0, .heapRef 0)] hp jh0
  have h02 :
      Jvm.runJvm csiaHooks 15 HashLifeCellState_aliveCells_1_isEmpty_prog st0 =
      Jvm.runJvm csiaHooks 13 HashLifeCellState_aliveCells_1_isEmpty_prog
        { st0 with pc := 2, stack := [.i32 sz] } := rfl
  change Jvm.runJvm csiaHooks 15 HashLifeCellState_aliveCells_1_isEmpty_prog st0 = _
  rw [h02]
  cases hz : (sz == 0) with
  | true =>
    rw [csia_run_ifne_zero (by rfl) rfl (by rw [csia_isZero_i32, hz])]
    rfl
  | false =>
    rw [csia_run_ifne_nonzero (by rfl) rfl (by rw [csia_isZero_i32, hz])]
    rfl

theorem csia_hashAliveCells_1_iterator_equiv (mcId : Nat) (off : UInt64) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashAliveCells1 [("this$0", .ext (.hashCellState mcId off))])
    let mc := hp.macroCellLookup mcId
    let side : UInt32 := (1 : UInt32) <<< (csiaMacroLevel mc &&& 31)
    Jvm.runJvm csiaHooks 55 HashLifeCellState_aliveCells_1_iterator_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.ext (.macroIter (csiaMacroId mc) off 0 0 side side)) := by
  dsimp only
  let jh0 : Jvm.JvmHeap CsiaExt :=
    { objects := #[.instance csiaClsHashAliveCells1 [("this$0", .ext (.hashCellState mcId off))]] }
  let st0 := csiaInitState [(0, .heapRef 0)] hp jh0
  let mc := hp.macroCellLookup mcId
  let side : UInt32 := (1 : UInt32) <<< (csiaMacroLevel mc &&& 31)
  have hrun :
      Jvm.runJvm csiaHooks 55 HashLifeCellState_aliveCells_1_iterator_prog st0 =
      some (.ext (.macroIter (csiaMacroId mc) off 0 0
        ((0 : UInt32) + (((UInt64.ofBitVec (side.toBitVec.signExtend 64) <<< 32) |||
          (UInt64.ofBitVec (side.toBitVec.signExtend 64) &&& 4294967295)) >>> 32).toUInt32)
        ((0 : UInt32) + ((UInt64.ofBitVec (side.toBitVec.signExtend 64) <<< 32) |||
          (UInt64.ofBitVec (side.toBitVec.signExtend 64) &&& 4294967295)).toUInt32))) := rfl
  change Jvm.runJvm csiaHooks 55 HashLifeCellState_aliveCells_1_iterator_prog st0 = _
  rw [hrun, i2l_shl32, i2l_and_low32, csia_u64_pack_hi, csia_u64_pack_lo, UInt32.zero_add]

theorem csia_hashAliveCells_1_add_throws (self : CsiaVal) (x : UInt64) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        HashLifeCellState_aliveCells_1_add_prog
        (csiaInitState [(0, self), (1, .i64 x)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, .i64 x)] hp

theorem csia_hashAliveCells_1_remove_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        HashLifeCellState_aliveCells_1_remove_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_hashAliveCells_1_addAll_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        HashLifeCellState_aliveCells_1_addAll_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_hashAliveCells_1_removeAll_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        HashLifeCellState_aliveCells_1_removeAll_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_hashAliveCells_1_retainAll_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        HashLifeCellState_aliveCells_1_retainAll_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_hashAliveCells_1_clear_throws (self : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        HashLifeCellState_aliveCells_1_clear_prog
        (csiaInitState [(0, self)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self)] hp

theorem csia_hashAliveCells_1_size_equiv (sz : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashAliveCells1 [("size", .i32 sz)])
    Jvm.runJvm csiaHooks 10 HashLifeCellState_aliveCells_1_size_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.i32 sz) := rfl

theorem csia_hashAliveCells_1_contains_1_nonOffset_equiv (id : Nat) (h : UInt32) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsHashAliveCells1 [])
    Jvm.runJvm csiaHooks 15 HashLifeCellState_aliveCells_1_contains_1_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.obj id h))] hp jh) =
    some (.i32 0) := rfl

theorem csia_hashAliveCells_1_contains_1_offset_equiv (mcId : Nat) (off coord : UInt64)
    (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashAliveCells1 [("this$0", .ext (.hashCellState mcId off))])
    let d := csiaOffsetMinus coord off
    Jvm.runJvm csiaHooks 15 HashLifeCellState_aliveCells_1_contains_1_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.boxedOffset coord))] hp jh) =
    some (.i32 (if hp.macroContainsFn mcId (d >>> 32).toUInt32 d.toUInt32 then 1 else 0)) := rfl

theorem csia_hashAliveCells_1_add_1_throws (self arg : CsiaVal) (hp : CsiaHeap) :
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 10
        HashLifeCellState_aliveCells_1_add_1_prog
        (csiaInitState [(0, self), (1, arg)] hp {}) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/UnsupportedOperationException" []) :=
  csia_unsupportedOp_throws [(0, self), (1, arg)] hp

theorem csia_hashAliveCells_1_toArray_equiv (arrId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsHashAliveCells1 [])
    Jvm.runJvm csiaHooks 15 HashLifeCellState_aliveCells_1_toArray_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.objArray arrId))] hp jh) =
    some (.ext (.objArray (hp.toArray1Fn selfAddr arrId))) := rfl

theorem csia_hashAliveCells_1_toArray_1_equiv (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsHashAliveCells1 [])
    Jvm.runJvm csiaHooks 10 HashLifeCellState_aliveCells_1_toArray_1_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.ext (.objArray (hp.toArray0Fn selfAddr))) := rfl

theorem csia_hashWindowIter_1_init_equiv (mcId : Nat) (off : UInt64) (l t r b : UInt32)
    (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsHashWindowIter1 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 15
        HashLifeCellState_getAliveCellsInWindow_buPXSGY__inlined_Iterable_1_init_prog
        (csiaInitState [(0, .heapRef selfAddr),
          (1, .ext (.hashCellState mcId off)),
          (2, .ext (.intRect l t r b))] hp jh) =
        some (.unit, endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "this$0" =
        some (.ext (.hashCellState mcId off)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$cellWindow$inlined" =
        some (.ext (.intRect l t r b)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem csia_hashWindowIter_1_iterator_equiv (mcId : Nat) (off : UInt64) (l t r b : UInt32)
    (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsHashWindowIter1
        [("this$0", .ext (.hashCellState mcId off)),
         ("$cellWindow$inlined", .ext (.intRect l t r b))])
    let neg := csiaOffsetNeg off
    let dx := (neg >>> 32).toUInt32
    let dy := neg.toUInt32
    Jvm.runJvm csiaHooks 25
      HashLifeCellState_getAliveCellsInWindow_buPXSGY__inlined_Iterable_1_iterator_prog
      (csiaInitState [(0, .heapRef selfAddr)] hp jh) =
    some (.ext (.macroIter (csiaMacroId (hp.macroCellLookup mcId)) off
      (l + dx) (t + dy) (r + dx) (b + dy))) := rfl

/-! ### Group 7: `MacroCell_jbKt$iterator$1` & `MacroCell_jbKt$yieldLeafNode$1` (7 programs) -/

theorem csia_macroCell_iterator_1_init_equiv
    (thisIter mc : CsiaExt) (l t r b intLvl offDiff : UInt32) (off : UInt64) (contId : Nat)
    (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsMacroIter1 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 30 MacroCell_jbKt_iterator_1_init_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext thisIter),
          (2, .ext (.intRect l t r b)), (3, .i32 intLvl), (4, .ext mc),
          (5, .i64 off), (7, .i32 offDiff), (8, .ext (.continuation contId))] hp jh) =
        some (.unit, endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$this_iterator" = some (.ext thisIter) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$cellWindow" = some (.ext (.intRect l t r b)) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$intLevel" = some (.i32 intLvl) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$macroCell" = some (.ext mc) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$offset" = some (.i64 off) ∧
      csiaGetField? endSt.jvmHeap selfAddr "$offsetDiff" = some (.i32 offDiff) :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def csiaMacroIterHeap (scopeId : Nat) (lbl : UInt32) (thisIter mc : CsiaExt)
    (l t r b intLvl offDiff : UInt32) (off : UInt64) : Jvm.JvmHeap CsiaExt :=
  { objects := #[.instance csiaClsMacroIter1
      [("L$0", .ext (.seqScope scopeId)), ("label", .i32 lbl),
       ("$this_iterator", .ext thisIter), ("$cellWindow", .ext (.intRect l t r b)),
       ("$intLevel", .i32 intLvl), ("$macroCell", .ext mc),
       ("$offset", .i64 off), ("$offsetDiff", .i32 offDiff)]] }

theorem csia_macroCell_iterator_1_invokeSuspend_empty_equiv
    (scopeId id : Nat) (l t r b intLvl offDiff : UInt32) (off : UInt64) (hp : CsiaHeap) :
    let emptyMc := CsiaExt.macroCellOther id 0
    let jh := csiaMacroIterHeap scopeId 0 emptyMc emptyMc l t r b intLvl offDiff off
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 30 MacroCell_jbKt_iterator_1_invokeSuspend_prog
        (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh) =
        some (.ext .unitObj, endSt) := by
  dsimp only
  let emptyMc := CsiaExt.macroCellOther id 0
  let jh := csiaMacroIterHeap scopeId 0 emptyMc emptyMc l t r b intLvl offDiff off
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 csiaHooks 30
    MacroCell_jbKt_iterator_1_invokeSuspend_prog
    (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh) _ rfl rfl⟩

theorem csia_macroCell_iterator_1_invokeSuspend_invalidLabel_throws
    (scopeId id : Nat) (l t r b intLvl offDiff : UInt32) (off : UInt64) (hp : CsiaHeap) :
    let mc := CsiaExt.macroCellOther id 0
    let jh := csiaMacroIterHeap scopeId 9 mc mc l t r b intLvl offDiff off
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers csiaHooks [] (fun _ _ => none) 25
        MacroCell_jbKt_iterator_1_invokeSuspend_prog
        (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance "java/lang/IllegalStateException" []) := by
  dsimp only
  let mc := CsiaExt.macroCellOther id 0
  let jh := csiaMacroIterHeap scopeId 9 mc mc l t r b intLvl offDiff off
  refine ⟨1, _, Jvm.runJvmResWithHandlers_of_fast0 csiaHooks [] (fun _ _ => none) 25
    MacroCell_jbKt_iterator_1_invokeSuspend_prog
    (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh) _ rfl rfl, rfl⟩

theorem csia_macroCell_iterator_1_invokeSuspend_cellNode_equiv
    (scopeId id nw ne sw se : Nat) (off : UInt64) (offDiff : UInt32)
    (hp : CsiaHeap) (hsy : hp.suspendOnYieldAll = false) (hyi : hp.yieldedIters = []) :
    let node := CsiaExt.macroCellNode id 5 1 nw ne sw se
    let jh := csiaMacroIterHeap scopeId 0 node node 0 0 32 32 5 offDiff off
    let negDiff : UInt32 := -offDiff
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 400 MacroCell_jbKt_iterator_1_invokeSuspend_prog
        (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.yieldedIters =
        [(csiaMacroId (hp.macroCellLookup nw), off, 0, 0, 32, 32),
         (csiaMacroId (hp.macroCellLookup ne),
           csiaOffsetPlus off (csiaPackOffset offDiff 0), negDiff, 0, (32 : UInt32) + negDiff, 32),
         (csiaMacroId (hp.macroCellLookup sw),
           csiaOffsetPlus off (csiaPackOffset 0 offDiff), 0, negDiff, 32, (32 : UInt32) + negDiff),
         (csiaMacroId (hp.macroCellLookup se),
           csiaOffsetPlus off (csiaPackOffset offDiff offDiff),
           negDiff, negDiff, (32 : UInt32) + negDiff, (32 : UInt32) + negDiff)] := by
  dsimp only
  let node := CsiaExt.macroCellNode id 5 1 nw ne sw se
  let jh := csiaMacroIterHeap scopeId 0 node node 0 0 32 32 5 offDiff off
  let negDiff : UInt32 := -offDiff
  have h1 :
      (Jvm.runJvmResFast csiaHooks 400 MacroCell_jbKt_iterator_1_invokeSuspend_prog 0
        MacroCell_jbKt_iterator_1_invokeSuspend_prog
        (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)]
          { hp with suspendOnYieldAll := false, yieldedIters := [] } jh)).map
        (fun p => (p.1, p.2.heap.yieldedIters)) =
      some (Jvm.JvmVal.ext CsiaExt.unitObj,
        [(csiaMacroId (hp.macroCellLookup nw), off, (0 : UInt32), (0 : UInt32), (32 : UInt32), (32 : UInt32)),
         (csiaMacroId (hp.macroCellLookup ne),
           csiaOffsetPlus off ((UInt64.ofBitVec (offDiff.toBitVec.signExtend 64) <<< 32) ||| 0),
           (0 : UInt32) + (((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) ||| 0) >>> 32).toUInt32,
           (0 : UInt32) + ((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) ||| 0).toUInt32,
           (32 : UInt32) + (((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) ||| 0) >>> 32).toUInt32,
           (32 : UInt32) + ((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) ||| 0).toUInt32),
         (csiaMacroId (hp.macroCellLookup sw),
           csiaOffsetPlus off (0 ||| offDiff.toUInt64),
           (0 : UInt32) + ((0 ||| negDiff.toUInt64) >>> 32).toUInt32,
           (0 : UInt32) + (0 ||| negDiff.toUInt64).toUInt32,
           (32 : UInt32) + ((0 ||| negDiff.toUInt64) >>> 32).toUInt32,
           (32 : UInt32) + (0 ||| negDiff.toUInt64).toUInt32),
         (csiaMacroId (hp.macroCellLookup se),
           csiaOffsetPlus off
             ((UInt64.ofBitVec (offDiff.toBitVec.signExtend 64) <<< 32) ||| offDiff.toUInt64),
           (0 : UInt32) + (((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) |||
             negDiff.toUInt64) >>> 32).toUInt32,
           (0 : UInt32) + ((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) |||
            negDiff.toUInt64).toUInt32,
           (32 : UInt32) + (((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) |||
                  negDiff.toUInt64) >>> 32).toUInt32,
           (32 : UInt32) + ((UInt64.ofBitVec (negDiff.toBitVec.signExtend 64) <<< 32) |||
                 negDiff.toUInt64).toUInt32)]) := rfl
  have hhp : hp = { hp with suspendOnYieldAll := false, yieldedIters := [] } := by
    cases hp; simp_all
  rw [hhp]
  have hmap := Jvm.runJvmRes_map_of_runJvmResFast0 csiaHooks
    (fun p => (p.1, p.2.heap.yieldedIters)) 400
    MacroCell_jbKt_iterator_1_invokeSuspend_prog _ _ rfl h1
  cases hres : Jvm.runJvmRes csiaHooks 400 MacroCell_jbKt_iterator_1_invokeSuspend_prog
      (csiaInitState [(0, .heapRef 0), (1, .ext .unitObj)]
        { hp with suspendOnYieldAll := false, yieldedIters := [] } jh) with
  | none => simp [hres] at hmap
  | some p =>
    simp only [hres, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
    obtain ⟨hp1, hp2⟩ := hmap
    refine ⟨p.2, by rw [← hp1], ?_⟩
    rw [hp2]
    have h0u64 : (0 : UInt32).toUInt64 = 0 := rfl
    have h0shl : (0 : UInt64) <<< 32 = 0 := rfl
    simp only [i2l_shl32, csiaPackOffset, h0u64, h0shl, csia_u64_or_zero, csia_u64_zero_or,
      csia_u64_shl32_hi, csia_u64_pack_hi, csia_u64_pack_lo, csia_u64_toUInt32,
      UInt32.zero_add]
    have h0lo : ((negDiff.toUInt64 <<< 32).toUInt32) = 0 := by
      simpa [csia_u64_or_zero] using csia_u64_pack_lo negDiff 0
    have h0hi : (negDiff.toUInt64 >>> 32).toUInt32 = 0 := by
      simpa [csia_u64_zero_or] using csia_u64_pack_hi 0 negDiff
    simp only [h0lo, h0hi, UInt32.add_zero]
    rfl

theorem csia_macroCell_iterator_1_create_equiv
    (thisIter mc : CsiaExt) (l t r b intLvl offDiff : UInt32) (off : UInt64)
    (scopeId contId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsMacroIter1
        [("$this_iterator", .ext thisIter), ("$cellWindow", .ext (.intRect l t r b)),
         ("$intLevel", .i32 intLvl), ("$macroCell", .ext mc),
         ("$offset", .i64 off), ("$offsetDiff", .i32 offDiff)])
    ∃ newAddr endSt,
      Jvm.runJvmRes csiaHooks 30 MacroCell_jbKt_iterator_1_create_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.seqScope scopeId)),
          (2, .ext (.continuation contId))] hp jh) =
        some (.heapRef newAddr, endSt) ∧
      csiaGetField? endSt.jvmHeap newAddr "L$0" = some (.ext (.seqScope scopeId)) ∧
      csiaGetField? endSt.jvmHeap newAddr "$this_iterator" = some (.ext thisIter) ∧
      csiaGetField? endSt.jvmHeap newAddr "$cellWindow" = some (.ext (.intRect l t r b)) ∧
      csiaGetField? endSt.jvmHeap newAddr "$intLevel" = some (.i32 intLvl) ∧
      csiaGetField? endSt.jvmHeap newAddr "$macroCell" = some (.ext mc) ∧
      csiaGetField? endSt.jvmHeap newAddr "$offset" = some (.i64 off) ∧
      csiaGetField? endSt.jvmHeap newAddr "$offsetDiff" = some (.i32 offDiff) :=
  ⟨1, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem csia_macroCell_iterator_1_invoke_equiv
    (thisIter mc : CsiaExt) (l t r b intLvl offDiff : UInt32) (off : UInt64)
    (scopeId contId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsMacroIter1
        [("$this_iterator", .ext thisIter), ("$cellWindow", .ext (.intRect l t r b)),
         ("$intLevel", .i32 intLvl), ("$macroCell", .ext mc),
         ("$offset", .i64 off), ("$offsetDiff", .i32 offDiff)])
    Jvm.runJvm csiaHooks 15 MacroCell_jbKt_iterator_1_invoke_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.seqScope scopeId)),
        (2, .ext (.continuation contId))] hp jh) =
    some (.ext (.opaqueVal (hp.invokeSuspendFn 1))) := rfl

theorem csia_macroCell_iterator_1_invoke_1_equiv
    (scopeId contId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsMacroIter1 [])
    Jvm.runJvm csiaHooks 15 MacroCell_jbKt_iterator_1_invoke_1_prog
      (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.seqScope scopeId)),
        (2, .ext (.continuation contId))] hp jh) =
    some (.ext (.opaqueVal (hp.invokeFn selfAddr))) := rfl

theorem csia_macroCell_yieldLeafNode_1_init_equiv (contId : Nat) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc (.instance csiaClsMacroYieldLeaf1 [])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 10 MacroCell_jbKt_yieldLeafNode_1_init_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, .ext (.continuation contId))] hp jh) =
        some (.unit, endSt) :=
  ⟨_, rfl⟩

theorem csia_macroCell_yieldLeafNode_1_invokeSuspend_equiv
    (lbl : UInt32) (resVal : CsiaVal) (hp : CsiaHeap) :
    let (selfAddr, jh) := ({} : Jvm.JvmHeap CsiaExt).alloc
      (.instance csiaClsMacroYieldLeaf1 [("label", .i32 lbl), ("result", .null)])
    ∃ endSt,
      Jvm.runJvmRes csiaHooks 25 MacroCell_jbKt_yieldLeafNode_1_invokeSuspend_prog
        (csiaInitState [(0, .heapRef selfAddr), (1, resVal)] hp jh) =
        some (.ext (.opaqueVal (hp.yieldLeafNodeFn selfAddr)), endSt) ∧
      csiaGetField? endSt.jvmHeap selfAddr "result" = some resVal ∧
      csiaGetField? endSt.jvmHeap selfAddr "label" = some (.i32 (lbl ||| 2147483648)) :=
  ⟨_, rfl, rfl, rfl⟩

end Algorithm.KotlinJvmVerification
