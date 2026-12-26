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

import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Class Constants, Domain Model, Heap Layout, and Hooks -/

private abbrev tglClsImpl := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl"
private abbrev tglClsComp := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion"
private abbrev tglClsSurr := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate"
private abbrev tglClsGenealogy := "com/alexvanyo/composelife/model/GameOfLifeGenealogy"
private abbrev tglClsRecord := "com/alexvanyo/composelife/model/ComputationRecord"
private abbrev tglClsStatus := "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
private abbrev tglClsRunning := "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running"
private abbrev tglClsPaused := "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused"
private abbrev tglClsMutState := "androidx/compose/runtime/MutableState"
private abbrev tglClsState := "androidx/compose/runtime/State"
private abbrev tglClsMutSnap := "androidx/compose/runtime/snapshots/MutableSnapshot"
private abbrev tglClsSnap := "androidx/compose/runtime/snapshots/Snapshot"
private abbrev tglClsApplyRes := "androidx/compose/runtime/snapshots/SnapshotApplyResult"
private abbrev tglClsEvolve1 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1"
private abbrev tglClsEvolve21 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1"
private abbrev tglClsFlatMap1 :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1"
private abbrev tglClsEvolveImpl1 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$1"
private abbrev tglClsEvolveImpl2 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2"
private abbrev tglClsEvolveImpl21 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1"
private abbrev tglClsEvolveImpl211 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1"
private abbrev tglClsEvolveImpl2112 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2"
private abbrev tglClsEvolveImpl2113 := "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3"
private abbrev tglClsTicker21 :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1"

/-- Mathematical model of `ComputationRecord(computedGenerations, computedTime)`. -/
private structure TglRecord where
  computedGenerations : UInt32
  computedTime : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Fold-order sum of `computedGenerations` matching Kotlin's `sumOf` loop. -/
private def tglSumGensFold (acc : UInt32) : List TglRecord → UInt32
  | [] => acc
  | r :: rs => tglSumGensFold (acc + r.computedGenerations) rs

/-- Signed 64-bit comparison matching `Duration.compareTo-LRDsOJo`. -/
private def tglCmpI64 (a b : UInt64) : UInt32 :=
  if a == b then 0
  else if a.toBitVec.slt b.toBitVec then 4294967295
  else 1

/-- Exact predicate for dropping entries older than `1010.milliseconds` in `emit`. -/
private def tglIsOldRecord (lastTick : UInt64) (r : TglRecord) : Bool :=
  (1010 : UInt64).toBitVec.slt (lastTick - r.computedTime).toBitVec

/-- Loop accumulator model for Kotlin's `dropWhile` compilation in `evolveImpl$2$1$1$3.emit`. -/
private def tglDropWhileLoop (lastTick : UInt64) (yielding : Bool) (acc : List TglRecord) :
    List TglRecord → List TglRecord
  | [] => acc
  | r :: rs =>
    if yielding then
      tglDropWhileLoop lastTick true (acc ++ [r]) rs
    else if tglIsOldRecord lastTick r then
      tglDropWhileLoop lastTick false acc rs
    else
      tglDropWhileLoop lastTick true (acc ++ [r]) rs

private theorem tglDropWhileLoop_true (lastTick : UInt64) (acc : List TglRecord) (xs : List TglRecord) :
    tglDropWhileLoop lastTick true acc xs = acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp [tglDropWhileLoop]
  | cons r rs ih =>
    simp only [tglDropWhileLoop, ↓reduceIte, ih, List.append_assoc, List.singleton_append]

private theorem tglDropWhileLoop_eq_dropWhile (lastTick : UInt64) (xs : List TglRecord) :
    tglDropWhileLoop lastTick false [] xs = xs.dropWhile (tglIsOldRecord lastTick) := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    unfold tglDropWhileLoop List.dropWhile
    cases hOld : tglIsOldRecord lastTick r
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, tglDropWhileLoop_true]
      rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, ih]

private theorem tglCmpI64_sle_zero (a b : UInt64) :
    (tglCmpI64 a b).toBitVec.sle 0#32 = !b.toBitVec.slt a.toBitVec := by
  unfold tglCmpI64
  by_cases hEq : a = b
  · subst hEq
    have hnslt : a.toBitVec.slt a.toBitVec = false := by rw [BitVec.slt_eq_decide]; simp
    simp [hnslt]
  · have hBeq : (a == b) = false := beq_false_of_ne hEq
    simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
    cases hlt : a.toBitVec.slt b.toBitVec
    · have hgt : b.toBitVec.slt a.toBitVec = true := by
        have hne : a.toBitVec ≠ b.toBitVec := fun h => hEq (UInt64.eq_of_toBitVec_eq h)
        have hle : b.toBitVec.toInt ≤ a.toBitVec.toInt := by
          rw [BitVec.slt_eq_decide] at hlt
          have := of_decide_eq_false hlt
          omega
        have hneI : b.toBitVec.toInt ≠ a.toBitVec.toInt := fun h => hne (BitVec.eq_of_toInt_eq h.symm)
        rw [BitVec.slt_eq_decide]
        exact decide_eq_true (by omega)
      simp [hgt]
    · have hngt : b.toBitVec.slt a.toBitVec = false := by
        rw [BitVec.slt_eq_decide] at hlt ⊢
        have := of_decide_eq_true hlt
        exact decide_eq_false (by omega)
      simp [hngt]

/-- Domain extension values for `TemporalGameOfLifeStateImpl` and all its inner classes. -/
private inductive TglExt where
  | unitObj
  | suspended
  | boxedDouble (v : Float)
  | cellState (id : Nat)
  | uuid (id : Nat)
  | uuidCompanion
  | durationCompanion
  | durationUnit (isSeconds : Bool)
  | duration (raw : UInt64)
  | instant (raw : UInt64)
  | record (r : TglRecord)
  | recordList (xs : List TglRecord)
  | recordIter
  | pausedStatus
  | algorithm (id : Nat)
  | clock (id : Nat)
  | dispatchers (id : Nat)
  | coroutineCtx (tag : String)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | channel (id : Nat)
  | mutex (id : Nat)
  | flow (tag : String)
  | flowCollector (id : Nat)
  | fn0 (tag : String)
  | snapshotCompanion
  | opaqueResult (tag : String)
  deriving Repr, Inhabited

/-- Auxiliary domain heap modeling clock, UUIDs, mutex/channel/coroutine/snapshot effects,
    and active iterator/ArrayList accumulators. -/
private structure TglHeap where
  nextUuid : Nat := 1
  clockNow : UInt64 := 0
  durToDoubleFn : UInt64 → Float := fun _ => 1.0
  durDivFn : UInt64 → Float → UInt64 := fun d _ => d
  channelSendSuspends : Bool := false
  channelSends : Nat := 0
  mutexLockSuspends : Bool := false
  mutexLocked : Bool := false
  mutexUnlocked : Bool := false
  coroutineScopeSuspends : Bool := true
  coroutineScopeCalls : Nat := 0
  withContextSuspends : Bool := false
  withContextCalls : Nat := 0
  emitAllSuspends : Bool := false
  emitAllCalls : Nat := 0
  lastEmittedFlow : String := ""
  collectLatestSuspends : Bool := false
  collectLatestCalls : Nat := 0
  flowCollectSuspends : Bool := false
  flowCollectCalls : Nat := 0
  delaySuspends : Bool := true
  delayCalls : Nat := 0
  lastDelay : UInt64 := 0
  collectorEmitSuspends : Bool := true
  collectorEmits : Nat := 0
  evolveSuspends : Bool := true
  evolveImplSuspends : Bool := true
  snapshotMadeCurrent : Bool := false
  snapshotRestored : Bool := false
  snapshotApplied : Bool := false
  snapshotChecked : Bool := false
  snapshotDisposed : Bool := false
  iterRem : List TglRecord := []
  accList : List TglRecord := []
  deriving Inhabited

private abbrev TglVal := Jvm.JvmVal TglExt
private abbrev TglState := Jvm.JvmState TglExt TglHeap

private def initTglState (slots : List (Nat × TglVal))
    (hp : TglHeap := {}) (jh : Jvm.JvmHeap TglExt := {}) : TglState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def tglUpdFields (fs : List (String × TglVal)) (k : String) (v : TglVal) :
    List (String × TglVal) :=
  (k, v) :: fs.filter (fun p => p.1 != k)

private def tglSetObjField (jh : Jvm.JvmHeap TglExt) (addr : Nat) (k : String) (v : TglVal) :
    Option (Jvm.JvmHeap TglExt) :=
  match jh.get? addr with
  | some (.instance cls fs) => some (jh.setFast addr (.instance cls (tglUpdFields fs k v)))
  | _ => none

private def tglReadDelegate (jh : Jvm.JvmHeap TglExt) (selfAddr : Nat) (delField : String) :
    Option TglVal :=
  match jh.readField? (.heapRef selfAddr) delField with
  | some (.heapRef sAddr) => jh.readField? (.heapRef sAddr) "value"
  | _ => none

private def tglWriteDelegate (jh : Jvm.JvmHeap TglExt) (selfAddr : Nat) (delField : String)
    (newVal : TglVal) : Option (Jvm.JvmHeap TglExt) :=
  match jh.readField? (.heapRef selfAddr) delField with
  | some (.heapRef sAddr) =>
    match jh.get? sAddr with
    | some (.instance cls _) => some (jh.setFast sAddr (.instance cls [("value", newVal)]))
    | _ => none
  | _ => none

/-- Exact mathematical average generations per second matching `getAverageGenerationsPerSecond`. -/
private def tglAvgGps (durToDoubleFn : UInt64 → Float) (tracker : List TglRecord) : Float :=
  match tracker with
  | [] | [_] => 0.0
  | r0 :: r1 :: rest =>
    let total := tglSumGensFold 0 (r1 :: rest)
    let lastRec := (r0 :: r1 :: rest).getLast (by simp)
    let dur := lastRec.computedTime - r0.computedTime
    Jvm.i32ToFloat total / durToDoubleFn dur

/-- Canonical `TemporalGameOfLifeStateImpl` heap layout at address `0`:
    - `0`: `TemporalGameOfLifeStateImpl`
    - `1`: `_generationsPerStep$delegate` (`MutableState`)
    - `2`: `targetStepsPerSecond$delegate` (`MutableState`)
    - `3`: `seedId$delegate` (`MutableState`)
    - `4`: `_seedCellState$delegate` (`MutableState`)
    - `5`: `cellStateGenealogy$delegate` (`State`)
    - `6`: `isRunning$delegate` (`MutableState`)
    - `7`: `completedGenerationTracker$delegate` (`MutableState`)
    - `8`: `GameOfLifeGenealogy`
    - `9+`: `extraObjs` -/
private def mkTglHeap
    (seedCell : Nat := 10)
    (computedCell : Nat := 20)
    (isRunning : Bool := true)
    (gensPerStep : UInt32 := 1)
    (targetSps : Float := 60.0)
    (seedId : Nat := 1)
    (tracker : List TglRecord := [])
    (extraObjs : List (Jvm.HeapObj TglExt) := [])
    (statics : List (String × String × TglVal) := []) : Jvm.JvmHeap TglExt :=
  { objects := Array.mk (
      [ .instance tglClsImpl
          [ ("_generationsPerStep$delegate", .heapRef 1)
          , ("targetStepsPerSecond$delegate", .heapRef 2)
          , ("seedId$delegate", .heapRef 3)
          , ("_seedCellState$delegate", .heapRef 4)
          , ("cellStateGenealogy$delegate", .heapRef 5)
          , ("isRunning$delegate", .heapRef 6)
          , ("stepManualTicker", .ext (.channel 0))
          , ("evolveMutex", .ext (.mutex 0))
          , ("completedGenerationTracker$delegate", .heapRef 7) ]
      , .instance tglClsMutState [("value", .boxedInt gensPerStep)]
      , .instance tglClsMutState [("value", .ext (.boxedDouble targetSps))]
      , .instance tglClsMutState [("value", .ext (.uuid seedId))]
      , .instance tglClsMutState [("value", .ext (.cellState seedCell))]
      , .instance tglClsState [("value", .heapRef 8)]
      , .instance tglClsMutState [("value", .boxedBool isRunning)]
      , .instance tglClsMutState [("value", .ext (.recordList tracker))]
      , .instance tglClsGenealogy
          [ ("seedCellState", .ext (.cellState seedCell))
          , ("generationsPerStep", .i32 gensPerStep)
          , ("computedCellState", .ext (.cellState computedCell)) ]
      ] ++ extraObjs)
    statics := statics }

private def tglIsSubtype (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" ||
  match sub, sup with
  | "androidx/compose/runtime/MutableState", "androidx/compose/runtime/State"
  | "androidx/compose/runtime/snapshots/MutableSnapshot", "androidx/compose/runtime/snapshots/Snapshot"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running",
    "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused",
    "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1",
    "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1",
    "kotlin/jvm/functions/Function3"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$1",
    "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2",
    "kotlin/jvm/functions/Function3"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3",
    "kotlinx/coroutines/flow/FlowCollector"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1",
    "kotlin/jvm/functions/Function2"
  | "java/util/ArrayList", "java/util/List"
  | "java/util/ArrayList", "java/util/Collection"
  | "java/util/ArrayList", "java/lang/Iterable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Exception"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
  | "java/lang/RuntimeException", "java/lang/Exception"
  | "java/lang/RuntimeException", "java/lang/Throwable"
  | "java/lang/Exception", "java/lang/Throwable"
  | "java/lang/Integer", "java/lang/Number"
  | "java/lang/Double", "java/lang/Number"
  | "java/lang/Boolean", "java/lang/Comparable" => true
  | _, _ => false

private def tglBeqRefExt : TglExt → TglExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def tglCheckInstanceOfExt (cls : String) (e : TglExt) : Bool :=
  match e, cls with
  | .flow _, "kotlinx/coroutines/flow/Flow"
  | .cellState _, "com/alexvanyo/composelife/model/CellState"
  | .boxedDouble _, "java/lang/Number"
  | .boxedDouble _, "java/lang/Double"
  | .uuid _, "kotlin/uuid/Uuid"
  | .duration _, "kotlin/time/Duration"
  | .duration _, "java/lang/Comparable"
  | .record _, "com/alexvanyo/composelife/model/ComputationRecord"
  | .recordList _, "java/util/List"
  | .recordList _, "java/util/Collection"
  | .recordList _, "java/lang/Iterable"
  | .pausedStatus, "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | .algorithm _, "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | .clock _, "kotlin/time/Clock"
  | .dispatchers _, "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
  | .coroutineScope _, "kotlinx/coroutines/CoroutineScope"
  | .continuation _, "kotlin/coroutines/Continuation"
  | .channel _, "kotlinx/coroutines/channels/Channel"
  | .channel _, "kotlinx/coroutines/channels/ReceiveChannel"
  | .mutex _, "kotlinx/coroutines/sync/Mutex"
  | .flowCollector _, "kotlinx/coroutines/flow/FlowCollector"
  | .unitObj, "kotlin/Unit" => true
  | _, "java/lang/Object" => true
  | _, _ => false

private def tglCheckInstanceOf (cls : String) (v : TglVal) : Bool :=
  match v with
  | .ext e => tglCheckInstanceOfExt cls e
  | .boxedInt _ => cls == "java/lang/Integer" || cls == "java/lang/Number" || cls == "java/lang/Object"
  | .boxedBool _ => cls == "java/lang/Boolean" || cls == "java/lang/Object"
  | .pair _ _ => cls == "kotlin/Pair" || cls == "java/lang/Object"
  | .str _ => cls == "java/lang/String" || cls == "java/lang/Object"
  | _ => false

private def tglCheckCast (cls : String) (v : TglVal) : Option TglVal :=
  match v with
  | .null => some .null
  | _ => if tglCheckInstanceOf cls v then some v else none

private def tglNewClassInitFields (cls : String) : List (String × TglVal) :=
  match cls with
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$1" =>
    [("label", .i32 0), ("result", .null)]
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1" =>
    [("label", .i32 0)]
  | _ => []

private def tglResolveStatic (_st : TglState) (cls field _desc : String) : Option TglVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
  | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
  | "kotlin/time/Duration", "Companion" => some (.ext .durationCompanion)
  | "kotlin/time/DurationUnit", "SECONDS" => some (.ext (.durationUnit true))
  | "kotlin/time/DurationUnit", "MILLISECONDS" => some (.ext (.durationUnit false))
  | "androidx/compose/runtime/snapshots/Snapshot", "Companion" => some (.ext .snapshotCompanion)
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused", "INSTANCE" =>
    some (.ext .pausedStatus)
  | _, _ => none

/-- Extract a `TglRecord` from either `.ext (.record r)` or a heap-allocated `ComputationRecord`. -/
private def tglAsRecord? (jh : Jvm.JvmHeap TglExt) : TglVal → Option TglRecord
  | .ext (.record r) => some r
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "computedGenerations",
          jh.readField? (.heapRef addr) "computedTime" with
    | some (.i32 g), some (.ext (.instant t)) => some ⟨g, t⟩
    | _, _ => none
  | _ => none

/-- Extract a `List TglRecord` from either `.ext (.recordList xs)` or a heap `ArrayList`. -/
private def tglAsRecordList? (jh : Jvm.JvmHeap TglExt) (hp : TglHeap) : TglVal → Option (List TglRecord)
  | .ext (.recordList xs) => some xs
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance "java/util/ArrayList" _) => some hp.accList
    | _ => none
  | _ => none

/-- Semantic `TemporalGameOfLifeStateImpl` hooks handling all runtime, Compose, coroutine,
    and helper method calls across all 77 target programs. -/
private def tglHooks : Jvm.JvmHooks TglExt TglHeap where
  isSubtypeOf := tglIsSubtype
  beqRefExt := tglBeqRefExt
  extDisjointFromHeap := fun
    | .suspended | .unitObj => true
    | _ => false
  checkInstanceOf := tglCheckInstanceOf
  checkCast := tglCheckCast
  resolveStatic := tglResolveStatic
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls (tglNewClassInitFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeDynamic st bsmKind bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .heapRef _ :: rest =>
        let tag :=
          if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl.cellStateGenealogy_delegate$lambda$0:(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;)Lcom/alexvanyo/composelife/model/GameOfLifeGenealogy;" then
            "cellStateGenealogy"
          else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl.evolveImpl$lambda$0:(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;)Lkotlin/Pair;" then
            "evolveImpl_lambda_0"
          else "evolveImpl_2_lambda_0"
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 tag) :: rest })
      | _ => .inr none
    else .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V",
        .str _ :: v :: rest =>
      if v.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/Integer", "valueOf", "(I)Ljava/lang/Integer;", .i32 x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt x :: rest })
    | "java/lang/Double", "valueOf", "(D)Ljava/lang/Double;", .f64 d :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDouble d) :: rest })
    | "java/lang/Boolean", "valueOf", "(Z)Ljava/lang/Boolean;", v :: rest =>
      match v.asI32? with
      | some iv => .inl (some { st with pc := st.pc + 1, stack := .boxedBool (iv != 0) :: rest })
      | none => .inr none
    | "kotlin/TuplesKt", "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;", b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
        "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
        .null :: .i32 2 :: _ :: initVal :: rest =>
      let (a, jh') := st.jvmHeap.allocFast (.instance tglClsMutState [("value", initVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := jh' })
    | "androidx/compose/runtime/SnapshotStateKt", "derivedStateOf",
        "(Lkotlin/jvm/functions/Function0;)Landroidx/compose/runtime/State;", fnVal :: rest =>
      let (a, jh') := st.jvmHeap.allocFast (.instance tglClsState [("value", fnVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := jh' })
    | "androidx/compose/runtime/SnapshotStateKt", "snapshotFlow",
        "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;", .ext (.fn0 tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow ("snapshotFlow:" ++ tag)) :: rest })
    | "androidx/compose/runtime/snapshots/Snapshot$Companion", "takeMutableSnapshot$default",
        "(Landroidx/compose/runtime/snapshots/Snapshot$Companion;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/runtime/snapshots/MutableSnapshot;",
        .null :: .i32 3 :: .null :: .null :: .ext .snapshotCompanion :: rest =>
      let (a, jh') := st.jvmHeap.allocFast (.instance tglClsMutSnap [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := jh' })
    | "kotlinx/coroutines/channels/ChannelKt", "Channel$default",
        "(ILkotlinx/coroutines/channels/BufferOverflow;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Lkotlinx/coroutines/channels/Channel;",
        .null :: .i32 6 :: .null :: .null :: .i32 0 :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.channel 0) :: rest })
    | "kotlinx/coroutines/sync/MutexKt", "Mutex$default",
        "(ZILjava/lang/Object;)Lkotlinx/coroutines/sync/Mutex;", .null :: .i32 1 :: .i32 0 :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutex 0) :: rest })
    | "kotlin/collections/CollectionsKt", "emptyList", "()Ljava/util/List;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.recordList []) :: rest })
    | "kotlin/collections/CollectionsKt", "drop", "(Ljava/lang/Iterable;I)Ljava/util/List;",
        .i32 n :: .ext (.recordList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.recordList (xs.drop n.toNat)) :: rest })
    | "kotlin/collections/CollectionsKt", "first", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.recordList (r :: _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.record r) :: rest })
    | "kotlin/collections/CollectionsKt", "last", "(Ljava/util/List;)Ljava/lang/Object;",
        .ext (.recordList xs) :: rest =>
      match xs.getLast? with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .ext (.record r) :: rest })
      | none => .inr none
    | "kotlin/collections/CollectionsKt", "plus", "(Ljava/util/Collection;Ljava/lang/Object;)Ljava/util/List;",
        elem :: .ext (.recordList xs) :: rest =>
      match tglAsRecord? st.jvmHeap elem with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .ext (.recordList (xs ++ [r])) :: rest })
      | none => .inr none
    | "kotlin/time/DurationKt", "toDuration", "(ILkotlin/time/DurationUnit;)J",
        .ext (.durationUnit isSec) :: .i32 n :: rest =>
      let raw : UInt64 := if isSec then n.toUInt64 * 1000 else n.toUInt64
      .inl (some { st with pc := st.pc + 1, stack := .i64 raw :: rest })
    | "kotlin/time/Duration", "toDouble-impl", "(JLkotlin/time/DurationUnit;)D",
        .ext (.durationUnit true) :: .i64 raw :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (st.heap.durToDoubleFn raw) :: rest })
    | "kotlin/time/Duration", "div-UwyO8pc", "(JD)J", .f64 d :: .i64 raw :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.durDivFn raw d) :: rest })
    | "kotlin/time/Duration", "box-impl", "(J)Lkotlin/time/Duration;", .i64 raw :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.duration raw) :: rest })
    | "kotlin/time/Duration", "compareTo-LRDsOJo", "(JJ)I", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (tglCmpI64 a b) :: rest })
    | "kotlin/ranges/RangesKt", "coerceAtLeast", "(Ljava/lang/Comparable;Ljava/lang/Comparable;)Ljava/lang/Comparable;",
        .ext (.duration minVal) :: .ext (.duration v) :: rest =>
      let res := if v.toBitVec.slt minVal.toBitVec then minVal else v
      .inl (some { st with pc := st.pc + 1, stack := .ext (.duration res) :: rest })
    | "kotlinx/coroutines/CoroutineScopeKt", "coroutineScope",
        "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: rest =>
      let rv : TglVal := if st.heap.coroutineScopeSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with coroutineScopeCalls := st.heap.coroutineScopeCalls + 1 } })
    | "kotlinx/coroutines/BuildersKt", "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: _ :: rest =>
      let rv : TglVal := if st.heap.withContextSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with withContextCalls := st.heap.withContextCalls + 1 } })
    | "kotlinx/coroutines/DelayKt", "delay-VtjQ1oo", "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .i64 dur :: rest =>
      let rv : TglVal := if st.heap.delaySuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with delayCalls := st.heap.delayCalls + 1, lastDelay := dur } })
    | "kotlinx/coroutines/flow/FlowKt", "transformLatest",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function3;)Lkotlinx/coroutines/flow/Flow;",
        _ :: .ext (.flow tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow ("transformLatest:" ++ tag)) :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "flowOn",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/CoroutineContext;)Lkotlinx/coroutines/flow/Flow;",
        _ :: .ext (.flow tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow ("flowOn:" ++ tag)) :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "buffer$default",
        "(Lkotlinx/coroutines/flow/Flow;ILkotlinx/coroutines/channels/BufferOverflow;ILjava/lang/Object;)Lkotlinx/coroutines/flow/Flow;",
        .null :: .i32 _ :: .null :: .i32 _ :: .ext (.flow tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow ("buffer:" ++ tag)) :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "receiveAsFlow",
        "(Lkotlinx/coroutines/channels/ReceiveChannel;)Lkotlinx/coroutines/flow/Flow;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "receiveAsFlow") :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "merge", "([Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "merged") :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "conflate", "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;",
        .ext (.flow tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow ("conflate:" ++ tag)) :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "produceIn",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlinx/coroutines/CoroutineScope;)Lkotlinx/coroutines/channels/ReceiveChannel;",
        .ext (.coroutineScope _) :: .ext (.flow _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.channel 1) :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "consumeAsFlow",
        "(Lkotlinx/coroutines/channels/ReceiveChannel;)Lkotlinx/coroutines/flow/Flow;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "consumeAsFlow") :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "collectLatest",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: _ :: rest =>
      let rv : TglVal := if st.heap.collectLatestSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with collectLatestCalls := st.heap.collectLatestCalls + 1 } })
    | "kotlinx/coroutines/flow/FlowKt", "flow", "(Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "stepTimeTicker") :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "emptyFlow", "()Lkotlinx/coroutines/flow/Flow;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "emptyFlow") :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "emitAll",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext (.flow tag) :: .ext (.flowCollector _) :: rest =>
      let rv : TglVal := if st.heap.emitAllSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with emitAllCalls := st.heap.emitAllCalls + 1, lastEmittedFlow := tag } })
    | "kotlinx/coroutines/flow/FlowKt", "zip",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function3;)Lkotlinx/coroutines/flow/Flow;",
        _ :: .ext (.flow _) :: .ext (.flow _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "zipped") :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "access$getCellStateGenealogy",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;)Lcom/alexvanyo/composelife/model/GameOfLifeGenealogy;",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "cellStateGenealogy$delegate" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "access$getCompletedGenerationTracker",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;)Ljava/util/List;",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "completedGenerationTracker$delegate" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "access$setCompletedGenerationTracker",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Ljava/util/List;)V",
        listVal :: .heapRef selfAddr :: rest =>
      match tglAsRecordList? st.jvmHeap st.heap listVal with
      | some xs =>
        match tglWriteDelegate st.jvmHeap selfAddr "completedGenerationTracker$delegate" (.ext (.recordList xs)) with
        | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | none => .inr none
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
        nv :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance "androidx/compose/runtime/MutableState" _) =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest
          jvmHeap := st.jvmHeap.setFast a (.instance tglClsMutState [("value", nv)]) })
      | _ => .inr none
    | "java/util/List", "size", "()I", .ext (.recordList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.recordList xs) :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := .ext .recordIter :: rest
        heap := { st.heap with iterRem := xs } })
    | "java/util/Iterator", "hasNext", "()Z", .ext .recordIter :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := .i32 (if st.heap.iterRem.isEmpty then 0 else 1) :: rest })
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .ext .recordIter :: rest =>
      match st.heap.iterRem with
      | r :: rs =>
        .inl (some { st with
          pc := st.pc + 1, stack := .ext (.record r) :: rest
          heap := { st.heap with iterRem := rs } })
      | [] => .inr none
    | "kotlin/time/Clock", "now", "()Lkotlin/time/Instant;", .ext (.clock _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.instant st.heap.clockNow) :: rest })
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", "getCellTicker",
        "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx "CellTicker") :: rest })
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", "getDefault",
        "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx "Default") :: rest })
    | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", "computeGenerationsWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        .i32 _ :: .ext (.cellState _) :: .ext (.algorithm _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "computedGenerations") :: rest })
    | "kotlinx/coroutines/channels/Channel", "send",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext .unitObj :: .ext (.channel _) :: rest =>
      let rv : TglVal := if st.heap.channelSendSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with channelSends := st.heap.channelSends + 1 } })
    | "kotlinx/coroutines/sync/Mutex", "lock",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.mutex _) :: rest =>
      let rv : TglVal := if st.heap.mutexLockSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with mutexLocked := true } })
    | "kotlinx/coroutines/sync/Mutex", "unlock", "(Ljava/lang/Object;)V",
        _ :: .ext (.mutex _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with mutexUnlocked := true } })
    | "kotlinx/coroutines/flow/Flow", "collect",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.flow _) :: rest =>
      let rv : TglVal := if st.heap.flowCollectSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with flowCollectCalls := st.heap.flowCollectCalls + 1 } })
    | "kotlinx/coroutines/flow/FlowCollector", "emit",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext .unitObj :: .ext (.flowCollector _) :: rest =>
      let rv : TglVal := if st.heap.collectorEmitSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := rv :: rest
        heap := { st.heap with collectorEmits := st.heap.collectorEmits + 1 } })
    | _, _, _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef a :: rest =>
      match tglSetObjField st.jvmHeap a "message" (.str msg) with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "kotlin/KotlinNothingValueException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/util/ArrayList", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with accList := [] } })
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>", "(Lkotlin/coroutines/Continuation;)V",
        comp :: .heapRef a :: rest =>
      match tglSetObjField st.jvmHeap a "completion" comp with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
        comp :: .i32 arity :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let fs' := tglUpdFields (tglUpdFields fs "arity" (.i32 arity)) "completion" comp
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", .null :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;ZID)V",
        .f64 sps :: .i32 gps :: runVal :: seedVal :: .heapRef a :: rest =>
      match runVal.asI32? with
      | some r =>
        let jh' := st.jvmHeap.setFast a (.instance tglClsSurr
          [ ("seedCellState", seedVal), ("isRunning", .i32 r)
          , ("generationsPerStep", .i32 gps), ("targetStepsPerSecond", .f64 sps) ])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running", "<init>",
        "(D)V", .f64 avg :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsRunning [("averageGenerationsPerSecond", .f64 avg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/GameOfLifeGenealogy", "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;I)V", .i32 gps :: seedVal :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsGenealogy
        [ ("seedCellState", seedVal), ("generationsPerStep", .i32 gps), ("computedCellState", seedVal) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/ComputationRecord", "<init>",
        "(ILkotlin/time/Instant;)V", instVal :: .i32 gps :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsRecord
        [ ("computedGenerations", .i32 gps), ("computedTime", instVal) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;ZID)V",
        .f64 sps :: .i32 gps :: runVal :: seedVal :: .heapRef selfAddr :: rest =>
      match runVal.asI32? with
      | some r =>
        let (a1, h1) := st.jvmHeap.allocFast (.instance tglClsMutState [("value", .boxedInt gps)])
        let (a2, h2) := h1.allocFast (.instance tglClsMutState [("value", .ext (.boxedDouble sps))])
        let (a3, h3) := h2.allocFast (.instance tglClsMutState [("value", .ext (.uuid st.heap.nextUuid))])
        let (a4, h4) := h3.allocFast (.instance tglClsMutState [("value", seedVal)])
        let (a5, h5) := h4.allocFast (.instance tglClsState [("value", .ext (.fn0 "cellStateGenealogy"))])
        let (a6, h6) := h5.allocFast (.instance tglClsMutState [("value", .boxedBool (r != 0))])
        let (a7, h7) := h6.allocFast (.instance tglClsMutState [("value", .ext (.recordList []))])
        let h8 := h7.setFast selfAddr (.instance tglClsImpl
          [ ("_generationsPerStep$delegate", .heapRef a1)
          , ("targetStepsPerSecond$delegate", .heapRef a2)
          , ("seedId$delegate", .heapRef a3)
          , ("_seedCellState$delegate", .heapRef a4)
          , ("cellStateGenealogy$delegate", .heapRef a5)
          , ("isRunning$delegate", .heapRef a6)
          , ("stepManualTicker", .ext (.channel 0))
          , ("evolveMutex", .ext (.mutex 0))
          , ("completedGenerationTracker$delegate", .heapRef a7) ])
        .inl (some { st with
          pc := st.pc + 1, stack := rest, jvmHeap := h8
          heap := { st.heap with nextUuid := st.heap.nextUuid + 1 } })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "<init>",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate;)V",
        .heapRef surrAddr :: .heapRef selfAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef surrAddr) "seedCellState",
            st.jvmHeap.readField? (.heapRef surrAddr) "isRunning",
            st.jvmHeap.readField? (.heapRef surrAddr) "generationsPerStep",
            st.jvmHeap.readField? (.heapRef surrAddr) "targetStepsPerSecond" with
      | some seedVal, some runVal, some (.i32 gps), some (.f64 sps) =>
        match runVal.asI32? with
        | some r =>
          let (a1, h1) := st.jvmHeap.allocFast (.instance tglClsMutState [("value", .boxedInt gps)])
          let (a2, h2) := h1.allocFast (.instance tglClsMutState [("value", .ext (.boxedDouble sps))])
          let (a3, h3) := h2.allocFast (.instance tglClsMutState [("value", .ext (.uuid st.heap.nextUuid))])
          let (a4, h4) := h3.allocFast (.instance tglClsMutState [("value", seedVal)])
          let (a5, h5) := h4.allocFast (.instance tglClsState [("value", .ext (.fn0 "cellStateGenealogy"))])
          let (a6, h6) := h5.allocFast (.instance tglClsMutState [("value", .boxedBool (r != 0))])
          let (a7, h7) := h6.allocFast (.instance tglClsMutState [("value", .ext (.recordList []))])
          let h8 := h7.setFast selfAddr (.instance tglClsImpl
            [ ("_generationsPerStep$delegate", .heapRef a1)
            , ("targetStepsPerSecond$delegate", .heapRef a2)
            , ("seedId$delegate", .heapRef a3)
            , ("_seedCellState$delegate", .heapRef a4)
            , ("cellStateGenealogy$delegate", .heapRef a5)
            , ("isRunning$delegate", .heapRef a6)
            , ("stepManualTicker", .ext (.channel 0))
            , ("evolveMutex", .ext (.mutex 0))
            , ("completedGenerationTracker$delegate", .heapRef a7) ])
          .inl (some { st with
            pc := st.pc + 1, stack := rest, jvmHeap := h8
            heap := { st.heap with nextUuid := st.heap.nextUuid + 1 } })
        | none => .inr none
      | _, _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "get_generationsPerStep", "()I",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "_generationsPerStep$delegate" with
      | some (.boxedInt x) => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "set_generationsPerStep", "(I)V",
        .i32 x :: .heapRef selfAddr :: rest =>
      match tglWriteDelegate st.jvmHeap selfAddr "_generationsPerStep$delegate" (.boxedInt x) with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getSeedId", "()Lkotlin/uuid/Uuid;",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "seedId$delegate" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "setSeedId", "(Lkotlin/uuid/Uuid;)V",
        v :: .heapRef selfAddr :: rest =>
      match tglWriteDelegate st.jvmHeap selfAddr "seedId$delegate" v with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "get_seedCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "_seedCellState$delegate" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "set_seedCellState",
        "(Lcom/alexvanyo/composelife/model/CellState;)V", v :: .heapRef selfAddr :: rest =>
      match tglWriteDelegate st.jvmHeap selfAddr "_seedCellState$delegate" v with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getCellStateGenealogy",
        "()Lcom/alexvanyo/composelife/model/GameOfLifeGenealogy;", .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "cellStateGenealogy$delegate" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "isRunning", "()Z",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "isRunning$delegate" with
      | some (.boxedBool b) => .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "setRunning", "(Z)V",
        v :: .heapRef selfAddr :: rest =>
      match v.asI32? with
      | some iv =>
        match tglWriteDelegate st.jvmHeap selfAddr "isRunning$delegate" (.boxedBool (iv != 0)) with
        | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | none => .inr none
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getCompletedGenerationTracker",
        "()Ljava/util/List;", .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "completedGenerationTracker$delegate" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "setCompletedGenerationTracker",
        "(Ljava/util/List;)V", listVal :: .heapRef selfAddr :: rest =>
      match tglAsRecordList? st.jvmHeap st.heap listVal with
      | some xs =>
        match tglWriteDelegate st.jvmHeap selfAddr "completedGenerationTracker$delegate" (.ext (.recordList xs)) with
        | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | none => .inr none
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getAverageGenerationsPerSecond", "()D",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "completedGenerationTracker$delegate" with
      | some (.ext (.recordList xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 (tglAvgGps st.heap.durToDoubleFn xs) :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getSurrogate",
        "()Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate;",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "_seedCellState$delegate",
            tglReadDelegate st.jvmHeap selfAddr "isRunning$delegate",
            tglReadDelegate st.jvmHeap selfAddr "_generationsPerStep$delegate",
            tglReadDelegate st.jvmHeap selfAddr "targetStepsPerSecond$delegate" with
      | some seedVal, some (.boxedBool run), some (.boxedInt gps), some (.ext (.boxedDouble sps)) =>
        let (a, jh') := st.jvmHeap.allocFast (.instance tglClsSurr
          [ ("seedCellState", seedVal), ("isRunning", .i32 (if run then 1 else 0))
          , ("generationsPerStep", .i32 gps), ("targetStepsPerSecond", .f64 sps) ])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := jh' })
      | _, _, _, _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1", "<init>",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Lkotlin/coroutines/Continuation;)V",
        comp :: this0 :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let fs' := tglUpdFields (tglUpdFields fs "this$0" this0) "completion" comp
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1", "<init>",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lkotlin/coroutines/Continuation;)V",
        comp :: disp :: clk :: alg :: this0 :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsEvolve21
        [ ("label", .i32 0), ("this$0", this0), ("$$context-GameOfLifeAlgorithm", alg)
        , ("$$context-Clock", clk), ("$$context-ComposeLifeDispatchers", disp), ("completion", comp) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", comp :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsFlatMap1 [("label", .i32 0), ("completion", comp)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$1", "<init>",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Lkotlin/coroutines/Continuation;)V",
        comp :: this0 :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let fs' := tglUpdFields (tglUpdFields fs "this$0" this0) "completion" comp
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := st.jvmHeap.setFast a (.instance c fs') })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2", "<init>",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlinx/coroutines/flow/Flow;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V",
        comp :: clk :: tick :: alg :: this0 :: disp :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsEvolveImpl2
        [ ("label", .i32 0), ("$dispatchers", disp), ("this$0", this0), ("$algorithm", alg)
        , ("$stepTicker", tick), ("$clock", clk), ("completion", comp) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1", "<init>",
        "(Lkotlinx/coroutines/channels/ReceiveChannel;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlinx/coroutines/flow/Flow;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V",
        comp :: clk :: this0 :: tick :: alg :: curGen :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsEvolveImpl21
        [ ("label", .i32 0), ("$currentCellStateGenealogy", curGen), ("$algorithm", alg)
        , ("$stepTicker", tick), ("this$0", this0), ("$clock", clk), ("completion", comp) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1", "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlinx/coroutines/flow/Flow;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Lkotlin/time/Clock;Lkotlin/coroutines/Continuation;)V",
        comp :: clk :: this0 :: tick :: alg :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsEvolveImpl211
        [ ("label", .i32 0), ("$algorithm", alg), ("$stepTicker", tick)
        , ("this$0", this0), ("$clock", clk), ("completion", comp) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", comp :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsEvolveImpl2112 [("label", .i32 0), ("completion", comp)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3", "<init>",
        "(Lkotlin/time/Clock;Lcom/alexvanyo/composelife/model/GameOfLifeGenealogy;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;)V",
        this0 :: gen :: clk :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsEvolveImpl2113
        [ ("$clock", clk), ("$cellStateGenealogy", gen), ("this$0", this0) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1", "<init>",
        "(DLkotlin/coroutines/Continuation;)V", comp :: .f64 sps :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglClsTicker21
        [ ("label", .i32 0), ("$targetStepsPerSecond", .f64 sps), ("completion", comp) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Number", "intValue", "()I", .boxedInt x :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
    | "java/lang/Number", "doubleValue", "()D", .ext (.boxedDouble d) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 d :: rest })
    | "java/lang/Boolean", "booleanValue", "()Z", .boxedBool b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "kotlin/Pair", "component1", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "kotlin/Pair", "component2", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | "kotlin/uuid/Uuid$Companion", "random", "()Lkotlin/uuid/Uuid;", .ext .uuidCompanion :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := .ext (.uuid st.heap.nextUuid) :: rest
        heap := { st.heap with nextUuid := st.heap.nextUuid + 1 } })
    | "kotlin/time/Duration$Companion", "getZERO-UwyO8pc", "()J", .ext .durationCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "kotlin/time/Duration", "unbox-impl", "()J", .ext (.duration raw) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 raw :: rest })
    | "kotlin/time/Instant", "minus-UwyO8pc", "(Lkotlin/time/Instant;)J",
        .ext (.instant b) :: .ext (.instant a) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (a - b) :: rest })
    | "com/alexvanyo/composelife/model/ComputationRecord", "getComputedGenerations", "()I",
        .ext (.record r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 r.computedGenerations :: rest })
    | "com/alexvanyo/composelife/model/ComputationRecord", "getComputedTime", "()Lkotlin/time/Instant;",
        .ext (.record r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.instant r.computedTime) :: rest })
    | "java/util/ArrayList", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef _ :: rest =>
      match tglAsRecord? st.jvmHeap elem with
      | some r =>
        .inl (some { st with
          pc := st.pc + 1, stack := .i32 1 :: rest
          heap := { st.heap with accList := st.heap.accList ++ [r] } })
      | none => .inr none
    | "androidx/compose/runtime/snapshots/Snapshot", "makeCurrent",
        "()Landroidx/compose/runtime/snapshots/Snapshot;", .heapRef _ :: rest =>
      let (pa, jh') := st.jvmHeap.allocFast (.instance tglClsSnap [])
      .inl (some { st with
        pc := st.pc + 1, stack := .heapRef pa :: rest, jvmHeap := jh'
        heap := { st.heap with snapshotMadeCurrent := true } })
    | "androidx/compose/runtime/snapshots/Snapshot", "restoreCurrent",
        "(Landroidx/compose/runtime/snapshots/Snapshot;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with snapshotRestored := true } })
    | "androidx/compose/runtime/snapshots/MutableSnapshot", "apply",
        "()Landroidx/compose/runtime/snapshots/SnapshotApplyResult;", .heapRef _ :: rest =>
      let (ra, jh') := st.jvmHeap.allocFast (.instance tglClsApplyRes [])
      .inl (some { st with
        pc := st.pc + 1, stack := .heapRef ra :: rest, jvmHeap := jh'
        heap := { st.heap with snapshotApplied := true } })
    | "androidx/compose/runtime/snapshots/SnapshotApplyResult", "check", "()V", .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with snapshotChecked := true } })
    | "androidx/compose/runtime/snapshots/MutableSnapshot", "dispose", "()V", .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with snapshotDisposed := true } })
    | "com/alexvanyo/composelife/model/GameOfLifeGenealogy", "getComputedCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "computedCellState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/GameOfLifeGenealogy", "setComputedCellState",
        "(Lcom/alexvanyo/composelife/model/CellState;)V", v :: .heapRef a :: rest =>
      match tglSetObjField st.jvmHeap a "computedCellState" v with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "com/alexvanyo/composelife/model/GameOfLifeGenealogy", "getSeedCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "seedCellState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/GameOfLifeGenealogy", "getGenerationsPerStep", "()I",
        .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "generationsPerStep" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "getSeedCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "seedCellState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "isRunning", "()Z",
        .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "isRunning" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "getGenerationsPerStep", "()I",
        .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "generationsPerStep" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$Surrogate", "getTargetStepsPerSecond", "()D",
        .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "targetStepsPerSecond" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "cellStateGenealogy$delegate" with
      | some (.heapRef gAddr) =>
        match st.jvmHeap.readField? (.heapRef gAddr) "computedCellState" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getSeedCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "_seedCellState$delegate" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "setSeedCellState",
        "(Lcom/alexvanyo/composelife/model/CellState;)V", newSeed :: .heapRef selfAddr :: rest =>
      match tglWriteDelegate st.jvmHeap selfAddr "_seedCellState$delegate" newSeed with
      | some jh1 =>
        match tglWriteDelegate jh1 selfAddr "seedId$delegate" (.ext (.uuid st.heap.nextUuid)) with
        | some jh2 =>
          .inl (some { st with
            pc := st.pc + 1, stack := rest, jvmHeap := jh2
            heap := { st.heap with nextUuid := st.heap.nextUuid + 1 } })
        | none => .inr none
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getGenerationsPerStep", "()I",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "_generationsPerStep$delegate" with
      | some (.boxedInt x) => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getTargetStepsPerSecond", "()D",
        .heapRef selfAddr :: rest =>
      match tglReadDelegate st.jvmHeap selfAddr "targetStepsPerSecond$delegate" with
      | some (.ext (.boxedDouble d)) => .inl (some { st with pc := st.pc + 1, stack := .f64 d :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "setIsRunning", "(Z)V",
        v :: .heapRef selfAddr :: rest =>
      match v.asI32? with
      | some iv =>
        match tglWriteDelegate st.jvmHeap selfAddr "isRunning$delegate" (.boxedBool (iv != 0)) with
        | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | none => .inr none
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "evolve",
        "(Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.evolveSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "evolveImpl",
        "(Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.evolveImplSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        comp :: _ :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let (na, jh') := st.jvmHeap.allocFast (.instance c (tglUpdFields fs "completion" comp))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef na :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.evolveImplSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1", "invoke",
        "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.evolveImplSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1",
        "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.emitAllSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1",
        "invoke", "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.emitAllSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        comp :: arg :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let fs' := tglUpdFields (tglUpdFields fs "L$0" arg) "completion" comp
        let (na, jh') := st.jvmHeap.allocFast (.instance c fs')
        .inl (some { st with pc := st.pc + 1, stack := .heapRef na :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.withContextSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2", "invoke",
        "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.withContextSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        comp :: _ :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let (na, jh') := st.jvmHeap.allocFast (.instance c (tglUpdFields fs "completion" comp))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef na :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.collectLatestSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1", "invoke",
        "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.collectLatestSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        comp :: arg :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let fs' := tglUpdFields (tglUpdFields fs "L$0" arg) "completion" comp
        let (na, jh') := st.jvmHeap.allocFast (.instance c fs')
        .inl (some { st with pc := st.pc + 1, stack := .heapRef na :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.flowCollectSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1", "invoke",
        "(Lcom/alexvanyo/composelife/model/GameOfLifeGenealogy;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .heapRef _ :: rest =>
      let rv : TglVal := if st.heap.flowCollectSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "L$0" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2", "invoke",
        "(Lcom/alexvanyo/composelife/model/CellState;Lkotlin/Unit;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: cs :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := cs :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3", "emit",
        "(Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: cs :: .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "$cellStateGenealogy" with
      | some (.heapRef gAddr) =>
        match tglSetObjField st.jvmHeap gAddr "computedCellState" cs with
        | some jh' => .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, jvmHeap := jh' })
        | none => .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        comp :: arg :: .heapRef a :: rest =>
      match st.jvmHeap.get? a with
      | some (.instance c fs) =>
        let fs' := tglUpdFields (tglUpdFields fs "L$0" arg) "completion" comp
        let (na, jh') := st.jvmHeap.allocFast (.instance c fs')
        .inl (some { st with pc := st.pc + 1, stack := .heapRef na :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1", "invoke",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | _, _, _, _ => .inr none

local instance : Jvm.HasDefaultIsZero tglHooks := ⟨rfl⟩

/-! ### Throw Hooks for Exception-Table Verification -/

private def tglThrowOnCoroutineScope (exAddr : Nat) : Jvm.JvmThrowHook TglExt TglHeap :=
  fun st instr =>
    match instr with
    | .invokestatic "kotlinx/coroutines/CoroutineScopeKt" "coroutineScope"
        "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
      some (.heapRef exAddr, st.jvmHeap, st.heap)
    | _ => none

private def tglThrowOnClockNow (exAddr : Nat) : Jvm.JvmThrowHook TglExt TglHeap :=
  fun st instr =>
    match instr with
    | .invokeinterface "kotlin/time/Clock" "now" "()Lkotlin/time/Instant;" =>
      some (.heapRef exAddr, st.jvmHeap, st.heap)
    | _ => none

private def tglThrowOnSetComputedCellState (exAddr : Nat) : Jvm.JvmThrowHook TglExt TglHeap :=
  fun st instr =>
    match instr with
    | .invokevirtual "com/alexvanyo/composelife/model/GameOfLifeGenealogy" "setComputedCellState"
        "(Lcom/alexvanyo/composelife/model/CellState;)V" =>
      some (.heapRef exAddr, st.jvmHeap, st.heap)
    | _ => none

/-! ### Section 1: `TemporalGameOfLifeStateImpl` Constructors & Class Initializer (4 progs) -/

theorem temporalGameOfLifeStateImpl_init_equiv
    (seedCell : Nat) (isRunning : Bool) (gensPerStep : UInt32) (targetSps : Float) (hp : TglHeap) :
    let jh0 : Jvm.JvmHeap TglExt := { objects := #[.instance tglClsImpl []] }
    ∃ endSt,
      Jvm.runJvmRes tglHooks 90 TemporalGameOfLifeStateImpl_init_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.cellState seedCell))
          , (2, .i32 (if isRunning then 1 else 0)), (3, .i32 gensPerStep), (4, .f64 targetSps) ]
          hp jh0) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_generationsPerStep$delegate" = some (.boxedInt gensPerStep) ∧
      tglReadDelegate endSt.jvmHeap 0 "targetStepsPerSecond$delegate" = some (.ext (.boxedDouble targetSps)) ∧
      tglReadDelegate endSt.jvmHeap 0 "seedId$delegate" = some (.ext (.uuid hp.nextUuid)) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState seedCell)) ∧
      tglReadDelegate endSt.jvmHeap 0 "isRunning$delegate" = some (.boxedBool isRunning) ∧
      tglReadDelegate endSt.jvmHeap 0 "completedGenerationTracker$delegate" = some (.ext (.recordList [])) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "stepManualTicker" = some (.ext (.channel 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "evolveMutex" = some (.ext (.mutex 0)) := by
  cases isRunning <;> jvm_prove

theorem temporalGameOfLifeStateImpl_init_1_equiv
    (seedCell : Nat) (isRunning : Bool) (gensPerStep : UInt32) (targetSps : Float) (hp : TglHeap) :
    let jh0 : Jvm.JvmHeap TglExt := { objects := #[
      .instance tglClsImpl [],
      .instance tglClsSurr
        [ ("seedCellState", .ext (.cellState seedCell))
        , ("isRunning", .i32 (if isRunning then 1 else 0))
        , ("generationsPerStep", .i32 gensPerStep)
        , ("targetStepsPerSecond", .f64 targetSps) ]] }
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_init_1_prog
        (initTglState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState seedCell)) ∧
      tglReadDelegate endSt.jvmHeap 0 "isRunning$delegate" = some (.boxedBool isRunning) ∧
      tglReadDelegate endSt.jvmHeap 0 "_generationsPerStep$delegate" = some (.boxedInt gensPerStep) ∧
      tglReadDelegate endSt.jvmHeap 0 "targetStepsPerSecond$delegate" = some (.ext (.boxedDouble targetSps)) := by
  cases isRunning <;> jvm_prove

theorem temporalGameOfLifeStateImpl_init_2_equiv
    (seedCell : Nat) (isRunning : Bool) (gensPerStep : UInt32) (targetSps : Float) (hp : TglHeap) :
    let jh0 : Jvm.JvmHeap TglExt := { objects := #[
      .instance tglClsImpl [],
      .instance tglClsSurr
        [ ("seedCellState", .ext (.cellState seedCell))
        , ("isRunning", .i32 (if isRunning then 1 else 0))
        , ("generationsPerStep", .i32 gensPerStep)
        , ("targetStepsPerSecond", .f64 targetSps) ]] }
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_init_2_prog
        (initTglState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState seedCell)) ∧
      tglReadDelegate endSt.jvmHeap 0 "isRunning$delegate" = some (.boxedBool isRunning) ∧
      tglReadDelegate endSt.jvmHeap 0 "_generationsPerStep$delegate" = some (.boxedInt gensPerStep) ∧
      tglReadDelegate endSt.jvmHeap 0 "targetStepsPerSecond$delegate" = some (.ext (.boxedDouble targetSps)) := by
  cases isRunning <;> jvm_prove

theorem temporalGameOfLifeStateImpl_clinit_equiv (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_clinit_prog
        (initTglState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? tglClsImpl "Companion" = some (.heapRef 0) := by
  jvm_prove

/-! ### Section 2: Properties, Delegates, Accessors, Surrogate, Lambdas, and `step` (30 progs) -/

theorem temporalGameOfLifeStateImpl_getCellState_equiv
    (seedCell computedCell : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_getCellState_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (seedCell := seedCell) (computedCell := computedCell))) =
        some (.ext (.cellState computedCell), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_setCellState_equiv
    (seedCell newCell : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_setCellState_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.cellState newCell))] hp
          (mkTglHeap (seedCell := seedCell))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState newCell)) ∧
      tglReadDelegate endSt.jvmHeap 0 "seedId$delegate" = some (.ext (.uuid hp.nextUuid)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_get_generationsPerStep_equiv
    (gps : UInt32) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_get_generationsPerStep_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (gensPerStep := gps))) =
        some (.i32 gps, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_set_generationsPerStep_equiv
    (oldGps newGps : UInt32) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_set_generationsPerStep_prog
        (initTglState [(0, .heapRef 0), (1, .i32 newGps)] hp (mkTglHeap (gensPerStep := oldGps))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_generationsPerStep$delegate" = some (.boxedInt newGps) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_getGenerationsPerStep_equiv
    (gps : UInt32) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_getGenerationsPerStep_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (gensPerStep := gps))) =
        some (.i32 gps, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_setGenerationsPerStep_equiv
    (seedCell computedCell : Nat) (oldGps newGps : UInt32) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_setGenerationsPerStep_prog
        (initTglState [(0, .heapRef 0), (1, .i32 newGps)] hp
          (mkTglHeap (seedCell := seedCell) (computedCell := computedCell) (gensPerStep := oldGps))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState computedCell)) ∧
      tglReadDelegate endSt.jvmHeap 0 "seedId$delegate" = some (.ext (.uuid hp.nextUuid)) ∧
      tglReadDelegate endSt.jvmHeap 0 "_generationsPerStep$delegate" = some (.boxedInt newGps) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_getTargetStepsPerSecond_equiv
    (targetSps : Float) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_getTargetStepsPerSecond_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (targetSps := targetSps))) =
        some (.f64 targetSps, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_setTargetStepsPerSecond_equiv
    (oldSps newSps : Float) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_setTargetStepsPerSecond_prog
        (initTglState [(0, .heapRef 0), (1, .f64 newSps)] hp (mkTglHeap (targetSps := oldSps))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "targetStepsPerSecond$delegate" = some (.ext (.boxedDouble newSps)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_getStatus_equiv
    (isRunning : Bool) (tracker : List TglRecord) (hp : TglHeap) :
    let expVal : TglVal := if isRunning then .heapRef 9 else .ext .pausedStatus
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_getStatus_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (isRunning := isRunning) (tracker := tracker))) =
        some (expVal, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "averageGenerationsPerSecond" =
        (if isRunning then some (.f64 (tglAvgGps hp.durToDoubleFn tracker)) else none) := by
  cases isRunning <;> jvm_prove

theorem temporalGameOfLifeStateImpl_getSeedId_equiv (seedId : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_getSeedId_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (seedId := seedId))) =
        some (.ext (.uuid seedId), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_setSeedId_equiv (oldId newId : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_setSeedId_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.uuid newId))] hp (mkTglHeap (seedId := oldId))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "seedId$delegate" = some (.ext (.uuid newId)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_get_seedCellState_equiv (seedCell : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_get_seedCellState_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (seedCell := seedCell))) =
        some (.ext (.cellState seedCell), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_set_seedCellState_equiv (oldCell newCell : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_set_seedCellState_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.cellState newCell))] hp (mkTglHeap (seedCell := oldCell))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState newCell)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_getSeedCellState_equiv (seedCell : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_getSeedCellState_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (seedCell := seedCell))) =
        some (.ext (.cellState seedCell), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_setSeedCellState_equiv (oldCell newCell : Nat) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_setSeedCellState_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.cellState newCell))] hp (mkTglHeap (seedCell := oldCell))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState newCell)) ∧
      tglReadDelegate endSt.jvmHeap 0 "seedId$delegate" = some (.ext (.uuid hp.nextUuid)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_getCellStateGenealogy_equiv (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_getCellStateGenealogy_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap)) =
        some (.heapRef 8, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_isRunning_equiv (isRunning : Bool) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_isRunning_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (isRunning := isRunning))) =
        some (.i32 (if isRunning then 1 else 0), endSt) := by
  cases isRunning <;> jvm_prove

theorem temporalGameOfLifeStateImpl_setRunning_equiv (oldRun newRun : Bool) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_setRunning_prog
        (initTglState [(0, .heapRef 0), (1, .i32 (if newRun then 1 else 0))] hp
          (mkTglHeap (isRunning := oldRun))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "isRunning$delegate" = some (.boxedBool newRun) := by
  cases newRun <;> jvm_prove

theorem temporalGameOfLifeStateImpl_setIsRunning_equiv (oldRun newRun : Bool) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_setIsRunning_prog
        (initTglState [(0, .heapRef 0), (1, .i32 (if newRun then 1 else 0))] hp
          (mkTglHeap (isRunning := oldRun))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "isRunning$delegate" = some (.boxedBool newRun) := by
  cases newRun <;> jvm_prove

theorem temporalGameOfLifeStateImpl_step_equiv (suspends : Bool) (hp : TglHeap) :
    let hp' := { hp with channelSendSuspends := suspends }
    let expVal : TglVal := if suspends then .ext .suspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes tglHooks 40 TemporalGameOfLifeStateImpl_step_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.continuation 0))] hp' (mkTglHeap (isRunning := true))) =
        some (expVal, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "isRunning$delegate" = some (.boxedBool false) ∧
      endSt.heap.channelSends = hp.channelSends + 1 := by
  cases suspends <;> jvm_prove

theorem temporalGameOfLifeStateImpl_getCompletedGenerationTracker_equiv
    (tracker : List TglRecord) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_getCompletedGenerationTracker_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (tracker := tracker))) =
        some (.ext (.recordList tracker), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_setCompletedGenerationTracker_equiv
    (oldTracker newTracker : List TglRecord) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_setCompletedGenerationTracker_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.recordList newTracker))] hp
          (mkTglHeap (tracker := oldTracker))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "completedGenerationTracker$delegate" =
        some (.ext (.recordList newTracker)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_getSurrogate_equiv
    (seedCell : Nat) (isRunning : Bool) (gps : UInt32) (targetSps : Float) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_getSurrogate_prog
        (initTglState [(0, .heapRef 0)] hp
          (mkTglHeap (seedCell := seedCell) (isRunning := isRunning)
            (gensPerStep := gps) (targetSps := targetSps))) =
        some (.heapRef 9, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "seedCellState" = some (.ext (.cellState seedCell)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "isRunning" = some (.i32 (if isRunning then 1 else 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "generationsPerStep" = some (.i32 gps) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "targetStepsPerSecond" = some (.f64 targetSps) := by
  cases isRunning <;> jvm_prove

theorem temporalGameOfLifeStateImpl_cellStateGenealogy_delegate_lambda_0_equiv
    (seedCell : Nat) (gps : UInt32) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_cellStateGenealogy_delegate_lambda_0_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (seedCell := seedCell) (gensPerStep := gps))) =
        some (.heapRef 9, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "seedCellState" = some (.ext (.cellState seedCell)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "generationsPerStep" = some (.i32 gps) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "computedCellState" = some (.ext (.cellState seedCell)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_evolveImpl_lambda_0_equiv
    (isRunning : Bool) (targetSps : Float) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_lambda_0_prog
        (initTglState [(0, .heapRef 0)] hp
          (mkTglHeap (isRunning := isRunning) (targetSps := targetSps))) =
        some (.pair (.boxedBool isRunning) (.ext (.boxedDouble targetSps)), endSt) := by
  cases isRunning <;> jvm_prove

theorem temporalGameOfLifeStateImpl_access_setCompletedGenerationTracker_equiv
    (oldTracker newTracker : List TglRecord) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_access_setCompletedGenerationTracker_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.recordList newTracker))] hp
          (mkTglHeap (tracker := oldTracker))) =
        some (.unit, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "completedGenerationTracker$delegate" =
        some (.ext (.recordList newTracker)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_access_getCompletedGenerationTracker_equiv
    (tracker : List TglRecord) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_access_getCompletedGenerationTracker_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (tracker := tracker))) =
        some (.ext (.recordList tracker), endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_access_getCellStateGenealogy_equiv (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_access_getCellStateGenealogy_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap)) =
        some (.heapRef 8, endSt) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_access_getSurrogate_equiv
    (seedCell : Nat) (isRunning : Bool) (gps : UInt32) (targetSps : Float) (hp : TglHeap) :
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_access_getSurrogate_prog
        (initTglState [(0, .heapRef 0)] hp
          (mkTglHeap (seedCell := seedCell) (isRunning := isRunning)
            (gensPerStep := gps) (targetSps := targetSps))) =
        some (.heapRef 9, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "seedCellState" = some (.ext (.cellState seedCell)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "isRunning" = some (.i32 (if isRunning then 1 else 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "generationsPerStep" = some (.i32 gps) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "targetStepsPerSecond" = some (.f64 targetSps) := by
  cases isRunning <;> jvm_prove

private theorem tglSetLocal_self {f : Nat → TglVal} {k : Nat} {v : TglVal} (h : f k = v) :
    Jvm.setLocal f k v = f := by
  funext i
  unfold Jvm.setLocal
  split
  · next heq => subst heq; exact h.symm
  · rfl

private theorem tglStepInstr_last (pc : Nat) (xs : List TglRecord) (r : TglRecord)
    (rest : List TglVal) (locs : Nat → TglVal) (jh : Jvm.JvmHeap TglExt) (hp : TglHeap)
    (hLast : xs.getLast? = some r) :
    Jvm.stepInstr tglHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "last" "(Ljava/util/List;)Ljava/lang/Object;")
      ⟨pc, .ext (.recordList xs) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.record r) :: rest, locs, jh, hp⟩) := by
  change (match xs.getLast? with
    | some x =>
      (Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.ext (.record x) :: rest) locs jh hp)) :
        Option TglState ⊕ Option TglVal)
    | none => Sum.inr none) = _
  rw [hLast]

/-! ### Section 3: `getAverageGenerationsPerSecond` Inductive Loop Proof (1 prog) -/

private theorem tglAvgGps_loop_aux
    (r0 r1 : TglRecord) (rs rem : List TglRecord) (acc : UInt32) (locs : Nat → TglVal)
    (hp : TglHeap) (extraFuel : Nat)
    (hLoc0 : locs 0 = .heapRef 0)
    (hLoc3 : locs 3 = .i32 acc)
    (hLoc4 : locs 4 = .ext .recordIter) :
    let jh := mkTglHeap (tracker := r0 :: r1 :: rs)
    let fuel := 22 * rem.length + 25 + extraFuel
    let lastRec := (r0 :: r1 :: rs).getLast (by simp)
    ∃ endSt,
      Jvm.runJvmResFast tglHooks fuel TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog
        19 (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
        ⟨19, [], locs, jh, { hp with iterRem := rem }⟩ =
        some (.f64 (Jvm.i32ToFloat (tglSumGensFold acc rem) /
          hp.durToDoubleFn (lastRec.computedTime - r0.computedTime)), endSt) := by
  induction rem generalizing acc locs hp extraFuel with
  | nil =>
    dsimp only [tglSumGensFold]
    have hLast : (r0 :: r1 :: rs).getLast? = some ((r0 :: r1 :: rs).getLast (by simp)) := by
      rw [List.getLast?_eq_some_getLast]
    have hFuel : 22 * ([] : List TglRecord).length + 25 + extraFuel = extraFuel + 25 := by
      simp only [List.length_nil]; omega
    let jh := mkTglHeap (tracker := r0 :: r1 :: rs)
    let hp0 := { hp with iterRem := [] }
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 0 (.heapRef 0)) 3 (.i32 acc)) 4 (.ext .recordIter)
    have hLocsEq : locs' = locs := by
      simp only [locs', tglSetLocal_self hLoc0, tglSetLocal_self hLoc3, tglSetLocal_self hLoc4]
    let locs1 := Jvm.setLocal locs' 1 (.i32 acc)
    let lastRec := (r0 :: r1 :: rs).getLast (by simp)
    have hPre :
        Jvm.runJvmResFast tglHooks (extraFuel + 25)
          TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 19
          (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
          ⟨19, [], locs', jh, hp0⟩ =
        Jvm.runJvmResFast tglHooks (extraFuel + 18)
          TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 44
          (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 44)
          ⟨44, [.ext (.recordList (r0 :: r1 :: rs))], locs1, jh, hp0⟩ :=
      Jvm.runJvmResFast_of_stepFastN tglHooks 7 (extraFuel + 25)
        TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 19
        (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
        ⟨19, [], locs', jh, hp0⟩ (extraFuel + 18) 44
        (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 44)
        ⟨44, [.ext (.recordList (r0 :: r1 :: rs))], locs1, jh, hp0⟩ (by jvm_rfl)
    have hStep44 :
        Jvm.runJvmResFast tglHooks (extraFuel + 18)
          TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 44
          (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 44)
          ⟨44, [.ext (.recordList (r0 :: r1 :: rs))], locs1, jh, hp0⟩ =
        Jvm.runJvmResFast tglHooks (extraFuel + 17)
          TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 45
          (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 45)
          ⟨45, [.ext (.record lastRec)], locs1, jh, hp0⟩ := by
      have hDrop44 : TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 44 =
          .invokestatic "kotlin/collections/CollectionsKt" "last" "(Ljava/util/List;)Ljava/lang/Object;" ::
            TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 45 := rfl
      rw [hDrop44]
      exact Jvm.runJvmResFast_step_of_stepInstr tglHooks rfl
        (fun h => by cases h.1)
        (tglStepInstr_last 44 (r0 :: r1 :: rs) lastRec [] locs1 jh hp0 hLast) rfl
    have hPost :
        Jvm.runJvmResFast tglHooks (extraFuel + 17)
          TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 45
          (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 45)
          ⟨45, [.ext (.record lastRec)], locs1, jh, hp0⟩ =
        some (.f64 (Jvm.i32ToFloat acc / hp.durToDoubleFn (lastRec.computedTime - r0.computedTime)),
          ⟨60, [.f64 (Jvm.i32ToFloat acc / hp.durToDoubleFn (lastRec.computedTime - r0.computedTime))],
            Jvm.setLocal locs1 2 (.i64 (lastRec.computedTime - r0.computedTime)), jh, hp0⟩) := by
      jvm_rfl
    refine ⟨⟨60, [.f64 (Jvm.i32ToFloat acc / hp.durToDoubleFn (lastRec.computedTime - r0.computedTime))],
      Jvm.setLocal locs1 2 (.i64 (lastRec.computedTime - r0.computedTime)), jh, hp0⟩, ?_⟩
    rw [hFuel, ← hLocsEq, hPre, hStep44, hPost]
  | cons r tl ih =>
    dsimp only [tglSumGensFold]
    have hFuel : 22 * (r :: tl).length + 25 + extraFuel = (22 * tl.length + 25 + (extraFuel + 1)) + 21 := by
      simp only [List.length_cons]; omega
    let jh := mkTglHeap (tracker := r0 :: r1 :: rs)
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 0 (.heapRef 0)) 3 (.i32 acc)) 4 (.ext .recordIter)
    have hLocsEq : locs' = locs := by
      simp only [locs', tglSetLocal_self hLoc0, tglSetLocal_self hLoc3, tglSetLocal_self hLoc4]
    let locsNext :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        locs' 5 (.ext (.record r))) 6 (.ext (.record r))) 8 (.i32 acc)) 7 (.i32 0))
        9 (.i32 r.computedGenerations)) 3 (.i32 (acc + r.computedGenerations))
    have hStepIter :
        Jvm.runJvmResFast tglHooks ((22 * tl.length + 25 + (extraFuel + 1)) + 21)
          TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 19
          (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
          ⟨19, [], locs', jh, { hp with iterRem := r :: tl }⟩ =
        Jvm.runJvmResFast tglHooks (22 * tl.length + 25 + (extraFuel + 1))
          TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 19
          (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
          ⟨19, [], locsNext, jh, { hp with iterRem := tl }⟩ :=
      Jvm.runJvmResFast_of_stepFastN tglHooks 21 ((22 * tl.length + 25 + (extraFuel + 1)) + 21)
        TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 19
        (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
        ⟨19, [], locs', jh, { hp with iterRem := r :: tl }⟩ (22 * tl.length + 25 + (extraFuel + 1)) 19
        (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
        ⟨19, [], locsNext, jh, { hp with iterRem := tl }⟩ (by jvm_rfl)
    obtain ⟨endSt, hEnd⟩ := ih (acc + r.computedGenerations) locsNext hp (extraFuel + 1)
      (by simp [locsNext, locs', Jvm.setLocal])
      (by simp [locsNext, Jvm.setLocal])
      (by simp [locsNext, locs', Jvm.setLocal])
    refine ⟨endSt, ?_⟩
    rw [hFuel, ← hLocsEq, hStepIter]
    exact hEnd

theorem temporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_equiv
    (tracker : List TglRecord) (hp : TglHeap)
    (hLenBound : tracker.length < 2147483648) :
    let fuel := 22 * tracker.length + 50
    ∃ endSt,
      Jvm.runJvmRes tglHooks fuel TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog
        (initTglState [(0, .heapRef 0)] hp (mkTglHeap (tracker := tracker))) =
        some (.f64 (tglAvgGps hp.durToDoubleFn tracker), endSt) := by
  cases tracker with
  | nil =>
    dsimp only [tglAvgGps]
    jvm_prove
  | cons r0 rest =>
    cases rest with
    | nil =>
      dsimp only [tglAvgGps]
      jvm_prove
    | cons r1 rs =>
      dsimp only [tglAvgGps]
      have hSleTrue : (UInt32.toBitVec 2).sle (UInt32.ofNat (r0 :: r1 :: rs).length).toBitVec = true := by
        rw [BitVec.sle_eq_decide]
        have h2 : (UInt32.toBitVec 2).toInt = 2 := rfl
        have hLenNat : (UInt32.ofNat (r0 :: r1 :: rs).length).toBitVec.toNat = (r0 :: r1 :: rs).length := by
          change (r0 :: r1 :: rs).length % 2 ^ 32 = (r0 :: r1 :: rs).length
          exact Nat.mod_eq_of_lt (by omega)
        have hLenInt : (UInt32.ofNat (r0 :: r1 :: rs).length).toBitVec.toInt =
            ((r0 :: r1 :: rs).length : Int) := by
          unfold BitVec.toInt
          rw [hLenNat]
          split <;> omega
        rw [h2, hLenInt]
        have hGe2 : (2 : Int) ≤ ((r0 :: r1 :: rs).length : Int) := by
          simp only [List.length_cons]; omega
        exact decide_eq_true hGe2
      have hFuelEq : 22 * (r0 :: r1 :: rs).length + 50 = (22 * (r1 :: rs).length + 25 + 30) + 17 := by
        simp only [List.length_cons]; omega
      let initLocs := Jvm.setLocal (fun _ => (.i32 0 : TglVal)) 0 (.heapRef 0)
      let loopLocs :=
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal initLocs 2 (.ext (.recordList (r1 :: rs))))
          3 (.i32 0)) 4 (.ext .recordIter)
      obtain ⟨endSt, hLoop⟩ := tglAvgGps_loop_aux r0 r1 rs (r1 :: rs) 0 loopLocs hp 30
        (by simp [loopLocs, initLocs, Jvm.setLocal])
        (by simp [loopLocs, Jvm.setLocal])
        (by simp [loopLocs, Jvm.setLocal])
      refine ⟨endSt, ?_⟩
      apply Jvm.runJvmRes_of_runJvmResFast0
      · rfl
      · rw [hFuelEq]
        rw [← hLoop]
        dsimp only [initTglState, Jvm.initJvmState, List.foldl]
        have hPre4 :
            Jvm.runJvmResFast tglHooks ((22 * (r1 :: rs).length + 25 + 30) + 17)
              TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 0
              TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog
              ⟨0, [], initLocs, mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ =
            Jvm.runJvmResFast tglHooks ((22 * (r1 :: rs).length + 25 + 30) + 13)
              TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 4
              (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 4)
              ⟨4, [.i32 2, .i32 (UInt32.ofNat (r0 :: r1 :: rs).length)], initLocs,
                mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ :=
          Jvm.runJvmResFast_of_stepFastN tglHooks 4 ((22 * (r1 :: rs).length + 25 + 30) + 17)
            TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 0
            TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog
            ⟨0, [], initLocs, mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩
            ((22 * (r1 :: rs).length + 25 + 30) + 13) 4
            (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 4)
            ⟨4, [.i32 2, .i32 (UInt32.ofNat (r0 :: r1 :: rs).length)], initLocs,
              mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ (by jvm_rfl)
        have hStep4 :
            Jvm.runJvmResFast tglHooks ((22 * (r1 :: rs).length + 25 + 30) + 13)
              TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 4
              (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 4)
              ⟨4, [.i32 2, .i32 (UInt32.ofNat (r0 :: r1 :: rs).length)], initLocs,
                mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ =
            Jvm.runJvmResFast tglHooks ((22 * (r1 :: rs).length + 25 + 30) + 12)
              TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 7
              (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 7)
              ⟨7, [], initLocs, mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ := by
          refine Jvm.runJvmResFast_of_stepFastN tglHooks 1 ((22 * (r1 :: rs).length + 25 + 30) + 13)
            TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 4
            (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 4)
            ⟨4, [.i32 2, .i32 (UInt32.ofNat (r0 :: r1 :: rs).length)], initLocs,
              mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩
            ((22 * (r1 :: rs).length + 25 + 30) + 12) 7
            (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 7)
            ⟨7, [], initLocs, mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ ?_
          change Jvm.stepFastN tglHooks 1 (((22 * (r1 :: rs).length + 25 + 30) + 12) + 1)
            TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 4
            (.if_icmpge 7 :: TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 5)
            ⟨4, [.i32 2, .i32 (UInt32.ofNat (r0 :: r1 :: rs).length)], initLocs,
              mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ = _
          simp only [Jvm.stepFastN, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.asI32?,
            hSleTrue, ↓reduceIte]
        have hPost7 :
            Jvm.runJvmResFast tglHooks ((22 * (r1 :: rs).length + 25 + 30) + 12)
              TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 7
              (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 7)
              ⟨7, [], initLocs, mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩ =
            Jvm.runJvmResFast tglHooks (22 * (r1 :: rs).length + 25 + 30)
              TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 19
              (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
              ⟨19, [], loopLocs, mkTglHeap (tracker := r0 :: r1 :: rs), { hp with iterRem := r1 :: rs }⟩ :=
          Jvm.runJvmResFast_of_stepFastN tglHooks 12 ((22 * (r1 :: rs).length + 25 + 30) + 12)
            TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog 7
            (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 7)
            ⟨7, [], initLocs, mkTglHeap (tracker := r0 :: r1 :: rs), hp⟩
            (22 * (r1 :: rs).length + 25 + 30) 19
            (TemporalGameOfLifeStateImpl_getAverageGenerationsPerSecond_prog.drop 19)
            ⟨19, [], loopLocs, mkTglHeap (tracker := r0 :: r1 :: rs), { hp with iterRem := r1 :: rs }⟩ (by jvm_rfl)
        rw [hPre4, hStep4, hPost7]

/-! ### Section 4: `evolve` (WITH `evolve_handlers`) and `evolveImpl` (2 progs) -/

theorem temporalGameOfLifeStateImpl_evolve_equiv
    (lockSuspends : Bool) (algId clkId dispId contId : Nat) (hp : TglHeap) :
    let hp' := { hp with mutexLockSuspends := lockSuspends, coroutineScopeSuspends := true }
    ∃ endSt,
      Jvm.runJvmResWithHandlers tglHooks TemporalGameOfLifeStateImpl_evolve_handlers
        (fun _ _ => none) 120 TemporalGameOfLifeStateImpl_evolve_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.algorithm algId)), (2, .ext (.clock clkId))
          , (3, .ext (.dispatchers dispId)), (4, .ext (.continuation contId)) ]
          hp' (mkTglHeap)) =
        some (.returned (.ext .suspended), endSt) ∧
      endSt.heap.mutexLocked = true ∧
      endSt.heap.coroutineScopeCalls = (if lockSuspends then hp.coroutineScopeCalls else hp.coroutineScopeCalls + 1) := by
  cases lockSuspends <;> jvm_prove

theorem temporalGameOfLifeStateImpl_evolve_resume_label1_equiv
    (algId clkId dispId : Nat) (hp : TglHeap) :
    let hp' := { hp with coroutineScopeSuspends := true }
    let jh0 := mkTglHeap (extraObjs := [
      .instance tglClsEvolve1
        [ ("this$0", .heapRef 0), ("label", .i32 2147483649), ("result", .ext .unitObj)
        , ("L$0", .ext (.algorithm algId)), ("L$1", .ext (.clock clkId))
        , ("L$2", .ext (.dispatchers dispId)), ("L$3", .ext (.mutex 0)) ]])
    ∃ endSt,
      Jvm.runJvmResWithHandlers tglHooks TemporalGameOfLifeStateImpl_evolve_handlers
        (fun _ _ => none) 120 TemporalGameOfLifeStateImpl_evolve_prog
        (initTglState
          [ (0, .heapRef 0), (1, .null), (2, .null), (3, .null), (4, .heapRef 9) ]
          hp' jh0) =
        some (.returned (.ext .suspended), endSt) ∧
      endSt.heap.coroutineScopeCalls = hp.coroutineScopeCalls + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 9) "label" = some (.i32 2) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_evolve_finally_on_throw_equiv
    (seedCell computedCell algId clkId dispId contId : Nat) (hp : TglHeap) :
    let hp' := { hp with mutexLockSuspends := false, mutexUnlocked := false }
    let jh0 := mkTglHeap (seedCell := seedCell) (computedCell := computedCell)
      (extraObjs := [.instance "java/lang/Throwable" []])
    ∃ endSt,
      Jvm.runJvmResWithHandlers tglHooks TemporalGameOfLifeStateImpl_evolve_handlers
        (tglThrowOnCoroutineScope 9) 140 TemporalGameOfLifeStateImpl_evolve_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.algorithm algId)), (2, .ext (.clock clkId))
          , (3, .ext (.dispatchers dispId)), (4, .ext (.continuation contId)) ]
          hp' jh0) =
        some (.thrown (.heapRef 9), endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "_seedCellState$delegate" = some (.ext (.cellState computedCell)) ∧
      tglReadDelegate endSt.jvmHeap 0 "seedId$delegate" = some (.ext (.uuid hp.nextUuid)) ∧
      endSt.heap.mutexLocked = true ∧
      endSt.heap.mutexUnlocked = true := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_evolveImpl_equiv
    (algId clkId dispId contId : Nat) (hp : TglHeap) :
    let hp' := { hp with coroutineScopeSuspends := true }
    ∃ endSt,
      Jvm.runJvmRes tglHooks 130 TemporalGameOfLifeStateImpl_evolveImpl_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.algorithm algId)), (2, .ext (.clock clkId))
          , (3, .ext (.dispatchers dispId)), (4, .ext (.continuation contId)) ]
          hp' (mkTglHeap)) =
        some (.ext .suspended, endSt) ∧
      endSt.heap.coroutineScopeCalls = hp.coroutineScopeCalls + 1 := by
  jvm_prove

/-! ### Section 5: `TemporalGameOfLifeStateImpl$evolve$1` (2 progs) -/

theorem temporalGameOfLifeStateImpl_evolve_1_init_equiv (contId : Nat) (hp : TglHeap) :
    let jh0 := mkTglHeap (extraObjs := [.instance tglClsEvolve1 []])
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_evolve_1_init_prog
        (initTglState [(0, .heapRef 9), (1, .heapRef 0), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "completion" = some (.ext (.continuation contId)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_evolve_1_invokeSuspend_equiv
    (labelVal : UInt32) (suspends : Bool) (hp : TglHeap) :
    let hp' := { hp with evolveSuspends := suspends }
    let jh0 := mkTglHeap (extraObjs := [
      .instance tglClsEvolve1 [("this$0", .heapRef 0), ("label", .i32 labelVal), ("result", .null)]])
    let expVal : TglVal := if suspends then .ext .suspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolve_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 9), (1, .ext .unitObj)] hp' jh0) =
        some (expVal, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "result" = some (.ext .unitObj) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "label" = some (.i32 (labelVal ||| 2147483648)) := by
  cases suspends <;> jvm_prove

/-! ### Section 6: `TemporalGameOfLifeStateImpl$evolve$2$1` (5 progs) -/

theorem temporalGameOfLifeStateImpl_evolve_2_1_equiv
    (algId clkId dispId scopeId contId : Nat) (hp : TglHeap) :
    let hp' := { hp with evolveImplSuspends := true }
    let jhInit := mkTglHeap (extraObjs := [.instance tglClsEvolve21 []])
    let jhObj := mkTglHeap (extraObjs := [
      .instance tglClsEvolve21
        [ ("label", .i32 0), ("this$0", .heapRef 0), ("$$context-GameOfLifeAlgorithm", .ext (.algorithm algId))
        , ("$$context-Clock", .ext (.clock clkId)), ("$$context-ComposeLifeDispatchers", .ext (.dispatchers dispId)) ]])
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolve_2_1_init_prog
        (initTglState
          [ (0, .heapRef 9), (1, .heapRef 0), (2, .ext (.algorithm algId))
          , (3, .ext (.clock clkId)), (4, .ext (.dispatchers dispId)), (5, .ext (.continuation contId)) ]
          hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "$$context-GameOfLifeAlgorithm" = some (.ext (.algorithm algId))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 35 TemporalGameOfLifeStateImpl_evolve_2_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 9), (1, .ext .unitObj)] hp' jhObj) =
        some (.ext .suspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolve_2_1_create_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "completion" = some (.ext (.continuation contId))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolve_2_1_invoke_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (.ext .suspended, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolve_2_1_invoke_1_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (.ext .suspended, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-! ### Section 7: `TemporalGameOfLifeStateImpl$evolveImpl$$inlined$flatMapLatest$1` (4 progs) -/

theorem temporalGameOfLifeStateImpl_evolveImpl_flatMapLatest_1_equiv
    (isRunning : Bool) (targetSps : Float) (fcId contId : Nat) (labelVal : UInt32) (suspends : Bool)
    (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : TglHeap) :
    let hp' := { hp with emitAllSuspends := suspends }
    let jhInit : Jvm.JvmHeap TglExt := { objects := #[.instance tglClsFlatMap1 []] }
    let pairVal : TglVal := .pair (.boxedBool isRunning) (.ext (.boxedDouble targetSps))
    let jhObj : Jvm.JvmHeap TglExt := { objects := #[
      .instance tglClsFlatMap1
        [ ("label", .i32 labelVal), ("L$0", .ext (.flowCollector fcId)), ("L$1", pairVal) ]] }
    let expSuspend : TglVal := if labelVal == 0 && suspends then .ext .suspended else .ext .unitObj
    let expInvoke : TglVal := if suspends then .ext .suspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_evolveImpl__inlined_flatMapLatest_1_init_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 85 TemporalGameOfLifeStateImpl_evolveImpl__inlined_flatMapLatest_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jhObj) =
        some (expSuspend, endSt) ∧
      endSt.heap.lastEmittedFlow =
        (if labelVal == 0 then (if isRunning then "stepTimeTicker" else "emptyFlow") else hp.lastEmittedFlow)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl__inlined_flatMapLatest_1_invoke_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.flowCollector fcId)), (2, pairVal), (3, .ext (.continuation contId)) ]
          hp' jhObj) =
        some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl__inlined_flatMapLatest_1_invoke_1_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.flowCollector fcId)), (2, pairVal), (3, .ext (.continuation contId)) ]
          hp' jhObj) =
        some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, ?_, ?_, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases isRunning <;> cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-! ### Section 8: `TemporalGameOfLifeStateImpl$evolveImpl$1` (2 progs) -/

theorem temporalGameOfLifeStateImpl_evolveImpl_1_init_equiv (contId : Nat) (hp : TglHeap) :
    let jh0 := mkTglHeap (extraObjs := [.instance tglClsEvolveImpl1 []])
    ∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_evolveImpl_1_init_prog
        (initTglState [(0, .heapRef 9), (1, .heapRef 0), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "completion" = some (.ext (.continuation contId)) := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_evolveImpl_1_invokeSuspend_equiv
    (labelVal : UInt32) (suspends : Bool) (hp : TglHeap) :
    let hp' := { hp with evolveImplSuspends := suspends }
    let jh0 := mkTglHeap (extraObjs := [
      .instance tglClsEvolveImpl1 [("this$0", .heapRef 0), ("label", .i32 labelVal), ("result", .null)]])
    let expVal : TglVal := if suspends then .ext .suspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 9), (1, .ext .unitObj)] hp' jh0) =
        some (expVal, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "result" = some (.ext .unitObj) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "label" = some (.i32 (labelVal ||| 2147483648)) := by
  cases suspends <;> jvm_prove

/-! ### Section 9: `TemporalGameOfLifeStateImpl$evolveImpl$2` (6 progs) -/

theorem temporalGameOfLifeStateImpl_evolveImpl_2_equiv
    (algId clkId dispId scopeId contId : Nat) (labelVal : UInt32) (suspends : Bool)
    (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : TglHeap) :
    let hp' := { hp with withContextSuspends := suspends }
    let jhInit := mkTglHeap (extraObjs := [.instance tglClsEvolveImpl2 []])
    let jhObj := mkTglHeap (extraObjs := [
      .instance tglClsEvolveImpl2
        [ ("label", .i32 labelVal), ("L$0", .ext (.coroutineScope scopeId)), ("L$1", .ext (.channel 1))
        , ("$dispatchers", .ext (.dispatchers dispId)), ("this$0", .heapRef 0)
        , ("$algorithm", .ext (.algorithm algId)), ("$stepTicker", .ext (.flow "merged"))
        , ("$clock", .ext (.clock clkId)) ]])
    let expSuspend : TglVal := if labelVal == 0 && suspends then .ext .suspended else .ext .unitObj
    let expInvoke : TglVal := if suspends then .ext .suspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_2_init_prog
        (initTglState
          [ (0, .heapRef 9), (1, .ext (.dispatchers dispId)), (2, .heapRef 0)
          , (3, .ext (.algorithm algId)), (4, .ext (.flow "merged"))
          , (5, .ext (.clock clkId)), (6, .ext (.continuation contId)) ]
          hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "$dispatchers" = some (.ext (.dispatchers dispId))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 75 TemporalGameOfLifeStateImpl_evolveImpl_2_invokeSuspend_prog
        (initTglState [(0, .heapRef 9), (1, .ext .unitObj)] hp' jhObj) =
        some (expSuspend, endSt) ∧
      endSt.heap.withContextCalls =
        (if labelVal == 0 then hp.withContextCalls + 1 else hp.withContextCalls)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 30 TemporalGameOfLifeStateImpl_evolveImpl_2_create_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "L$0" = some (.ext (.coroutineScope scopeId))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_invoke_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_evolveImpl_2_invokeSuspend_lambda_0_prog
        (initTglState [(0, .heapRef 0)] hp' jhObj) =
        some (.heapRef 8, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_invoke_1_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove, ?_, by jvm_prove, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-! ### Section 10: `TemporalGameOfLifeStateImpl$evolveImpl$2$1` (5 progs) -/

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_equiv
    (algId clkId scopeId contId : Nat) (labelVal : UInt32) (suspends : Bool)
    (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : TglHeap) :
    let hp' := { hp with collectLatestSuspends := suspends }
    let jhInit := mkTglHeap (extraObjs := [.instance tglClsEvolveImpl21 []])
    let jhObj := mkTglHeap (extraObjs := [
      .instance tglClsEvolveImpl21
        [ ("label", .i32 labelVal), ("$currentCellStateGenealogy", .ext (.channel 1))
        , ("$algorithm", .ext (.algorithm algId)), ("$stepTicker", .ext (.flow "merged"))
        , ("this$0", .heapRef 0), ("$clock", .ext (.clock clkId)) ]])
    let expSuspend : TglVal := if labelVal == 0 && suspends then .ext .suspended else .ext .unitObj
    let expInvoke : TglVal := if suspends then .ext .suspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_2_1_init_prog
        (initTglState
          [ (0, .heapRef 9), (1, .ext (.channel 1)), (2, .ext (.algorithm algId))
          , (3, .ext (.flow "merged")), (4, .heapRef 0)
          , (5, .ext (.clock clkId)), (6, .ext (.continuation contId)) ]
          hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "$currentCellStateGenealogy" = some (.ext (.channel 1))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 55 TemporalGameOfLifeStateImpl_evolveImpl_2_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 9), (1, .ext .unitObj)] hp' jhObj) =
        some (expSuspend, endSt) ∧
      endSt.heap.collectLatestCalls =
        (if labelVal == 0 then hp.collectLatestCalls + 1 else hp.collectLatestCalls)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_2_1_create_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "this$0" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_1_invoke_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_1_invoke_1_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp' jhObj) =
        some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove, ?_, ?_⟩
  · rcases hLabel with rfl | rfl
    · cases suspends <;> jvm_prove
    · jvm_prove
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-! ### Section 11: `TemporalGameOfLifeStateImpl$evolveImpl$2$1$1` (5 progs + handlers) -/

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_equiv
    (algId clkId : Nat) (tracker : List TglRecord) (nowVal : UInt64)
    (labelVal : UInt32) (suspends : Bool) (hLabel : labelVal = 0 ∨ labelVal = 1) (hp : TglHeap) :
    let hp' := { hp with clockNow := nowVal, flowCollectSuspends := suspends }
    let jhObj := mkTglHeap (tracker := tracker) (extraObjs := [
      .instance tglClsEvolveImpl211
        [ ("label", .i32 labelVal), ("L$0", .heapRef 8)
        , ("$algorithm", .ext (.algorithm algId)), ("$stepTicker", .ext (.flow "merged"))
        , ("this$0", .heapRef 0), ("$clock", .ext (.clock clkId)) ]])
    let expVal : TglVal := if labelVal == 0 && suspends then .ext .suspended else .ext .unitObj
    let expTracker : List TglRecord :=
      if labelVal == 0 then tracker ++ [TglRecord.mk 0 nowVal] else tracker
    ∃ endSt,
      Jvm.runJvmResWithHandlers tglHooks
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_handlers
        (fun _ _ => none) 160 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 9), (1, .ext .unitObj)] hp' jhObj) =
        some (.returned expVal, endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "completedGenerationTracker$delegate" =
        some (.ext (.recordList expTracker)) ∧
      endSt.heap.snapshotMadeCurrent = (if labelVal == 0 then true else hp.snapshotMadeCurrent) ∧
      endSt.heap.snapshotRestored = (if labelVal == 0 then true else hp.snapshotRestored) ∧
      endSt.heap.snapshotApplied = (if labelVal == 0 then true else hp.snapshotApplied) ∧
      endSt.heap.snapshotChecked = (if labelVal == 0 then true else hp.snapshotChecked) ∧
      endSt.heap.snapshotDisposed = (if labelVal == 0 then true else hp.snapshotDisposed) := by
  rcases hLabel with rfl | rfl
  · cases suspends <;> jvm_prove
  · jvm_prove

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_throws_equiv
    (algId clkId : Nat) (tracker : List TglRecord) (hp : TglHeap) :
    let hp' :=
      { hp with snapshotMadeCurrent := false, snapshotRestored := false
                snapshotApplied := false, snapshotChecked := false, snapshotDisposed := false }
    let jhObj := mkTglHeap (tracker := tracker) (extraObjs := [
      .instance tglClsEvolveImpl211
        [ ("label", .i32 0), ("L$0", .heapRef 8)
        , ("$algorithm", .ext (.algorithm algId)), ("$stepTicker", .ext (.flow "merged"))
        , ("this$0", .heapRef 0), ("$clock", .ext (.clock clkId)) ],
      .instance "java/lang/Throwable" []])
    ∃ endSt,
      Jvm.runJvmResWithHandlers tglHooks
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_handlers
        (tglThrowOnClockNow 10) 140 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 9), (1, .ext .unitObj)] hp' jhObj) =
        some (.thrown (.heapRef 10), endSt) ∧
      endSt.heap.snapshotMadeCurrent = true ∧
      endSt.heap.snapshotRestored = true ∧
      endSt.heap.snapshotApplied = false ∧
      endSt.heap.snapshotChecked = false ∧
      endSt.heap.snapshotDisposed = true := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_1_other_equiv
    (algId clkId contId : Nat) (suspends : Bool) (hp : TglHeap) :
    let hp' := { hp with flowCollectSuspends := suspends }
    let jhInit := mkTglHeap (extraObjs := [.instance tglClsEvolveImpl211 []])
    let jhObj := mkTglHeap (extraObjs := [
      .instance tglClsEvolveImpl211
        [ ("label", .i32 0), ("L$0", .heapRef 8)
        , ("$algorithm", .ext (.algorithm algId)), ("$stepTicker", .ext (.flow "merged"))
        , ("this$0", .heapRef 0), ("$clock", .ext (.clock clkId)) ]])
    let expInvoke : TglVal := if suspends then .ext .suspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_init_prog
        (initTglState
          [ (0, .heapRef 9), (1, .ext (.algorithm algId)), (2, .ext (.flow "merged"))
          , (3, .heapRef 0), (4, .ext (.clock clkId)), (5, .ext (.continuation contId)) ]
          hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "this$0" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 30 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_create_prog
        (initTglState [(0, .heapRef 9), (1, .heapRef 8), (2, .ext (.continuation contId))] hp' jhObj) =
        some (.heapRef 10, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "L$0" = some (.heapRef 8)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invoke_prog
        (initTglState [(0, .heapRef 9), (1, .heapRef 8), (2, .ext (.continuation contId))] hp' jhObj) =
        some (expInvoke, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invoke_1_prog
        (initTglState [(0, .heapRef 9), (1, .heapRef 8), (2, .ext (.continuation contId))] hp' jhObj) =
        some (expInvoke, endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, ?_, ?_⟩
  · cases suspends <;> jvm_prove
  · cases suspends <;> jvm_prove

/-! ### Section 12: `TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2` (4 progs) -/

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_1_2_equiv
    (cellId contId : Nat) (hp : TglHeap) :
    let jhInit : Jvm.JvmHeap TglExt := { objects := #[.instance tglClsEvolveImpl2112 []] }
    let jhObj : Jvm.JvmHeap TglExt := { objects := #[
      .instance tglClsEvolveImpl2112 [("label", .i32 0), ("L$0", .ext (.cellState cellId))]] }
    (∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_2_init_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_2_invokeSuspend_prog
        (initTglState [(0, .heapRef 0), (1, .ext .unitObj)] hp jhObj) =
        some (.ext (.cellState cellId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_2_invoke_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.cellState cellId)), (2, .ext .unitObj), (3, .ext (.continuation contId)) ]
          hp jhObj) =
        some (.ext (.cellState cellId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_2_invoke_1_prog
        (initTglState
          [ (0, .heapRef 0), (1, .ext (.cellState cellId)), (2, .ext .unitObj), (3, .ext (.continuation contId)) ]
          hp jhObj) =
        some (.ext (.cellState cellId), endSt)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-! ### Section 13: `TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3` (3 progs + handlers) -/

private def mkTglEmitPreHeap (newCell clkId : Nat) (gps : UInt32) (lastTick : UInt64)
    (tracker : List TglRecord) : Jvm.JvmHeap TglExt :=
  { objects := Array.mk (
      [ .instance tglClsImpl
          [ ("_generationsPerStep$delegate", .heapRef 1)
          , ("targetStepsPerSecond$delegate", .heapRef 2)
          , ("seedId$delegate", .heapRef 3)
          , ("_seedCellState$delegate", .heapRef 4)
          , ("cellStateGenealogy$delegate", .heapRef 5)
          , ("isRunning$delegate", .heapRef 6)
          , ("stepManualTicker", .ext (.channel 0))
          , ("evolveMutex", .ext (.mutex 0))
          , ("completedGenerationTracker$delegate", .heapRef 7) ]
      , .instance tglClsMutState [("value", .boxedInt gps)]
      , .instance tglClsMutState [("value", .ext (.boxedDouble 60.0))]
      , .instance tglClsMutState [("value", .ext (.uuid 1))]
      , .instance tglClsMutState [("value", .ext (.cellState 10))]
      , .instance tglClsState [("value", .heapRef 8)]
      , .instance tglClsMutState [("value", .boxedBool true)]
      , .instance tglClsMutState [("value", .ext (.recordList tracker))]
      , .instance tglClsGenealogy
          [ ("computedCellState", .ext (.cellState newCell))
          , ("seedCellState", .ext (.cellState 10))
          , ("generationsPerStep", .i32 gps) ]
      , .instance tglClsEvolveImpl2113
          [ ("$clock", .ext (.clock clkId)), ("$cellStateGenealogy", .heapRef 8), ("this$0", .heapRef 0) ]
      , .instance tglClsMutSnap []
      , .instance tglClsSnap []
      , .instance tglClsRecord [("computedGenerations", .i32 gps), ("computedTime", .ext (.instant lastTick))]
      , .instance "java/util/ArrayList" [] ])
    statics := [] }

private theorem tglEmit_dropWhile_loop_aux
    (newCell clkId : Nat) (gps : UInt32) (lastTick : UInt64) (tracker : List TglRecord)
    (rem acc : List TglRecord) (yielding : Bool)
    (locs : Nat → TglVal) (hp : TglHeap) (extraFuel : Nat)
    (hLoc3 : locs 3 = .ext (.instant lastTick))
    (hLoc8 : locs 8 = .heapRef 10)
    (hLoc11 : locs 11 = .heapRef 10)
    (hLoc13 : locs 13 = .heapRef 11)
    (hLoc17 : locs 17 = .heapRef 0)
    (hLoc19 : locs 19 = .i32 (if yielding then 1 else 0))
    (hLoc20 : locs 20 = .heapRef 13)
    (hLoc21 : locs 21 = .ext .recordIter) :
    let jh := mkTglEmitPreHeap newCell clkId gps lastTick tracker
    let fuel := 38 * rem.length + 35 + extraFuel
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast tglHooks
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
        fuel TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
        67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
        ⟨67, [], locs, jh, { hp with iterRem := rem, accList := acc }⟩ =
        some (.returned (.ext .unitObj), endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "completedGenerationTracker$delegate" =
        some (.ext (.recordList (tglDropWhileLoop lastTick yielding acc rem))) ∧
      endSt.heap.snapshotRestored = true ∧
      endSt.heap.snapshotApplied = true ∧
      endSt.heap.snapshotChecked = true ∧
      endSt.heap.snapshotDisposed = true := by
  induction rem generalizing acc yielding locs hp extraFuel with
  | nil =>
    dsimp only [tglDropWhileLoop]
    have hFuel : 38 * ([] : List TglRecord).length + 35 + extraFuel = extraFuel + 35 := by
      simp only [List.length_nil]; omega
    let jh := mkTglEmitPreHeap newCell clkId gps lastTick tracker
    let locs' :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
          3 (.ext (.instant lastTick))) 8 (.heapRef 10)) 11 (.heapRef 10))
          13 (.heapRef 11)) 17 (.heapRef 0)) 19 (.i32 (if yielding then 1 else 0)))
          20 (.heapRef 13)) 21 (.ext .recordIter)
    have hLocsEq : locs' = locs := by
      simp only [locs', tglSetLocal_self hLoc3, tglSetLocal_self hLoc8, tglSetLocal_self hLoc11,
        tglSetLocal_self hLoc13, tglSetLocal_self hLoc17, tglSetLocal_self hLoc19,
        tglSetLocal_self hLoc20, tglSetLocal_self hLoc21]
    let jhEnd := ((jh.setFast 7 (.instance tglClsMutState [("value", .ext (.recordList acc))])).allocFast
      (.instance tglClsApplyRes [])).2
    let hpEnd := { hp with
      iterRem := [], accList := acc, snapshotRestored := true,
      snapshotApplied := true, snapshotChecked := true, snapshotDisposed := true }
    let locsEnd := Jvm.setLocal (Jvm.setLocal locs' 25 (.ext .unitObj)) 11 (.ext .unitObj)
    have hNilRun :
        Jvm.runJvmResWithHandlersFast tglHooks
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
          (extraFuel + 35) TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
          67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
          ⟨67, [], locs', jh, { hp with iterRem := [], accList := acc }⟩ =
        some (.returned (.ext .unitObj), ⟨153, [.ext .unitObj], locsEnd, jhEnd, hpEnd⟩) := by
      jvm_rfl
    have hReadAfter :
        tglReadDelegate jhEnd 0 "completedGenerationTracker$delegate" = some (.ext (.recordList acc)) := rfl
    refine ⟨⟨153, [.ext .unitObj], locsEnd, jhEnd, hpEnd⟩, ?_, hReadAfter, rfl, rfl, rfl, rfl⟩
    rw [hFuel, ← hLocsEq, hNilRun]
  | cons r tl ih =>
    dsimp only
    let jh := mkTglEmitPreHeap newCell clkId gps lastTick tracker
    let locs' :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
          3 (.ext (.instant lastTick))) 8 (.heapRef 10)) 11 (.heapRef 10))
          13 (.heapRef 11)) 17 (.heapRef 0)) 19 (.i32 (if yielding then 1 else 0)))
          20 (.heapRef 13)) 21 (.ext .recordIter)
    have hLocsEq : locs' = locs := by
      simp only [locs', tglSetLocal_self hLoc3, tglSetLocal_self hLoc8, tglSetLocal_self hLoc11,
        tglSetLocal_self hLoc13, tglSetLocal_self hLoc17, tglSetLocal_self hLoc19,
        tglSetLocal_self hLoc20, tglSetLocal_self hLoc21]
    cases yielding with
    | true =>
      simp only [tglDropWhileLoop, ↓reduceIte]
      have hFuel : 38 * (r :: tl).length + 35 + extraFuel =
          (38 * tl.length + 35 + (extraFuel + 25)) + 13 := by
        simp only [List.length_cons]; omega
      let locsNext := Jvm.setLocal locs' 22 (.ext (.record r))
      have hStepTrue :
          Jvm.runJvmResWithHandlersFast tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
            ((38 * tl.length + 35 + (extraFuel + 25)) + 13)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
            ⟨67, [], locs', jh, { hp with iterRem := r :: tl, accList := acc }⟩ =
          Jvm.runJvmResWithHandlersFast tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
            (38 * tl.length + 35 + (extraFuel + 25))
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
            ⟨67, [], locsNext, jh, { hp with iterRem := tl, accList := acc ++ [r] }⟩ :=
        Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 13
          ((38 * tl.length + 35 + (extraFuel + 25)) + 13)
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
          67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
          ⟨67, [], locs', jh, { hp with iterRem := r :: tl, accList := acc }⟩
          (38 * tl.length + 35 + (extraFuel + 25)) 67
          (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
          ⟨67, [], locsNext, jh, { hp with iterRem := tl, accList := acc ++ [r] }⟩ (by jvm_rfl)
      obtain ⟨endSt, hEnd, hTr, hR, hA, hC, hD⟩ :=
        ih (acc ++ [r]) true locsNext hp (extraFuel + 25)
          (by simp [locsNext, locs', Jvm.setLocal])
          (by simp [locsNext, locs', Jvm.setLocal])
          (by simp [locsNext, locs', Jvm.setLocal])
          (by simp [locsNext, locs', Jvm.setLocal])
          (by simp [locsNext, locs', Jvm.setLocal])
          (by simp [locsNext, locs', Jvm.setLocal])
          (by simp [locsNext, locs', Jvm.setLocal])
          (by simp [locsNext, locs', Jvm.setLocal])
      refine ⟨endSt, ?_, hTr, hR, hA, hC, hD⟩
      rw [hFuel, ← hLocsEq, hStepTrue]
      exact hEnd
    | false =>
      have hSle := tglCmpI64_sle_zero (lastTick - r.computedTime) 1010
      let locsMid :=
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs' 22 (.ext (.record r)))
          23 (.ext (.record r))) 24 (.i32 0)
      cases hOld : tglIsOldRecord lastTick r with
      | true =>
        simp only [tglDropWhileLoop, Bool.false_eq_true, ↓reduceIte, hOld]
        have hOldSlt : (1010 : UInt64).toBitVec.slt (lastTick - r.computedTime).toBitVec = true := hOld
        rw [hOldSlt] at hSle
        simp only [Bool.not_true] at hSle
        have hFuel : 38 * (r :: tl).length + 35 + extraFuel =
            (38 * tl.length + 35 + (extraFuel + 11)) + 27 := by
          simp only [List.length_cons]; omega
        have hPre95 :
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 11)) + 27)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
              ⟨67, [], locs', jh, { hp with iterRem := r :: tl, accList := acc }⟩ =
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 11)) + 4)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              95 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
              ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
                { hp with iterRem := tl, accList := acc }⟩ :=
          Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 23
            ((38 * tl.length + 35 + (extraFuel + 11)) + 27)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
            ⟨67, [], locs', jh, { hp with iterRem := r :: tl, accList := acc }⟩
            ((38 * tl.length + 35 + (extraFuel + 11)) + 4) 95
            (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
            ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
              { hp with iterRem := tl, accList := acc }⟩ (by jvm_rfl)
        have hStep95 :
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 11)) + 4)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              95 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
              ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
                { hp with iterRem := tl, accList := acc }⟩ =
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 11)) + 3)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              96 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 96)
              ⟨96, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ := by
          refine Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 1
            ((38 * tl.length + 35 + (extraFuel + 11)) + 4)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            95 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
            ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
              { hp with iterRem := tl, accList := acc }⟩
            ((38 * tl.length + 35 + (extraFuel + 11)) + 3) 96
            (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 96)
            ⟨96, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ ?_
          change Jvm.stepFastWithHandlersN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 1
            (((38 * tl.length + 35 + (extraFuel + 11)) + 3) + 1)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            95 (.ifle 98 :: TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 96)
            ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
              { hp with iterRem := tl, accList := acc }⟩ = _
          simp only [Jvm.stepFastWithHandlersN, Jvm.isBranchInstr,
            Jvm.dispatchBranch, Jvm.JvmVal.asI32?, hSle, Bool.false_eq_true, ↓reduceIte]
        have hPost96 :
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 11)) + 3)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              96 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 96)
              ⟨96, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ =
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              (38 * tl.length + 35 + (extraFuel + 11))
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
              ⟨67, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ :=
          Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 3
            ((38 * tl.length + 35 + (extraFuel + 11)) + 3)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            96 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 96)
            ⟨96, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩
            (38 * tl.length + 35 + (extraFuel + 11)) 67
            (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
            ⟨67, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ (by jvm_rfl)
        obtain ⟨endSt, hEnd, hTr, hR, hA, hC, hD⟩ :=
          ih acc false locsMid hp (extraFuel + 11)
            (by simp [locsMid, locs', Jvm.setLocal])
            (by simp [locsMid, locs', Jvm.setLocal])
            (by simp [locsMid, locs', Jvm.setLocal])
            (by simp [locsMid, locs', Jvm.setLocal])
            (by simp [locsMid, locs', Jvm.setLocal])
            (by simp [locsMid, locs', Jvm.setLocal])
            (by simp [locsMid, locs', Jvm.setLocal])
            (by simp [locsMid, locs', Jvm.setLocal])
        refine ⟨endSt, ?_, hTr, hR, hA, hC, hD⟩
        rw [hFuel, ← hLocsEq, hPre95, hStep95, hPost96]
        exact hEnd
      | false =>
        simp only [tglDropWhileLoop, Bool.false_eq_true, ↓reduceIte, hOld]
        have hOldSlt : (1010 : UInt64).toBitVec.slt (lastTick - r.computedTime).toBitVec = false := hOld
        rw [hOldSlt] at hSle
        simp only [Bool.not_false] at hSle
        have hFuel : 38 * (r :: tl).length + 35 + extraFuel =
            (38 * tl.length + 35 + (extraFuel + 5)) + 33 := by
          simp only [List.length_cons]; omega
        let locsNext := Jvm.setLocal locsMid 19 (.i32 1)
        have hPre95 :
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 5)) + 33)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
              ⟨67, [], locs', jh, { hp with iterRem := r :: tl, accList := acc }⟩ =
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 5)) + 10)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              95 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
              ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
                { hp with iterRem := tl, accList := acc }⟩ :=
          Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 23
            ((38 * tl.length + 35 + (extraFuel + 5)) + 33)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
            ⟨67, [], locs', jh, { hp with iterRem := r :: tl, accList := acc }⟩
            ((38 * tl.length + 35 + (extraFuel + 5)) + 10) 95
            (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
            ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
              { hp with iterRem := tl, accList := acc }⟩ (by jvm_rfl)
        have hStep95 :
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 5)) + 10)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              95 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
              ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
                { hp with iterRem := tl, accList := acc }⟩ =
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 5)) + 9)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              98 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 98)
              ⟨98, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ := by
          refine Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 1
            ((38 * tl.length + 35 + (extraFuel + 5)) + 10)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            95 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 95)
            ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
              { hp with iterRem := tl, accList := acc }⟩
            ((38 * tl.length + 35 + (extraFuel + 5)) + 9) 98
            (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 98)
            ⟨98, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ ?_
          change Jvm.stepFastWithHandlersN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 1
            (((38 * tl.length + 35 + (extraFuel + 5)) + 9) + 1)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            95 (.ifle 98 :: TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 96)
            ⟨95, [.i32 (tglCmpI64 (lastTick - r.computedTime) 1010)], locsMid, jh,
              { hp with iterRem := tl, accList := acc }⟩ = _
          simp only [Jvm.stepFastWithHandlersN, Jvm.isBranchInstr,
            Jvm.dispatchBranch, Jvm.JvmVal.asI32?, hSle, ↓reduceIte]
        have hPost98 :
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              ((38 * tl.length + 35 + (extraFuel + 5)) + 9)
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              98 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 98)
              ⟨98, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩ =
            Jvm.runJvmResWithHandlersFast tglHooks
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
              (38 * tl.length + 35 + (extraFuel + 5))
              TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
              67 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
              ⟨67, [], locsNext, jh, { hp with iterRem := tl, accList := acc ++ [r] }⟩ :=
          Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 9
            ((38 * tl.length + 35 + (extraFuel + 5)) + 9)
            TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
            98 (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 98)
            ⟨98, [], locsMid, jh, { hp with iterRem := tl, accList := acc }⟩
            (38 * tl.length + 35 + (extraFuel + 5)) 67
            (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
            ⟨67, [], locsNext, jh, { hp with iterRem := tl, accList := acc ++ [r] }⟩ (by jvm_rfl)
        obtain ⟨endSt, hEnd, hTr, hR, hA, hC, hD⟩ :=
          ih (acc ++ [r]) true locsNext hp (extraFuel + 5)
            (by simp [locsNext, locsMid, locs', Jvm.setLocal])
            (by simp [locsNext, locsMid, locs', Jvm.setLocal])
            (by simp [locsNext, locsMid, locs', Jvm.setLocal])
            (by simp [locsNext, locsMid, locs', Jvm.setLocal])
            (by simp [locsNext, locsMid, locs', Jvm.setLocal])
            (by simp [locsNext, Jvm.setLocal])
            (by simp [locsNext, locsMid, locs', Jvm.setLocal])
            (by simp [locsNext, locsMid, locs', Jvm.setLocal])
        refine ⟨endSt, ?_, hTr, hR, hA, hC, hD⟩
        rw [hFuel, ← hLocsEq, hPre95, hStep95, hPost98]
        exact hEnd

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_equiv
    (newCell clkId contId : Nat) (gps : UInt32) (lastTick : UInt64)
    (tracker : List TglRecord) (hp : TglHeap) :
    let newRec := TglRecord.mk gps lastTick
    let hp' := { hp with clockNow := lastTick }
    let jh0 := mkTglHeap (gensPerStep := gps) (tracker := tracker) (extraObjs := [
      .instance tglClsEvolveImpl2113
        [ ("$clock", .ext (.clock clkId)), ("$cellStateGenealogy", .heapRef 8), ("this$0", .heapRef 0) ]])
    let fuel := 38 * (tracker ++ [newRec]).length + 110
    ∃ endSt,
      Jvm.runJvmResWithHandlers tglHooks
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers
        (fun _ _ => none) fuel TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.cellState newCell)), (2, .ext (.continuation contId))]
          hp' jh0) =
        some (.returned (.ext .unitObj), endSt) ∧
      tglReadDelegate endSt.jvmHeap 0 "completedGenerationTracker$delegate" =
        some (.ext (.recordList ((tracker ++ [newRec]).dropWhile (tglIsOldRecord lastTick)))) ∧
      endSt.heap.snapshotRestored = true ∧
      endSt.heap.snapshotApplied = true ∧
      endSt.heap.snapshotChecked = true ∧
      endSt.heap.snapshotDisposed = true := by
  dsimp only
  let newRec := TglRecord.mk gps lastTick
  let hp' := { hp with clockNow := lastTick }
  let jh0 := mkTglHeap (gensPerStep := gps) (tracker := tracker) (extraObjs := [
    .instance tglClsEvolveImpl2113
      [ ("$clock", .ext (.clock clkId)), ("$cellStateGenealogy", .heapRef 8), ("this$0", .heapRef 0) ]])
  let jhPre := mkTglEmitPreHeap newCell clkId gps lastTick tracker
  let locsInit :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => (.i32 0 : TglVal)) 0 (.heapRef 9))
      1 (.ext (.cellState newCell))) 2 (.ext (.continuation contId))
  let locs67 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal locsInit 3 (.ext (.instant lastTick))) 4 (.ext .snapshotCompanion))
      5 (.heapRef 8)) 6 (.heapRef 0)) 7 (.i32 0)) 8 (.heapRef 10)) 9 (.i32 0)) 10 (.i32 0))
      11 (.heapRef 10)) 12 (.i32 0)) 13 (.heapRef 11)) 14 (.i32 0)) 15 (.heapRef 12))
      16 (.ext (.recordList (tracker ++ [newRec])))) 17 (.heapRef 0))
      18 (.i32 0)) 19 (.i32 0)) 20 (.heapRef 13)) 21 (.ext .recordIter)
  let hpPre := { hp' with snapshotMadeCurrent := true, accList := [] }
  obtain ⟨endSt, hLoop, hTr, hR, hA, hC, hD⟩ :=
    tglEmit_dropWhile_loop_aux newCell clkId gps lastTick tracker (tracker ++ [newRec]) [] false
      locs67 hpPre 8
      (by simp [locs67, Jvm.setLocal])
      (by simp [locs67, Jvm.setLocal])
      (by simp [locs67, Jvm.setLocal])
      (by simp [locs67, Jvm.setLocal])
      (by simp [locs67, Jvm.setLocal])
      (by simp [locs67, Jvm.setLocal])
      (by simp [locs67, Jvm.setLocal])
      (by simp [locs67, Jvm.setLocal])
  rw [tglDropWhileLoop_eq_dropWhile] at hTr
  refine ⟨endSt, ?_, hTr, hR, hA, hC, hD⟩
  apply Jvm.runJvmResWithHandlers_of_fast0
  · rfl
  · have hFuel : 38 * (tracker ++ [newRec]).length + 110 =
        (38 * (tracker ++ [newRec]).length + 35 + 8) + 67 := by omega
    rw [hFuel, ← hLoop]
    dsimp only [initTglState, Jvm.initJvmState, List.foldl]
    have hPreEq :
        Jvm.runJvmResWithHandlersFast tglHooks
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
          ((38 * (tracker ++ [newRec]).length + 35 + 8) + 67)
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog 0
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
          ⟨0, [], locsInit, jh0, hp'⟩ =
        Jvm.runJvmResWithHandlersFast tglHooks
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none)
          (38 * (tracker ++ [newRec]).length + 35 + 8)
          TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog 67
          (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
          ⟨67, [], locs67, jhPre, { hpPre with iterRem := tracker ++ [newRec], accList := [] }⟩ :=
      Jvm.runJvmResWithHandlersFast_of_stepN tglHooks
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers (fun _ _ => none) 67
        ((38 * (tracker ++ [newRec]).length + 35 + 8) + 67)
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog 0
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
        ⟨0, [], locsInit, jh0, hp'⟩
        (38 * (tracker ++ [newRec]).length + 35 + 8) 67
        (TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog.drop 67)
        ⟨67, [], locs67, jhPre, { hpPre with iterRem := tracker ++ [newRec], accList := [] }⟩ (by jvm_rfl)
    exact hPreEq

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_throws_equiv
    (newCell clkId contId : Nat) (gps : UInt32) (lastTick : UInt64)
    (tracker : List TglRecord) (hp : TglHeap) :
    let hp' :=
      { hp with clockNow := lastTick, snapshotMadeCurrent := false, snapshotRestored := false
                snapshotApplied := false, snapshotChecked := false, snapshotDisposed := false }
    let jh0 := mkTglHeap (gensPerStep := gps) (tracker := tracker) (extraObjs := [
      .instance tglClsEvolveImpl2113
        [ ("$clock", .ext (.clock clkId)), ("$cellStateGenealogy", .heapRef 8), ("this$0", .heapRef 0) ],
      .instance "java/lang/Throwable" []])
    ∃ endSt,
      Jvm.runJvmResWithHandlers tglHooks
        TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_handlers
        (tglThrowOnSetComputedCellState 10) 120 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.cellState newCell)), (2, .ext (.continuation contId))]
          hp' jh0) =
        some (.thrown (.heapRef 10), endSt) ∧
      endSt.heap.snapshotMadeCurrent = true ∧
      endSt.heap.snapshotRestored = true ∧
      endSt.heap.snapshotApplied = false ∧
      endSt.heap.snapshotChecked = false ∧
      endSt.heap.snapshotDisposed = true := by
  jvm_prove

theorem temporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_init_and_emit1_equiv
    (newCell clkId contId : Nat) (hp : TglHeap) :
    let jhInit := mkTglHeap (extraObjs := [.instance tglClsEvolveImpl2113 []])
    let jhObj := mkTglHeap (extraObjs := [
      .instance tglClsEvolveImpl2113
        [ ("$clock", .ext (.clock clkId)), ("$cellStateGenealogy", .heapRef 8), ("this$0", .heapRef 0) ]])
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_init_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.clock clkId)), (2, .heapRef 8), (3, .heapRef 0)] hp jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "$clock" = some (.ext (.clock clkId)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "$cellStateGenealogy" = some (.heapRef 8) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "this$0" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_3_emit_1_prog
        (initTglState [(0, .heapRef 9), (1, .ext (.cellState newCell)), (2, .ext (.continuation contId))] hp jhObj) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 8) "computedCellState" = some (.ext (.cellState newCell))) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

/-! ### Section 14: `TemporalGameOfLifeStateImpl$evolveImpl$stepTimeTicker$2$1` (5 progs) -/

theorem temporalGameOfLifeStateImpl_evolveImpl_stepTimeTicker_2_1_equiv
    (targetSps : Float) (fcId contId : Nat) (j0 j1 : UInt64) (labelVal : UInt32)
    (hLabel : labelVal = 0 ∨ labelVal = 1 ∨ labelVal = 2) (hp : TglHeap) :
    let hp' := { hp with delaySuspends := true, collectorEmitSuspends := true }
    let jhInit : Jvm.JvmHeap TglExt := { objects := #[.instance tglClsTicker21 []] }
    let jhObj : Jvm.JvmHeap TglExt := { objects := #[
      .instance tglClsTicker21
        [ ("label", .i32 labelVal), ("$targetStepsPerSecond", .f64 targetSps)
        , ("L$0", .ext (.flowCollector fcId)), ("J$0", .i64 j0), ("J$1", .i64 j1) ]] }
    (∃ endSt,
      Jvm.runJvmRes tglHooks 15 TemporalGameOfLifeStateImpl_evolveImpl_stepTimeTicker_2_1_init_prog
        (initTglState [(0, .heapRef 0), (1, .f64 targetSps), (3, .ext (.continuation contId))] hp' jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$targetStepsPerSecond" = some (.f64 targetSps) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId))) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 75 TemporalGameOfLifeStateImpl_evolveImpl_stepTimeTicker_2_1_invokeSuspend_prog
        (initTglState [(0, .heapRef 0), (1, .ext .unitObj)] hp' jhObj) =
        some (.ext .suspended, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 25 TemporalGameOfLifeStateImpl_evolveImpl_stepTimeTicker_2_1_create_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.flowCollector fcId)), (2, .ext (.continuation contId))] hp' jhObj) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.flowCollector fcId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$targetStepsPerSecond" = some (.f64 targetSps)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_stepTimeTicker_2_1_invoke_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.flowCollector fcId)), (2, .ext (.continuation contId))] hp' jhObj) =
        some (.ext .suspended, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes tglHooks 20 TemporalGameOfLifeStateImpl_evolveImpl_stepTimeTicker_2_1_invoke_1_prog
        (initTglState [(0, .heapRef 0), (1, .ext (.flowCollector fcId)), (2, .ext (.continuation contId))] hp' jhObj) =
        some (.ext .suspended, endSt)) := by
  refine ⟨by jvm_prove, ?_, by jvm_prove, by jvm_prove, by jvm_prove⟩
  rcases hLabel with rfl | rfl | rfl
  · cases hSlt : (hp.durDivFn 1000 targetSps).toBitVec.slt 0#64 <;> jvm_prove
  · jvm_prove
  · cases hSlt : (hp.durDivFn 1000 targetSps).toBitVec.slt 0#64 <;> jvm_prove

end Algorithm.KotlinJvmVerification
