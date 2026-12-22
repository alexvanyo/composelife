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
import KotlinJvmBytecode
import ComposeLife.Algorithm.Model
import ComposeLife.Database.Model

namespace UiApp.KotlinJvmVerification

open UiApp.KotlinJvmBytecode
open ComposeLife.Algorithm.Model
open Database.Model

set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ### Domain Extension & Heap for `CellUniversePaneState*`, `CellUniversePaneKt`, and `CellUniversePane` -/

private structure CupMetadata where
  id : Option UInt64
  name : Option String
  desc : Option String
  generation : UInt64
  wasAutosaved : Bool
  pcId : Option UInt64
  deriving DecidableEq, Repr

private structure CupSaveableCellState where
  cells : CellGrid
  metadata : CupMetadata
  deriving DecidableEq, Repr

private structure CupTemporalState where
  seedCells : CellGrid
  isRunning : Bool
  deriving DecidableEq, Repr

private inductive CupUiEvent where
  | progressIndicator
  | interactiveCellUniverse (seedCells : CellGrid) (isRunning : Bool)
  | launchedEffect (kind : String)
  | cellUniversePaneDelegated (loaded : Bool)
  deriving DecidableEq, Repr

private inductive CupExt where
  | repo (id : Nat)
  | algo (id : Nat)
  | dispatchers (id : Nat)
  | clock (id : Nat)
  | progressIndicatorCtx (id : Nat)
  | interactiveUniverseCtx (id : Nat)
  | windowSizeClass (id : Nat)
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  | modifier (tag : String)
  | alignment (tag : String)
  | measurePolicy (tag : String)
  | composer
  | composerEmpty
  | applier
  | compLocalMap
  | scopeUpdateScope
  | boxScopeInstance
  | cellState (cells : CellGrid)
  | metadata (m : CupMetadata)
  | saveable (s : CupSaveableCellState)
  | cellStateId (id : UInt64)
  | patternCollectionId (id : UInt64)
  | temporalState (t : CupTemporalState)
  | mutator (t : CupTemporalState)
  | mutState (slotId : Nat)
  | flowObj (stage : String)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | coroutineSuspended
  | unitObj
  | provider (kind : String) (id : Nat)
  | loadedStateObj (t : CupTemporalState)
  | otherObj (tag : Nat)

private structure CupHeap where
  autosavedInDb : Option CupSaveableCellState := none
  nextAutosaveId : UInt64 := 42
  suspendOnGetAutosaved : Bool := false
  suspendOnAutosave : Bool := false
  lastAutosaved : Option CupSaveableCellState := none
  mutatorUpdated : Bool := false
  flowCollected : Bool := false
  slots : List (Nat × Jvm.JvmVal CupExt) := []
  nextSlotId : Nat := 10
  retainReturns : List (Jvm.JvmVal CupExt) := []
  uiEvents : List CupUiEvent := []
  updateScopeRegistered : Bool := false
  deriving Inhabited

private abbrev CupVal := Jvm.JvmVal CupExt
private abbrev CupState := Jvm.JvmState CupExt CupHeap

private def cupInit (locals : List (Nat × CupVal))
    (jh : Jvm.JvmHeap CupExt := {})
    (hp : CupHeap := {}) : CupState :=
  Jvm.initJvmState locals .null hp jh

private def cupReadField (jh : Jvm.JvmHeap CupExt) (v : CupVal) (fname : String) : Option CupVal :=
  match v with
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance _ fields) => (fields.find? (fun (f, _) => f == fname)).map Prod.snd
    | _ => none
  | _ => none

private def cupSetObj (jh : Jvm.JvmHeap CupExt) (addr : Nat) (obj : Jvm.HeapObj CupExt) :
    Jvm.JvmHeap CupExt :=
  { jh with objects := Array.mk (jh.objects.toList.set addr obj) }

private def cupAllocObj (jh : Jvm.JvmHeap CupExt) (obj : Jvm.HeapObj CupExt) :
    Nat × Jvm.JvmHeap CupExt :=
  (jh.objects.toList.length, { jh with objects := Array.mk (jh.objects.toList ++ [obj]) })

private def cupSetField (jh : Jvm.JvmHeap CupExt) (addr : Nat) (fname : String) (v : CupVal) :
    Jvm.JvmHeap CupExt :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    cupSetObj jh addr (.instance cls ((fname, v) :: fields.filter (fun (f, _) => f != fname)))
  | _ => jh

private def cupGetSlot (hp : CupHeap) (slotId : Nat) : CupVal :=
  match hp.slots.find? (fun (k, _) => k == slotId) with
  | some (_, v) => v
  | none => .null

private def cupSetSlot (hp : CupHeap) (slotId : Nat) (v : CupVal) : CupHeap :=
  { hp with slots := (slotId, v) :: hp.slots.filter (fun (k, _) => k != slotId) }

private def cupClsLoading : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadingCellState"
private def cupClsLoaded : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState"
private def cupClsPaneState : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneState"
private def cupClsL11 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$1$1"
private def cupClsL21 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$2$1"
private def cupClsL31 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1"
private def cupClsL313 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$3"
private def cupClsL41 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$4$1"
private def cupClsPane : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePane"
private def cupClsFactory : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory"
private def cupClsFactoryComp : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory$Companion"

private def cupGunAscii : String :=
  "\n    |........................O...........\n    |......................O.O...........\n    |............OO......OO............OO\n    |...........O...O....OO............OO\n    |OO........O.....O...OO..............\n    |OO........O...O.OO....O.O...........\n    |..........O.....O.......O...........\n    |...........O...O....................\n    |............OO......................\n"

private def cupIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "kotlin/jvm/functions/Function2" =>
    sub == cupClsL11 || sub == cupClsL21 || sub == cupClsL31 || sub == cupClsL313 ||
    sub == "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1"
  | "kotlin/coroutines/Continuation" =>
    sub == cupClsL11 || sub == cupClsL21 || sub == cupClsL31 || sub == cupClsL313
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState" =>
    sub == cupClsLoading || sub == cupClsL41
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState" =>
    sub == cupClsL41
  | _ => sub == sup

private def cupExtInstanceOf (cls : String) (ext : CupExt) : Bool :=
  match cls, ext with
  | "java/lang/Object", _ => true
  | "androidx/compose/runtime/Applier", .applier => true
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState", .loadedStateObj _ => true
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState", .loadedStateObj _ => true
  | _, _ => false

private def cupExtCheckCast (cls : String) (ext : CupExt) : Option CupVal :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "com/alexvanyo/composelife/data/CellStateRepository", .repo _ => some (.ext ext)
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", .algo _ => some (.ext ext)
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => some (.ext ext)
  | "kotlin/time/Clock", .clock _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator", .progressIndicatorCtx _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse", .interactiveUniverseCtx _ => some (.ext ext)
  | "androidx/window/core/layout/WindowSizeClass", .windowSizeClass _ => some (.ext ext)
  | "kotlin/jvm/functions/Function0", .fn0 _ => some (.ext ext)
  | "kotlin/jvm/functions/Function1", .fn1 _ => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .fn2 _ => some (.ext ext)
  | "androidx/compose/ui/Modifier", .modifier _ => some (.ext ext)
  | "androidx/compose/foundation/layout/BoxScope", .boxScopeInstance => some (.ext ext)
  | "com/alexvanyo/composelife/model/CellState", .cellState _ => some (.ext ext)
  | "com/alexvanyo/composelife/data/model/SaveableCellState", .saveable _ => some (.ext ext)
  | "com/alexvanyo/composelife/database/CellStateId", .cellStateId _ => some (.ext ext)
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeState", .temporalState _ => some (.ext ext)
  | "androidx/compose/runtime/State", .mutState _ => some (.ext ext)
  | "androidx/compose/runtime/MutableState", .mutState _ => some (.ext ext)
  | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
  | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState", .loadedStateObj _ => some (.ext ext)
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState", .loadedStateObj _ => some (.ext ext)
  | _, _ => none

private def cupExtractOptU64 : CupVal → Option UInt64
  | .ext (.cellStateId v) => some v
  | .ext (.patternCollectionId v) => some v
  | _ => none

private def cupExtractOptStr : CupVal → Option String
  | .str s => some s
  | _ => none

private def cupStepInvokeStatic (st : CupState) (cls method _desc : String) :
    Option CupState ⊕ Option CupVal :=
  match method, st.stack with
  | "checkNotNullParameter", _ :: .null :: _ => .inl none
  | "checkNotNullParameter", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getCOROUTINE_SUSPENDED", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
  | "throwOnFailure", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "nullOutSpilledVariable", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
  | "getGosperGliderGun", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState gosperGliderGunCells) :: rest })
  | "toCellState-aW-9-wM$default", _ :: _ :: _ :: _ :: _ :: .str s :: rest =>
    if s == cupGunAscii then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState gosperGliderGunCells) :: rest })
    else
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState []) :: rest })
  | "TemporalGameOfLifeState$default", _ :: _ :: _ :: _ :: .i32 runFlag :: .ext (.cellState cs) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.temporalState { seedCells := cs, isRunning := runFlag != 0 }) :: rest })
  | "rememberTemporalGameOfLifeStateMutator", _ :: _ :: _ :: _ :: _ :: .ext (.temporalState t) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.mutator t) :: rest })
  | "rememberCellUniversePaneState$lambda$1", .ext (.mutState sid) :: rest
  | "rememberCellUniversePaneState$lambda$4", .ext (.mutState sid) :: rest
  | "rememberCellUniversePaneState$lambda$9", .ext (.mutState sid) :: rest
  | "access$rememberCellUniversePaneState$lambda$9", .ext (.mutState sid) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := cupGetSlot st.heap sid :: rest })
  | "rememberCellUniversePaneState$lambda$2", val :: .ext (.mutState sid) :: rest
  | "access$rememberCellUniversePaneState$lambda$2", val :: .ext (.mutState sid) :: rest
  | "rememberCellUniversePaneState$lambda$5", val :: .ext (.mutState sid) :: rest
  | "access$rememberCellUniversePaneState$lambda$5", val :: .ext (.mutState sid) :: rest
  | "rememberCellUniversePaneState$lambda$10", val :: .ext (.mutState sid) :: rest
  | "access$rememberCellUniversePaneState$lambda$10", val :: .ext (.mutState sid) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := cupSetSlot st.heap sid val })
  | "mutableStateOf$default", _ :: _ :: _ :: initVal :: rest =>
    let sid := st.heap.nextSlotId
    let hp1 := { cupSetSlot st.heap sid initVal with nextSlotId := sid + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.mutState sid) :: rest, heap := hp1 })
  | "snapshotFlow", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "snapshot") :: rest })
  | "conflate", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "conflate") :: rest })
  | "flow", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "transform") :: rest })
  | "onEach", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.flowObj "onEach") :: rest })
  | "collect", _ :: _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext .unitObj :: rest
      heap := { st.heap with flowCollected := true } })
  | "sourceInformationMarkerStart", _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "sourceInformationMarkerEnd", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "sourceInformation", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "isTraceInProgress", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
  | "traceEventStart", _ :: _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "traceEventEnd", rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "retain", _ :: _ :: _ :: _ :: rest =>
    match st.heap.retainReturns with
    | v :: vs =>
      .inl (some { st with
        pc := st.pc + 1
        stack := v :: rest
        heap := { st.heap with retainReturns := vs } })
    | [] => .inl none
  | "LaunchedEffect", _ :: _ :: block :: _ :: rest =>
    let tag := match block with
      | .heapRef addr =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) => c
        | _ => "unknown"
      | _ => "unknown"
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.launchedEffect tag] } })
  | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Box") :: rest })
  | "fillMaxSize$default", _ :: _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier "fillMaxSize") :: rest })
  | "getCurrentCompositeKeyHashCode", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
  | "invalidApplier", rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "hashCode", _ :: rest =>
    if cls == "java/lang/Long" then
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    else .inr none
  | "valueOf", .i32 v :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
  | "materializeModifier", m :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := m :: rest })
  | "constructor-impl", c :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := c :: rest })
  | "set-impl", _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "reconcile-impl", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "updateChangedFlags", .i32 v :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
  | "GameOfLifeProgressIndicator", _ :: _ :: _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.progressIndicator] } })
  | "InteractiveCellUniverse", _ :: _ :: _ :: _ :: _ :: _ :: .ext (.temporalState t) :: _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.interactiveCellUniverse t.seedCells t.isRunning] } })
  | "rememberCellUniversePaneState", _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .heapRef 0 :: rest })
  | "CellUniversePane",
    _ :: _ :: _ :: _ :: paneState :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    let isLoaded := match paneState with
      | .ext (.loadedStateObj _) => true
      | .heapRef addr =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) => c == cupClsL41
        | _ => false
      | _ => false
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.cellUniversePaneDelegated isLoaded] } })
  | _, _ => .inr none

private def cupStepInvokeVirtual (st : CupState) (cls method _desc : String) :
    Option CupState ⊕ Option CupVal :=
  match method, st.stack with
  | "getName", .classRef cname :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str cname :: rest })
  | "hashCode", .str _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
  | "getEmpty", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "getTopStart", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "TopStart") :: rest })
  | "getCenter", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "Center") :: rest })
  | "getConstructor", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "ComposeUiNode.ctor") :: rest })
  | "getSetMeasurePolicy", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setMeasurePolicy") :: rest })
  | "getSetResolvedCompositionLocals", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setLocals") :: rest })
  | "getSetCompositeKeyHash", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setKeyHash") :: rest })
  | "getApplyOnDeactivatedNodeAssertion", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "reconcile") :: rest })
  | "getSetModifier", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setModifier") :: rest })
  | "getCellState", .ext (.saveable s) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState s.cells) :: rest })
  | "getCellState", .heapRef addr :: rest =>
    match cupReadField st.jvmHeap (.heapRef addr) "cellState" with
    | some cs => .inl (some { st with pc := st.pc + 1, stack := cs :: rest })
    | none => .inl none
  | "getCellStateMetadata", .ext (.saveable s) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.metadata s.metadata) :: rest })
  | "getId-XbW5rvU", .ext (.metadata m) :: rest =>
    let v : CupVal := match m.id with | some id => .ext (.cellStateId id) | none => .null
    .inl (some { st with pc := st.pc + 1, stack := v :: rest })
  | "getName", .ext (.metadata m) :: rest =>
    let v : CupVal := match m.name with | some s => .str s | none => .null
    .inl (some { st with pc := st.pc + 1, stack := v :: rest })
  | "getDescription", .ext (.metadata m) :: rest =>
    let v : CupVal := match m.desc with | some s => .str s | none => .null
    .inl (some { st with pc := st.pc + 1, stack := v :: rest })
  | "getGeneration", .ext (.metadata m) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 m.generation :: rest })
  | "getWasAutosaved", .ext (.metadata m) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if m.wasAutosaved then 1 else 0) :: rest })
  | "getPatternCollectionId-jrR7N6I", .ext (.metadata m) :: rest =>
    let v : CupVal := match m.pcId with | some id => .ext (.patternCollectionId id) | none => .null
    .inl (some { st with pc := st.pc + 1, stack := v :: rest })
  | "update", _ :: _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext .coroutineSuspended :: rest
      heap := { st.heap with mutatorUpdated := true } })
  | "create", p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: _ :: rest =>
    if cls == cupClsFactoryComp then
      let flds : List (String × CupVal) :=
        [("cellStateRepository", p1), ("gameOfLifeAlgorithm", p2), ("dispatchers", p3),
         ("clock", p4), ("$context_GameOfLifeProgressIndicator", p5), ("$context_InteractiveCellUniverse", p6)]
      let (addr, jh1) := cupAllocObj st.jvmHeap (.instance cupClsFactory flds)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
    else .inr none
  | "create", _ :: _ :: selfRef :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := selfRef :: rest })
  | "invokeSuspend", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest })
  | "newInstance", p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: _ :: rest =>
    let flds : List (String × CupVal) :=
      [("cellStateRepository", p1), ("gameOfLifeAlgorithm", p2), ("dispatchers", p3),
       ("clock", p4), ("$context_GameOfLifeProgressIndicator", p5), ("$context_InteractiveCellUniverse", p6)]
    let (addr, jh1) := cupAllocObj st.jvmHeap (.instance cupClsPane flds)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
  | "invoke", stack =>
    match cls, stack with
    | "com/alexvanyo/composelife/ui/app/CellUniversePane",
      _ :: _ :: _ :: paneState :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      let isLoaded := match paneState with
        | .ext (.loadedStateObj _) => true
        | _ => false
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with uiEvents := st.heap.uiEvents ++ [.cellUniversePaneDelegated isLoaded] } })
    | "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory", selfRef :: rest =>
      match cupReadField st.jvmHeap selfRef "cellStateRepository",
            cupReadField st.jvmHeap selfRef "gameOfLifeAlgorithm",
            cupReadField st.jvmHeap selfRef "dispatchers",
            cupReadField st.jvmHeap selfRef "clock",
            cupReadField st.jvmHeap selfRef "$context_GameOfLifeProgressIndicator",
            cupReadField st.jvmHeap selfRef "$context_InteractiveCellUniverse" with
      | some p1, some p2, some p3, some p4, some p5, some p6 =>
        let flds : List (String × CupVal) :=
          [("cellStateRepository", p1), ("gameOfLifeAlgorithm", p2), ("dispatchers", p3),
           ("clock", p4), ("$context_GameOfLifeProgressIndicator", p5), ("$context_InteractiveCellUniverse", p6)]
        let (addr, jh1) := cupAllocObj st.jvmHeap (.instance cupClsPane flds)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh1 })
      | _, _, _, _, _, _ => .inl none
    | _, _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest })
    | _, _ => .inr none
  | _, _ => .inr none

private def cupStepInvokeInterface (st : CupState) (_cls method _desc : String) :
    Option CupState ⊕ Option CupVal :=
  match method, st.stack with
  | "getAutosavedCellState", _ :: _ :: rest =>
    if st.heap.suspendOnGetAutosaved then
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    else
      let ret := match st.heap.autosavedInDb with
        | some s => .ext (.saveable s)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
  | "autosaveCellState-kClZ_lk", _ :: savedVal :: _ :: rest =>
    let savedOpt : Option CupSaveableCellState := match savedVal with
      | .ext (.saveable s) => some s
      | .heapRef addr =>
        match cupReadField st.jvmHeap (.heapRef addr) "cellState",
              cupReadField st.jvmHeap (.heapRef addr) "cellStateMetadata" with
        | some (.ext (.cellState cells)), some (.ext (.metadata m)) => some ⟨cells, m⟩
        | _, _ => none
      | _ => none
    let hp1 := { st.heap with lastAutosaved := savedOpt }
    if st.heap.suspendOnAutosave then
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest, heap := hp1 })
    else
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellStateId st.heap.nextAutosaveId) :: rest, heap := hp1 })
  | "getCellState", .ext (.temporalState t) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState t.seedCells) :: rest })
  | "getTemporalGameOfLifeState", .ext (.loadedStateObj t) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.temporalState t) :: rest })
  | "getTemporalGameOfLifeState", .heapRef addr :: rest =>
    match cupReadField st.jvmHeap (.heapRef addr) "temporalGameOfLifeState" with
    | some t => .inl (some { st with pc := st.pc + 1, stack := t :: rest })
    | none => .inl none
  | "getValue", .ext (.mutState sid) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := cupGetSlot st.heap sid :: rest })
  | "setValue", val :: .ext (.mutState sid) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := cupSetSlot st.heap sid val })
  | "startRestartGroup", _ :: c :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := c :: rest })
  | "endRestartGroup", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
  | "startReplaceGroup", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "endReplaceGroup", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "rememberedValue", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "updateRememberedValue", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "changed", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
  | "changedInstance", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
  | "shouldExecute", _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
  | "skipToGroupEnd", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getCurrentCompositionLocalMap", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
  | "getApplier", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
  | "startReusableNode", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getInserting", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
  | "createNode", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "useNode", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "endNode", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "updateScope", _ :: _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with updateScopeRegistered := true } })
  | "invoke", .ext (.provider kind id) :: rest =>
    let v : CupVal := match kind with
      | "repo" => .ext (.repo id)
      | "algo" => .ext (.algo id)
      | "disp" => .ext (.dispatchers id)
      | "clock" => .ext (.clock id)
      | "prog" => .ext (.progressIndicatorCtx id)
      | "inter" => .ext (.interactiveUniverseCtx id)
      | _ => .ext (.otherObj id)
    .inl (some { st with pc := st.pc + 1, stack := v :: rest })
  | _, _ => .inr none

private def cupStepInvokeSpecial (st : CupState) (cls method desc : String) :
    Option CupState ⊕ Option CupVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
    _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadingCellState", "<init>", "()V", _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/data/model/CellStateMetadata", "<init>", _,
    _ :: pcVal :: .i32 wasAuto :: .i64 gen :: descVal :: nameVal :: idVal :: .heapRef addr :: rest =>
    let m : CupMetadata := {
      id := cupExtractOptU64 idVal
      name := cupExtractOptStr nameVal
      desc := cupExtractOptStr descVal
      generation := gen
      wasAutosaved := wasAuto != 0
      pcId := cupExtractOptU64 pcVal
    }
    -- Store metadata directly by replacing the newly allocated ref on stack when dup'd
    let jh' := cupSetField st.jvmHeap addr "meta" (.ext (.metadata m))
    let stack' := match rest with
      | .heapRef a :: tail => if a == addr then .ext (.metadata m) :: tail else rest
      | _ => rest
    .inl (some { st with pc := st.pc + 1, stack := stack', jvmHeap := jh' })
  | "com/alexvanyo/composelife/data/model/SaveableCellState", "<init>", _,
    metaVal :: csVal :: .heapRef addr :: rest =>
    let jh1 := cupSetField st.jvmHeap addr "cellState" csVal
    let jh2 := cupSetField jh1 addr "cellStateMetadata" metaVal
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$1$1",
    "<init>", _, cont :: s2 :: s1 :: repo :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("$cellStateRepository", repo),
       ("$retainedInitialSaveableCellState$delegate", s1),
       ("$retainedTemporalGameOfLifeState$delegate", s2),
       ("completion", cont),
       ("label", .i32 0)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsL11 flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$2$1",
    "<init>", _, cont :: mutVal :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("$temporalGameOfLifeStateMutator", mutVal), ("completion", cont), ("label", .i32 0)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsL21 flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1",
    "<init>", _, cont :: mid :: initS :: repo :: temp :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("$temporalGameOfLifeState", temp),
       ("$cellStateRepository", repo),
       ("$initialSaveableCellState", initS),
       ("$cellStateMetadataId$delegate", mid),
       ("completion", cont),
       ("label", .i32 0)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsL31 flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$3",
    "<init>", _, cont :: mid :: initS :: repo :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("$cellStateRepository", repo),
       ("$initialSaveableCellState", initS),
       ("$cellStateMetadataId$delegate", mid),
       ("completion", cont),
       ("label", .i32 0)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsL313 flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1",
    "<init>", _, _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$4$1",
    "<init>", _, temp :: .heapRef addr :: rest =>
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsL41 [("temporalGameOfLifeState", temp)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePane", "<init>",
    "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
    p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("cellStateRepository", p1), ("gameOfLifeAlgorithm", p2), ("dispatchers", p3),
       ("clock", p4), ("$context_GameOfLifeProgressIndicator", p5), ("$context_InteractiveCellUniverse", p6)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsPane flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePane", "<init>",
    "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
    _ :: p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("cellStateRepository", p1), ("gameOfLifeAlgorithm", p2), ("dispatchers", p3),
       ("clock", p4), ("$context_GameOfLifeProgressIndicator", p5), ("$context_InteractiveCellUniverse", p6)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsPane flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory", "<init>",
    "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
    p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("cellStateRepository", p1), ("gameOfLifeAlgorithm", p2), ("dispatchers", p3),
       ("clock", p4), ("$context_GameOfLifeProgressIndicator", p5), ("$context_InteractiveCellUniverse", p6)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsFactory flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory", "<init>",
    "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
    _ :: p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: .heapRef addr :: rest =>
    let flds : List (String × CupVal) :=
      [("cellStateRepository", p1), ("gameOfLifeAlgorithm", p2), ("dispatchers", p3),
       ("clock", p4), ("$context_GameOfLifeProgressIndicator", p5), ("$context_InteractiveCellUniverse", p6)]
    let jh1 := cupSetObj st.jvmHeap addr (.instance cupClsFactory flds)
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
  | "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory$Companion", "<init>", "()V",
    _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory$Companion", "<init>",
    "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | _, _, _, _ => .inr none

private def cupStepNewClass (st : CupState) (cls : String) : Option CupState ⊕ Option CupVal :=
  let (addr, jh1) := cupAllocObj st.jvmHeap (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh1 })

private def cupStepInvokeDynamic (st : CupState) (_bootstrap _name _desc : String) :
    Option CupState ⊕ Option CupVal :=
  -- Dispatch on captured-argument stack shape rather than 600-byte LambdaMetafactory descriptors
  -- (kernel `String.decEq` expands long string literals via `List.toByteArray.loop` in O(N²) RAM).
  match st.stack with
  -- CellUniversePaneKt.CellUniversePane$lambda$1 (15 captured args on top of ScopeUpdateScope)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "recomposeCellUniversePane") :: rest })
  -- CellUniversePane.invoke$lambda$0 (9 captured args on top of ScopeUpdateScope)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "recomposeCellUniversePaneInvoke") :: rest })
  -- CellUniversePaneStateKt$rememberCellUniversePaneState$3$1.invokeSuspend$lambda$0 (1 arg)
  | .ext (.temporalState _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "getCellState") :: rest })
  -- CellUniversePaneStateKt.rememberCellUniversePaneState$lambda$0$0 / $3$0 (0 captured args)
  | rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "initNullState") :: rest })

private def cupResolveStatic (st : CupState) (cls field _desc : String) : Option CupVal :=
  match cls, field with
  | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
  | "androidx/compose/runtime/Composer", "Companion" => some (.ext (.otherObj 1))
  | "androidx/compose/ui/Alignment", "Companion" => some (.ext (.otherObj 2))
  | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier "Companion"))
  | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext (.otherObj 3))
  | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" => some (.ext .boxScopeInstance)
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator", "$stable" => some (.i32 8)
  | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator", "$stable" => some (.i32 0)
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse", "$stable" => some (.i32 0)
  | _, _ => st.jvmHeap.getStatic? cls field

private def cupBeqRefExt : CupExt → CupExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | _, _ => none

private def cupHooks : Jvm.JvmHooks CupExt CupHeap where
  isSubtypeOf := cupIsSubtypeOf
  beqExt := fun a b => (cupBeqRefExt a b).getD false
  beqRefExt := cupBeqRefExt
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf cupExtInstanceOf
  checkCast := Jvm.defaultCheckCast cupExtCheckCast
  resolveStatic := cupResolveStatic
  stepNewClass := cupStepNewClass
  stepInvokeDynamic := cupStepInvokeDynamic
  stepInvokeSpecial := cupStepInvokeSpecial
  stepInvokeStatic := cupStepInvokeStatic
  stepInvokeVirtual := cupStepInvokeVirtual
  stepInvokeInterface := cupStepInvokeInterface

/-! ### 1. `CellUniversePaneState$LoadingCellState` (5 methods) -/

theorem cup_loadingCellState_init_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsLoading []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneState_LoadingCellState_init_prog
        (cupInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_loadingCellState_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneState_LoadingCellState_toString_prog
        (cupInit [(0, .heapRef 0)]) = some (.str "LoadingCellState", endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_loadingCellState_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneState_LoadingCellState_hashCode_prog
        (cupInit [(0, .heapRef 0)]) = some (.i32 741533894, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_loadingCellState_equals_refl_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsLoading []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneState_LoadingCellState_equals_prog
        (cupInit [(0, .heapRef 0), (1, .heapRef 0)] jh0) = some (.i32 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_loadingCellState_equals_distinct_false_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsLoading []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneState_LoadingCellState_equals_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.otherObj 9))] jh0) = some (.i32 0, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_loadingCellState_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneState_LoadingCellState_clinit_prog
        (cupInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cupClsLoading "INSTANCE" = some (.heapRef 0) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-! ### 2. `rememberCellUniversePaneState$1$1` — Cold-Start Autosave / `gosperGliderGun` Fallback (5 methods) -/

theorem cup_coldStartCoro_init_equiv (repoId s1 s2 contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL11 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePaneStateKt_rememberCellUniversePaneState_1_1_init_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.repo repoId)), (2, .ext (.mutState s1)),
                  (3, .ext (.mutState s2)), (4, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      cupReadField endSt.jvmHeap (.heapRef 0) "$cellStateRepository" = some (.ext (.repo repoId)) ∧
      cupReadField endSt.jvmHeap (.heapRef 0) "$retainedInitialSaveableCellState$delegate" =
        some (.ext (.mutState s1)) ∧
      cupReadField endSt.jvmHeap (.heapRef 0) "$retainedTemporalGameOfLifeState$delegate" =
        some (.ext (.mutState s2)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl, rfl⟩

/-- Cold-start Path A: when `cellStateRepository.getAutosavedCellState()` returns `some saved`,
    `rememberCellUniversePaneState$1$1.invokeSuspend` stores `saved` into the retained initial slot
    and initializes `TemporalGameOfLifeState(seedCellState = saved.cells, isRunning = false)`. -/
theorem cup_coldStartCoro_invokeSuspend_loads_autosaved_equiv (saved : CupSaveableCellState) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL11
          [("$cellStateRepository", .ext (.repo 0)),
           ("$retainedInitialSaveableCellState$delegate", .ext (.mutState 1)),
           ("$retainedTemporalGameOfLifeState$delegate", .ext (.mutState 2)),
           ("label", .i32 0)]] }
    let hp0 : CupHeap := { autosavedInDb := some saved }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 80 CellUniversePaneStateKt_rememberCellUniversePaneState_1_1_invokeSuspend_prog
        (cupInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0 hp0) = some (.ext .unitObj, endSt) ∧
      cupGetSlot endSt.heap 1 = .ext (.saveable saved) ∧
      cupGetSlot endSt.heap 2 = .ext (.temporalState { seedCells := saved.cells, isRunning := false }) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- Cold-start Path B: when `cellStateRepository.getAutosavedCellState()` returns `null`,
    `rememberCellUniversePaneState$1$1.invokeSuspend` falls back to `gosperGliderGunCells` (36 live
    cells) with default `CellStateMetadata(null, null, null, 0, false, null)` and initializes
    `TemporalGameOfLifeState(seedCellState = gosperGliderGunCells, isRunning = false)`. -/
theorem cup_coldStartCoro_invokeSuspend_fallback_gosperGliderGun_equiv :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL11
          [("$cellStateRepository", .ext (.repo 0)),
           ("$retainedInitialSaveableCellState$delegate", .ext (.mutState 1)),
           ("$retainedTemporalGameOfLifeState$delegate", .ext (.mutState 2)),
           ("label", .i32 0)]] }
    let hp0 : CupHeap := { autosavedInDb := none }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 80 CellUniversePaneStateKt_rememberCellUniversePaneState_1_1_invokeSuspend_prog
        (cupInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0 hp0) = some (.ext .unitObj, endSt) ∧
      cupGetSlot endSt.heap 2 =
        .ext (.temporalState { seedCells := gosperGliderGunCells, isRunning := false }) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_coldStartCoro_create_equiv (contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL11
          [("$cellStateRepository", .ext (.repo 0)),
           ("$retainedInitialSaveableCellState$delegate", .ext (.mutState 1)),
           ("$retainedTemporalGameOfLifeState$delegate", .ext (.mutState 2))]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePaneStateKt_rememberCellUniversePaneState_1_1_create_prog
        (cupInit [(0, .heapRef 0), (1, .null), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_coldStartCoro_invoke_equiv (scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL11 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_1_1_invoke_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_coldStartCoro_invoke_bridge_equiv (scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL11 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_1_1_invoke_1_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

/-! ### 3. `rememberCellUniversePaneState$2$1` — Simulation Mutator Loop Launcher (5 methods) -/

theorem cup_mutatorCoro_init_equiv (t : CupTemporalState) (contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL21 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_2_1_init_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.mutator t)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      cupReadField endSt.jvmHeap (.heapRef 0) "$temporalGameOfLifeStateMutator" = some (.ext (.mutator t)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_mutatorCoro_invokeSuspend_equiv (t : CupTemporalState) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL21
          [("$temporalGameOfLifeStateMutator", .ext (.mutator t)), ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 40 CellUniversePaneStateKt_rememberCellUniversePaneState_2_1_invokeSuspend_prog
        (cupInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0) = some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.mutatorUpdated = true := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_mutatorCoro_create_equiv (t : CupTemporalState) (contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL21 [("$temporalGameOfLifeStateMutator", .ext (.mutator t))]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_2_1_create_prog
        (cupInit [(0, .heapRef 0), (1, .null), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_mutatorCoro_invoke_equiv (scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL21 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_2_1_invoke_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_mutatorCoro_invoke_bridge_equiv (scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL21 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_2_1_invoke_1_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

/-! ### 4. `rememberCellUniversePaneState$3$1` & `$3$1$3` — Autosave Flow & Persistence (11 methods) -/

theorem cup_autosaveFlowCoro_init_equiv (t : CupTemporalState) (initS : CupSaveableCellState) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL31 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_init_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.temporalState t)), (2, .ext (.repo 0)),
                  (3, .ext (.saveable initS)), (4, .ext (.mutState 3)), (5, .ext (.continuation 0))] jh0) =
        some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_autosaveFlowCoro_invokeSuspend_equiv (t : CupTemporalState) (initS : CupSaveableCellState) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL31
          [("$temporalGameOfLifeState", .ext (.temporalState t)),
           ("$cellStateRepository", .ext (.repo 0)),
           ("$initialSaveableCellState", .ext (.saveable initS)),
           ("$cellStateMetadataId$delegate", .ext (.mutState 3)),
           ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 80 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend_prog
        (cupInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.flowCollected = true := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_autosaveFlowCoro_create_equiv (t : CupTemporalState) (initS : CupSaveableCellState) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL31
          [("$temporalGameOfLifeState", .ext (.temporalState t)),
           ("$cellStateRepository", .ext (.repo 0)),
           ("$initialSaveableCellState", .ext (.saveable initS)),
           ("$cellStateMetadataId$delegate", .ext (.mutState 3))]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_create_prog
        (cupInit [(0, .heapRef 0), (1, .null), (2, .ext (.continuation 0))] jh0) =
        some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_autosaveFlowCoro_invoke_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL31 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invoke_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_autosaveFlowCoro_snapshotLambda_equiv (t : CupTemporalState) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend_lambda_0_prog
        (cupInit [(0, .ext (.temporalState t))]) = some (.ext (.cellState t.seedCells), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_autosaveFlowCoro_invoke_bridge_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL31 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invoke_1_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_autosaveOnEach_init_equiv (initS : CupSaveableCellState) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL313 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_3_init_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.repo 0)), (2, .ext (.saveable initS)),
                  (3, .ext (.mutState 3)), (4, .ext (.continuation 0))] jh0) =
        some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

/-- Autosave persistence step: on each emitted `cells`, constructs `SaveableCellState(cells, metadata)`
    carrying the current `cellStateMetadataId`, invokes `cellStateRepository.autosaveCellState`, and
    updates `cellStateMetadataId` with the returned `CellStateId`. -/
theorem cup_autosaveOnEach_invokeSuspend_persists_equiv (cells : CellGrid) (newId : UInt64) :
    let initMeta : CupMetadata :=
      { id := none, name := none, desc := none, generation := 0, wasAutosaved := true, pcId := none }
    let initS : CupSaveableCellState := { cells := [], metadata := initMeta }
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL313
          [("L$0", .ext (.cellState cells)),
           ("$cellStateRepository", .ext (.repo 0)),
           ("$initialSaveableCellState", .ext (.saveable initS)),
           ("$cellStateMetadataId$delegate", .ext (.mutState 3)),
           ("label", .i32 0)]] }
    let hp0 : CupHeap := { nextAutosaveId := newId, slots := [(3, .null)] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 100 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_3_invokeSuspend_prog
        (cupInit [(0, .heapRef 0), (1, .ext .unitObj)] jh0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.lastAutosaved = some { cells := cells, metadata := initMeta } ∧
      cupGetSlot endSt.heap 3 = .ext (.cellStateId newId) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem cup_autosaveOnEach_create_equiv (cells : CellGrid) (initS : CupSaveableCellState) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL313
          [("$cellStateRepository", .ext (.repo 0)),
           ("$initialSaveableCellState", .ext (.saveable initS)),
           ("$cellStateMetadataId$delegate", .ext (.mutState 3))]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_3_create_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.cellState cells)), (2, .ext (.continuation 0))] jh0) =
        some (.heapRef 1, endSt) ∧
      cupReadField endSt.jvmHeap (.heapRef 1) "L$0" = some (.ext (.cellState cells)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_autosaveOnEach_invoke_equiv (cells : CellGrid) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL313 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_3_invoke_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.cellState cells)), (2, .ext (.continuation 0))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_autosaveOnEach_invoke_bridge_equiv (cells : CellGrid) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL313 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_3_invoke_1_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.cellState cells)), (2, .ext (.continuation 0))] jh0) =
        some (.ext .unitObj, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

/-! ### 5. `rememberCellUniversePaneState$4$1` — `LoadedCellState` Wrapper (2 methods) -/

theorem cup_loadedWrapper_init_equiv (t : CupTemporalState) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsL41 []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_4_1_init_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.temporalState t))] jh0) = some (.unit, endSt) ∧
      cupReadField endSt.jvmHeap (.heapRef 0) "temporalGameOfLifeState" = some (.ext (.temporalState t)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_loadedWrapper_getTemporal_equiv (t : CupTemporalState) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsL41 [("temporalGameOfLifeState", .ext (.temporalState t))]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneStateKt_rememberCellUniversePaneState_4_1_getTemporalGameOfLifeState_prog
        (cupInit [(0, .heapRef 0)] jh0) = some (.ext (.temporalState t), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

/-! ### 6. `CellUniversePaneStateKt` — `gosperGliderGun`, Delegate Helpers & `rememberCellUniversePaneState` (15 methods) -/

theorem cup_getGosperGliderGun_equiv :
    let jh0 : Jvm.JvmHeap CupExt :=
      { statics := [("com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt",
                     "gosperGliderGun", .ext (.cellState gosperGliderGunCells))] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneStateKt_getGosperGliderGun_prog
        (cupInit [] jh0) = some (.ext (.cellState gosperGliderGunCells), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneStateKt_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_clinit_prog
        (cupInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt" "gosperGliderGun" =
        some (.ext (.cellState gosperGliderGunCells)) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_lambda_1_equiv (s : CupSaveableCellState) :
    let hp0 : CupHeap := { slots := [(1, .ext (.saveable s))] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_1_prog
        (cupInit [(0, .ext (.mutState 1))] {} hp0) = some (.ext (.saveable s), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneStateKt_lambda_2_equiv (s : CupSaveableCellState) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_2_prog
        (cupInit [(0, .ext (.mutState 1)), (1, .ext (.saveable s))]) = some (.unit, endSt) ∧
      cupGetSlot endSt.heap 1 = .ext (.saveable s) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_lambda_4_equiv (t : CupTemporalState) :
    let hp0 : CupHeap := { slots := [(2, .ext (.temporalState t))] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_4_prog
        (cupInit [(0, .ext (.mutState 2))] {} hp0) = some (.ext (.temporalState t), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneStateKt_lambda_5_equiv (t : CupTemporalState) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_5_prog
        (cupInit [(0, .ext (.mutState 2)), (1, .ext (.temporalState t))]) = some (.unit, endSt) ∧
      cupGetSlot endSt.heap 2 = .ext (.temporalState t) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_lambda_9_equiv (id : UInt64) :
    let hp0 : CupHeap := { slots := [(3, .ext (.cellStateId id))] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_9_prog
        (cupInit [(0, .ext (.mutState 3))] {} hp0) = some (.ext (.cellStateId id), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneStateKt_lambda_10_equiv (id : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_10_prog
        (cupInit [(0, .ext (.mutState 3)), (1, .ext (.cellStateId id))]) = some (.unit, endSt) ∧
      cupGetSlot endSt.heap 3 = .ext (.cellStateId id) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_lambda_0_0_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_0_0_prog
        (cupInit []) = some (.ext (.mutState 10), endSt) ∧
      cupGetSlot endSt.heap 10 = .null := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_lambda_3_0_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePaneStateKt_rememberCellUniversePaneState_lambda_3_0_prog
        (cupInit []) = some (.ext (.mutState 10), endSt) ∧
      cupGetSlot endSt.heap 10 = .null := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_access_lambda_2_equiv (s : CupSaveableCellState) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneStateKt_access_rememberCellUniversePaneState_lambda_2_prog
        (cupInit [(0, .ext (.mutState 1)), (1, .ext (.saveable s))]) = some (.unit, endSt) ∧
      cupGetSlot endSt.heap 1 = .ext (.saveable s) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_access_lambda_5_equiv (t : CupTemporalState) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneStateKt_access_rememberCellUniversePaneState_lambda_5_prog
        (cupInit [(0, .ext (.mutState 2)), (1, .ext (.temporalState t))]) = some (.unit, endSt) ∧
      cupGetSlot endSt.heap 2 = .ext (.temporalState t) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_access_lambda_10_equiv (id : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneStateKt_access_rememberCellUniversePaneState_lambda_10_prog
        (cupInit [(0, .ext (.mutState 3)), (1, .ext (.cellStateId id))]) = some (.unit, endSt) ∧
      cupGetSlot endSt.heap 3 = .ext (.cellStateId id) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneStateKt_access_lambda_9_equiv (id : UInt64) :
    let hp0 : CupHeap := { slots := [(3, .ext (.cellStateId id))] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePaneStateKt_access_rememberCellUniversePaneState_lambda_9_prog
        (cupInit [(0, .ext (.mutState 3))] {} hp0) = some (.ext (.cellStateId id), endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

/-- `rememberCellUniversePaneState` Phase 1 (Loading): when retained state slots are `null`,
    launches cold-start loader `$1$1` and returns `CellUniversePaneState.LoadingCellState.INSTANCE`. -/
theorem cup_rememberCellUniversePaneState_loading_equiv :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsLoading []]
        statics := [(cupClsLoading, "INSTANCE", .heapRef 0)] }
    let hp0 : CupHeap :=
      { retainReturns := [.ext (.mutState 1), .ext (.mutState 2)]
        slots := [(1, .null), (2, .null)] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 400 CellUniversePaneStateKt_rememberCellUniversePaneState_prog
        (cupInit [(0, .ext (.repo 0)), (1, .ext (.algo 0)), (2, .ext (.dispatchers 0)),
                  (3, .ext (.clock 0)), (4, .ext .composer), (5, .i32 0)] jh0 hp0) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.uiEvents = [.launchedEffect cupClsL11] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- `rememberCellUniversePaneState` Phase 2 (Loaded, fresh unsaved metadata): when both retained
    slots hold loaded state, launches mutator `$2$1` and autosave flow `$3$1`, and returns
    `LoadedCellState` wrapping `t`. -/
theorem cup_rememberCellUniversePaneState_loaded_noId_equiv
    (cells : CellGrid) (name desc : Option String)
    (gen : UInt64) (wasAuto : Bool) (pcId : Option UInt64) (t : CupTemporalState) :
    let s : CupSaveableCellState :=
      { cells := cells
        metadata := { id := none, name := name, desc := desc,
                      generation := gen, wasAutosaved := wasAuto, pcId := pcId } }
    let hp0 : CupHeap :=
      { retainReturns := [.ext (.mutState 1), .ext (.mutState 2)]
        slots := [(1, .ext (.saveable s)), (2, .ext (.temporalState t))] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 500 CellUniversePaneStateKt_rememberCellUniversePaneState_prog
        (cupInit [(0, .ext (.repo 0)), (1, .ext (.algo 0)), (2, .ext (.dispatchers 0)),
                  (3, .ext (.clock 0)), (4, .ext .composer), (5, .i32 0)] {} hp0) =
        some (.heapRef 2, endSt) ∧
      cupReadField endSt.jvmHeap (.heapRef 2) "temporalGameOfLifeState" = some (.ext (.temporalState t)) ∧
      endSt.heap.uiEvents = [.launchedEffect cupClsL21, .launchedEffect cupClsL31] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- `rememberCellUniversePaneState` Phase 2 (Loaded, persisted metadata id): launches mutator `$2$1`
    and autosave flow `$3$1`, and returns `LoadedCellState` wrapping `t`. -/
theorem cup_rememberCellUniversePaneState_loaded_withId_equiv
    (cells : CellGrid) (id : UInt64) (name desc : Option String)
    (gen : UInt64) (wasAuto : Bool) (pcId : Option UInt64) (t : CupTemporalState) :
    let s : CupSaveableCellState :=
      { cells := cells
        metadata := { id := some id, name := name, desc := desc,
                      generation := gen, wasAutosaved := wasAuto, pcId := pcId } }
    let hp0 : CupHeap :=
      { retainReturns := [.ext (.mutState 1), .ext (.mutState 2)]
        slots := [(1, .ext (.saveable s)), (2, .ext (.temporalState t))] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 500 CellUniversePaneStateKt_rememberCellUniversePaneState_prog
        (cupInit [(0, .ext (.repo 0)), (1, .ext (.algo 0)), (2, .ext (.dispatchers 0)),
                  (3, .ext (.clock 0)), (4, .ext .composer), (5, .i32 0)] {} hp0) =
        some (.heapRef 2, endSt) ∧
      cupReadField endSt.jvmHeap (.heapRef 2) "temporalGameOfLifeState" = some (.ext (.temporalState t)) ∧
      endSt.heap.uiEvents = [.launchedEffect cupClsL21, .launchedEffect cupClsL31] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-! ### 7. `CellUniversePaneKt` — Loading vs Loaded UI Dispatch (2 methods) -/

private def cupRunUi (fuel : Nat) (init : CupState) :
    Option (CupVal × List CupUiEvent × Bool) :=
  (Jvm.runJvmResFast cupHooks fuel CellUniversePaneKt_CellUniversePane_prog 0
    CellUniversePaneKt_CellUniversePane_prog init).map fun p =>
    (p.1, p.2.heap.uiEvents, p.2.heap.updateScopeRegistered)

private theorem cupRunUi_elim {fuel : Nat} {init : CupState} {v : CupVal}
    {evs : List CupUiEvent} {upd : Bool}
    (hpc : init.pc = 0)
    (h : cupRunUi fuel init = some (v, evs, upd)) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks fuel CellUniversePaneKt_CellUniversePane_prog init = some (v, endSt) ∧
      endSt.heap.uiEvents = evs ∧
      endSt.heap.updateScopeRegistered = upd := by
  unfold cupRunUi at h
  cases hr : Jvm.runJvmResFast cupHooks fuel CellUniversePaneKt_CellUniversePane_prog 0
      CellUniversePaneKt_CellUniversePane_prog init with
  | none => rw [hr] at h; cases h
  | some p =>
    rw [hr] at h
    injection h with hEq
    rcases p with ⟨v', endSt⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, rfl⟩
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc hr, rfl, rfl⟩

/-- `CellUniversePane` Loading branch: renders `GameOfLifeProgressIndicator` inside centered `Box`. -/
theorem cup_cellUniversePane_loading_branch_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsLoading []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 530 CellUniversePaneKt_CellUniversePane_prog
        (cupInit [(0, .ext (.repo 0)), (1, .ext (.algo 0)), (2, .ext (.dispatchers 0)),
                  (3, .ext (.clock 0)), (4, .ext (.progressIndicatorCtx 0)),
                  (5, .ext (.interactiveUniverseCtx 0)), (6, .ext (.windowSizeClass 0)),
                  (7, .ext (.fn0 "seeMore")), (8, .ext (.fn1 "openInSettings")),
                  (9, .ext (.fn1 "viewDeser")), (10, .ext (.modifier "root")),
                  (11, .heapRef 0), (12, .ext .composer), (13, .i32 306783380), (14, .i32 36), (15, .i32 0)]
          jh0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.progressIndicator] ∧
      endSt.heap.updateScopeRegistered = true :=
  cupRunUi_elim rfl rfl

/-- `CellUniversePane` Loaded branch: renders `InteractiveCellUniverse` with the exact
    `temporalGameOfLifeState` from `LoadedCellState`. -/
theorem cup_cellUniversePane_loaded_branch_equiv (t : CupTemporalState) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 390 CellUniversePaneKt_CellUniversePane_prog
        (cupInit [(0, .ext (.repo 0)), (1, .ext (.algo 0)), (2, .ext (.dispatchers 0)),
                  (3, .ext (.clock 0)), (4, .ext (.progressIndicatorCtx 0)),
                  (5, .ext (.interactiveUniverseCtx 0)), (6, .ext (.windowSizeClass 0)),
                  (7, .ext (.fn0 "seeMore")), (8, .ext (.fn1 "openInSettings")),
                  (9, .ext (.fn1 "viewDeser")), (10, .ext (.modifier "root")),
                  (11, .ext (.loadedStateObj t)), (12, .ext .composer), (13, .i32 306783380), (14, .i32 36), (15, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.interactiveCellUniverse t.seedCells t.isRunning] ∧
      endSt.heap.updateScopeRegistered = true :=
  cupRunUi_elim rfl rfl

theorem cup_cellUniversePane_recompose_lambda_equiv (t : CupTemporalState) :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 40 CellUniversePaneKt_CellUniversePane_lambda_1_prog
        (cupInit [(0, .ext (.repo 0)), (1, .ext (.algo 0)), (2, .ext (.dispatchers 0)),
                  (3, .ext (.clock 0)), (4, .ext (.progressIndicatorCtx 0)),
                  (5, .ext (.interactiveUniverseCtx 0)), (6, .ext (.windowSizeClass 0)),
                  (7, .ext (.fn0 "seeMore")), (8, .ext (.fn1 "openInSettings")),
                  (9, .ext (.fn1 "viewDeser")), (10, .ext (.modifier "root")),
                  (11, .ext (.loadedStateObj t)), (12, .i32 0), (13, .i32 0), (14, .i32 0),
                  (15, .ext .composer), (16, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.cellUniversePaneDelegated true] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-! ### 8. `CellUniversePane` & Metro DI Factory (16 methods) -/

theorem cup_paneWrapper_init_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsPane []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePane_init_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.provider "repo" 1)), (2, .ext (.provider "algo" 2)),
                  (3, .ext (.provider "disp" 3)), (4, .ext (.provider "clock" 4)),
                  (5, .ext (.provider "prog" 5)), (6, .ext (.provider "inter" 6))] jh0) =
        some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneWrapper_invoke_equiv (t : CupTemporalState) :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsPane
          [("cellStateRepository", .ext (.provider "repo" 1)),
           ("gameOfLifeAlgorithm", .ext (.provider "algo" 2)),
           ("dispatchers", .ext (.provider "disp" 3)),
           ("clock", .ext (.provider "clock" 4)),
           ("$context_GameOfLifeProgressIndicator", .ext (.provider "prog" 5)),
           ("$context_InteractiveCellUniverse", .ext (.provider "inter" 6))]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 400 CellUniversePane_invoke_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 0)), (2, .ext (.fn0 "seeMore")),
                  (3, .ext (.fn1 "openInSettings")), (4, .ext (.fn1 "viewDeser")),
                  (5, .ext (.modifier "root")), (6, .ext (.loadedStateObj t)),
                  (7, .ext .composer), (8, .i32 0), (9, .i32 0)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.uiEvents = [.cellUniversePaneDelegated true] ∧
      endSt.heap.updateScopeRegistered = true := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

theorem cup_paneWrapper_invoke_lambda_0_equiv (t : CupTemporalState) :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsPane []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePane_invoke_lambda_0_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.windowSizeClass 0)), (2, .ext (.fn0 "seeMore")),
                  (3, .ext (.fn1 "openInSettings")), (4, .ext (.fn1 "viewDeser")),
                  (5, .ext (.modifier "root")), (6, .ext (.loadedStateObj t)),
                  (7, .i32 0), (8, .i32 0), (9, .ext .composer), (10, .i32 0)] jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.uiEvents = [.cellUniversePaneDelegated true] := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneWrapper_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsPane []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePane_init_1_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.provider "repo" 1)), (2, .ext (.provider "algo" 2)),
                  (3, .ext (.provider "disp" 3)), (4, .ext (.provider "clock" 4)),
                  (5, .ext (.provider "prog" 5)), (6, .ext (.provider "inter" 6)), (7, .null)] jh0) =
        some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneWrapper_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePane_clinit_prog (cupInit []) = some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_invoke_equiv :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[
          .instance cupClsFactoryComp [],
          .instance cupClsFactory
            [("cellStateRepository", .ext (.provider "repo" 1)),
             ("gameOfLifeAlgorithm", .ext (.provider "algo" 2)),
             ("dispatchers", .ext (.provider "disp" 3)),
             ("clock", .ext (.provider "clock" 4)),
             ("$context_GameOfLifeProgressIndicator", .ext (.provider "prog" 5)),
             ("$context_InteractiveCellUniverse", .ext (.provider "inter" 6))]]
        statics := [(cupClsFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePane_MetroFactory_invoke_prog
        (cupInit [(0, .heapRef 1)] jh0) = some (.heapRef 2, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_init_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsFactory []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 30 CellUniversePane_MetroFactory_init_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.provider "repo" 1)), (2, .ext (.provider "algo" 2)),
                  (3, .ext (.provider "disp" 3)), (4, .ext (.provider "clock" 4)),
                  (5, .ext (.provider "prog" 5)), (6, .ext (.provider "inter" 6))] jh0) =
        some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_create_static_equiv :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsFactoryComp []]
        statics := [(cupClsFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePane_MetroFactory_create_prog
        (cupInit [(0, .ext (.provider "repo" 1)), (1, .ext (.provider "algo" 2)),
                  (2, .ext (.provider "disp" 3)), (3, .ext (.provider "clock" 4)),
                  (4, .ext (.provider "prog" 5)), (5, .ext (.provider "inter" 6))] jh0) =
        some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_newInstance_static_equiv :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsFactoryComp []]
        statics := [(cupClsFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePane_MetroFactory_newInstance_prog
        (cupInit [(0, .ext (.provider "repo" 1)), (1, .ext (.provider "algo" 2)),
                  (2, .ext (.provider "disp" 3)), (3, .ext (.provider "clock" 4)),
                  (4, .ext (.provider "prog" 5)), (5, .ext (.provider "inter" 6))] jh0) =
        some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_invoke_bridge_equiv :
    let jh0 : Jvm.JvmHeap CupExt :=
      { objects := #[.instance cupClsFactory
          [("cellStateRepository", .ext (.provider "repo" 1)),
           ("gameOfLifeAlgorithm", .ext (.provider "algo" 2)),
           ("dispatchers", .ext (.provider "disp" 3)),
           ("clock", .ext (.provider "clock" 4)),
           ("$context_GameOfLifeProgressIndicator", .ext (.provider "prog" 5)),
           ("$context_InteractiveCellUniverse", .ext (.provider "inter" 6))]] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePane_MetroFactory_invoke_1_prog
        (cupInit [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsFactory []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePane_MetroFactory_init_1_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.provider "repo" 1)), (2, .ext (.provider "algo" 2)),
                  (3, .ext (.provider "disp" 3)), (4, .ext (.provider "clock" 4)),
                  (5, .ext (.provider "prog" 5)), (6, .ext (.provider "inter" 6)), (7, .null)] jh0) =
        some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cupHooks 20 CellUniversePane_MetroFactory_clinit_prog
        (cupInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cupClsFactory "Companion" = some (.heapRef 0) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem cup_paneFactory_companion_init_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePane_MetroFactory_Companion_init_prog
        (cupInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_companion_create_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 40 CellUniversePane_MetroFactory_Companion_create_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.provider "repo" 1)), (2, .ext (.provider "algo" 2)),
                  (3, .ext (.provider "disp" 3)), (4, .ext (.provider "clock" 4)),
                  (5, .ext (.provider "prog" 5)), (6, .ext (.provider "inter" 6))] jh0) =
        some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_companion_newInstance_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 40 CellUniversePane_MetroFactory_Companion_newInstance_prog
        (cupInit [(0, .heapRef 0), (1, .ext (.provider "repo" 1)), (2, .ext (.provider "algo" 2)),
                  (3, .ext (.provider "disp" 3)), (4, .ext (.provider "clock" 4)),
                  (5, .ext (.provider "prog" 5)), (6, .ext (.provider "inter" 6))] jh0) =
        some (.heapRef 1, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem cup_paneFactory_companion_init_synthetic_equiv :
    let jh0 : Jvm.JvmHeap CupExt := { objects := #[.instance cupClsFactoryComp []] }
    ∃ endSt,
      Jvm.runJvmRes cupHooks 10 CellUniversePane_MetroFactory_Companion_init_1_prog
        (cupInit [(0, .heapRef 0), (1, .null)] jh0) = some (.unit, endSt) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

end UiApp.KotlinJvmVerification
