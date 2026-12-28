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
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    Wave 9E — Part 1: MetroFactory (+ Companion + Wrapper) Verification (43 progs)
      1. `InteractiveCellUniverse` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs)
      2. `InteractiveCellUniverseOverlay` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs)
      3. `GameOfLifeProgressIndicator$MetroFactory` + `$MetroFactory$Companion` (11 progs)
    ============================================================================ -/

private def w9em1ClsIcu : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse"

private def w9em1ClsIcuMf : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory"

private def w9em1ClsIcuMfComp : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory$Companion"

private def w9em1ClsIcuKt : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt"

private def w9em1ClsOverlay : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay"

private def w9em1ClsOverlayMf : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory"

private def w9em1ClsOverlayMfComp : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory$Companion"

private def w9em1ClsOverlayKt : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt"

private def w9em1ClsProgInd : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator"

private def w9em1ClsProgIndMf : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory"

private def w9em1ClsProgIndMfComp : String :=
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory$Companion"

private inductive W9EMf1Ext where
  | provider (tag : Nat) (id : Nat)
  | provided (tag : Nat) (id : Nat)
  | arg (tag : Nat) (id : Nat)
  | modCompanion
  | composer
  | scopeUpdateScope
  | recomposeLam (kind : Nat) (recvAddr : Nat) (changed defMask : UInt32)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9EMf1Val := Jvm.JvmVal W9EMf1Ext

private structure W9EMf1IcuCall where
  cspId : Nat
  crwId : Nat
  fsmId : Nat
  mcwId : Nat
  ovId : Nat
  modIsCompanion : Bool
  stateIsNull : Bool
  ch0 : UInt32
  ch1 : UInt32
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9EMf1OverlayCall where
  actionCardId : Nat
  modIsCompanion : Bool
  ch0 : UInt32
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9EMf1Heap where
  paramChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  icuCalls : List W9EMf1IcuCall := []
  overlayCalls : List W9EMf1OverlayCall := []
  updatedScopes : List (Nat × Nat × UInt32 × UInt32) := []
  deriving Repr, Inhabited

private abbrev W9EMf1State := Jvm.JvmState W9EMf1Ext W9EMf1Heap

private def w9em1InitState (slots : List (Nat × W9EMf1Val))
    (hp : W9EMf1Heap := {}) (jh : Jvm.JvmHeap W9EMf1Ext := {}) : W9EMf1State :=
  Jvm.initJvmState slots .null hp jh

private def w9em1BeqRefExt : W9EMf1Ext → W9EMf1Ext → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .modCompanion, .modCompanion => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9em1ProvidedId : W9EMf1Val → Nat
  | .ext (.provided _ id) => id
  | _ => 0

private def w9em1IsModComp : W9EMf1Val → Bool
  | .ext .modCompanion => true
  | _ => false

private def w9em1Heap1 (cls : String) : Jvm.JvmHeap W9EMf1Ext :=
  { objects := #[.instance cls []] }

private def w9em1Field (jh : Jvm.JvmHeap W9EMf1Ext) (addr : Nat) (f : String) : Option W9EMf1Val :=
  jh.readField? (.heapRef addr) f

private def w9em1Hooks0 : Jvm.JvmHooks W9EMf1Ext W9EMf1Heap where
  beqRefExt := w9em1BeqRefExt
  extDisjointFromHeap := fun _ => true
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/Modifier", .ext .modCompanion => some v
    | "com/alexvanyo/composelife/model/CellStateParser", .ext (.provided 1 _) => some v
    | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriter", .ext (.provided 2 _) => some v
    | "com/alexvanyo/composelife/ui/util/FullscreenModeManager", .ext (.provided 3 _) => some v
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindow", .ext (.provided 4 _) => some v
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay", .ext (.provided 5 _) => some v
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard", .ext (.provided 1 _) => some v
    | _, _ => none
  resolveStatic st cls field _desc :=
    match cls, field with
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext .modCompanion)
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/model/CellStateParser", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard", "$stable" => some (.i32 0)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepInvokeStatic st cls method desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt" =>
        match method, desc, st.stack with
        | "InteractiveCellUniverse", _,
          .i32 defMask :: .i32 ch1 :: .i32 ch0 :: .ext .composer :: stateVal :: modVal ::
          _onView :: _onOpen :: _onSee :: _wsc :: _temp ::
          ovVal :: mcwVal :: fsmVal :: crwVal :: cspVal :: rest =>
          let call : W9EMf1IcuCall := {
            cspId := w9em1ProvidedId cspVal
            crwId := w9em1ProvidedId crwVal
            fsmId := w9em1ProvidedId fsmVal
            mcwId := w9em1ProvidedId mcwVal
            ovId := w9em1ProvidedId ovVal
            modIsCompanion := w9em1IsModComp modVal
            stateIsNull := stateVal.isNull
            ch0 := ch0
            ch1 := ch1
            defMask := defMask
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with icuCalls := st.heap.icuCalls ++ [call] } })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt" =>
        match method, desc, st.stack with
        | "InteractiveCellUniverseOverlay", _,
          .i32 defMask :: .i32 ch0 :: .ext .composer :: modVal ::
          _onView :: _onOpen :: _onSee :: _wsc :: _vp :: _state :: _temp ::
          acVal :: rest =>
          let call : W9EMf1OverlayCall := {
            actionCardId := w9em1ProvidedId acVal
            modIsCompanion := w9em1IsModComp modVal
            ch0 := ch0
            defMask := defMask
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with overlayCalls := st.heap.overlayCalls ++ [call] } })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "startRestartGroup", _, .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest,
                             heap := { st.heap with startedGroups := st.heap.startedGroups ++ [key] } })
      | "changed", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "changedInstance", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "shouldExecute", _, .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "skipToGroupEnd", _, .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | "endRestartGroup", _, .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, desc, st.stack with
      | "updateScope", _, .ext (.recomposeLam k r ch dm) :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes ++ [(k, r, ch, dm)] } })
      | _, _, _ => .inr none
    | "dev/zacsweers/metro/Provider" =>
      match method, desc, st.stack with
      | "invoke", _, .ext (.provider tag id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.provided tag id) :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .i32 dm :: .i32 ch :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .heapRef r :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 2 r ch dm) :: rest })
      | .i32 dm :: .i32 ch :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .heapRef r :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 1 r ch dm) :: rest })
      | _ => .inr none
    else .inr none

private def w9em1RunInit (hooks : Jvm.JvmHooks W9EMf1Ext W9EMf1Heap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × W9EMf1Val)) (st : W9EMf1State) (rest : List W9EMf1Val) :
    Option W9EMf1State ⊕ Option W9EMf1Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9em1InitState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Level-1 hooks: dispatch leaf `<init>` constructors and `Wrapper.invoke` directly to lifted bytecode. -/
private def w9em1Hooks1 : Jvm.JvmHooks W9EMf1Ext W9EMf1Heap :=
  { w9em1Hooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse" =>
        match method, desc, st.stack with
        | "<init>", _, p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks0 40 InteractiveCellUniverse_init_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks0 40 InteractiveCellUniverse_MetroFactory_init_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, obj :: rest =>
          w9em1RunInit w9em1Hooks0 15 InteractiveCellUniverse_MetroFactory_Companion_init_prog
            [(0, obj)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay" =>
        match method, desc, st.stack with
        | "<init>", _, p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks0 20 InteractiveCellUniverseOverlay_init_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks0 20 InteractiveCellUniverseOverlay_MetroFactory_init_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, obj :: rest =>
          w9em1RunInit w9em1Hooks0 15 InteractiveCellUniverseOverlay_MetroFactory_Companion_init_prog
            [(0, obj)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator" =>
        match method, desc, st.stack with
        | "<init>", _, p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks0 40 GameOfLifeProgressIndicator_init_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks0 40 GameOfLifeProgressIndicator_MetroFactory_init_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, obj :: rest =>
          w9em1RunInit w9em1Hooks0 15 GameOfLifeProgressIndicator_MetroFactory_Companion_init_prog
            [(0, obj)] st rest
        | _, _, _ => .inr none
      | _ => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse" =>
        match method, desc, st.stack with
        | "invoke", _,
          dm :: ch :: comp :: state :: mod :: onView :: onOpen :: onSee :: wsc :: temp :: recv :: rest =>
          w9em1RunInit w9em1Hooks0 350 InteractiveCellUniverse_invoke_prog
            [(0, recv), (1, temp), (2, wsc), (3, onSee), (4, onOpen), (5, onView),
             (6, mod), (7, state), (8, comp), (9, ch), (10, dm)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay" =>
        match method, desc, st.stack with
        | "invoke", _,
          dm :: ch :: comp :: mod :: onView :: onOpen :: onSee :: wsc :: vp :: state :: temp :: recv :: rest =>
          w9em1RunInit w9em1Hooks0 350 InteractiveCellUniverseOverlay_invoke_prog
            [(0, recv), (1, temp), (2, state), (3, vp), (4, wsc), (5, onSee), (6, onOpen),
             (7, onView), (8, mod), (9, comp), (10, ch), (11, dm)] st rest
        | _, _, _ => .inr none
      | _ => .inr none }

/-- Level-2 hooks: dispatch synthetic `DefaultConstructorMarker` `<init>` bridges to lifted `*_init_1_prog`. -/
private def w9em1Hooks2 : Jvm.JvmHooks W9EMf1Ext W9EMf1Heap :=
  { w9em1Hooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 25 InteractiveCellUniverse_init_1_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 25 InteractiveCellUniverse_MetroFactory_init_1_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 20 InteractiveCellUniverse_MetroFactory_Companion_init_1_prog
            [(0, obj)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 20 InteractiveCellUniverseOverlay_init_1_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 20 InteractiveCellUniverseOverlay_MetroFactory_init_1_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 20 InteractiveCellUniverseOverlay_MetroFactory_Companion_init_1_prog
            [(0, obj)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 25 GameOfLifeProgressIndicator_init_1_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 25 GameOfLifeProgressIndicator_MetroFactory_init_1_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: obj :: rest =>
          w9em1RunInit w9em1Hooks1 20 GameOfLifeProgressIndicator_MetroFactory_Companion_init_1_prog
            [(0, obj)] st rest
        | _, _, _ => w9em1Hooks1.stepInvokeSpecial st cls method desc
      | _ => w9em1Hooks1.stepInvokeSpecial st cls method desc }

private def w9em1RunRet (hooks : Jvm.JvmHooks W9EMf1Ext W9EMf1Heap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × W9EMf1Val)) (st : W9EMf1State) (rest : List W9EMf1Val) :
    Option W9EMf1State ⊕ Option W9EMf1Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9em1InitState slots st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | none => .inr none

/-- Level-3 hooks: dispatch `Companion.create` / `Companion.newInstance` directly to lifted bytecode. -/
private def w9em1Hooks3 : Jvm.JvmHooks W9EMf1Ext W9EMf1Heap :=
  { w9em1Hooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create", _, p5 :: p4 :: p3 :: p2 :: p1 :: comp :: rest =>
          w9em1RunRet w9em1Hooks2 60 InteractiveCellUniverse_MetroFactory_Companion_create_prog
            [(0, comp), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | "newInstance", _, p5 :: p4 :: p3 :: p2 :: p1 :: comp :: rest =>
          w9em1RunRet w9em1Hooks2 60 InteractiveCellUniverse_MetroFactory_Companion_newInstance_prog
            [(0, comp), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create", _, p1 :: comp :: rest =>
          w9em1RunRet w9em1Hooks2 40 InteractiveCellUniverseOverlay_MetroFactory_Companion_create_prog
            [(0, comp), (1, p1)] st rest
        | "newInstance", _, p1 :: comp :: rest =>
          w9em1RunRet w9em1Hooks2 40 InteractiveCellUniverseOverlay_MetroFactory_Companion_newInstance_prog
            [(0, comp), (1, p1)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create", _, p5 :: p4 :: p3 :: p2 :: p1 :: comp :: rest =>
          w9em1RunRet w9em1Hooks2 60 GameOfLifeProgressIndicator_MetroFactory_Companion_create_prog
            [(0, comp), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | "newInstance", _, p5 :: p4 :: p3 :: p2 :: p1 :: comp :: rest =>
          w9em1RunRet w9em1Hooks2 60 GameOfLifeProgressIndicator_MetroFactory_Companion_newInstance_prog
            [(0, comp), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | _ => w9em1Hooks2.stepInvokeVirtual st cls method desc }

/-- Level-4 hooks: dispatch `MetroFactory.invoke` directly from bridge `MetroFactory.invoke()Object`. -/
private def w9em1Hooks4 : Jvm.JvmHooks W9EMf1Ext W9EMf1Heap :=
  { w9em1Hooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", _, mf :: rest =>
          w9em1RunRet w9em1Hooks3 40 InteractiveCellUniverse_MetroFactory_invoke_prog [(0, mf)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", _, mf :: rest =>
          w9em1RunRet w9em1Hooks3 30 InteractiveCellUniverseOverlay_MetroFactory_invoke_prog [(0, mf)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", _, mf :: rest =>
          w9em1RunRet w9em1Hooks3 40 GameOfLifeProgressIndicator_MetroFactory_invoke_prog [(0, mf)] st rest
        | _, _, _ => .inr none
      | _ => w9em1Hooks3.stepInvokeVirtual st cls method desc }

/-! ### Group 1: `InteractiveCellUniverse` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs) -/

theorem interactiveCellUniverse_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 10 InteractiveCellUniverse_clinit_prog (w9em1InitState []) =
        some (.unit, endSt) ∧
      endSt.pc = 0 := by
  jvm_prove

theorem interactiveCellUniverse_init_and_bridge_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh0 := w9em1Heap1 w9em1ClsIcu
    let slots : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 30 InteractiveCellUniverse_init_prog (w9em1InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "cellStateParser" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 0 "clipboardReaderWriter" = some (.ext (.provider 2 p2)) ∧
      w9em1Field endSt.jvmHeap 0 "fullscreenModeManager" = some (.ext (.provider 3 p3)) ∧
      w9em1Field endSt.jvmHeap 0 "$context_MutableCellWindow" = some (.ext (.provider 4 p4)) ∧
      w9em1Field endSt.jvmHeap 0 "$context_InteractiveCellUniverseOverlay" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 20 InteractiveCellUniverse_init_1_prog (w9em1InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "cellStateParser" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 0 "$context_InteractiveCellUniverseOverlay" = some (.ext (.provider 5 p5))) := by
  jvm_prove

theorem interactiveCellUniverse_metroFactory_companion_and_clinit_equiv :
    let jh0 := w9em1Heap1 w9em1ClsIcuMfComp
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 10 InteractiveCellUniverse_MetroFactory_Companion_init_prog
        (w9em1InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 15 InteractiveCellUniverse_MetroFactory_Companion_init_1_prog
        (w9em1InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 20 InteractiveCellUniverse_MetroFactory_clinit_prog (w9em1InitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9em1ClsIcuMf "Companion" = some (.heapRef 0)) := by
  jvm_prove

theorem interactiveCellUniverse_metroFactory_init_and_bridge_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh0 := w9em1Heap1 w9em1ClsIcuMf
    let slots : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 30 InteractiveCellUniverse_MetroFactory_init_prog (w9em1InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "cellStateParser" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 0 "$context_InteractiveCellUniverseOverlay" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 20 InteractiveCellUniverse_MetroFactory_init_1_prog (w9em1InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "fullscreenModeManager" = some (.ext (.provider 3 p3))) := by
  jvm_prove

theorem interactiveCellUniverse_metroFactory_create_newInstance_invoke_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh1 := (w9em1Heap1 w9em1ClsIcuMfComp).setStatic w9em1ClsIcuMf "Companion" (.heapRef 0)
    let args : List (Nat × W9EMf1Val) :=
      [(0, .ext (.provider 1 p1)), (1, .ext (.provider 2 p2)), (2, .ext (.provider 3 p3)),
       (3, .ext (.provider 4 p4)), (4, .ext (.provider 5 p5))]
    let compArgs : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    let jh3 : Jvm.JvmHeap W9EMf1Ext :=
      ({ objects := #[.instance w9em1ClsIcuMfComp [], .instance w9em1ClsIcuMf []]
         statics := [(w9em1ClsIcuMf, "Companion", .heapRef 0)] } : Jvm.JvmHeap W9EMf1Ext)
      |>.writeField 1 "cellStateParser" (.ext (.provider 1 p1))
      |>.writeField 1 "clipboardReaderWriter" (.ext (.provider 2 p2))
      |>.writeField 1 "fullscreenModeManager" (.ext (.provider 3 p3))
      |>.writeField 1 "$context_MutableCellWindow" (.ext (.provider 4 p4))
      |>.writeField 1 "$context_InteractiveCellUniverseOverlay" (.ext (.provider 5 p5))
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 60 InteractiveCellUniverse_MetroFactory_Companion_create_prog
        (w9em1InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "cellStateParser" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 1 "$context_InteractiveCellUniverseOverlay" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 60 InteractiveCellUniverse_MetroFactory_Companion_newInstance_prog
        (w9em1InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "clipboardReaderWriter" = some (.ext (.provider 2 p2)) ∧
      w9em1Field endSt.jvmHeap 1 "$context_MutableCellWindow" = some (.ext (.provider 4 p4))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 30 InteractiveCellUniverse_MetroFactory_create_prog
        (w9em1InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "fullscreenModeManager" = some (.ext (.provider 3 p3))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 30 InteractiveCellUniverse_MetroFactory_newInstance_prog
        (w9em1InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "cellStateParser" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 40 InteractiveCellUniverse_MetroFactory_invoke_prog
        (w9em1InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em1Field endSt.jvmHeap 2 "cellStateParser" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 2 "$context_InteractiveCellUniverseOverlay" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks4 20 InteractiveCellUniverse_MetroFactory_invoke_1_prog
        (w9em1InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em1Field endSt.jvmHeap 2 "clipboardReaderWriter" = some (.ext (.provider 2 p2)) ∧
      w9em1Field endSt.jvmHeap 2 "$context_MutableCellWindow" = some (.ext (.provider 4 p4))) := by
  jvm_prove

theorem interactiveCellUniverse_metroFactory_nullGuard_equiv :
    let jh0 := w9em1Heap1 w9em1ClsIcuMfComp
    Jvm.runJvmRes w9em1Hooks2 30 InteractiveCellUniverse_MetroFactory_Companion_create_prog
      (w9em1InitState [(0, .heapRef 0), (1, .null), (2, .ext (.provider 2 2)),
        (3, .ext (.provider 3 3)), (4, .ext (.provider 4 4)), (5, .ext (.provider 5 5))] {} jh0) = none := by
  dsimp only
  jvm_rfl

theorem interactiveCellUniverse_invoke_equiv
    (p1 p2 p3 p4 p5 : Nat) (paramChanged defMod defState returnNullScope : Bool) :
    let jh1 := (w9em1Heap1 w9em1ClsIcu)
      |>.writeField 0 "cellStateParser" (.ext (.provider 1 p1))
      |>.writeField 0 "clipboardReaderWriter" (.ext (.provider 2 p2))
      |>.writeField 0 "fullscreenModeManager" (.ext (.provider 3 p3))
      |>.writeField 0 "$context_MutableCellWindow" (.ext (.provider 4 p4))
      |>.writeField 0 "$context_InteractiveCellUniverseOverlay" (.ext (.provider 5 p5))
    let dm : UInt32 := (if defMod then 32 else 0) ||| (if defState then 64 else 0)
    let hp0 : W9EMf1Heap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let slots : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .ext .composer), (9, .i32 0), (10, .i32 dm)]
    let shouldExec := paramChanged
    ∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 350 InteractiveCellUniverse_invoke_prog (w9em1InitState slots hp0 jh1) =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = [784836783] ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.icuCalls.map (fun c =>
        (c.cspId, c.crwId, c.fsmId, c.mcwId, c.ovId, c.modIsCompanion, c.stateIsNull, c.defMask)) =
        (if shouldExec then [(p1, p2, p3, p4, p5, defMod, defState, (0 : UInt32))] else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, 0, 0, dm)]) := by
  cases paramChanged <;> cases defMod <;> cases defState <;> cases returnNullScope <;> jvm_prove

theorem interactiveCellUniverse_invoke_lambda0_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh1 := (w9em1Heap1 w9em1ClsIcu)
      |>.writeField 0 "cellStateParser" (.ext (.provider 1 p1))
      |>.writeField 0 "clipboardReaderWriter" (.ext (.provider 2 p2))
      |>.writeField 0 "fullscreenModeManager" (.ext (.provider 3 p3))
      |>.writeField 0 "$context_MutableCellWindow" (.ext (.provider 4 p4))
      |>.writeField 0 "$context_InteractiveCellUniverseOverlay" (.ext (.provider 5 p5))
    let hp0 : W9EMf1Heap := { paramChanged := false, inserting := false, returnNullScope := true }
    let slots : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .i32 0), (9, .i32 0), (10, .ext .composer), (11, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 40 InteractiveCellUniverse_invoke_lambda_0_prog (w9em1InitState slots hp0 jh1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [784836783] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.icuCalls.length = 1 := by
  jvm_prove

/-! ### Group 2: `InteractiveCellUniverseOverlay` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs) -/

theorem interactiveCellUniverseOverlay_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 10 InteractiveCellUniverseOverlay_clinit_prog (w9em1InitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9em1ClsOverlay "$stable" = some (.i32 8) := by
  jvm_prove

theorem interactiveCellUniverseOverlay_init_and_bridge_equiv (p1 : Nat) :
    let jh0 := w9em1Heap1 w9em1ClsOverlay
    let slots : List (Nat × W9EMf1Val) := [(0, .heapRef 0), (1, .ext (.provider 1 p1))]
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 20 InteractiveCellUniverseOverlay_init_prog (w9em1InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 20 InteractiveCellUniverseOverlay_init_1_prog (w9em1InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) := by
  jvm_prove

theorem interactiveCellUniverseOverlay_metroFactory_companion_and_clinit_equiv :
    let jh0 := w9em1Heap1 w9em1ClsOverlayMfComp
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 10 InteractiveCellUniverseOverlay_MetroFactory_Companion_init_prog
        (w9em1InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 15 InteractiveCellUniverseOverlay_MetroFactory_Companion_init_1_prog
        (w9em1InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 20 InteractiveCellUniverseOverlay_MetroFactory_clinit_prog (w9em1InitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9em1ClsOverlayMf "Companion" = some (.heapRef 0)) := by
  jvm_prove

theorem interactiveCellUniverseOverlay_metroFactory_init_and_bridge_equiv (p1 : Nat) :
    let jh0 := w9em1Heap1 w9em1ClsOverlayMf
    let slots : List (Nat × W9EMf1Val) := [(0, .heapRef 0), (1, .ext (.provider 1 p1))]
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 20 InteractiveCellUniverseOverlay_MetroFactory_init_prog
        (w9em1InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 20 InteractiveCellUniverseOverlay_MetroFactory_init_1_prog
        (w9em1InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) := by
  jvm_prove

theorem interactiveCellUniverseOverlay_metroFactory_create_newInstance_invoke_equiv (p1 : Nat) :
    let jh1 := (w9em1Heap1 w9em1ClsOverlayMfComp).setStatic w9em1ClsOverlayMf "Companion" (.heapRef 0)
    let args : List (Nat × W9EMf1Val) := [(0, .ext (.provider 1 p1))]
    let compArgs : List (Nat × W9EMf1Val) := [(0, .heapRef 0), (1, .ext (.provider 1 p1))]
    let jh3 : Jvm.JvmHeap W9EMf1Ext :=
      ({ objects := #[.instance w9em1ClsOverlayMfComp [], .instance w9em1ClsOverlayMf []]
         statics := [(w9em1ClsOverlayMf, "Companion", .heapRef 0)] } : Jvm.JvmHeap W9EMf1Ext)
      |>.writeField 1 "$context_CellUniverseActionCard" (.ext (.provider 1 p1))
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 40 InteractiveCellUniverseOverlay_MetroFactory_Companion_create_prog
        (w9em1InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 40 InteractiveCellUniverseOverlay_MetroFactory_Companion_newInstance_prog
        (w9em1InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 30 InteractiveCellUniverseOverlay_MetroFactory_create_prog
        (w9em1InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 30 InteractiveCellUniverseOverlay_MetroFactory_newInstance_prog
        (w9em1InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 30 InteractiveCellUniverseOverlay_MetroFactory_invoke_prog
        (w9em1InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em1Field endSt.jvmHeap 2 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks4 20 InteractiveCellUniverseOverlay_MetroFactory_invoke_1_prog
        (w9em1InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em1Field endSt.jvmHeap 2 "$context_CellUniverseActionCard" = some (.ext (.provider 1 p1))) := by
  jvm_prove

theorem interactiveCellUniverseOverlay_invoke_equiv
    (p1 : Nat) (paramChanged defMod returnNullScope : Bool) :
    let jh1 := (w9em1Heap1 w9em1ClsOverlay).writeField 0 "$context_CellUniverseActionCard" (.ext (.provider 1 p1))
    let dm : UInt32 := if defMod then 128 else 0
    let hp0 : W9EMf1Heap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let slots : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .ext (.arg 8 80)), (9, .ext .composer), (10, .i32 0), (11, .i32 dm)]
    let shouldExec := paramChanged
    ∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 350 InteractiveCellUniverseOverlay_invoke_prog (w9em1InitState slots hp0 jh1) =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3539611230] ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.overlayCalls.map (fun c => (c.actionCardId, c.modIsCompanion, c.defMask)) =
        (if shouldExec then [(p1, defMod, (0 : UInt32))] else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, 0, 0, dm)]) := by
  cases paramChanged <;> cases defMod <;> cases returnNullScope <;> jvm_prove

theorem interactiveCellUniverseOverlay_invoke_lambda0_equiv (p1 : Nat) :
    let jh1 := (w9em1Heap1 w9em1ClsOverlay).writeField 0 "$context_CellUniverseActionCard" (.ext (.provider 1 p1))
    let hp0 : W9EMf1Heap := { paramChanged := false, inserting := false, returnNullScope := true }
    let slots : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .ext (.arg 8 80)), (9, .i32 0), (10, .i32 0), (11, .ext .composer), (12, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 40 InteractiveCellUniverseOverlay_invoke_lambda_0_prog
        (w9em1InitState slots hp0 jh1) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3539611230] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.overlayCalls.length = 1 := by
  jvm_prove

/-! ### Group 3: `GameOfLifeProgressIndicator$MetroFactory` + `$MetroFactory$Companion` (11 progs) -/

theorem gameOfLifeProgressIndicator_metroFactory_companion_and_clinit_equiv :
    let jh0 := w9em1Heap1 w9em1ClsProgIndMfComp
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 10 GameOfLifeProgressIndicator_MetroFactory_Companion_init_prog
        (w9em1InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 15 GameOfLifeProgressIndicator_MetroFactory_Companion_init_1_prog
        (w9em1InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 20 GameOfLifeProgressIndicator_MetroFactory_clinit_prog (w9em1InitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9em1ClsProgIndMf "Companion" = some (.heapRef 0)) := by
  jvm_prove

theorem gameOfLifeProgressIndicator_metroFactory_init_and_bridge_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh0 := w9em1Heap1 w9em1ClsProgIndMf
    let slots : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks0 30 GameOfLifeProgressIndicator_MetroFactory_init_prog
        (w9em1InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "$context_ImmutableCellWindow" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 0 "random" = some (.ext (.provider 2 p2)) ∧
      w9em1Field endSt.jvmHeap 0 "clock" = some (.ext (.provider 3 p3)) ∧
      w9em1Field endSt.jvmHeap 0 "gameOfLifeAlgorithm" = some (.ext (.provider 4 p4)) ∧
      w9em1Field endSt.jvmHeap 0 "dispatchers" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks1 20 GameOfLifeProgressIndicator_MetroFactory_init_1_prog
        (w9em1InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em1Field endSt.jvmHeap 0 "dispatchers" = some (.ext (.provider 5 p5))) := by
  jvm_prove

theorem gameOfLifeProgressIndicator_metroFactory_create_newInstance_invoke_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh1 := (w9em1Heap1 w9em1ClsProgIndMfComp).setStatic w9em1ClsProgIndMf "Companion" (.heapRef 0)
    let args : List (Nat × W9EMf1Val) :=
      [(0, .ext (.provider 1 p1)), (1, .ext (.provider 2 p2)), (2, .ext (.provider 3 p3)),
       (3, .ext (.provider 4 p4)), (4, .ext (.provider 5 p5))]
    let compArgs : List (Nat × W9EMf1Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    let jh3 : Jvm.JvmHeap W9EMf1Ext :=
      ({ objects := #[.instance w9em1ClsProgIndMfComp [], .instance w9em1ClsProgIndMf []]
         statics := [(w9em1ClsProgIndMf, "Companion", .heapRef 0)] } : Jvm.JvmHeap W9EMf1Ext)
      |>.writeField 1 "$context_ImmutableCellWindow" (.ext (.provider 1 p1))
      |>.writeField 1 "random" (.ext (.provider 2 p2))
      |>.writeField 1 "clock" (.ext (.provider 3 p3))
      |>.writeField 1 "gameOfLifeAlgorithm" (.ext (.provider 4 p4))
      |>.writeField 1 "dispatchers" (.ext (.provider 5 p5))
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 60 GameOfLifeProgressIndicator_MetroFactory_Companion_create_prog
        (w9em1InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "$context_ImmutableCellWindow" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 1 "dispatchers" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks2 60 GameOfLifeProgressIndicator_MetroFactory_Companion_newInstance_prog
        (w9em1InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "random" = some (.ext (.provider 2 p2)) ∧
      w9em1Field endSt.jvmHeap 1 "gameOfLifeAlgorithm" = some (.ext (.provider 4 p4))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 30 GameOfLifeProgressIndicator_MetroFactory_create_prog
        (w9em1InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "clock" = some (.ext (.provider 3 p3))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 30 GameOfLifeProgressIndicator_MetroFactory_newInstance_prog
        (w9em1InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em1Field endSt.jvmHeap 1 "$context_ImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks3 40 GameOfLifeProgressIndicator_MetroFactory_invoke_prog
        (w9em1InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em1Field endSt.jvmHeap 2 "$context_ImmutableCellWindow" = some (.ext (.provider 1 p1)) ∧
      w9em1Field endSt.jvmHeap 2 "dispatchers" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em1Hooks4 20 GameOfLifeProgressIndicator_MetroFactory_invoke_1_prog
        (w9em1InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em1Field endSt.jvmHeap 2 "clock" = some (.ext (.provider 3 p3)) ∧
      w9em1Field endSt.jvmHeap 2 "gameOfLifeAlgorithm" = some (.ext (.provider 4 p4))) := by
  jvm_prove

end UiApp.KotlinJvmVerification
