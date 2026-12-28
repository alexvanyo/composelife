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
    Wave 9E — `ui/app/__GENERATED__CALLABLES__Kt` Verification (32 progs)
      1. `CellUniversePane` (4 overloads + 4 recomposition lambdas = 8 progs)
      2. `ComposeLifeAppUi` (4 overloads + 4 recomposition lambdas = 8 progs)
      3. `ComposeLifeAppUiWithLoadedPreferences` (2 overloads + 2 lambdas = 4 progs)
      4. `InteractiveCellUniverse` (4 overloads + 4 recomposition lambdas = 8 progs)
      5. `InteractiveCellUniverseOverlay` (2 overloads + 2 lambdas = 4 progs)
    ============================================================================ -/

private inductive W9EAppExt where
  | ctx (kind : Nat) (id : Nat)
  | arg (tag : Nat) (id : Nat)
  | composer
  | scopeUpdateScope
  | recomposeLam (ctxKind ctxId arity : Nat) (changed : UInt32)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9EAppVal := Jvm.JvmVal W9EAppExt

private structure W9EAppInvokeCall where
  ctxKind : Nat
  ctxId : Nat
  modIsNull : Bool
  stateIsNull : Bool
  durVal : UInt64
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9EAppHeap where
  paramChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  invokeCalls : List W9EAppInvokeCall := []
  updatedScopes : List (Nat × Nat × Nat × UInt32) := []
  deriving Repr, Inhabited

private abbrev W9EAppState := Jvm.JvmState W9EAppExt W9EAppHeap

private def w9eAppInitState (slots : List (Nat × W9EAppVal))
    (hp : W9EAppHeap := {}) (jh : Jvm.JvmHeap W9EAppExt := {}) : W9EAppState :=
  Jvm.initJvmState slots .null hp jh

private def w9eAppBeqRefExt : W9EAppExt → W9EAppExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9eAppPeelToScope : List W9EAppVal → Nat → Option (W9EAppVal × Nat × List W9EAppVal)
  | x :: .ext .scopeUpdateScope :: rest, n => some (x, n + 1, .ext .scopeUpdateScope :: rest)
  | _ :: xs, n => w9eAppPeelToScope xs (n + 1)
  | _, _ => none

private def w9eAppHooks0 : Jvm.JvmHooks W9EAppExt W9EAppHeap where
  beqRefExt := w9eAppBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay", "$stable" => some (.i32 0)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepInvokeStatic st _cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none => .inr none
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
      | "updateScope", _, .ext (.recomposeLam ck cid ar ch) :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes ++ [(ck, cid, ar, ch)] } })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls with
    | "com/alexvanyo/composelife/ui/app/CellUniversePane" =>
      match method, desc, st.stack with
      | "invoke", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: stateVal :: modVal ::
        _onView :: _onOpen :: _onSee :: _wsc :: .ext (.ctx 1 cid) :: rest =>
        let call : W9EAppInvokeCall := {
          ctxKind := 1, ctxId := cid, modIsNull := modVal.isNull,
          stateIsNull := stateVal.isNull, durVal := 0, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi" =>
      match method, desc, st.stack with
      | "invoke-8HUqYh0", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: stateVal :: modVal ::
        .i64 dur :: _wsc :: .ext (.ctx 2 cid) :: rest =>
        let call : W9EAppInvokeCall := {
          ctxKind := 2, ctxId := cid, modIsNull := modVal.isNull,
          stateIsNull := stateVal.isNull, durVal := dur, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences" =>
      match method, desc, st.stack with
      | "invoke", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: modVal :: _state :: _wsc :: .ext (.ctx 3 cid) :: rest =>
        let call : W9EAppInvokeCall := {
          ctxKind := 3, ctxId := cid, modIsNull := modVal.isNull,
          stateIsNull := false, durVal := 0, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse" =>
      match method, desc, st.stack with
      | "invoke", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: stateVal :: modVal ::
        _onView :: _onOpen :: _onSee :: _wsc :: _temp :: .ext (.ctx 4 cid) :: rest =>
        let call : W9EAppInvokeCall := {
          ctxKind := 4, ctxId := cid, modIsNull := modVal.isNull,
          stateIsNull := stateVal.isNull, durVal := 0, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay" =>
      match method, desc, st.stack with
      | "invoke", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: modVal ::
        _onView :: _onOpen :: _onSee :: _wsc :: _vp :: _state :: _temp :: .ext (.ctx 5 cid) :: rest =>
        let call : W9EAppInvokeCall := {
          ctxKind := 5, ctxId := cid, modIsNull := modVal.isNull,
          stateIsNull := false, durVal := 0, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .i32 ch :: _ =>
        match w9eAppPeelToScope st.stack 0 with
        | some (.ext (.ctx ck cid), ar, rest) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam ck cid ar ch) :: rest })
        | _ => .inr none
      | _ => .inr none
    else .inr none

private def w9eAppRunCallable (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × W9EAppVal)) (st : W9EAppState) (rest : List W9EAppVal) :
    Option W9EAppState ⊕ Option W9EAppVal :=
  match Jvm.runJvmResFast w9eAppHooks0 fuel prog 0 prog (w9eAppInitState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Level-1 hooks: dispatch recomposition lambdas directly to the real lifted `ui/app/__GENERATED__CALLABLES__Kt` progs. -/
private def w9eAppHooks1 : Jvm.JvmHooks W9EAppExt W9EAppHeap :=
  { w9eAppHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match cls with
        | "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt" =>
          match method, desc, st.stack with
          | "CellUniversePane", _,
            ch :: comp :: state :: mod :: onView :: onOpen :: onSee :: wsc :: ctx :: rest =>
            w9eAppRunCallable 280 __GENERATED__CALLABLES__Kt_CellUniversePane_prog
              [(0, ctx), (1, wsc), (2, onSee), (3, onOpen), (4, onView), (5, mod), (6, state),
               (7, comp), (8, ch)] st rest
          | "CellUniversePane", _,
            ch :: comp :: .ext (.arg 5 mId) :: onView :: onOpen :: onSee :: wsc :: ctx :: rest =>
            w9eAppRunCallable 260 __GENERATED__CALLABLES__Kt_CellUniversePane_2_prog
              [(0, ctx), (1, wsc), (2, onSee), (3, onOpen), (4, onView), (5, .ext (.arg 5 mId)),
               (6, comp), (7, ch)] st rest
          | "CellUniversePane", _,
            ch :: comp :: .ext (.arg 6 sId) :: onView :: onOpen :: onSee :: wsc :: ctx :: rest =>
            w9eAppRunCallable 260 __GENERATED__CALLABLES__Kt_CellUniversePane_3_prog
              [(0, ctx), (1, wsc), (2, onSee), (3, onOpen), (4, onView), (5, .ext (.arg 6 sId)),
               (6, comp), (7, ch)] st rest
          | "CellUniversePane", _,
            ch :: comp :: onView :: onOpen :: onSee :: wsc :: ctx :: rest =>
            w9eAppRunCallable 240 __GENERATED__CALLABLES__Kt_CellUniversePane_1_prog
              [(0, ctx), (1, wsc), (2, onSee), (3, onOpen), (4, onView), (5, comp), (6, ch)] st rest
          | "ComposeLifeAppUi-MMVEmd4", _,
            ch :: comp :: state :: mod :: dur :: wsc :: ctx :: rest =>
            w9eAppRunCallable 240 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_prog
              [(0, ctx), (1, wsc), (2, dur), (4, mod), (5, state), (6, comp), (7, ch)] st rest
          | "ComposeLifeAppUi-FVca1V4", _,
            ch :: comp :: dur :: wsc :: ctx :: rest =>
            w9eAppRunCallable 200 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_1_prog
              [(0, ctx), (1, wsc), (2, dur), (4, comp), (5, ch)] st rest
          | "ComposeLifeAppUi-USBMPiE", _,
            ch :: comp :: .ext (.arg 4 mId) :: dur :: wsc :: ctx :: rest =>
            w9eAppRunCallable 220 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_2_prog
              [(0, ctx), (1, wsc), (2, dur), (4, .ext (.arg 4 mId)), (5, comp), (6, ch)] st rest
          | "ComposeLifeAppUi-USBMPiE", _,
            ch :: comp :: .ext (.arg 5 sId) :: dur :: wsc :: ctx :: rest =>
            w9eAppRunCallable 220 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_3_prog
              [(0, ctx), (1, wsc), (2, dur), (4, .ext (.arg 5 sId)), (5, comp), (6, ch)] st rest
          | "ComposeLifeAppUiWithLoadedPreferences", _,
            ch :: comp :: mod :: state :: wsc :: ctx :: rest =>
            w9eAppRunCallable 220 __GENERATED__CALLABLES__Kt_ComposeLifeAppUiWithLoadedPreferences_prog
              [(0, ctx), (1, wsc), (2, state), (3, mod), (4, comp), (5, ch)] st rest
          | "ComposeLifeAppUiWithLoadedPreferences", _,
            ch :: comp :: state :: wsc :: ctx :: rest =>
            w9eAppRunCallable 200 __GENERATED__CALLABLES__Kt_ComposeLifeAppUiWithLoadedPreferences_1_prog
              [(0, ctx), (1, wsc), (2, state), (3, comp), (4, ch)] st rest
          | "InteractiveCellUniverse", _,
            ch :: comp :: state :: mod :: onView :: onOpen :: onSee :: wsc :: temp :: ctx :: rest =>
            w9eAppRunCallable 300 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_prog
              [(0, ctx), (1, temp), (2, wsc), (3, onSee), (4, onOpen), (5, onView), (6, mod), (7, state),
               (8, comp), (9, ch)] st rest
          | "InteractiveCellUniverse", _,
            ch :: comp :: .ext (.arg 6 mId) :: onView :: onOpen :: onSee :: wsc :: temp :: ctx :: rest =>
            w9eAppRunCallable 280 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_2_prog
              [(0, ctx), (1, temp), (2, wsc), (3, onSee), (4, onOpen), (5, onView), (6, .ext (.arg 6 mId)),
               (7, comp), (8, ch)] st rest
          | "InteractiveCellUniverse", _,
            ch :: comp :: .ext (.arg 7 sId) :: onView :: onOpen :: onSee :: wsc :: temp :: ctx :: rest =>
            w9eAppRunCallable 280 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_3_prog
              [(0, ctx), (1, temp), (2, wsc), (3, onSee), (4, onOpen), (5, onView), (6, .ext (.arg 7 sId)),
               (7, comp), (8, ch)] st rest
          | "InteractiveCellUniverse", _,
            ch :: comp :: onView :: onOpen :: onSee :: wsc :: temp :: ctx :: rest =>
            w9eAppRunCallable 260 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_1_prog
              [(0, ctx), (1, temp), (2, wsc), (3, onSee), (4, onOpen), (5, onView), (6, comp), (7, ch)] st rest
          | "InteractiveCellUniverseOverlay", _,
            ch :: comp :: mod :: onView :: onOpen :: onSee :: wsc :: vp :: state :: temp :: ctx :: rest =>
            w9eAppRunCallable 340 __GENERATED__CALLABLES__Kt_InteractiveCellUniverseOverlay_prog
              [(0, ctx), (1, temp), (2, state), (3, vp), (4, wsc), (5, onSee), (6, onOpen),
               (7, onView), (8, mod), (9, comp), (10, ch)] st rest
          | "InteractiveCellUniverseOverlay", _,
            ch :: comp :: onView :: onOpen :: onSee :: wsc :: vp :: state :: temp :: ctx :: rest =>
            w9eAppRunCallable 320 __GENERATED__CALLABLES__Kt_InteractiveCellUniverseOverlay_1_prog
              [(0, ctx), (1, temp), (2, state), (3, vp), (4, wsc), (5, onSee), (6, onOpen),
               (7, onView), (8, comp), (9, ch)] st rest
          | _, _, _ => .inr none
        | _ => .inr none }

/-! ### 1. `CellUniversePane` callables (8 progs) -/

theorem appCallables_cellUniversePane_equiv
    (cid : Nat) (paramChanged returnNullScope : Bool) :
    let hp0 : W9EAppHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let s0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext .composer), (8, .i32 0)]
    let s1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext .composer), (6, .i32 0)]
    let s2 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext .composer), (7, .i32 0)]
    let s3 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 6 60)), (6, .ext .composer), (7, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 280 __GENERATED__CALLABLES__Kt_CellUniversePane_prog
        (w9eAppInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [528713601] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 1, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, cid, 8, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 240 __GENERATED__CALLABLES__Kt_CellUniversePane_1_prog
        (w9eAppInitState s1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2860999204] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 1, ctxId := cid, modIsNull := true, stateIsNull := true, durVal := 0, defMask := 48 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, cid, 6, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 260 __GENERATED__CALLABLES__Kt_CellUniversePane_2_prog
        (w9eAppInitState s2 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1993305719] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 1, ctxId := cid, modIsNull := false, stateIsNull := true, durVal := 0, defMask := 32 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, cid, 7, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 260 __GENERATED__CALLABLES__Kt_CellUniversePane_3_prog
        (w9eAppInitState s3 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3623340910] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 1, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 16 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, cid, 7, 0)])) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem appCallables_cellUniversePane_lambdas_equiv (cid : Nat) :
    let hp0 : W9EAppHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let l0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .i32 0), (8, .ext .composer), (9, .i32 0)]
    let l1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]
    let l2 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .i32 0), (7, .ext .composer), (8, .i32 0)]
    let l3 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 6 60)), (6, .i32 0), (7, .ext .composer), (8, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_CellUniversePane_lambda_0_prog
        (w9eAppInitState l0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [528713601] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 1, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_CellUniversePane_lambda_1_prog
        (w9eAppInitState l1 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [2860999204] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 1, ctxId := cid, modIsNull := true, stateIsNull := true, durVal := 0, defMask := 48 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_CellUniversePane_lambda_2_prog
        (w9eAppInitState l2 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1993305719] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 1, ctxId := cid, modIsNull := false, stateIsNull := true, durVal := 0, defMask := 32 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_CellUniversePane_lambda_3_prog
        (w9eAppInitState l3 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3623340910] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 1, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 16 }]) := by
  jvm_prove

/-! ### 2. `ComposeLifeAppUi` callables (8 progs) -/

theorem appCallables_composeLifeAppUi_equiv
    (cid : Nat) (dur : UInt64) (paramChanged returnNullScope : Bool) :
    let hp0 : W9EAppHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let s0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext .composer), (7, .i32 0)]
    let s1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .ext .composer), (5, .i32 0)]
    let s2 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .ext (.arg 4 40)), (5, .ext .composer), (6, .i32 0)]
    let s3 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .ext (.arg 5 50)), (5, .ext .composer), (6, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 240 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_prog
        (w9eAppInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [4223895374] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 2, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := dur, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, cid, 6, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 200 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_1_prog
        (w9eAppInitState s1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3891321979] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 2, ctxId := cid, modIsNull := true, stateIsNull := true, durVal := dur, defMask := 12 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, cid, 4, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 220 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_2_prog
        (w9eAppInitState s2 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1147446784] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 2, ctxId := cid, modIsNull := false, stateIsNull := true, durVal := dur, defMask := 8 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, cid, 5, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 220 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_3_prog
        (w9eAppInitState s3 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2996220489] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 2, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := dur, defMask := 4 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, cid, 5, 0)])) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem appCallables_composeLifeAppUi_lambdas_equiv (cid : Nat) (dur : UInt64) :
    let hp0 : W9EAppHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let l0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .i32 0), (7, .ext .composer), (8, .i32 0)]
    let l1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .i32 0), (5, .ext .composer), (6, .i32 0)]
    let l2 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .ext (.arg 4 40)), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]
    let l3 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i64 dur),
       (4, .ext (.arg 5 50)), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_MMVEmd4_lambda_0_prog
        (w9eAppInitState l0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [4223895374] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 2, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := dur, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_FVca1V4_lambda_0_prog
        (w9eAppInitState l1 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3891321979] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 2, ctxId := cid, modIsNull := true, stateIsNull := true, durVal := dur, defMask := 12 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_USBMPiE_lambda_0_prog
        (w9eAppInitState l2 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1147446784] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 2, ctxId := cid, modIsNull := false, stateIsNull := true, durVal := dur, defMask := 8 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_ComposeLifeAppUi_USBMPiE_lambda_1_prog
        (w9eAppInitState l3 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [2996220489] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 2, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := dur, defMask := 4 }]) := by
  jvm_prove

/-! ### 3. `ComposeLifeAppUiWithLoadedPreferences` callables (4 progs) -/

theorem appCallables_composeLifeAppUiWithLoadedPreferences_equiv
    (cid : Nat) (paramChanged returnNullScope : Bool) :
    let hp0 : W9EAppHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let s0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext .composer), (5, .i32 0)]
    let s1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext .composer), (4, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 220 __GENERATED__CALLABLES__Kt_ComposeLifeAppUiWithLoadedPreferences_prog
        (w9eAppInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [374445076] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 3, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, cid, 5, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 200 __GENERATED__CALLABLES__Kt_ComposeLifeAppUiWithLoadedPreferences_1_prog
        (w9eAppInitState s1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [4158654439] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 3, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 4 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, cid, 4, 0)])) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem appCallables_composeLifeAppUiWithLoadedPreferences_lambdas_equiv (cid : Nat) :
    let hp0 : W9EAppHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let l0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .i32 0), (5, .ext .composer), (6, .i32 0)]
    let l1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .i32 0), (4, .ext .composer), (5, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_ComposeLifeAppUiWithLoadedPreferences_lambda_0_prog
        (w9eAppInitState l0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [374445076] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 3, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_ComposeLifeAppUiWithLoadedPreferences_lambda_1_prog
        (w9eAppInitState l1 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [4158654439] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 3, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 4 }]) := by
  jvm_prove

/-! ### 4. `InteractiveCellUniverse` callables (8 progs) -/

theorem appCallables_interactiveCellUniverse_equiv
    (cid : Nat) (paramChanged returnNullScope : Bool) :
    let hp0 : W9EAppHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let s0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .ext .composer), (9, .i32 0)]
    let s1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext .composer), (7, .i32 0)]
    let s2 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .ext .composer), (8, .i32 0)]
    let s3 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 7 70)),
       (7, .ext .composer), (8, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 300 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_prog
        (w9eAppInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3384138131] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 4, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(4, cid, 9, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 260 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_1_prog
        (w9eAppInitState s1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2354545732] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 4, ctxId := cid, modIsNull := true, stateIsNull := true, durVal := 0, defMask := 96 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(4, cid, 7, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 280 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_2_prog
        (w9eAppInitState s2 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3912478807] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 4, ctxId := cid, modIsNull := false, stateIsNull := true, durVal := 0, defMask := 64 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(4, cid, 8, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 280 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_3_prog
        (w9eAppInitState s3 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1858193606] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 4, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 32 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(4, cid, 8, 0)])) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem appCallables_interactiveCellUniverse_lambdas_equiv (cid : Nat) :
    let hp0 : W9EAppHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let l0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .i32 0), (9, .ext .composer), (10, .i32 0)]
    let l1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)),
       (6, .i32 0), (7, .ext .composer), (8, .i32 0)]
    let l2 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .i32 0), (8, .ext .composer), (9, .i32 0)]
    let l3 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 4 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 7 70)),
       (7, .i32 0), (8, .ext .composer), (9, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_lambda_0_prog
        (w9eAppInitState l0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3384138131] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 4, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_lambda_1_prog
        (w9eAppInitState l1 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [2354545732] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 4, ctxId := cid, modIsNull := true, stateIsNull := true, durVal := 0, defMask := 96 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_lambda_2_prog
        (w9eAppInitState l2 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3912478807] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 4, ctxId := cid, modIsNull := false, stateIsNull := true, durVal := 0, defMask := 64 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_InteractiveCellUniverse_lambda_3_prog
        (w9eAppInitState l3 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1858193606] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 4, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 32 }]) := by
  jvm_prove

/-! ### 5. `InteractiveCellUniverseOverlay` callables (4 progs) -/

theorem appCallables_interactiveCellUniverseOverlay_equiv
    (cid : Nat) (paramChanged returnNullScope : Bool) :
    let hp0 : W9EAppHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let s0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 5 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .ext (.arg 8 80)), (9, .ext .composer), (10, .i32 0)]
    let s1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 5 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .ext .composer), (9, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 340 __GENERATED__CALLABLES__Kt_InteractiveCellUniverseOverlay_prog
        (w9eAppInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2710285894] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 5, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(5, cid, 10, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks0 320 __GENERATED__CALLABLES__Kt_InteractiveCellUniverseOverlay_1_prog
        (w9eAppInitState s1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3638578549] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 5, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 128 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(5, cid, 9, 0)])) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem appCallables_interactiveCellUniverseOverlay_lambdas_equiv (cid : Nat) :
    let hp0 : W9EAppHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let l0 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 5 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .ext (.arg 8 80)), (9, .i32 0), (10, .ext .composer), (11, .i32 0)]
    let l1 : List (Nat × W9EAppVal) :=
      [(0, .ext (.ctx 5 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)), (7, .ext (.arg 7 70)),
       (8, .i32 0), (9, .ext .composer), (10, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_InteractiveCellUniverseOverlay_lambda_0_prog
        (w9eAppInitState l0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [2710285894] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 5, ctxId := cid, modIsNull := false, stateIsNull := false, durVal := 0, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eAppHooks1 30 __GENERATED__CALLABLES__Kt_InteractiveCellUniverseOverlay_lambda_1_prog
        (w9eAppInitState l1 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3638578549] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 5, ctxId := cid, modIsNull := true, stateIsNull := false, durVal := 0, defMask := 128 }]) := by
  jvm_prove

end UiApp.KotlinJvmVerification
