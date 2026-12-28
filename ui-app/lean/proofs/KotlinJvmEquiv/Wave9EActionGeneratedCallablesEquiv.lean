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
    Wave 9E — `ui/app/action/__GENERATED__CALLABLES__Kt` Verification (16 progs)
      1. `CellUniverseActionCard` (2 overloads + 2 recomposition lambdas = 4 progs)
      2. `ClipboardCellStatePreview` (2 overloads + 2 recomposition lambdas = 4 progs)
      3. `InlineEditPane` (4 overloads + 4 recomposition lambdas = 8 progs)
    ============================================================================ -/

private inductive W9EActExt where
  | ctx (kind : Nat) (id : Nat)
  | arg (tag : Nat) (id : Nat)
  | composer
  | scopeUpdateScope
  | recomposeLam (ctxKind ctxId arity : Nat) (changed : UInt32)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9EActVal := Jvm.JvmVal W9EActExt

private structure W9EActInvokeCall where
  ctxKind : Nat
  ctxId : Nat
  modIsNull : Bool
  extraIsNull : Bool
  flagVal : Bool
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9EActHeap where
  paramChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  invokeCalls : List W9EActInvokeCall := []
  updatedScopes : List (Nat × Nat × Nat × UInt32) := []
  deriving Repr, Inhabited

private abbrev W9EActState := Jvm.JvmState W9EActExt W9EActHeap

private def w9eActInitState (slots : List (Nat × W9EActVal))
    (hp : W9EActHeap := {}) (jh : Jvm.JvmHeap W9EActExt := {}) : W9EActState :=
  Jvm.initJvmState slots .null hp jh

private def w9eActBeqRefExt : W9EActExt → W9EActExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9eActPeelToScope : List W9EActVal → Nat → Option (W9EActVal × Nat × List W9EActVal)
  | x :: .ext .scopeUpdateScope :: rest, n => some (x, n + 1, .ext .scopeUpdateScope :: rest)
  | _ :: xs, n => w9eActPeelToScope xs (n + 1)
  | _, _ => none

private def w9eActHooks0 : Jvm.JvmHooks W9EActExt W9EActHeap where
  beqRefExt := w9eActBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/ui/app/action/InlineEditPane", "$stable" => some (.i32 0)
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
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard" =>
      match method, desc, st.stack with
      | "invoke", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: modVal :: _state :: _onView :: _onSee :: _onOpen :: _temp ::
        .ext (.ctx 1 cid) :: rest =>
        let call : W9EActInvokeCall := {
          ctxKind := 1, ctxId := cid, modIsNull := modVal.isNull,
          extraIsNull := false, flagVal := false, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview" =>
      match method, desc, st.stack with
      | "invoke", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: modVal :: _onView :: _onPin :: _onPaste ::
        .i32 pinned :: _res :: .ext (.ctx 2 cid) :: rest =>
        let call : W9EActInvokeCall := {
          ctxKind := 2, ctxId := cid, modIsNull := modVal.isNull,
          extraIsNull := false, flagVal := pinned != 0, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/InlineEditPane" =>
      match method, desc, st.stack with
      | "invoke", _,
        .i32 dm :: .i32 _ch :: .ext .composer :: scrollVal :: modVal :: _onView :: _setSel ::
        .ext (.ctx 3 cid) :: rest =>
        let call : W9EActInvokeCall := {
          ctxKind := 3, ctxId := cid, modIsNull := modVal.isNull,
          extraIsNull := scrollVal.isNull, flagVal := false, defMask := dm
        }
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with invokeCalls := st.heap.invokeCalls ++ [call] } })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .i32 ch :: _ =>
        match w9eActPeelToScope st.stack 0 with
        | some (.ext (.ctx ck cid), ar, rest) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam ck cid ar ch) :: rest })
        | _ => .inr none
      | _ => .inr none
    else .inr none

private def w9eActRunCallable (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × W9EActVal)) (st : W9EActState) (rest : List W9EActVal) :
    Option W9EActState ⊕ Option W9EActVal :=
  match Jvm.runJvmResFast w9eActHooks0 fuel prog 0 prog (w9eActInitState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Level-1 hooks: dispatch recomposition lambdas directly to the real lifted `action/__GENERATED__CALLABLES__Kt` progs. -/
private def w9eActHooks1 : Jvm.JvmHooks W9EActExt W9EActHeap :=
  { w9eActHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match cls with
        | "com/alexvanyo/composelife/ui/app/action/__GENERATED__CALLABLES__Kt" =>
          match method, desc, st.stack with
          | "CellUniverseActionCard", _,
            ch :: comp :: mod :: state :: onView :: onSee :: onOpen :: temp :: ctx :: rest =>
            w9eActRunCallable 260 __GENERATED__CALLABLES__Kt_CellUniverseActionCard_prog
              [(0, ctx), (1, temp), (2, onOpen), (3, onSee), (4, onView), (5, state),
               (6, mod), (7, comp), (8, ch)] st rest
          | "CellUniverseActionCard", _,
            ch :: comp :: state :: onView :: onSee :: onOpen :: temp :: ctx :: rest =>
            w9eActRunCallable 240 __GENERATED__CALLABLES__Kt_CellUniverseActionCard_1_prog
              [(0, ctx), (1, temp), (2, onOpen), (3, onSee), (4, onView), (5, state),
               (6, comp), (7, ch)] st rest
          | "ClipboardCellStatePreview", _,
            ch :: comp :: mod :: onView :: onPin :: onPaste :: pinned :: res :: ctx :: rest =>
            w9eActRunCallable 260 __GENERATED__CALLABLES__Kt_ClipboardCellStatePreview_prog
              [(0, ctx), (1, res), (2, pinned), (3, onPaste), (4, onPin), (5, onView),
               (6, mod), (7, comp), (8, ch)] st rest
          | "ClipboardCellStatePreview", _,
            ch :: comp :: onView :: onPin :: onPaste :: pinned :: res :: ctx :: rest =>
            w9eActRunCallable 240 __GENERATED__CALLABLES__Kt_ClipboardCellStatePreview_1_prog
              [(0, ctx), (1, res), (2, pinned), (3, onPaste), (4, onPin), (5, onView),
               (6, comp), (7, ch)] st rest
          | "InlineEditPane", _,
            ch :: comp :: scroll :: mod :: onView :: setSel :: ctx :: rest =>
            w9eActRunCallable 220 __GENERATED__CALLABLES__Kt_InlineEditPane_prog
              [(0, ctx), (1, setSel), (2, onView), (3, mod), (4, scroll), (5, comp), (6, ch)] st rest
          | "InlineEditPane", _,
            ch :: comp :: .ext (.arg 3 mId) :: onView :: setSel :: ctx :: rest =>
            w9eActRunCallable 200 __GENERATED__CALLABLES__Kt_InlineEditPane_2_prog
              [(0, ctx), (1, setSel), (2, onView), (3, .ext (.arg 3 mId)), (4, comp), (5, ch)] st rest
          | "InlineEditPane", _,
            ch :: comp :: .ext (.arg 4 sId) :: onView :: setSel :: ctx :: rest =>
            w9eActRunCallable 200 __GENERATED__CALLABLES__Kt_InlineEditPane_3_prog
              [(0, ctx), (1, setSel), (2, onView), (3, .ext (.arg 4 sId)), (4, comp), (5, ch)] st rest
          | "InlineEditPane", _,
            ch :: comp :: onView :: setSel :: ctx :: rest =>
            w9eActRunCallable 180 __GENERATED__CALLABLES__Kt_InlineEditPane_1_prog
              [(0, ctx), (1, setSel), (2, onView), (3, comp), (4, ch)] st rest
          | _, _, _ => .inr none
        | _ => .inr none }

/-! ### 1. `CellUniverseActionCard` callables (4 progs) -/

theorem actionCallables_cellUniverseActionCard_equiv
    (cid : Nat) (paramChanged returnNullScope : Bool) :
    let hp0 : W9EActHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let slots0 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .ext .composer), (8, .i32 0)]
    let slots1 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext .composer), (7, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 260 __GENERATED__CALLABLES__Kt_CellUniverseActionCard_prog
        (w9eActInitState slots0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3501196732] ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 1, ctxId := cid, modIsNull := false, extraIsNull := false, flagVal := false, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, cid, 8, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 240 __GENERATED__CALLABLES__Kt_CellUniverseActionCard_1_prog
        (w9eActInitState slots1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1459948101] ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 1, ctxId := cid, modIsNull := true, extraIsNull := false, flagVal := false, defMask := 32 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, cid, 7, 0)])) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem actionCallables_cellUniverseActionCard_lambdas_equiv (cid : Nat) :
    let hp0 : W9EActHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let lam0Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .i32 0), (8, .ext .composer), (9, .i32 0)]
    let lam1Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 1 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)),
       (6, .i32 0), (7, .ext .composer), (8, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_CellUniverseActionCard_lambda_0_prog
        (w9eActInitState lam0Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3501196732] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 1, ctxId := cid, modIsNull := false, extraIsNull := false, flagVal := false, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_CellUniverseActionCard_lambda_1_prog
        (w9eActInitState lam1Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1459948101] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 1, ctxId := cid, modIsNull := true, extraIsNull := false, flagVal := false, defMask := 32 }]) := by
  jvm_prove

/-! ### 2. `ClipboardCellStatePreview` callables (4 progs) -/

theorem actionCallables_clipboardCellStatePreview_equiv
    (cid : Nat) (isPinned paramChanged returnNullScope : Bool) :
    let hp0 : W9EActHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let pInt : UInt32 := if isPinned then 1 else 0
    let slots0 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i32 pInt), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .ext .composer), (8, .i32 0)]
    let slots1 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i32 pInt), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext .composer), (7, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 260 __GENERATED__CALLABLES__Kt_ClipboardCellStatePreview_prog
        (w9eActInitState slots0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1752096938] ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 2, ctxId := cid, modIsNull := false, extraIsNull := false, flagVal := isPinned, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, cid, 8, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 240 __GENERATED__CALLABLES__Kt_ClipboardCellStatePreview_1_prog
        (w9eActInitState slots1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2714602391] ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 2, ctxId := cid, modIsNull := true, extraIsNull := false, flagVal := isPinned, defMask := 32 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, cid, 7, 0)])) := by
  cases isPinned <;> cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem actionCallables_clipboardCellStatePreview_lambdas_equiv (cid : Nat) (isPinned : Bool) :
    let hp0 : W9EActHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let pInt : UInt32 := if isPinned then 1 else 0
    let lam0Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i32 pInt), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .i32 0), (8, .ext .composer), (9, .i32 0)]
    let lam1Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 2 cid)), (1, .ext (.arg 1 10)), (2, .i32 pInt), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)),
       (6, .i32 0), (7, .ext .composer), (8, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_ClipboardCellStatePreview_lambda_0_prog
        (w9eActInitState lam0Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1752096938] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 2, ctxId := cid, modIsNull := false, extraIsNull := false, flagVal := isPinned, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_ClipboardCellStatePreview_lambda_1_prog
        (w9eActInitState lam1Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [2714602391] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 2, ctxId := cid, modIsNull := true, extraIsNull := false, flagVal := isPinned, defMask := 32 }]) := by
  cases isPinned <;> jvm_prove

/-! ### 3. `InlineEditPane` callables (8 progs) -/

theorem actionCallables_inlineEditPane_equiv
    (cid : Nat) (paramChanged returnNullScope : Bool) :
    let hp0 : W9EActHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let slots0 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 3 30)), (4, .ext (.arg 4 40)), (5, .ext .composer), (6, .i32 0)]
    let slots1 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext .composer), (4, .i32 0)]
    let slots2 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 3 30)), (4, .ext .composer), (5, .i32 0)]
    let slots3 : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 4 40)), (4, .ext .composer), (5, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 220 __GENERATED__CALLABLES__Kt_InlineEditPane_prog
        (w9eActInitState slots0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1925766646] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 3, ctxId := cid, modIsNull := false, extraIsNull := false, flagVal := false, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, cid, 6, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 180 __GENERATED__CALLABLES__Kt_InlineEditPane_1_prog
        (w9eActInitState slots1 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1850899779] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 3, ctxId := cid, modIsNull := true, extraIsNull := true, flagVal := false, defMask := 12 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, cid, 4, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 200 __GENERATED__CALLABLES__Kt_InlineEditPane_2_prog
        (w9eActInitState slots2 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3040940158] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 3, ctxId := cid, modIsNull := false, extraIsNull := true, flagVal := false, defMask := 8 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, cid, 5, 0)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks0 200 __GENERATED__CALLABLES__Kt_InlineEditPane_3_prog
        (w9eActInitState slots3 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3958131515] ∧
      endSt.heap.invokeCalls =
        (if paramChanged then
          [{ ctxKind := 3, ctxId := cid, modIsNull := true, extraIsNull := false, flagVal := false, defMask := 4 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, cid, 5, 0)])) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem actionCallables_inlineEditPane_lambdas_equiv (cid : Nat) :
    let hp0 : W9EActHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let lam0Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 3 30)), (4, .ext (.arg 4 40)), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]
    let lam1Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .i32 0), (4, .ext .composer), (5, .i32 0)]
    let lam2Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 3 30)), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]
    let lam3Slots : List (Nat × W9EActVal) :=
      [(0, .ext (.ctx 3 cid)), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 4 40)), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_InlineEditPane_lambda_0_prog
        (w9eActInitState lam0Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1925766646] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 3, ctxId := cid, modIsNull := false, extraIsNull := false, flagVal := false, defMask := 0 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_InlineEditPane_lambda_1_prog
        (w9eActInitState lam1Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1850899779] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 3, ctxId := cid, modIsNull := true, extraIsNull := true, flagVal := false, defMask := 12 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_InlineEditPane_lambda_2_prog
        (w9eActInitState lam2Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3040940158] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 3, ctxId := cid, modIsNull := false, extraIsNull := true, flagVal := false, defMask := 8 }]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9eActHooks1 30 __GENERATED__CALLABLES__Kt_InlineEditPane_lambda_3_prog
        (w9eActInitState lam3Slots hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3958131515] ∧
      endSt.heap.invokeCalls =
        [{ ctxKind := 3, ctxId := cid, modIsNull := true, extraIsNull := false, flagVal := false, defMask := 4 }]) := by
  jvm_prove

end UiApp.KotlinJvmVerification
