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
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- Domain extension for `CellUniversePaneKt`. -/
inductive CellUniversePaneUserExt where
  | repo
  | alg
  | dispatchers
  | clock
  | progressIndicatorCtx
  | interactiveUniverseCtx
  | windowSizeClass (id : Nat)
  | onSeeMore (id : Nat)
  | onOpenInSettings (id : Nat)
  | onViewDeser (id : Nat)
  | loadingState
  | loadedState (temporalId : Nat)
  | temporalState (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `CellUniversePaneKt`. -/
structure CellUniversePaneUserHeap where
  rememberedState : CellUniversePaneUserExt := .loadingState
  rememberedStateCalls : Nat := 0
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev CellUniversePaneExt := ComposeExt CellUniversePaneUserExt
abbrev CellUniversePaneHeap := ComposeHeap CellUniversePaneUserExt CellUniversePaneUserHeap

private def cellUniversePaneUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt", "rememberCellUniversePaneState" => some 6
  | "com/alexvanyo/composelife/ui/app/component/__GENERATED__CALLABLES__Kt",
      "GameOfLifeProgressIndicator" => some 3
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState",
      "getTemporalGameOfLifeState" => some 0
  | "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt",
      "InteractiveCellUniverse" => some 8
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneKt", "CellUniversePane" => some 16
  | "LambdaMetafactory", _ => some 15
  | _, _ => none

/-- Compose JVM hooks for `CellUniversePaneKt`. -/
def cellUniversePaneHooks : Jvm.JvmHooks CellUniversePaneExt CellUniversePaneHeap :=
  mkComposeHooks
    (userInstanceOf := fun u cls =>
      match u, cls with
      | .loadingState, "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadingCellState" => true
      | .loadedState _, "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState" => true
      | _, _ => false)
    (userCheckCast := fun cls u =>
      match u, cls with
      | .loadedState _, "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState" =>
        some (.ext (.user u))
      | _, _ => none)
    (userArity := cellUniversePaneUserArity)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator", "$stable"
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse", "$stable" => some (.i32 0)
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneState$LoadedCellState",
          "getTemporalGameOfLifeState", [.ext (.user (.loadedState tId))] =>
        some (some (.ext (.user (.temporalState tId))), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt",
          "rememberCellUniversePaneState", [_, _, _, _, _, _] =>
        some (some (.ext (.user st.heap.user.rememberedState)), st.jvmHeap,
          { st.heap with user := { st.heap.user with rememberedStateCalls := st.heap.user.rememberedStateCalls + 1 } })
      | "com/alexvanyo/composelife/ui/app/component/__GENERATED__CALLABLES__Kt",
          "GameOfLifeProgressIndicator", [_, _, _] =>
        some (none, st.jvmHeap, emitNode st.heap (.custom "GameOfLifeProgressIndicator" [] [] []))
      | "com/alexvanyo/composelife/ui/app/__GENERATED__CALLABLES__Kt",
          "InteractiveCellUniverse",
          [_, .ext (.user (.temporalState tId)), .ext (.user (.windowSizeClass wId)),
           .ext (.user (.onSeeMore sId)), .ext (.user (.onOpenInSettings oId)),
           .ext (.user (.onViewDeser dId)), _, _] =>
        let props :=
          [ ("temporalId", toString tId),
            ("windowSizeClass", toString wId),
            ("onSeeMore", toString sId),
            ("onOpenInSettings", toString oId),
            ("onViewDeser", toString dId) ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "InteractiveCellUniverse" props [] []))
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneKt", "CellUniversePane", args =>
        if args.length == 16 then
          some (none, st.jvmHeap,
            { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
        else none
      | _, _, _ => none)

private def cellUniversePaneSlots
    (wId sId oId dId : Nat) (mods : List ModAttr)
    (paneStateVal : Jvm.JvmVal CellUniversePaneExt) (defaultMask : UInt32 := 0) :
    List (Nat × Jvm.JvmVal CellUniversePaneExt) :=
  [ (0, .ext (.user .repo)),
    (1, .ext (.user .alg)),
    (2, .ext (.user .dispatchers)),
    (3, .ext (.user .clock)),
    (4, .ext (.user .progressIndicatorCtx)),
    (5, .ext (.user .interactiveUniverseCtx)),
    (6, .ext (.user (.windowSizeClass wId))),
    (7, .ext (.user (.onSeeMore sId))),
    (8, .ext (.user (.onOpenInSettings oId))),
    (9, .ext (.user (.onViewDeser dId))),
    (10, .ext (.modifier mods)),
    (11, paneStateVal),
    (12, .ext .composer),
    (13, .i32 0),
    (14, .i32 0),
    (15, .i32 defaultMask) ]

private def runPaneClean (st : Jvm.JvmState CellUniversePaneExt CellUniversePaneHeap) :
    Option (Jvm.JvmVal CellUniversePaneExt × List UiNode × Nat) :=
  match runJvmResClean cellUniversePaneHooks 700 CellUniversePaneKt_CellUniversePane_prog 0
      CellUniversePaneKt_CellUniversePane_prog st with
  | some (r, e) => some (r, e.heap.rootNodes, e.heap.user.rememberedStateCalls)
  | none => none

private theorem runPaneClean_sound
    {st : Jvm.JvmState CellUniversePaneExt CellUniversePaneHeap}
    {r : Jvm.JvmVal CellUniversePaneExt} {nodes : List UiNode} {remCalls : Nat}
    (hpc : st.pc = 0)
    (h : runPaneClean st = some (r, nodes, remCalls)) :
    ∃ endSt,
      Jvm.runJvmRes cellUniversePaneHooks 700 CellUniversePaneKt_CellUniversePane_prog st = some (r, endSt) ∧
      endSt.heap.rootNodes = nodes ∧
      endSt.heap.user.rememberedStateCalls = remCalls := by
  unfold runPaneClean at h
  cases hr : runJvmResClean cellUniversePaneHooks 700 CellUniversePaneKt_CellUniversePane_prog 0
      CellUniversePaneKt_CellUniversePane_prog st with
  | none => simp [hr] at h
  | some p =>
    rcases p with ⟨ret, endSt⟩
    simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, h1, h2⟩
    exact ⟨endSt, runJvmRes_of_runJvmResClean _ _ _ 0 _ st (ret, endSt) hpc rfl hr, h1, h2⟩

/-- UI Theorem 1: When `cellUniversePaneState` is `LoadingCellState`, `CellUniversePane` emits an outer
    `Box(mods)` containing a centered `Box(fillMaxSize)` with `GameOfLifeProgressIndicator`, and does
    NOT call `rememberCellUniversePaneState` or render `InteractiveCellUniverse`. -/
theorem cellUniversePane_loading_ui_equiv
    (wId sId oId dId : Nat) (mods : List ModAttr) :
    ∃ endSt,
      Jvm.runJvmRes cellUniversePaneHooks 700 CellUniversePaneKt_CellUniversePane_prog
        (initComposeState (cellUniversePaneSlots wId sId oId dId mods (.ext (.user .loadingState)))) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [ .layout "Box" mods
            [ .layout "Box" [.fillMaxSize none]
                [ .custom "GameOfLifeProgressIndicator" [] [] [] ] ] ] ∧
      endSt.heap.user.rememberedStateCalls = 0 :=
  runPaneClean_sound rfl rfl

/-- UI Theorem 2: When `cellUniversePaneState` is `LoadedCellState(temporalId)`, `CellUniversePane`
    emits an outer `Box(mods)` containing `InteractiveCellUniverse` with the exact `temporalGameOfLifeState`,
    `windowSizeClass`, and all three callbacks forwarded, and does NOT render `GameOfLifeProgressIndicator`. -/
theorem cellUniversePane_loaded_ui_equiv
    (tId wId sId oId dId : Nat) (mods : List ModAttr) :
    ∃ endSt,
      Jvm.runJvmRes cellUniversePaneHooks 700 CellUniversePaneKt_CellUniversePane_prog
        (initComposeState (cellUniversePaneSlots wId sId oId dId mods (.ext (.user (.loadedState tId))))) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [ .layout "Box" mods
            [ .custom "InteractiveCellUniverse"
                [ ("temporalId", toString tId),
                  ("windowSizeClass", toString wId),
                  ("onSeeMore", toString sId),
                  ("onOpenInSettings", toString oId),
                  ("onViewDeser", toString dId) ] [] [] ] ] ∧
      endSt.heap.user.rememberedStateCalls = 0 :=
  runPaneClean_sound rfl rfl

/-- UI Theorem 3: When `cellUniversePaneState` is `null`, `CellUniversePane` invokes
    `rememberCellUniversePaneState` and renders the returned state (`Loading` or `Loaded`). -/
theorem cellUniversePane_null_remembers_state_equiv
    (tId wId sId oId dId : Nat) (mods : List ModAttr) (isLoaded : Bool) :
    ∃ endSt,
      Jvm.runJvmRes cellUniversePaneHooks 700 CellUniversePaneKt_CellUniversePane_prog
        (initComposeState (cellUniversePaneSlots wId sId oId dId mods .null)
          { user := { rememberedState := if isLoaded then .loadedState tId else .loadingState } }) =
        some (.unit, endSt) ∧
      endSt.heap.user.rememberedStateCalls = 1 ∧
      endSt.heap.rootNodes =
        (if isLoaded then
          [ .layout "Box" mods
              [ .custom "InteractiveCellUniverse"
                  [ ("temporalId", toString tId),
                    ("windowSizeClass", toString wId),
                    ("onSeeMore", toString sId),
                    ("onOpenInSettings", toString oId),
                    ("onViewDeser", toString dId) ] [] [] ] ]
        else
          [ .layout "Box" mods
              [ .layout "Box" [.fillMaxSize none]
                  [ .custom "GameOfLifeProgressIndicator" [] [] [] ] ] ]) := by
  cases isLoaded
  · rcases runPaneClean_sound
      (st := initComposeState (cellUniversePaneSlots wId sId oId dId mods .null)
        { user := { rememberedState := .loadingState } })
      (r := .unit) (remCalls := 1)
      (nodes := [ .layout "Box" mods [ .layout "Box" [.fillMaxSize none]
        [ .custom "GameOfLifeProgressIndicator" [] [] [] ] ] ]) rfl rfl with ⟨endSt, hr, hn, hrem⟩
    exact ⟨endSt, hr, hrem, hn⟩
  · rcases runPaneClean_sound
      (st := initComposeState (cellUniversePaneSlots wId sId oId dId mods .null)
        { user := { rememberedState := .loadedState tId } })
      (r := .unit) (remCalls := 1)
      (nodes := [ .layout "Box" mods [ .custom "InteractiveCellUniverse"
        [ ("temporalId", toString tId),
          ("windowSizeClass", toString wId),
          ("onSeeMore", toString sId),
          ("onOpenInSettings", toString oId),
          ("onViewDeser", toString dId) ] [] [] ] ]) rfl rfl with ⟨endSt, hr, hn, hrem⟩
    exact ⟨endSt, hr, hrem, hn⟩

/-- Recompose lambda delegates to `CellUniversePane`. -/
theorem cellUniversePane_recompose_lambda_equiv
    (wId sId oId dId : Nat) (mods : List ModAttr) :
    ∃ endSt,
      Jvm.runJvmRes cellUniversePaneHooks 40 CellUniversePaneKt_CellUniversePane_lambda_1_prog
        (initComposeState
          [ (0, .ext (.user .repo)),
            (1, .ext (.user .alg)),
            (2, .ext (.user .dispatchers)),
            (3, .ext (.user .clock)),
            (4, .ext (.user .progressIndicatorCtx)),
            (5, .ext (.user .interactiveUniverseCtx)),
            (6, .ext (.user (.windowSizeClass wId))),
            (7, .ext (.user (.onSeeMore sId))),
            (8, .ext (.user (.onOpenInSettings oId))),
            (9, .ext (.user (.onViewDeser dId))),
            (10, .ext (.modifier mods)),
            (11, .ext (.user .loadingState)),
            (12, .i32 0),
            (13, .i32 0),
            (14, .i32 0),
            (15, .ext .composer),
            (16, .i32 0) ]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

end UiApp.KotlinJvmVerification
