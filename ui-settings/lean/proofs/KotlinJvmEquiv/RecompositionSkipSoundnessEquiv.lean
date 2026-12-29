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

import ComposerRuntime
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Recomposition Skipping Soundness & Side-Effect Freedom Across `:ui-settings`

Proves directly over the **real lifted JVM bytecode** across all **18 settings screens**
(**31 composable entry points** + **31 `updateScope` recomposition lambdas** = **62 lifted programs**)
in `:ui-settings` that:

1. **Side-Effect Freedom (`ZeroSideEffects`)**: Whenever `Composer.shouldExecute(false, ...) = false`
   (parameters unchanged and not inserting), every settings composable takes the `skipToGroupEnd()`
   fast path with:
   - strictly unchanged `jvmHeap` (`endSt.jvmHeap = initJvmHeap`, universally quantified over all heaps),
   - zero emitted UI nodes (`emittedUiNodes = 0`),
   - zero `LaunchedEffect` / coroutine launches (`launchedCoroutines = 0`),
   - zero preference / snapshot state writes (`stateWrites = 0`),
   - zero `DisposableEffect` registrations (`disposableEffects = 0`),
   - exactly one `Composer.skipToGroupEnd()` call (`skipToGroupEndCount = 1`),
   - balanced restart group (`startRestartGroupCount = 1`, `endRestartGroupCount = 1`, `restartGroupDepth = 0`),
   - balanced trace events (`traceEventStartCount = traceEventEndCount`, `traceDepth = 0`, for any `traceEnabled : Bool`),
   - verified `Composer.shouldExecute(false, 0) = false` observation.

2. **Exact Recomposition Forwarding (`ExactRecomposeForwarding` / `ExactRecomposeForwarding2`)**:
   Whenever `endRestartGroup()` returns a non-null `ScopeUpdateScope`, the registered `updateScope`
   lambda captures the exact original parameter tuple + `changed` + `defaultMask` (and `changed1`
   for `SettingUi`), and executing that real lifted `updateScope` lambda — universally quantified
   over arbitrary parameters, arbitrary `changed : UInt32`, arbitrary `defaultMask : UInt32`,
   arbitrary `recompFlags : UInt32`, and arbitrary `initJvmHeap` — forwards the exact original
   argument tuple with `RecomposeScopeImplKt.updateChangedFlags (changed ||| 1)` and zero side effects.
-/

/-- Symbolic runtime extension values for recomposition-skip soundness verification.
    Keeping `.arg id` opaque allows every composable argument to be universally quantified. -/
inductive RsSkipExt where
  | composer
  | scopeUpdateScope
  | unitObj
  | arg (id : Nat)
  | updateScopeLam (lamId : Nat)
  deriving Repr, Inhabited

abbrev RsSkipVal := Jvm.JvmVal RsSkipExt

/-- Captured `ScopeUpdateScope.updateScope` lambda target descriptor and exact captured arguments. -/
structure RsSkipCapturedLam where
  bsmArg : String
  captures : List RsSkipVal
  deriving Inhabited

/-- Recorded recomposition call issued by executing a registered `updateScope` lambda. -/
structure RsSkipRecomposeCall where
  cls : String
  method : String
  forwardedArgs : List RsSkipVal
  deriving Inhabited

/-- Side-effect and Compose-protocol instrumentation heap for recomposition-skip soundness. -/
structure RsSkipHeap where
  allChanged : Bool := false
  inserting : Bool := false
  returnNullScope : Bool := false
  traceEnabled : Bool := false
  emittedUiNodes : Nat := 0
  launchedCoroutines : Nat := 0
  stateWrites : Nat := 0
  disposableEffects : Nat := 0
  skipToGroupEndCount : Nat := 0
  startRestartGroupCount : Nat := 0
  endRestartGroupCount : Nat := 0
  restartGroupDepth : Nat := 0
  traceEventStartCount : Nat := 0
  traceEventEndCount : Nat := 0
  traceDepth : Nat := 0
  shouldExecuteLog : List (Bool × UInt32 × Bool) := []
  lambdas : List (Nat × RsSkipCapturedLam) := []
  nextLambdaId : Nat := 0
  registeredUpdateScope : Option RsSkipCapturedLam := none
  recomposeForwarding : List RsSkipRecomposeCall := []
  deriving Inhabited

abbrev RsSkipState := Jvm.JvmState RsSkipExt RsSkipHeap

private def rsSkipBeqRefExt : RsSkipExt → RsSkipExt → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def rsSkipInitState (slots : List (Nat × RsSkipVal))
    (hp : RsSkipHeap := {}) (jh : Jvm.JvmHeap RsSkipExt := {}) : RsSkipState :=
  Jvm.initJvmState slots .null hp jh

private def rsSkipBuildSlots : Nat → List RsSkipVal → List (Nat × RsSkipVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: rsSkipBuildSlots (idx + 1) vs

/-- Local variable slot table for a single-`changed`-word `@Composable` entry point:
    `origArgs`, followed by `composer`, `changed`, and `defaultMask`. -/
def rsSkipScreenSlots (origArgs : List RsSkipVal) (changed defaultMask : UInt32) :
    List (Nat × RsSkipVal) :=
  rsSkipBuildSlots 0 (origArgs ++ [.ext .composer, .i32 changed, .i32 defaultMask])

/-- Local variable slot table for a two-`changed`-word `@Composable` entry point (`SettingUi`):
    `origArgs`, followed by `composer`, `changed`, `changed1`, and `defaultMask`. -/
def rsSkipScreenSlots2 (origArgs : List RsSkipVal) (changed changed1 defaultMask : UInt32) :
    List (Nat × RsSkipVal) :=
  rsSkipBuildSlots 0 (origArgs ++ [.ext .composer, .i32 changed, .i32 changed1, .i32 defaultMask])

/-- Local variable slot table for an `updateScope` lambda (`Function2<Composer, Int, Unit>`):
    the exact `captures` from `invokedynamic`, followed by `composer` and `recompFlags`. -/
def rsSkipLamSlots (captures : List RsSkipVal) (recompFlags : UInt32) :
    List (Nat × RsSkipVal) :=
  rsSkipBuildSlots 0 (captures ++ [.ext .composer, .i32 recompFlags])

private def rsSkipAllocLambda (hp : RsSkipHeap) (lam : RsSkipCapturedLam) : Nat × RsSkipHeap :=
  let id := hp.nextLambdaId
  (id, { hp with lambdas := (id, lam) :: hp.lambdas, nextLambdaId := id + 1 })

private def rsSkipGetLambda? (hp : RsSkipHeap) (id : Nat) : Option RsSkipCapturedLam :=
  (hp.lambdas.find? (fun p => p.1 == id)).map Prod.snd

/-- Pops all captured arguments sitting above `.ext .scopeUpdateScope`, returning them in
    left-to-right call order while preserving `.ext .scopeUpdateScope` on top of the remaining stack. -/
private def rsSkipPopUntilScope :
    List RsSkipVal → List RsSkipVal → Option (List RsSkipVal × List RsSkipVal)
  | [], _ => none
  | .ext .scopeUpdateScope :: rest, acc => some (acc, .ext .scopeUpdateScope :: rest)
  | v :: rest, acc => rsSkipPopUntilScope rest (v :: acc)

private def rsSkipPopArgs (n : Nat) (stk : List RsSkipVal) :
    Option (List RsSkipVal × List RsSkipVal) :=
  let rec go : Nat → List RsSkipVal → List RsSkipVal → Option (List RsSkipVal × List RsSkipVal)
    | 0, rest, acc => some (acc, rest)
    | k + 1, v :: rest, acc => go k rest (v :: acc)
    | _ + 1, [], _ => none
  go n stk []

private def rsSkipRecordRecompose (st : RsSkipState) (cls method : String) (arity : Nat) :
    Option RsSkipState ⊕ Option RsSkipVal :=
  match rsSkipPopArgs arity st.stack with
  | some (args, rest) =>
    .inl (some {
      st with
      pc := st.pc + 1
      stack := rest
      heap := {
        st.heap with
        recomposeForwarding := st.heap.recomposeForwarding ++
          [{ cls := cls, method := method, forwardedArgs := args }]
      }
    })
  | none => .inr none

/-- Fail-closed JVM hooks instrumented to track UI node emissions, coroutine/`LaunchedEffect`
    launches, preference/state writes, `DisposableEffect` registrations, restart-group and trace
    event balance, `shouldExecute` observations, `updateScope` lambda captures, and exact
    recomposition forwarding with `ComposeJvm.Compose.updateChangedFlags`. -/
def rsSkipHooks : Jvm.JvmHooks RsSkipExt RsSkipHeap where
  beqRefExt := rsSkipBeqRefExt
  extDisjointFromHeap := fun _ => true
  resolveStatic := fun _st cls field _desc =>
    match cls with
    | "kotlin/Unit" =>
      if field == "INSTANCE" then some (.ext .unitObj) else none
    | _ => none
  stepInvokeInterface := fun st cls method desc =>
    if method == "startRestartGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext .composer :: rest
          heap := {
            st.heap with
            startRestartGroupCount := st.heap.startRestartGroupCount + 1
            restartGroupDepth := st.heap.restartGroupDepth + 1
          }
        })
      | _ => .inr none
    else if method == "changed" || method == "changedInstance" then
      match st.stack with
      | _ :: .ext .composer :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .i32 (if st.heap.allChanged then 1 else 0) :: rest
        })
      | _ => .inr none
    else if method == "shouldExecute" then
      match st.stack with
      | .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let pCh := paramsChanged != 0
        let exec := pCh || (flags != 0) || st.heap.inserting
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .i32 (if exec then 1 else 0) :: rest
          heap := {
            st.heap with
            shouldExecuteLog := st.heap.shouldExecuteLog ++ [(pCh, flags, exec)]
          }
        })
      | _ => .inr none
    else if method == "skipToGroupEnd" then
      match st.stack with
      | .ext .composer :: rest =>
        if st.heap.restartGroupDepth == 0 then .inr none
        else
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with skipToGroupEndCount := st.heap.skipToGroupEndCount + 1 }
          })
      | _ => .inr none
    else if method == "endRestartGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        if st.heap.restartGroupDepth == 0 then .inr none
        else
          let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
          .inl (some {
            st with
            pc := st.pc + 1
            stack := ret :: rest
            heap := {
              st.heap with
              endRestartGroupCount := st.heap.endRestartGroupCount + 1
              restartGroupDepth := st.heap.restartGroupDepth - 1
            }
          })
      | _ => .inr none
    else if method == "updateScope" then
      match st.stack with
      | .ext (.updateScopeLam lamId) :: .ext .scopeUpdateScope :: rest =>
        match rsSkipGetLambda? st.heap lamId with
        | some lam =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with registeredUpdateScope := some lam }
          })
        | none => .inr none
      | _ => .inr none
    else
      match cls with
      | "androidx/compose/runtime/Composer" =>
        match method, desc, st.stack with
        | "createNode", _, _ :: .ext .composer :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with emittedUiNodes := st.heap.emittedUiNodes + 1 }
          })
        | "useNode", _, .ext .composer :: rest
        | "startReusableNode", _, .ext .composer :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with emittedUiNodes := st.heap.emittedUiNodes + 1 }
          })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/MutableState" =>
        match method, desc, st.stack with
        | "setValue", _, _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with stateWrites := st.heap.stateWrites + 1 }
          })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "sourceInformation" then
      match st.stack with
      | .str _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match cls with
      | "androidx/compose/runtime/ComposerKt" =>
        match method, desc, st.stack with
        | "isTraceInProgress", "()Z", rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .i32 (if st.heap.traceEnabled then 1 else 0) :: rest
          })
        | "traceEventStart", "(IIILjava/lang/String;)V", .str _ :: .i32 _ :: .i32 _ :: .i32 _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := {
              st.heap with
              traceEventStartCount := st.heap.traceEventStartCount + 1
              traceDepth := st.heap.traceDepth + 1
            }
          })
        | "traceEventEnd", "()V", rest =>
          if st.heap.traceDepth == 0 then .inr none
          else
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                traceEventEndCount := st.heap.traceEventEndCount + 1
                traceDepth := st.heap.traceDepth - 1
              }
            })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/RecomposeScopeImplKt" =>
        match method, desc, st.stack with
        | "updateChangedFlags", "(I)I", .i32 flags :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .i32 (ComposeJvm.Compose.updateChangedFlags flags) :: rest
          })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/EffectsKt" =>
        match method, desc, st.stack with
        | "LaunchedEffect", _, _ :: .ext .composer :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with launchedCoroutines := st.heap.launchedCoroutines + 1 }
          })
        | "DisposableEffect", _, _ :: .ext .composer :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with disposableEffects := st.heap.disposableEffects + 1 }
          })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/BuildersKt" =>
        match method, desc, st.stack with
        | "launch$default", _, _ :: .i32 _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .ext (.arg 0) :: rest
            heap := { st.heap with launchedCoroutines := st.heap.launchedCoroutines + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingUiKt" =>
        match method, desc, st.stack with
        | "SettingUi", _, _ => rsSkipRecordRecompose st cls method 23
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt" =>
        match method, desc, st.stack with
        | "FullscreenSettingsDetailPane", _, _ => rsSkipRecordRecompose st cls method 8
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt" =>
        match method, desc, st.stack with
        | "FullscreenSettingsListPane", _, _ => rsSkipRecordRecompose st cls method 7
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt" =>
        match method, desc, st.stack with
        | "InlineSettingsPane", _, _ => rsSkipRecordRecompose st cls method 9
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt" =>
        match method, desc, st.stack with
        | "AlgorithmImplementationUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt" =>
        match method, desc, st.stack with
        | "DarkThemeConfigUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt" =>
        match method, desc, st.stack with
        | "CellShapeConfigUi", _, [a5, a4, a3, a2, a1, a0] =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := []
            heap := {
              st.heap with
              recomposeForwarding := st.heap.recomposeForwarding ++
                [{ cls := cls, method := method, forwardedArgs := [a0, a1, a2, a3, a4, a5] }]
            }
          })
        | "CellShapeConfigUi", _, [a4, a3, a2, a1, a0] =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := []
            heap := {
              st.heap with
              recomposeForwarding := st.heap.recomposeForwarding ++
                [{ cls := cls, method := method, forwardedArgs := [a0, a1, a2, a3, a4] }]
            }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt" =>
        match method, desc, st.stack with
        | "PatternCollectionsUi", _, [a8, a7, a6, a5, a4, a3, a2, a1, a0] =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := []
            heap := {
              st.heap with
              recomposeForwarding := st.heap.recomposeForwarding ++
                [{ cls := cls, method := method, forwardedArgs := [a0, a1, a2, a3, a4, a5, a6, a7, a8] }]
            }
          })
        | "PatternCollectionsUi", _, [a6, a5, a4, a3, a2, a1, a0] =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := []
            heap := {
              st.heap with
              recomposeForwarding := st.heap.recomposeForwarding ++
                [{ cls := cls, method := method, forwardedArgs := [a0, a1, a2, a3, a4, a5, a6] }]
            }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt" =>
        match method, desc, st.stack with
        | "CellStatePreviewUi", _, _ => rsSkipRecordRecompose st cls method 5
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt" =>
        match method, desc, st.stack with
        | "CellStatePruningPeriodUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt" =>
        match method, desc, st.stack with
        | "PatternCollectionsSynchronizationPeriodUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt" =>
        match method, desc, st.stack with
        | "DisableAGSLUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt" =>
        match method, desc, st.stack with
        | "DisableOpenGLUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt" =>
        match method, desc, st.stack with
        | "DoNotKeepProcessUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt" =>
        match method, desc, st.stack with
        | "EnableWindowShapeClippingUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt" =>
        match method, desc, st.stack with
        | "ClipboardWatchingOnboardingCompletedUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt" =>
        match method, desc, st.stack with
        | "EnableClipboardWatchingUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt" =>
        match method, desc, st.stack with
        | "SynchronizePatternCollectionsOnMeteredNetworkUi", _, _ => rsSkipRecordRecompose st cls method 6
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      match rsSkipPopUntilScope st.stack [] with
      | some (caps, rest) =>
        let (lamId, hp') := rsSkipAllocLambda st.heap { bsmArg := bsmArg, captures := caps }
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.updateScopeLam lamId) :: rest
          heap := hp'
        })
      | none => .inr none
    else .inr none

/-! ### Explicit Side-Effect-Freedom & Exact Recomposition Forwarding Predicates -/

/-- Explicit side-effect-freedom and balanced Compose-protocol predicate on a post-skip JVM state. -/
def ZeroSideEffects (initJvmHeap : Jvm.JvmHeap RsSkipExt) (endSt : RsSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.emittedUiNodes = 0 ∧
  endSt.heap.launchedCoroutines = 0 ∧
  endSt.heap.stateWrites = 0 ∧
  endSt.heap.disposableEffects = 0 ∧
  endSt.heap.skipToGroupEndCount = 1 ∧
  endSt.heap.startRestartGroupCount = 1 ∧
  endSt.heap.endRestartGroupCount = 1 ∧
  endSt.heap.restartGroupDepth = 0 ∧
  endSt.heap.traceEventStartCount = endSt.heap.traceEventEndCount ∧
  endSt.heap.traceDepth = 0 ∧
  endSt.heap.shouldExecuteLog = [(false, 0, false)]

/-- Exact recomposition forwarding predicate for a single-`changed`-word `updateScope` callback:
    zero side effects, unchanged `jvmHeap`, and exact original argument tuple forwarded with
    `RecomposeScopeImplKt.updateChangedFlags (changed ||| 1)` and `defaultMask`. -/
def ExactRecomposeForwarding
    (initJvmHeap : Jvm.JvmHeap RsSkipExt)
    (cls method : String)
    (origArgs : List RsSkipVal)
    (changed defaultMask : UInt32)
    (endSt : RsSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.emittedUiNodes = 0 ∧
  endSt.heap.launchedCoroutines = 0 ∧
  endSt.heap.stateWrites = 0 ∧
  endSt.heap.disposableEffects = 0 ∧
  endSt.heap.recomposeForwarding =
    [{ cls := cls
       method := method
       forwardedArgs :=
         origArgs ++
         [.ext .composer,
          .i32 (ComposeJvm.Compose.updateChangedFlags (changed ||| 1)),
          .i32 defaultMask] }]

/-- Exact recomposition forwarding predicate for a two-`changed`-word `updateScope` callback (`SettingUi`):
    zero side effects, unchanged `jvmHeap`, and exact original argument tuple forwarded with
    `updateChangedFlags (changed ||| 1)`, `updateChangedFlags changed1`, and `defaultMask`. -/
def ExactRecomposeForwarding2
    (initJvmHeap : Jvm.JvmHeap RsSkipExt)
    (cls method : String)
    (origArgs : List RsSkipVal)
    (changed changed1 defaultMask : UInt32)
    (endSt : RsSkipState) : Prop :=
  endSt.jvmHeap = initJvmHeap ∧
  endSt.heap.emittedUiNodes = 0 ∧
  endSt.heap.launchedCoroutines = 0 ∧
  endSt.heap.stateWrites = 0 ∧
  endSt.heap.disposableEffects = 0 ∧
  endSt.heap.recomposeForwarding =
    [{ cls := cls
       method := method
       forwardedArgs :=
         origArgs ++
         [.ext .composer,
          .i32 (ComposeJvm.Compose.updateChangedFlags (changed ||| 1)),
          .i32 (ComposeJvm.Compose.updateChangedFlags changed1),
          .i32 defaultMask] }]

/-- Any JVM heap with arbitrary object array `objs` and arbitrary additional static fields
    `extraStatics`, where Kotlin's singleton `kotlin/Unit.INSTANCE` is bound to `.ext .unitObj`. -/
def rsSkipJvmHeap (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) : Jvm.JvmHeap RsSkipExt :=
  { objects := objs
    statics := ("kotlin/Unit", "INSTANCE", .ext .unitObj) :: extraStatics }

/-- Bundled recomposition-skip soundness & exact `updateScope` forwarding specification for a
    single-`changed`-word `@Composable` entry point `(prog, updateScopeProg)`.
    Proves:
    1. For both `returnNullScope = false` and `returnNullScope = true`, and any `traceEnabled : Bool`,
       executing `prog` when `shouldExecute(false, 0) = false` terminates with `ZeroSideEffects` and
       registers the exact `updateScope` callback iff `returnNullScope = false`.
    2. Executing `updateScopeProg` on the registered capture tuple (and universally for ANY
       `changed defaultMask recompFlags : UInt32`) satisfies `ExactRecomposeForwarding`. -/
def RecompositionSkipSoundSpec
    (prog updateScopeProg : List UiSettings.JvmVerification.JvmInstr)
    (skipFuel lamFuel : Nat)
    (cls method expectedBsmArg : String)
    (origArgs : List RsSkipVal)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) : Prop :=
  let jh := rsSkipJvmHeap objs extraStatics
  let hp0 : RsSkipHeap := { returnNullScope := returnNullScope, traceEnabled := traceEnabled }
  (∃ st1,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots origArgs 0 0) hp0 jh) = some (.unit, st1) ∧
    ZeroSideEffects jh st1 ∧
    st1.heap.registeredUpdateScope =
      if returnNullScope then none
      else some { bsmArg := expectedBsmArg, captures := origArgs ++ [.i32 0, .i32 0] }) ∧
  (∀ (changed defaultMask recompFlags : UInt32),
    ∃ st2,
      Jvm.runJvmRes rsSkipHooks lamFuel updateScopeProg
        (rsSkipInitState (rsSkipLamSlots (origArgs ++ [.i32 changed, .i32 defaultMask]) recompFlags) hp0 jh) =
          some (.ext .unitObj, st2) ∧
      ExactRecomposeForwarding jh cls method origArgs changed defaultMask st2)

/-- Bundled recomposition-skip soundness & exact `updateScope` forwarding specification for a
    two-`changed`-word `@Composable` entry point (`SettingUi`). -/
def RecompositionSkipSoundSpec2
    (prog updateScopeProg : List UiSettings.JvmVerification.JvmInstr)
    (skipFuel lamFuel : Nat)
    (cls method expectedBsmArg : String)
    (origArgs : List RsSkipVal)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) : Prop :=
  let jh := rsSkipJvmHeap objs extraStatics
  let hp0 : RsSkipHeap := { returnNullScope := returnNullScope, traceEnabled := traceEnabled }
  (∃ st1,
    Jvm.runJvmRes rsSkipHooks skipFuel prog
      (rsSkipInitState (rsSkipScreenSlots2 origArgs 0 0 0) hp0 jh) = some (.unit, st1) ∧
    ZeroSideEffects jh st1 ∧
    st1.heap.registeredUpdateScope =
      if returnNullScope then none
      else some { bsmArg := expectedBsmArg, captures := origArgs ++ [.i32 0, .i32 0, .i32 0] }) ∧
  (∀ (changed changed1 defaultMask recompFlags : UInt32),
    ∃ st2,
      Jvm.runJvmRes rsSkipHooks lamFuel updateScopeProg
        (rsSkipInitState (rsSkipLamSlots (origArgs ++ [.i32 changed, .i32 changed1, .i32 defaultMask]) recompFlags) hp0 jh) =
          some (.ext .unitObj, st2) ∧
      ExactRecomposeForwarding2 jh cls method origArgs changed changed1 defaultMask st2)

/-- Algebraic sanity check on AndroidX `RecomposeScopeImplKt.updateChangedFlags`:
    OR-ing `1` before `updateChangedFlags` always preserves force-recompose bit `0`,
    and maps `0` to `1`. -/
theorem rsSkip_updateChangedFlags_or_one_spec :
    ComposeJvm.Compose.updateChangedFlags (0 ||| 1) = 1 ∧
    ∀ (changed : UInt32), (ComposeJvm.Compose.updateChangedFlags (changed ||| 1) &&& 1) = 1 := by
  refine ⟨rfl, ?_⟩
  intro changed
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [ComposeJvm.Compose.updateChangedFlags,
    UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
    UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight,
    BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not]
  cases i with
  | zero => simp
  | succ k => simp

/-! ### Exact `LambdaMetafactory` Bootstrap Descriptors for All 31 Entry Points -/

private def rsSkipBsmSettingUi : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingUiKt.SettingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePreviewUi;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigUi;Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUi;Lcom/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi;Lcom/alexvanyo/composelife/ui/settings/PatternCollectionsUi;Lcom/alexvanyo/composelife/ui/settings/DisableAGSLUi;Lcom/alexvanyo/composelife/ui/settings/DisableOpenGLUi;Lcom/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi;Lcom/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi;Lcom/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi;Lcom/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi;Lcom/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi;Lcom/alexvanyo/composelife/ui/settings/Setting;Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;IIILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmFullscreenDetailPane : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane$lambda$1:(Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneState;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmFullscreenListPane : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt.FullscreenSettingsListPane$lambda$0:(Lcom/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneState;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmInlineSettingsPane : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt.InlineSettingsPane$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/ui/settings/SettingUi;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/ScrollState;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmAlgorithmImpl : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmAlgorithmImpl1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$3:(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDarkTheme : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDarkTheme1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$3:(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmCellShape : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$0:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmCellShape1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.CellShapeConfigUi$lambda$2:(Lcom/alexvanyo/composelife/ui/settings/CellShapeConfigUiState;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmPatternCollections : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt.PatternCollectionsUi$lambda$3:(Lcom/alexvanyo/composelife/data/PatternCollectionRepository;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmPatternCollections1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt.PatternCollectionsUi$lambda$5:(Lkotlin/time/Clock;Lcom/alexvanyo/composelife/ui/util/TimeZoneHolder;Lcom/alexvanyo/composelife/resourcestate/ResourceState;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmCellStatePreview : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt.CellStatePreviewUi$lambda$1:(Lcom/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmCellStatePruningPeriod : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt.CellStatePruningPeriodUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmCellStatePruningPeriod1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt.CellStatePruningPeriodUi$lambda$9:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmPatternSyncPeriod : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmPatternSyncPeriod1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt.PatternCollectionsSynchronizationPeriodUi$lambda$9:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDisableAGSL : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt.DisableAGSLUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDisableAGSL1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt.DisableAGSLUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDisableOpenGL : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt.DisableOpenGLUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDisableOpenGL1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt.DisableOpenGLUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDoNotKeepProcess : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt.DoNotKeepProcessUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmDoNotKeepProcess1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt.DoNotKeepProcessUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmEnableWindowShapeClipping : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmEnableWindowShapeClipping1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt.EnableWindowShapeClippingUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmClipboardOnboarding : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmClipboardOnboarding1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt.ClipboardWatchingOnboardingCompletedUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmEnableClipboardWatching : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmEnableClipboardWatching1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmSyncMeteredNetwork : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi$lambda$1:(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def rsSkipBsmSyncMeteredNetwork1 : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt.SynchronizePatternCollectionsOnMeteredNetworkUi$lambda$3:(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-! ### Screen 1: `SettingUiKt.SettingUi` -/

theorem settingUi_recompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec2
      SettingUiKt_SettingUi_prog
      SettingUiKt_SettingUi_lambda_1_prog
      460 45
      "com/alexvanyo/composelife/ui/settings/SettingUiKt"
      "SettingUi"
      rsSkipBsmSettingUi
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4),
       .ext (.arg p5), .ext (.arg p6), .ext (.arg p7), .ext (.arg p8), .ext (.arg p9),
       .ext (.arg p10), .ext (.arg p11), .ext (.arg p12), .ext (.arg p13), .ext (.arg p14),
       .ext (.arg p15), .ext (.arg p16), .ext (.arg p17), .ext (.arg p18)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec2 ZeroSideEffects ExactRecomposeForwarding2
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed changed1 defaultMask recompFlags
    jvm_prove

/-! ### Screen 2: `FullscreenSettingsDetailPaneKt.FullscreenSettingsDetailPane` -/

theorem fullscreenSettingsDetailPane_recompositionSkip_sound
    (p0 p1 p2 p3 p4 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_prog
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_lambda_1_prog
      200 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt"
      "FullscreenSettingsDetailPane"
      rsSkipBsmFullscreenDetailPane
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screen 3: `FullscreenSettingsListPaneKt.FullscreenSettingsListPane` -/

theorem fullscreenSettingsListPane_recompositionSkip_sound
    (p0 p1 p2 p3 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_lambda_0_prog
      160 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt"
      "FullscreenSettingsListPane"
      rsSkipBsmFullscreenListPane
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screen 4: `InlineSettingsPaneKt.InlineSettingsPane` -/

theorem inlineSettingsPane_recompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      InlineSettingsPaneKt_InlineSettingsPane_prog
      InlineSettingsPaneKt_InlineSettingsPane_lambda_1_prog
      200 30
      "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt"
      "InlineSettingsPane"
      rsSkipBsmInlineSettingsPane
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screen 5: `AlgorithmImplementationUiKt.AlgorithmImplementationUi` (outer & inner) -/

theorem algorithmImplementationUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi"
      rsSkipBsmAlgorithmImpl
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem algorithmImplementationUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi"
      rsSkipBsmAlgorithmImpl1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screen 6: `DarkThemeConfigUiKt.DarkThemeConfigUi` (outer & inner) -/

theorem darkThemeConfigUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi"
      rsSkipBsmDarkTheme
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem darkThemeConfigUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi"
      rsSkipBsmDarkTheme1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screen 7: `CellShapeConfigUiKt.CellShapeConfigUi` (outer & inner) -/

theorem cellShapeConfigUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      CellShapeConfigUiKt_CellShapeConfigUi_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_0_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi"
      rsSkipBsmCellShape
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem cellShapeConfigUi_inner_recompositionSkip_sound
    (p0 p1 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      CellShapeConfigUiKt_CellShapeConfigUi_1_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_2_prog
      130 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi"
      rsSkipBsmCellShape1
      [.ext (.arg p0), .ext (.arg p1)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screen 8: `PatternCollectionsUiKt.PatternCollectionsUi` (outer & inner) -/

theorem patternCollectionsUi_recompositionSkip_sound
    (p0 p1 p2 p3 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      PatternCollectionsUiKt_PatternCollectionsUi_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_3_prog
      170 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi"
      rsSkipBsmPatternCollections
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem patternCollectionsUi_inner_recompositionSkip_sound
    (p0 p1 p2 p3 p4 p5 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      PatternCollectionsUiKt_PatternCollectionsUi_1_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_5_prog
      230 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi"
      rsSkipBsmPatternCollections1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screen 9: `CellStatePreviewUiKt.CellStatePreviewUi` -/

theorem cellStatePreviewUi_recompositionSkip_sound
    (p0 p1 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      CellStatePreviewUiKt_CellStatePreviewUi_prog
      CellStatePreviewUiKt_CellStatePreviewUi_lambda_1_prog
      120 25
      "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt"
      "CellStatePreviewUi"
      rsSkipBsmCellStatePreview
      [.ext (.arg p0), .ext (.arg p1)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screens 10 & 11: `CellStatePruningPeriodUiKt` & `PatternCollectionsSynchronizationPeriodUiKt` -/

theorem cellStatePruningPeriodUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi"
      rsSkipBsmCellStatePruningPeriod
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem cellStatePruningPeriodUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_9_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi"
      rsSkipBsmCellStatePruningPeriod1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem patternCollectionsSyncPeriodUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi"
      rsSkipBsmPatternSyncPeriod
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem patternCollectionsSyncPeriodUi_inner_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_9_prog
      160 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi"
      rsSkipBsmPatternSyncPeriod1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Screens 12–18: All 7 Boolean Settings UIs (outer & inner stateless overloads) -/

theorem disableAGSLUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DisableAGSLUiKt_DisableAGSLUi_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi"
      rsSkipBsmDisableAGSL
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem disableAGSLUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DisableAGSLUiKt_DisableAGSLUi_1_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi"
      rsSkipBsmDisableAGSL1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem disableOpenGLUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DisableOpenGLUiKt_DisableOpenGLUi_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi"
      rsSkipBsmDisableOpenGL
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem disableOpenGLUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DisableOpenGLUiKt_DisableOpenGLUi_1_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi"
      rsSkipBsmDisableOpenGL1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem doNotKeepProcessUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi"
      rsSkipBsmDoNotKeepProcess
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem doNotKeepProcessUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi"
      rsSkipBsmDoNotKeepProcess1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem enableWindowShapeClippingUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi"
      rsSkipBsmEnableWindowShapeClipping
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem enableWindowShapeClippingUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi"
      rsSkipBsmEnableWindowShapeClipping1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem clipboardWatchingOnboardingCompletedUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi"
      rsSkipBsmClipboardOnboarding
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem clipboardWatchingOnboardingCompletedUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi"
      rsSkipBsmClipboardOnboarding1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem enableClipboardWatchingUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi"
      rsSkipBsmEnableClipboardWatching
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem enableClipboardWatchingUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi"
      rsSkipBsmEnableClipboardWatching1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem synchronizePatternCollectionsOnMeteredNetworkUi_recompositionSkip_sound
    (p0 p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_1_prog
      140 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi"
      rsSkipBsmSyncMeteredNetwork
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

theorem synchronizePatternCollectionsOnMeteredNetworkUi_inner_recompositionSkip_sound
    (b : Bool) (p1 p2 : Nat)
    (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    RecompositionSkipSoundSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_3_prog
      145 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi"
      rsSkipBsmSyncMeteredNetwork1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics := by
  unfold RecompositionSkipSoundSpec ZeroSideEffects ExactRecomposeForwarding
  refine ⟨?_, ?_⟩
  · cases returnNullScope <;> jvm_prove
  · intro changed defaultMask recompFlags
    jvm_prove

/-! ### Master Theorem: All 18 Settings Screens (31 Entry Points + 31 `updateScope` Lambdas) -/

/-- Master Recomposition Skipping Soundness & Side-Effect Freedom theorem across all **18**
    core settings UI screens (**31** composable entry points and **31** `updateScope` callbacks =
    **62** real lifted JVM bytecode programs) in `:ui-settings`.

    For every screen, arbitrary parameter values, arbitrary `returnNullScope : Bool`, arbitrary
    `traceEnabled : Bool`, and arbitrary initial `jh : Jvm.JvmHeap RsSkipExt`:
    1. Whenever `Composer.shouldExecute(false, 0) = false`, the compiled bytecode takes the
       `skipToGroupEnd()` fast path with strictly `ZeroSideEffects` (unchanged `jvmHeap`, zero
       emitted UI nodes, zero `LaunchedEffect`/coroutine launches, zero preference/state writes,
       zero `DisposableEffect` registrations, `skipToGroupEndCount = 1`, balanced restart group
       and trace events).
    2. Its registered `updateScope` callback captures the exact original parameter tuple and,
       when invoked for any `(changed, defaultMask, recompFlags)`, forwards the exact original
       parameter tuple with `RecomposeScopeImplKt.updateChangedFlags (changed ||| 1)`. -/
theorem uiSettings_allScreens_recompositionSkip_sideEffectFree_and_updateScope_sound
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Nat)
    (b : Bool) (returnNullScope traceEnabled : Bool)
    (objs : Array (Jvm.HeapObj RsSkipExt))
    (extraStatics : List (String × String × RsSkipVal)) :
    -- 1. SettingUi
    RecompositionSkipSoundSpec2
      SettingUiKt_SettingUi_prog SettingUiKt_SettingUi_lambda_1_prog 460 45
      "com/alexvanyo/composelife/ui/settings/SettingUiKt" "SettingUi" rsSkipBsmSettingUi
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4),
       .ext (.arg p5), .ext (.arg p6), .ext (.arg p7), .ext (.arg p8), .ext (.arg p9),
       .ext (.arg p10), .ext (.arg p11), .ext (.arg p12), .ext (.arg p13), .ext (.arg p14),
       .ext (.arg p15), .ext (.arg p16), .ext (.arg p17), .ext (.arg p18)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 2. FullscreenSettingsDetailPane
    RecompositionSkipSoundSpec
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_prog
      FullscreenSettingsDetailPaneKt_FullscreenSettingsDetailPane_lambda_1_prog 200 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPaneKt"
      "FullscreenSettingsDetailPane" rsSkipBsmFullscreenDetailPane
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 3. FullscreenSettingsListPane
    RecompositionSkipSoundSpec
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_prog
      FullscreenSettingsListPaneKt_FullscreenSettingsListPane_lambda_0_prog 160 30
      "com/alexvanyo/composelife/ui/settings/FullscreenSettingsListPaneKt"
      "FullscreenSettingsListPane" rsSkipBsmFullscreenListPane
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 4. InlineSettingsPane
    RecompositionSkipSoundSpec
      InlineSettingsPaneKt_InlineSettingsPane_prog
      InlineSettingsPaneKt_InlineSettingsPane_lambda_1_prog 200 30
      "com/alexvanyo/composelife/ui/settings/InlineSettingsPaneKt"
      "InlineSettingsPane" rsSkipBsmInlineSettingsPane
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 5. AlgorithmImplementationUi (outer & inner)
    RecompositionSkipSoundSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi" rsSkipBsmAlgorithmImpl
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog 160 25
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt"
      "AlgorithmImplementationUi" rsSkipBsmAlgorithmImpl1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 6. DarkThemeConfigUi (outer & inner)
    RecompositionSkipSoundSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi" rsSkipBsmDarkTheme
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog 160 25
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt"
      "DarkThemeConfigUi" rsSkipBsmDarkTheme1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 7. CellShapeConfigUi (outer & inner)
    RecompositionSkipSoundSpec
      CellShapeConfigUiKt_CellShapeConfigUi_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_0_prog 140 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi" rsSkipBsmCellShape
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      CellShapeConfigUiKt_CellShapeConfigUi_1_prog
      CellShapeConfigUiKt_CellShapeConfigUi_lambda_2_prog 130 25
      "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt"
      "CellShapeConfigUi" rsSkipBsmCellShape1
      [.ext (.arg p0), .ext (.arg p1)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 8. PatternCollectionsUi (outer & inner)
    RecompositionSkipSoundSpec
      PatternCollectionsUiKt_PatternCollectionsUi_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_3_prog 170 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi" rsSkipBsmPatternCollections
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      PatternCollectionsUiKt_PatternCollectionsUi_1_prog
      PatternCollectionsUiKt_PatternCollectionsUi_lambda_5_prog 230 30
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsUiKt"
      "PatternCollectionsUi" rsSkipBsmPatternCollections1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2), .ext (.arg p3), .ext (.arg p4), .ext (.arg p5)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 9. CellStatePreviewUi
    RecompositionSkipSoundSpec
      CellStatePreviewUiKt_CellStatePreviewUi_prog
      CellStatePreviewUiKt_CellStatePreviewUi_lambda_1_prog 120 25
      "com/alexvanyo/composelife/ui/settings/CellStatePreviewUiKt"
      "CellStatePreviewUi" rsSkipBsmCellStatePreview
      [.ext (.arg p0), .ext (.arg p1)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 10. CellStatePruningPeriodUi (outer & inner)
    RecompositionSkipSoundSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi" rsSkipBsmCellStatePruningPeriod
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_prog
      CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_9_prog 160 25
      "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt"
      "CellStatePruningPeriodUi" rsSkipBsmCellStatePruningPeriod1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 11. PatternCollectionsSynchronizationPeriodUi (outer & inner)
    RecompositionSkipSoundSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi" rsSkipBsmPatternSyncPeriod
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_prog
      PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_9_prog 160 25
      "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt"
      "PatternCollectionsSynchronizationPeriodUi" rsSkipBsmPatternSyncPeriod1
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 12. DisableAGSLUi (outer & inner)
    RecompositionSkipSoundSpec
      DisableAGSLUiKt_DisableAGSLUi_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi" rsSkipBsmDisableAGSL
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      DisableAGSLUiKt_DisableAGSLUi_1_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt"
      "DisableAGSLUi" rsSkipBsmDisableAGSL1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 13. DisableOpenGLUi (outer & inner)
    RecompositionSkipSoundSpec
      DisableOpenGLUiKt_DisableOpenGLUi_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi" rsSkipBsmDisableOpenGL
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      DisableOpenGLUiKt_DisableOpenGLUi_1_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt"
      "DisableOpenGLUi" rsSkipBsmDisableOpenGL1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 14. DoNotKeepProcessUi (outer & inner)
    RecompositionSkipSoundSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi" rsSkipBsmDoNotKeepProcess
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt"
      "DoNotKeepProcessUi" rsSkipBsmDoNotKeepProcess1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 15. EnableWindowShapeClippingUi (outer & inner)
    RecompositionSkipSoundSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi" rsSkipBsmEnableWindowShapeClipping
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt"
      "EnableWindowShapeClippingUi" rsSkipBsmEnableWindowShapeClipping1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 16. ClipboardWatchingOnboardingCompletedUi (outer & inner)
    RecompositionSkipSoundSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi" rsSkipBsmClipboardOnboarding
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt"
      "ClipboardWatchingOnboardingCompletedUi" rsSkipBsmClipboardOnboarding1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 17. EnableClipboardWatchingUi (outer & inner)
    RecompositionSkipSoundSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi" rsSkipBsmEnableClipboardWatching
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt"
      "EnableClipboardWatchingUi" rsSkipBsmEnableClipboardWatching1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    -- 18. SynchronizePatternCollectionsOnMeteredNetworkUi (outer & inner)
    RecompositionSkipSoundSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_1_prog 140 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi" rsSkipBsmSyncMeteredNetwork
      [.ext (.arg p0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics ∧
    RecompositionSkipSoundSpec
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_1_prog
      SynchronizePatternCollectionsOnMeteredNetworkUiKt_SynchronizePatternCollectionsOnMeteredNetworkUi_lambda_3_prog 145 25
      "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUiKt"
      "SynchronizePatternCollectionsOnMeteredNetworkUi" rsSkipBsmSyncMeteredNetwork1
      [.i32 (if b then 1 else 0), .ext (.arg p1), .ext (.arg p2)]
      returnNullScope traceEnabled objs extraStatics :=
  ⟨settingUi_recompositionSkip_sound p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 returnNullScope traceEnabled objs extraStatics,
   fullscreenSettingsDetailPane_recompositionSkip_sound p0 p1 p2 p3 p4 returnNullScope traceEnabled objs extraStatics,
   fullscreenSettingsListPane_recompositionSkip_sound p0 p1 p2 p3 returnNullScope traceEnabled objs extraStatics,
   inlineSettingsPane_recompositionSkip_sound p0 p1 p2 p3 p4 p5 returnNullScope traceEnabled objs extraStatics,
   algorithmImplementationUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   algorithmImplementationUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   darkThemeConfigUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   darkThemeConfigUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   cellShapeConfigUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   cellShapeConfigUi_inner_recompositionSkip_sound p0 p1 returnNullScope traceEnabled objs extraStatics,
   patternCollectionsUi_recompositionSkip_sound p0 p1 p2 p3 returnNullScope traceEnabled objs extraStatics,
   patternCollectionsUi_inner_recompositionSkip_sound p0 p1 p2 p3 p4 p5 returnNullScope traceEnabled objs extraStatics,
   cellStatePreviewUi_recompositionSkip_sound p0 p1 returnNullScope traceEnabled objs extraStatics,
   cellStatePruningPeriodUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   cellStatePruningPeriodUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   patternCollectionsSyncPeriodUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   patternCollectionsSyncPeriodUi_inner_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   disableAGSLUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   disableAGSLUi_inner_recompositionSkip_sound b p1 p2 returnNullScope traceEnabled objs extraStatics,
   disableOpenGLUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   disableOpenGLUi_inner_recompositionSkip_sound b p1 p2 returnNullScope traceEnabled objs extraStatics,
   doNotKeepProcessUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   doNotKeepProcessUi_inner_recompositionSkip_sound b p1 p2 returnNullScope traceEnabled objs extraStatics,
   enableWindowShapeClippingUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   enableWindowShapeClippingUi_inner_recompositionSkip_sound b p1 p2 returnNullScope traceEnabled objs extraStatics,
   clipboardWatchingOnboardingCompletedUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   clipboardWatchingOnboardingCompletedUi_inner_recompositionSkip_sound b p1 p2 returnNullScope traceEnabled objs extraStatics,
   enableClipboardWatchingUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   enableClipboardWatchingUi_inner_recompositionSkip_sound b p1 p2 returnNullScope traceEnabled objs extraStatics,
   synchronizePatternCollectionsOnMeteredNetworkUi_recompositionSkip_sound p0 p1 p2 returnNullScope traceEnabled objs extraStatics,
   synchronizePatternCollectionsOnMeteredNetworkUi_inner_recompositionSkip_sound b p1 p2 returnNullScope traceEnabled objs extraStatics⟩

end UiSettings.KotlinJvmVerification
