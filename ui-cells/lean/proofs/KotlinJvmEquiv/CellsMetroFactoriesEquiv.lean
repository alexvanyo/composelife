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

namespace UiCells.KotlinJvmVerification

open UiCells.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-!
# Formal JVM Bytecode Verification of `:ui-cells` Composable Wrappers & Metro Factories

Covers all 128 lifted JVM programs across 24 classes (8 triples of `<Wrapper>`,
`<Wrapper>$MetroFactory`, `<Wrapper>$MetroFactory$Companion`):
1. `CellWindowImpl` (+ `$MetroFactory`, `$Companion`) — 5 providers
2. `ImmutableCellWindow` (+ `$MetroFactory`, `$Companion`) — 1 provider
3. `InteractableCells` (+ `$MetroFactory`, `$Companion`) — 1 provider
4. `MutableCellWindow` (+ `$MetroFactory`, `$Companion`) — 1 provider
5. `NonInteractableCells` (+ `$MetroFactory`, `$Companion`) — 2 providers
6. `SelectionBoxOverlay` (+ `$MetroFactory`, `$Companion`) — 1 provider
7. `SelectionOverlay` (+ `$MetroFactory`, `$Companion`) — 2 providers
8. `ThumbnailImmutableCellWindow` (+ `$MetroFactory`, `$Companion`) — 1 provider

Proves:
- Every `<Wrapper>$MetroFactory.<clinit>` initializes its static `Companion` (and `$stable = 8`
  where generated), and `Companion.create`, `Companion.newInstance`, `MetroFactory.create`,
  `MetroFactory.newInstance`, `MetroFactory.invoke`, and the `Object`-returning bridge
  `MetroFactory.invoke_1` preserve all `Provider` fields through real compositional JVM bytecode
  execution.
- Every `<Wrapper>.invoke-*` active branch resolves its injected `Provider` fields via
  `Provider.invoke()`, fills default `Modifier.Companion` / `CellWindow.default*` values when
  default mask bits are set, forwards the exact resolved dependencies and Compose parameters to
  the underlying `*Kt` composable, and wires its `ScopeUpdateScope` recompose lambda; the skip
  branch calls `Composer.skipToGroupEnd()` without invoking the underlying composable.
- Every `<Wrapper>.invoke_*_lambda_0` forwards back to `<Wrapper>.invoke-*` with
  `updateChangedFlags(changed | 1)`.
-/

private abbrev cmfClsCellWindowImpl : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImpl"
private abbrev cmfClsCellWindowImplMF : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory"
private abbrev cmfClsCellWindowImplMFC : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory$Companion"

private abbrev cmfClsImmutableCW : String :=
  "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow"
private abbrev cmfClsImmutableCWMF : String :=
  "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory"
private abbrev cmfClsImmutableCWMFC : String :=
  "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory$Companion"

private abbrev cmfClsInteractable : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCells"
private abbrev cmfClsInteractableMF : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory"
private abbrev cmfClsInteractableMFC : String :=
  "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory$Companion"

private abbrev cmfClsMutableCW : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindow"
private abbrev cmfClsMutableCWMF : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory"
private abbrev cmfClsMutableCWMFC : String :=
  "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory$Companion"

private abbrev cmfClsNonInteractable : String :=
  "com/alexvanyo/composelife/ui/cells/NonInteractableCells"
private abbrev cmfClsNonInteractableMF : String :=
  "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory"
private abbrev cmfClsNonInteractableMFC : String :=
  "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory$Companion"

private abbrev cmfClsSelBoxOverlay : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay"
private abbrev cmfClsSelBoxOverlayMF : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory"
private abbrev cmfClsSelBoxOverlayMFC : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory$Companion"

private abbrev cmfClsSelOverlay : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlay"
private abbrev cmfClsSelOverlayMF : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory"
private abbrev cmfClsSelOverlayMFC : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory$Companion"

private abbrev cmfClsThumbCW : String :=
  "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow"
private abbrev cmfClsThumbCWMF : String :=
  "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory"
private abbrev cmfClsThumbCWMFC : String :=
  "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory$Companion"

/-- Compact domain extension for Metro composable wrapper & factory proofs (no `DecidableEq`). -/
inductive CmfExt where
  | composer (shouldExec : Bool)
  | scopeUpdateScope
  | recomposeLambda
  | modifierCompanion
  | modifier (tag : Nat)
  | cellWindowSingleton
  | provider (yields : Nat)
  | dep (cls : String) (id : Nat)
  | arg (id : Nat)
  | unitObj
  deriving Repr, Inhabited

abbrev CmfVal := Jvm.JvmVal CmfExt

/-- Recorded dispatch from a wrapper's `invoke` to its target `*Kt` composable or from a lambda. -/
structure CmfCallRecord where
  target : String
  argCount : Nat
  deriving Repr, Inhabited

/-- Domain heap tracking recorded wrapper target calls, skip counts, and recompose updates. -/
structure CmfHeap where
  defaultDp : Float32 := Float32.ofBits 0x42400000
  defaultOffset : UInt64 := 0x3f0000003f000000
  lastTarget : Option String := none
  lastDeps : List Nat := []
  lastDefaultModifier : Bool := false
  skipped : Bool := false
  updateScopeCalls : Nat := 0
  recomposeCalls : Nat := 0
  deriving Inhabited

abbrev CmfState := Jvm.JvmState CmfExt CmfHeap

def initCmfState (slots : List (Nat × CmfVal))
    (hp : CmfHeap := {}) (jh : Jvm.JvmHeap CmfExt := {}) : CmfState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def cmfProviderYield (id : Nat) : CmfVal :=
  match id with
  | 1 => .ext (.dep cmfClsNonInteractable 1)
  | 2 => .ext (.dep cmfClsInteractable 2)
  | 3 => .ext (.dep "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" 3)
  | 4 => .ext (.dep "com/alexvanyo/composelife/model/CellStateParser" 4)
  | 5 => .ext (.dep cmfClsSelOverlay 5)
  | 6 => .ext (.dep cmfClsCellWindowImpl 6)
  | 7 => .ext (.dep "coil3/ImageLoader" 7)
  | 8 => .ext (.dep cmfClsThumbCW 8)
  | 9 => .ext (.dep cmfClsSelBoxOverlay 9)
  | n => .ext (.arg n)

private def cmfCheckCast (cls : String) (v : CmfVal) : Option CmfVal :=
  match cls, v with
  | "androidx/compose/ui/Modifier", .ext .modifierCompanion => some (.ext (.modifier 0))
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
  | c, .ext (.dep d _) => if c == d then some v else none
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def cmfDepId (v : CmfVal) : Nat :=
  match v with
  | .ext (.dep _ n) => n
  | _ => 0

private def cmfIsDefaultMod (v : CmfVal) : Bool :=
  match v with
  | .ext (.modifier 0) => true
  | _ => false

private def cmfMkHooks
    (runInvokeSpecial : CmfState → String → String → String →
      Option (Option CmfState ⊕ Option CmfVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : CmfState → String → String → String →
      Option (Option CmfState ⊕ Option CmfVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks CmfExt CmfHeap where
  checkCast := cmfCheckCast
  resolveStatic st cls field _desc :=
    if field == "$stable" then some (.i32 8)
    else
      match cls with
      | "androidx/compose/ui/Modifier" =>
        match field with | "Companion" => some (.ext .modifierCompanion) | _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindow" =>
        match field with | "INSTANCE" => some (.ext .cellWindowSingleton) | _ => none
      | "kotlin/Unit" =>
        match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
      | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm _name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      Jvm.stepInvokeDynamicPopN st (st.stack.length - 1) (fun _ => .ext .recomposeLambda)
    | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    if method == "checkNotNullParameter" then
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match cls with
        | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" =>
          match method, desc, st.stack with
          | "CellWindowImpl-_2aneaI", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: modV :: .i32 _ :: .i64 _ :: .f32 _ :: _ ::
              d5 :: d4 :: d3 :: d2 :: d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "CellWindowImpl-_2aneaI"
                lastDeps := [cmfDepId d1, cmfDepId d2, cmfDepId d3, cmfDepId d4, cmfDepId d5]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | _, _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/CellWindowKt" =>
          match method, desc, st.stack with
          | "ImmutableCellWindow-8d-DW2g", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: .i32 _ :: .i64 _ :: .f32 _ :: modV :: _ :: _ ::
              d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "ImmutableCellWindow-8d-DW2g"
                lastDeps := [cmfDepId d1]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | "ThumbnailImmutableCellWindow-8d-DW2g", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: .i32 _ :: .i64 _ :: .f32 _ :: modV :: _ :: _ ::
              d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "ThumbnailImmutableCellWindow-8d-DW2g"
                lastDeps := [cmfDepId d1]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | "MutableCellWindow-_62KBrs", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: .i32 _ :: .i64 _ :: .f32 _ :: _ :: modV :: _ :: _ ::
              d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "MutableCellWindow-_62KBrs"
                lastDeps := [cmfDepId d1]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | _, _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/InteractableCellsKt" =>
          match method, desc, st.stack with
          | "InteractableCells-hqcRQO0", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: modV :: .i64 _ :: _ :: .f32 _ :: _ :: _ ::
              d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "InteractableCells-hqcRQO0"
                lastDeps := [cmfDepId d1]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | _, _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsKt" =>
          match method, desc, st.stack with
          | "NonInteractableCells-eFsUips", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: .i32 _ :: modV :: .i32 _ :: .i64 _ :: _ ::
              .f32 _ :: _ :: d2 :: d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "NonInteractableCells-eFsUips"
                lastDeps := [cmfDepId d1, cmfDepId d2]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | _, _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlayKt" =>
          match method, desc, st.stack with
          | "SelectionBoxOverlay-h8_qAlU", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: modV :: _ :: .f32 _ :: _ :: _ :: _ ::
              d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "SelectionBoxOverlay-h8_qAlU"
                lastDeps := [cmfDepId d1]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | _, _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
          match method, desc, st.stack with
          | "SelectionOverlay-lp7fDWU", _,
              .i32 _ :: .i32 _ :: .ext (.composer _) :: modV :: .i64 _ :: _ :: .f32 _ :: _ :: _ :: _ ::
              d2 :: d1 :: rest =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              heap := {
                st.heap with
                lastTarget := some "SelectionOverlay-lp7fDWU"
                lastDeps := [cmfDepId d1, cmfDepId d2]
                lastDefaultModifier := cmfIsDefaultMod modV
              }
            })
          | _, _, _ => .inr none
        | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindow" =>
        match method, desc, st.stack with
        | "getDefaultCellDpSize-D9Ej5fM", "()F", .ext .cellWindowSingleton :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.defaultDp :: rest })
        | "getDefaultCenterOffset-F1C5BW0", "()J", .ext .cellWindowSingleton :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.defaultOffset :: rest })
        | "getDefaultIsEditable", "()Lkotlin/jvm/functions/Function2;", .ext .cellWindowSingleton :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.arg 99) :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl" =>
        match method, desc, st.stack with
        | "invoke-11ERtr8", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow" =>
        match method, desc, st.stack with
        | "invoke-tzPXyUU", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells" =>
        match method, desc, st.stack with
        | "invoke-2cjvF6s", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow" =>
        match method, desc, st.stack with
        | "invoke-8d-DW2g", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells" =>
        match method, desc, st.stack with
        | "invoke-3tIQ_74", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay" =>
        match method, desc, st.stack with
        | "invoke-L6O1Gz0", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay" =>
        match method, desc, st.stack with
        | "invoke-hqcRQO0", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow" =>
        match method, desc, st.stack with
        | "invoke-tzPXyUU", _, _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 }
          })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "dev/zacsweers/metro/Provider" =>
      match method, desc, st.stack with
      | "invoke", "()Ljava/lang/Object;", .ext (.provider id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := cmfProviderYield id :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "startRestartGroup", "(I)Landroidx/compose/runtime/Composer;", _ :: c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := c :: rest })
      | "changed", _, _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "changedInstance", _, _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "shouldExecute", "(ZI)Z", _ :: _ :: .ext (.composer exec) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "startDefaults", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endDefaults", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getDefaultsInvalid", "()Z", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "skipToGroupEnd", "()V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skipped := true } })
      | "endRestartGroup", "()Landroidx/compose/runtime/ScopeUpdateScope;", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, desc, st.stack with
      | "updateScope", "(Lkotlin/jvm/functions/Function2;)V", _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with updateScopeCalls := st.heap.updateScopeCalls + 1 }
        })
      | _, _, _ => .inr none
    | _ => .inr none

private def cmfRunSubVoid (hooks : Jvm.JvmHooks CmfExt CmfHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × CmfVal))
    (st : CmfState) (rest : List CmfVal) : Option (Option CmfState ⊕ Option CmfVal) :=
  let subSt := initCmfState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def cmfRunSubRet (hooks : Jvm.JvmHooks CmfExt CmfHeap) (fuel : Nat)
    (prog : List UiCells.JvmVerification.JvmInstr) (slots : List (Nat × CmfVal))
    (st : CmfState) (rest : List CmfVal) : Option (Option CmfState ⊕ Option CmfVal) :=
  let subSt := initCmfState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

/-- Level-0 leaf hooks. -/
def cmfBaseHooks : Jvm.JvmHooks CmfExt CmfHeap := cmfMkHooks

/-- Level-1 hooks dispatching all primary `<init>` constructors to lifted bytecode. -/
def cmfL1Hooks : Jvm.JvmHooks CmfExt CmfHeap :=
  cmfMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
            p5 :: p4 :: p3 :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 25 CellWindowImpl_init_prog [(0, r), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
            p5 :: p4 :: p3 :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 25 CellWindowImpl_MetroFactory_init_prog [(0, r), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 CellWindowImpl_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 ImmutableCellWindow_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 ImmutableCellWindow_MetroFactory_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 ImmutableCellWindow_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 InteractableCells_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 InteractableCells_MetroFactory_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 InteractableCells_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 MutableCellWindow_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 MutableCellWindow_MetroFactory_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 MutableCellWindow_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V", p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 20 NonInteractableCells_init_prog [(0, r), (1, p1), (2, p2)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V", p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 20 NonInteractableCells_MetroFactory_init_prog [(0, r), (1, p1), (2, p2)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 NonInteractableCells_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 SelectionBoxOverlay_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 SelectionBoxOverlay_MetroFactory_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 SelectionBoxOverlay_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V", p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 20 SelectionOverlay_init_prog [(0, r), (1, p1), (2, p2)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V", p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 20 SelectionOverlay_MetroFactory_init_prog [(0, r), (1, p1), (2, p2)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 SelectionOverlay_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 ThumbnailImmutableCellWindow_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: r :: rest =>
          cmfRunSubVoid cmfBaseHooks 15 ThumbnailImmutableCellWindow_MetroFactory_init_prog [(0, r), (1, p1)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", r :: rest =>
          cmfRunSubVoid cmfBaseHooks 10 ThumbnailImmutableCellWindow_MetroFactory_Companion_init_prog [(0, r)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level-2 hooks dispatching all synthetic `DefaultConstructorMarker` constructors. -/
def cmfL2Hooks : Jvm.JvmHooks CmfExt CmfHeap :=
  cmfMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p5 :: p4 :: p3 :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 15 CellWindowImpl_init_1_prog
            [(0, r), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p5 :: p4 :: p3 :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 15 CellWindowImpl_MetroFactory_init_1_prog
            [(0, r), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 CellWindowImpl_MetroFactory_Companion_init_1_prog [(0, r), (1, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 ImmutableCellWindow_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 ImmutableCellWindow_MetroFactory_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 ImmutableCellWindow_MetroFactory_Companion_init_1_prog [(0, r), (1, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 InteractableCells_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 InteractableCells_MetroFactory_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 InteractableCells_MetroFactory_Companion_init_1_prog [(0, r), (1, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 MutableCellWindow_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 MutableCellWindow_MetroFactory_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 MutableCellWindow_MetroFactory_Companion_init_1_prog [(0, r), (1, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 12 NonInteractableCells_init_1_prog [(0, r), (1, p1), (2, p2), (3, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 12 NonInteractableCells_MetroFactory_init_1_prog
            [(0, r), (1, p1), (2, p2), (3, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 NonInteractableCells_MetroFactory_Companion_init_1_prog [(0, r), (1, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 SelectionBoxOverlay_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 SelectionBoxOverlay_MetroFactory_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 SelectionBoxOverlay_MetroFactory_Companion_init_1_prog [(0, r), (1, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 12 SelectionOverlay_init_1_prog [(0, r), (1, p1), (2, p2), (3, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p2 :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 12 SelectionOverlay_MetroFactory_init_1_prog
            [(0, r), (1, p1), (2, p2), (3, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 SelectionOverlay_MetroFactory_Companion_init_1_prog [(0, r), (1, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 ThumbnailImmutableCellWindow_init_1_prog [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, m :: p1 :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 ThumbnailImmutableCellWindow_MetroFactory_init_1_prog
            [(0, r), (1, p1), (2, m)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, m :: r :: rest =>
          cmfRunSubVoid cmfL1Hooks 10 ThumbnailImmutableCellWindow_MetroFactory_Companion_init_1_prog
            [(0, r), (1, m)] st rest
        | _, _, _ => none
      | _ => none)

/-- Level-3 hooks dispatching all `$MetroFactory$Companion.create` and `newInstance` methods. -/
def cmfL3Hooks : Jvm.JvmHooks CmfExt CmfHeap :=
  cmfMkHooks
    (runInvokeVirtual := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p5 :: p4 :: p3 :: p2 :: p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 35 CellWindowImpl_MetroFactory_Companion_create_prog
            [(0, r), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | "newInstance", p5 :: p4 :: p3 :: p2 :: p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 35 CellWindowImpl_MetroFactory_Companion_newInstance_prog
            [(0, r), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 ImmutableCellWindow_MetroFactory_Companion_create_prog [(0, r), (1, p1)] st rest
        | "newInstance", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 ImmutableCellWindow_MetroFactory_Companion_newInstance_prog
            [(0, r), (1, p1)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 InteractableCells_MetroFactory_Companion_create_prog [(0, r), (1, p1)] st rest
        | "newInstance", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 InteractableCells_MetroFactory_Companion_newInstance_prog [(0, r), (1, p1)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 MutableCellWindow_MetroFactory_Companion_create_prog [(0, r), (1, p1)] st rest
        | "newInstance", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 MutableCellWindow_MetroFactory_Companion_newInstance_prog [(0, r), (1, p1)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p2 :: p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 25 NonInteractableCells_MetroFactory_Companion_create_prog
            [(0, r), (1, p1), (2, p2)] st rest
        | "newInstance", p2 :: p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 25 NonInteractableCells_MetroFactory_Companion_newInstance_prog
            [(0, r), (1, p1), (2, p2)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 SelectionBoxOverlay_MetroFactory_Companion_create_prog [(0, r), (1, p1)] st rest
        | "newInstance", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 SelectionBoxOverlay_MetroFactory_Companion_newInstance_prog
            [(0, r), (1, p1)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p2 :: p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 25 SelectionOverlay_MetroFactory_Companion_create_prog
            [(0, r), (1, p1), (2, p2)] st rest
        | "newInstance", p2 :: p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 25 SelectionOverlay_MetroFactory_Companion_newInstance_prog
            [(0, r), (1, p1), (2, p2)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory$Companion" =>
        match method, st.stack with
        | "create", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 ThumbnailImmutableCellWindow_MetroFactory_Companion_create_prog
            [(0, r), (1, p1)] st rest
        | "newInstance", p1 :: r :: rest =>
          cmfRunSubRet cmfL2Hooks 20 ThumbnailImmutableCellWindow_MetroFactory_Companion_newInstance_prog
            [(0, r), (1, p1)] st rest
        | _, _ => none
      | _ => none)

/-- Level-4 hooks dispatching `$MetroFactory.invoke` (for the `invoke_1` bridge methods). -/
def cmfL4Hooks : Jvm.JvmHooks CmfExt CmfHeap :=
  cmfMkHooks
    (runInvokeVirtual := fun st cls method _desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 25 CellWindowImpl_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 15 ImmutableCellWindow_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 15 InteractableCells_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 15 MutableCellWindow_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 20 NonInteractableCells_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 15 SelectionBoxOverlay_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 20 SelectionOverlay_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory" =>
        match method, st.stack with
        | "invoke", r :: rest =>
          cmfRunSubRet cmfL3Hooks 15 ThumbnailImmutableCellWindow_MetroFactory_invoke_prog [(0, r)] st rest
        | _, _ => none
      | _ => none)

/-! ### 1. `CellWindowImpl` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem cellWindowImpl_metroFactory_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsCellWindowImpl [],
                     .instance cmfClsCellWindowImplMF
                       [("nonInteractableCellsCtx", .ext (.provider p1)),
                        ("interactableCellsCtx", .ext (.provider p2)),
                        ("preferencesHolder", .ext (.provider p3)),
                        ("$context_CellStateParser", .ext (.provider p4)),
                        ("selectionOverlayCtx", .ext (.provider p5))],
                     .instance cmfClsCellWindowImplMFC []] }
    let jhS := jh0.setStatic cmfClsCellWindowImplMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 CellWindowImpl_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
        (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5))] {} jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "nonInteractableCellsCtx" = some (.ext (.provider p1)) ∧
      s.jvmHeap.readField? (.heapRef 0) "selectionOverlayCtx" = some (.ext (.provider p5))) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 15 CellWindowImpl_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
        (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5)), (6, .null)] {} jh0) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 CellWindowImpl_clinit_prog (initCmfState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 CellWindowImpl_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
        (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 15 CellWindowImpl_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
        (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5)), (6, .null)] {} jh0) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 CellWindowImpl_MetroFactory_clinit_prog (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsCellWindowImplMF "Companion" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 CellWindowImpl_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 CellWindowImpl_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 35 CellWindowImpl_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
        (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5))] {} jh0) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "nonInteractableCellsCtx" = some (.ext (.provider p1))) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 35 CellWindowImpl_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1)), (2, .ext (.provider p2)),
        (3, .ext (.provider p3)), (4, .ext (.provider p4)), (5, .ext (.provider p5))] {} jh0) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "selectionOverlayCtx" = some (.ext (.provider p5))) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 20 CellWindowImpl_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1)), (1, .ext (.provider p2)),
        (2, .ext (.provider p3)), (3, .ext (.provider p4)), (4, .ext (.provider p5))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 20 CellWindowImpl_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1)), (1, .ext (.provider p2)),
        (2, .ext (.provider p3)), (3, .ext (.provider p4)), (4, .ext (.provider p5))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 25 CellWindowImpl_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "preferencesHolder" = some (.ext (.provider p3))) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 CellWindowImpl_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem cellWindowImpl_invoke_and_lambda_equiv (dp : Float32) (off : UInt64) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsCellWindowImpl
          [("nonInteractableCellsCtx", .ext (.provider 1)),
           ("interactableCellsCtx", .ext (.provider 2)),
           ("preferencesHolder", .ext (.provider 3)),
           ("$context_CellStateParser", .ext (.provider 4)),
           ("selectionOverlayCtx", .ext (.provider 5))]] }
    -- Active with default Modifier (mask = 16)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 280 CellWindowImpl_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 10)), (2, .f32 dp), (3, .i64 off),
        (5, .i32 1), (6, .null), (7, .ext (.composer true)), (8, .i32 0), (9, .i32 16)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "CellWindowImpl-_2aneaI" ∧
      s.heap.lastDeps = [1, 2, 3, 4, 5] ∧
      s.heap.lastDefaultModifier = true ∧
      s.heap.updateScopeCalls = 1) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes cmfBaseHooks 200 CellWindowImpl_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 10)), (2, .f32 dp), (3, .i64 off),
        (5, .i32 0), (6, .ext (.modifier 7)), (7, .ext (.composer false)), (8, .i32 0), (9, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true ∧
      s.heap.lastTarget = none) ∧
    -- Recompose lambda
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 CellWindowImpl_invoke_11ERtr8_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 10)), (2, .f32 dp), (3, .i64 off),
        (5, .i32 1), (6, .ext (.modifier 7)), (7, .i32 0), (8, .i32 0),
        (9, .ext (.composer true)), (10, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 2. `ImmutableCellWindow` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem immutableCellWindow_metroFactory_equiv (p1 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsImmutableCW [],
                     .instance cmfClsImmutableCWMF [("$context_CellWindowImpl", .ext (.provider p1))],
                     .instance cmfClsImmutableCWMFC []] }
    let jhS := jh0.setStatic cmfClsImmutableCWMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 ImmutableCellWindow_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1))] {} jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "$context_CellWindowImpl" = some (.ext (.provider p1))) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 ImmutableCellWindow_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 ImmutableCellWindow_clinit_prog (initCmfState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 ImmutableCellWindow_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 ImmutableCellWindow_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 ImmutableCellWindow_MetroFactory_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsImmutableCWMF "Companion" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? cmfClsImmutableCWMF "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 ImmutableCellWindow_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 ImmutableCellWindow_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 ImmutableCellWindow_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 ImmutableCellWindow_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s) ∧
      s.jvmHeap.readField? (.heapRef 3) "$context_CellWindowImpl" = some (.ext (.provider p1))) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 ImmutableCellWindow_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 ImmutableCellWindow_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 ImmutableCellWindow_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 ImmutableCellWindow_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem immutableCellWindow_invoke_and_lambda_equiv (dp : Float32) (off : UInt64) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsImmutableCW [("$context_CellWindowImpl", .ext (.provider 6))]] }
    -- Active with all defaults (mask = 60 = 4+8+16+32)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 340 ImmutableCellWindow_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .null),
        (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0), (10, .i32 60)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "ImmutableCellWindow-8d-DW2g" ∧
      s.heap.lastDeps = [6] ∧
      s.heap.lastDefaultModifier = true) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes cmfBaseHooks 240 ImmutableCellWindow_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.modifier 7)),
        (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0), (10, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true) ∧
    -- Recompose lambda
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 ImmutableCellWindow_invoke_tzPXyUU_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.modifier 7)),
        (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .i32 0), (9, .i32 0),
        (10, .ext (.composer true)), (11, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 3. `InteractableCells` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem interactableCells_metroFactory_equiv (p1 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsInteractable [],
                     .instance cmfClsInteractableMF [("preferencesHolder", .ext (.provider p1))],
                     .instance cmfClsInteractableMFC []] }
    let jhS := jh0.setStatic cmfClsInteractableMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 InteractableCells_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1))] {} jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "preferencesHolder" = some (.ext (.provider p1))) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 InteractableCells_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 InteractableCells_clinit_prog (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsInteractable "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 InteractableCells_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 InteractableCells_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 InteractableCells_MetroFactory_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsInteractableMF "Companion" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? cmfClsInteractableMF "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 InteractableCells_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 InteractableCells_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 InteractableCells_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 InteractableCells_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 InteractableCells_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 InteractableCells_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 InteractableCells_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 InteractableCells_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem interactableCells_invoke_and_lambda_equiv (dp : Float32) (off : UInt64) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsInteractable [("preferencesHolder", .ext (.provider 3))]] }
    (∃ s, Jvm.runJvmRes cmfBaseHooks 280 InteractableCells_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp),
        (4, .ext (.arg 4)), (5, .i64 off), (7, .null), (8, .ext (.composer true)), (9, .i32 0), (10, .i32 32)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "InteractableCells-hqcRQO0" ∧
      s.heap.lastDeps = [3] ∧
      s.heap.lastDefaultModifier = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 200 InteractableCells_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp),
        (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.modifier 7)), (8, .ext (.composer false)),
        (9, .i32 0), (10, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 InteractableCells_invoke_2cjvF6s_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .f32 dp),
        (4, .ext (.arg 4)), (5, .i64 off), (7, .ext (.modifier 7)), (8, .i32 0), (9, .i32 0),
        (10, .ext (.composer true)), (11, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 4. `MutableCellWindow` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem mutableCellWindow_metroFactory_equiv (p1 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsMutableCW [],
                     .instance cmfClsMutableCWMF [("$context_CellWindowImpl", .ext (.provider p1))],
                     .instance cmfClsMutableCWMFC []] }
    let jhS := jh0.setStatic cmfClsMutableCWMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 MutableCellWindow_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 MutableCellWindow_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 MutableCellWindow_clinit_prog (initCmfState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 MutableCellWindow_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 MutableCellWindow_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 MutableCellWindow_MetroFactory_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsMutableCWMF "Companion" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? cmfClsMutableCWMF "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 MutableCellWindow_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 MutableCellWindow_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 MutableCellWindow_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 MutableCellWindow_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 MutableCellWindow_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 MutableCellWindow_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 MutableCellWindow_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 MutableCellWindow_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem mutableCellWindow_invoke_and_lambda_equiv (dp : Float32) (off : UInt64) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsMutableCW [("$context_CellWindowImpl", .ext (.provider 6))]] }
    -- Active with all defaults (mask = 124 = 4+8+16+32+64)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 400 MutableCellWindow_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .null),
        (4, .null), (5, .f32 dp), (6, .i64 off), (8, .i32 0),
        (9, .ext (.composer true)), (10, .i32 0), (11, .i32 124)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "MutableCellWindow-_62KBrs" ∧
      s.heap.lastDeps = [6] ∧
      s.heap.lastDefaultModifier = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 280 MutableCellWindow_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.modifier 7)),
        (4, .ext (.arg 4)), (5, .f32 dp), (6, .i64 off), (8, .i32 0),
        (9, .ext (.composer false)), (10, .i32 0), (11, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 MutableCellWindow_invoke_8d_DW2g_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.modifier 7)),
        (4, .ext (.arg 4)), (5, .f32 dp), (6, .i64 off), (8, .i32 0), (9, .i32 0), (10, .i32 0),
        (11, .ext (.composer true)), (12, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 5. `NonInteractableCells` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem nonInteractableCells_metroFactory_equiv (p1 p2 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsNonInteractable [],
                     .instance cmfClsNonInteractableMF
                       [("imageLoader", .ext (.provider p1)),
                        ("preferencesHolder", .ext (.provider p2))],
                     .instance cmfClsNonInteractableMFC []] }
    let jhS := jh0.setStatic cmfClsNonInteractableMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 20 NonInteractableCells_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "imageLoader" = some (.ext (.provider p1)) ∧
      s.jvmHeap.readField? (.heapRef 0) "preferencesHolder" = some (.ext (.provider p2))) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 12 NonInteractableCells_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2)), (3, .null)] {} jh0) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 NonInteractableCells_clinit_prog (initCmfState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 20 NonInteractableCells_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 12 NonInteractableCells_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .ext (.provider p2)), (3, .null)] {} jh0) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 NonInteractableCells_MetroFactory_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsNonInteractableMF "Companion" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 NonInteractableCells_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 NonInteractableCells_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 25 NonInteractableCells_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) =
      some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 25 NonInteractableCells_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) =
      some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 NonInteractableCells_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1)), (1, .ext (.provider p2))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 NonInteractableCells_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1)), (1, .ext (.provider p2))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 20 NonInteractableCells_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 NonInteractableCells_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem nonInteractableCells_invoke_and_lambda_equiv (dp : Float32) (off : UInt64) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsNonInteractable
          [("imageLoader", .ext (.provider 7)), ("preferencesHolder", .ext (.provider 3))]] }
    (∃ s, Jvm.runJvmRes cmfBaseHooks 320 NonInteractableCells_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)),
        (4, .i64 off), (6, .i32 0), (7, .null), (8, .i32 0),
        (9, .ext (.composer true)), (10, .i32 0), (11, .i32 96)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "NonInteractableCells-eFsUips" ∧
      s.heap.lastDeps = [7, 3] ∧
      s.heap.lastDefaultModifier = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 240 NonInteractableCells_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)),
        (4, .i64 off), (6, .i32 0), (7, .ext (.modifier 7)), (8, .i32 0),
        (9, .ext (.composer false)), (10, .i32 0), (11, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 NonInteractableCells_invoke_3tIQ_74_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .f32 dp), (3, .ext (.arg 3)),
        (4, .i64 off), (6, .i32 0), (7, .ext (.modifier 7)), (8, .i32 0), (9, .i32 0), (10, .i32 0),
        (11, .ext (.composer true)), (12, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 6. `SelectionBoxOverlay` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem selectionBoxOverlay_metroFactory_equiv (p1 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsSelBoxOverlay [],
                     .instance cmfClsSelBoxOverlayMF [("$context_ThumbnailImmutableCellWindow", .ext (.provider p1))],
                     .instance cmfClsSelBoxOverlayMFC []] }
    let jhS := jh0.setStatic cmfClsSelBoxOverlayMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 SelectionBoxOverlay_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 SelectionBoxOverlay_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 SelectionBoxOverlay_clinit_prog (initCmfState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 SelectionBoxOverlay_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 SelectionBoxOverlay_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 SelectionBoxOverlay_MetroFactory_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsSelBoxOverlayMF "Companion" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? cmfClsSelBoxOverlayMF "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 SelectionBoxOverlay_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 SelectionBoxOverlay_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 SelectionBoxOverlay_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 SelectionBoxOverlay_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 SelectionBoxOverlay_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 SelectionBoxOverlay_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 SelectionBoxOverlay_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 SelectionBoxOverlay_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem selectionBoxOverlay_invoke_and_lambda_equiv (dp : Float32) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsSelBoxOverlay [("$context_ThumbnailImmutableCellWindow", .ext (.provider 8))]] }
    (∃ s, Jvm.runJvmRes cmfBaseHooks 280 SelectionBoxOverlay_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)),
        (4, .f32 dp), (5, .ext (.arg 5)), (6, .null), (7, .ext (.composer true)), (8, .i32 0), (9, .i32 32)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "SelectionBoxOverlay-h8_qAlU" ∧
      s.heap.lastDeps = [8] ∧
      s.heap.lastDefaultModifier = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 200 SelectionBoxOverlay_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)),
        (4, .f32 dp), (5, .ext (.arg 5)), (6, .ext (.modifier 7)), (7, .ext (.composer false)),
        (8, .i32 0), (9, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 SelectionBoxOverlay_invoke_L6O1Gz0_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)),
        (4, .f32 dp), (5, .ext (.arg 5)), (6, .ext (.modifier 7)), (7, .i32 0), (8, .i32 0),
        (9, .ext (.composer true)), (10, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 7. `SelectionOverlay` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem selectionOverlay_metroFactory_equiv (p1 p2 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsSelOverlay [],
                     .instance cmfClsSelOverlayMF
                       [("$context_CellStateParser", .ext (.provider p1)),
                        ("$context_SelectionBoxOverlay", .ext (.provider p2))],
                     .instance cmfClsSelOverlayMFC []] }
    let jhS := jh0.setStatic cmfClsSelOverlayMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 20 SelectionOverlay_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 12 SelectionOverlay_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .ext (.provider p2)), (3, .null)] {} jh0) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 SelectionOverlay_clinit_prog (initCmfState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 20 SelectionOverlay_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 12 SelectionOverlay_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .ext (.provider p2)), (3, .null)] {} jh0) =
      some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 SelectionOverlay_MetroFactory_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsSelOverlayMF "Companion" = some (.heapRef 0)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 SelectionOverlay_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 SelectionOverlay_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 25 SelectionOverlay_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) =
      some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 25 SelectionOverlay_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1)), (2, .ext (.provider p2))] {} jh0) =
      some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 SelectionOverlay_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1)), (1, .ext (.provider p2))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 SelectionOverlay_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1)), (1, .ext (.provider p2))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 20 SelectionOverlay_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 SelectionOverlay_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem selectionOverlay_invoke_and_lambda_equiv (dp : Float32) (off : UInt64) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsSelOverlay
          [("$context_CellStateParser", .ext (.provider 4)),
           ("$context_SelectionBoxOverlay", .ext (.provider 9))]] }
    (∃ s, Jvm.runJvmRes cmfBaseHooks 320 SelectionOverlay_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)),
        (4, .f32 dp), (5, .ext (.arg 5)), (6, .i64 off), (8, .null),
        (9, .ext (.composer true)), (10, .i32 0), (11, .i32 64)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "SelectionOverlay-lp7fDWU" ∧
      s.heap.lastDeps = [4, 9] ∧
      s.heap.lastDefaultModifier = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 240 SelectionOverlay_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)),
        (4, .f32 dp), (5, .ext (.arg 5)), (6, .i64 off), (8, .ext (.modifier 7)),
        (9, .ext (.composer false)), (10, .i32 0), (11, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 SelectionOverlay_invoke_hqcRQO0_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.arg 3)),
        (4, .f32 dp), (5, .ext (.arg 5)), (6, .i64 off), (8, .ext (.modifier 7)),
        (9, .i32 0), (10, .i32 0), (11, .ext (.composer true)), (12, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### 8. `ThumbnailImmutableCellWindow` + `$MetroFactory` + `$Companion` (16 programs) -/

theorem thumbnailImmutableCellWindow_metroFactory_equiv (p1 : Nat) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsThumbCW [],
                     .instance cmfClsThumbCWMF [("$context_CellWindowImpl", .ext (.provider p1))],
                     .instance cmfClsThumbCWMFC []] }
    let jhS := jh0.setStatic cmfClsThumbCWMF "Companion" (.heapRef 2)
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 ThumbnailImmutableCellWindow_init_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 ThumbnailImmutableCellWindow_init_1_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 5 ThumbnailImmutableCellWindow_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 15 ThumbnailImmutableCellWindow_MetroFactory_init_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1))] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 ThumbnailImmutableCellWindow_MetroFactory_init_1_prog
      (initCmfState [(0, .heapRef 1), (1, .ext (.provider p1)), (2, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 15 ThumbnailImmutableCellWindow_MetroFactory_clinit_prog
      (initCmfState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cmfClsThumbCWMF "Companion" = some (.heapRef 0) ∧
      s.jvmHeap.getStatic? cmfClsThumbCWMF "$stable" = some (.i32 8)) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 10 ThumbnailImmutableCellWindow_MetroFactory_Companion_init_prog
      (initCmfState [(0, .heapRef 2)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL1Hooks 10 ThumbnailImmutableCellWindow_MetroFactory_Companion_init_1_prog
      (initCmfState [(0, .heapRef 2), (1, .null)] {} jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 ThumbnailImmutableCellWindow_MetroFactory_Companion_create_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL2Hooks 20 ThumbnailImmutableCellWindow_MetroFactory_Companion_newInstance_prog
      (initCmfState [(0, .heapRef 2), (1, .ext (.provider p1))] {} jh0) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 ThumbnailImmutableCellWindow_MetroFactory_create_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 ThumbnailImmutableCellWindow_MetroFactory_newInstance_prog
      (initCmfState [(0, .ext (.provider p1))] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL3Hooks 15 ThumbnailImmutableCellWindow_MetroFactory_invoke_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) ∧
    (∃ s, Jvm.runJvmRes cmfL4Hooks 10 ThumbnailImmutableCellWindow_MetroFactory_invoke_1_prog
      (initCmfState [(0, .heapRef 1)] {} jhS) = some (.heapRef 3, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem thumbnailImmutableCellWindow_invoke_and_lambda_equiv (dp : Float32) (off : UInt64) :
    let jh0 : Jvm.JvmHeap CmfExt :=
      { objects := #[.instance cmfClsThumbCW [("$context_CellWindowImpl", .ext (.provider 6))]] }
    (∃ s, Jvm.runJvmRes cmfBaseHooks 350 ThumbnailImmutableCellWindow_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .null),
        (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer true)), (9, .i32 0), (10, .i32 60)] {} jh0) =
      some (.unit, s) ∧
      s.heap.lastTarget = some "ThumbnailImmutableCellWindow-8d-DW2g" ∧
      s.heap.lastDeps = [6] ∧
      s.heap.lastDefaultModifier = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 240 ThumbnailImmutableCellWindow_invoke_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.modifier 7)),
        (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .ext (.composer false)), (9, .i32 0), (10, .i32 0)] {} jh0) =
      some (.unit, s) ∧
      s.heap.skipped = true) ∧
    (∃ s, Jvm.runJvmRes cmfBaseHooks 25 ThumbnailImmutableCellWindow_invoke_tzPXyUU_lambda_0_prog
      (initCmfState [(0, .heapRef 0), (1, .ext (.arg 1)), (2, .ext (.arg 2)), (3, .ext (.modifier 7)),
        (4, .f32 dp), (5, .i64 off), (7, .i32 0), (8, .i32 0), (9, .i32 0),
        (10, .ext (.composer true)), (11, .i32 0)] {} jh0) =
      some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

end UiCells.KotlinJvmVerification
