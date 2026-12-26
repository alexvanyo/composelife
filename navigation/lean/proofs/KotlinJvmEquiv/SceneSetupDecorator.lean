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

import Jvm.Semantics
import DecoratorsJvmSemantics
import KotlinJvmBytecode
import models.NavEntryDecoratorsModel
import theorems.NavEntryDecoratorsModelTheorems

namespace Navigation.KotlinJvmVerification

open Navigation.DecoratorsJvmSemantics
open Navigation.KotlinJvmBytecode
open Navigation.DecoratorsModel

set_option maxRecDepth 4000

private abbrev sceneSetupSingletonCls : String :=
  "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt"

private abbrev sceneSetupCls : String :=
  "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator"

private abbrev sceneSetupKtCls : String :=
  "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt"

private abbrev sceneSetupSingletonLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt._get_lambda_1959066646_$lambda$0:(Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev sceneSetupOnPopTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator._init_$lambda$0:(Ljava/util/Map;Ljava/lang/Object;)Lkotlin/Unit;"

private abbrev sceneSetupDecorateTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator._init_$lambda$1:(Ljava/util/Map;Landroidx/navigation3/runtime/NavEntry;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private abbrev sceneSetupLocalDefaultTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt.LocalEntriesToExcludeFromCurrentScene$lambda$0:()Ljava/util/Set;"

def sceneSetupResolveProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt.<init>:()V" =>
    some ComposableSingletons_SceneSetupNavEntryDecoratorKt_init_prog
  | "com/alexvanyo/composelife/navigation3/scene/ComposableSingletons$SceneSetupNavEntryDecoratorKt.getLambda$1959066646$ComposeLife_navigation:()Lkotlin/jvm/functions/Function3;" =>
    some ComposableSingletons_SceneSetupNavEntryDecoratorKt_getLambda_1959066646_ComposeLife_navigation_prog
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator.<init>:(Ljava/util/Map;)V" =>
    some SceneSetupNavEntryDecorator_init_prog
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecorator.<init>:(Ljava/util/Map;ILkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
    some SceneSetupNavEntryDecorator_init_1_prog
  | "com/alexvanyo/composelife/navigation3/scene/SceneSetupNavEntryDecoratorKt.getLocalEntriesToExcludeFromCurrentScene:()Landroidx/compose/runtime/ProvidableCompositionLocal;" =>
    some SceneSetupNavEntryDecoratorKt_getLocalEntriesToExcludeFromCurrentScene_prog
  | _ => none

def sceneSetupHooks : Jvm.JvmHooks DecExt DecHeap :=
  mkDecHooks sceneSetupResolveProg 3 60

/-- Static heap initialized by `ComposableSingletons$SceneSetupNavEntryDecoratorKt.<clinit>` and
`SceneSetupNavEntryDecoratorKt.<clinit>`. -/
def sceneSetupInitializedHeap : Jvm.JvmHeap DecExt :=
  { objects := #[.instance sceneSetupSingletonCls []]
    statics := [
      (sceneSetupSingletonCls, "INSTANCE", .heapRef 0),
      (sceneSetupSingletonCls, "lambda$1959066646", .ext (.lambda3 sceneSetupSingletonLambdaTag none)),
      (sceneSetupKtCls, "LocalEntriesToExcludeFromCurrentScene", .ext (.compositionLocal sceneSetupLocalDefaultTag))
    ] }

/-! ### `ComposableSingletons$SceneSetupNavEntryDecoratorKt` (4 progs) -/

theorem composableSingletons_sceneSetup_init_equiv (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance sceneSetupSingletonCls []] }
    Jvm.runJvm decBaseHooks 10 ComposableSingletons_SceneSetupNavEntryDecoratorKt_init_prog
      (initDecJvmState [(0, .heapRef 0)] hp jh) =
    some .unit := rfl

theorem composableSingletons_sceneSetup_getLambda_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 10
      ComposableSingletons_SceneSetupNavEntryDecoratorKt_getLambda_1959066646_ComposeLife_navigation_prog
      (initDecJvmState [(0, .heapRef 0)] hp sceneSetupInitializedHeap) =
    some (.ext (.lambda3 sceneSetupSingletonLambdaTag none)) := rfl

theorem composableSingletons_sceneSetup_getLambda_cold_equiv (hp : DecHeap) :
    let jh0 : Jvm.JvmHeap DecExt :=
      { objects := #[.instance sceneSetupSingletonCls []]
        statics := [(sceneSetupSingletonCls, "INSTANCE", .heapRef 0), (sceneSetupSingletonCls, "lambda$1959066646", .null)] }
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 20
        ComposableSingletons_SceneSetupNavEntryDecoratorKt_getLambda_1959066646_ComposeLife_navigation_prog
        (initDecJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.lambda3 sceneSetupSingletonLambdaTag none), endSt) ∧
      endSt.jvmHeap.getStatic? sceneSetupSingletonCls "lambda$1959066646" =
        some (.ext (.lambda3 sceneSetupSingletonLambdaTag none)) :=
  ⟨_, rfl, rfl⟩

theorem composableSingletons_sceneSetup_clinit_equiv (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 20 ComposableSingletons_SceneSetupNavEntryDecoratorKt_clinit_prog
        (initDecJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? sceneSetupSingletonCls "INSTANCE" = some (.heapRef 0) :=
  ⟨_, rfl, rfl⟩

theorem composableSingletons_sceneSetup_lambda0_exec_equiv (tag : String) (eid compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 70 ComposableSingletons_SceneSetupNavEntryDecoratorKt__get_lambda_1959066646__lambda_0_prog
        (initDecJvmState [(0, .ext (.lambda2 tag eid)), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true, changedFlag := false, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.lastFn2Invoked = some tag ∧
      endSt.heap.skippedToGroupEnd = false :=
  ⟨_, rfl, rfl, rfl⟩

theorem composableSingletons_sceneSetup_lambda0_skip_equiv (tag : String) (eid compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 70 ComposableSingletons_SceneSetupNavEntryDecoratorKt__get_lambda_1959066646__lambda_0_prog
        (initDecJvmState [(0, .ext (.lambda2 tag eid)), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := false, changedFlag := false, lastFn2Invoked := none, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.lastFn2Invoked = none :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### `SceneSetupNavEntryDecorator` (8 progs) -/

theorem sceneSetupNavEntryDecorator_init_equiv (mid : Nat) (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance sceneSetupCls []] }
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 30 SceneSetupNavEntryDecorator_init_prog
        (initDecJvmState [(0, .heapRef 0), (1, .ext (.slotMapRef mid))] hp jh) =
        some (.unit, endSt) ∧
      getDecField? endSt.jvmHeap 0 "movableContentMap" = some (.ext (.slotMapRef mid)) ∧
      getDecField? endSt.jvmHeap 0 "onPop" = some (.ext (.lambda1 sceneSetupOnPopTag mid)) ∧
      getDecField? endSt.jvmHeap 0 "decorate" = some (.ext (.lambda3 sceneSetupDecorateTag (some mid))) :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem sceneSetupNavEntryDecorator_init1_explicit_equiv (mid : Nat) (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance sceneSetupCls []] }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 30 SceneSetupNavEntryDecorator_init_1_prog
        (initDecJvmState [(0, .heapRef 0), (1, .ext (.slotMapRef mid)), (2, .i32 0), (3, .null)] hp jh) =
        some (.unit, endSt) ∧
      getDecField? endSt.jvmHeap 0 "movableContentMap" = some (.ext (.slotMapRef mid)) :=
  ⟨_, rfl, rfl⟩

theorem sceneSetupNavEntryDecorator_init1_default_equiv (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance sceneSetupCls []] }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 30 SceneSetupNavEntryDecorator_init_1_prog
        (initDecJvmState [(0, .heapRef 0), (1, .null), (2, .i32 1), (3, .null)] { hp with slotMaps := #[] } jh) =
        some (.unit, endSt) ∧
      getDecField? endSt.jvmHeap 0 "movableContentMap" = some (.ext (.slotMapRef 0)) ∧
      endSt.heap.slotMaps = #[[]] :=
  ⟨_, rfl, rfl, rfl⟩

theorem sceneSetupNavEntryDecorator_getMovableContentMap_equiv (mid : Nat) (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt :=
      { objects := #[.instance sceneSetupCls [("movableContentMap", .ext (.slotMapRef mid))]] }
    Jvm.runJvm decBaseHooks 10 SceneSetupNavEntryDecorator_getMovableContentMap_prog
      (initDecJvmState [(0, .heapRef 0)] hp jh) =
    some (.ext (.slotMapRef mid)) := rfl

theorem sceneSetupNavEntryDecorator_init2_equiv (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt := { objects := #[.instance sceneSetupCls []] }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 30 SceneSetupNavEntryDecorator_init_2_prog
        (initDecJvmState [(0, .heapRef 0)] { hp with slotMaps := #[] } jh) =
        some (.unit, endSt) ∧
      getDecField? endSt.jvmHeap 0 "movableContentMap" = some (.ext (.slotMapRef 0)) ∧
      endSt.heap.slotMaps = #[[]] :=
  ⟨_, rfl, rfl, rfl⟩

theorem sceneSetupNavEntryDecorator_clinit_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 5 SceneSetupNavEntryDecorator_clinit_prog
      (initDecJvmState [] hp {}) = some .unit := rfl

/-- Verifies `SceneSetupNavEntryDecorator.onPop` (`_init_$lambda$0`) removes `contentKey`
from `movableContentMap` identically to `sceneSetupOnPop`. -/
theorem sceneSetupNavEntryDecorator_onPop_equiv (slots : List (Nat × Nat)) (ck : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 20 SceneSetupNavEntryDecorator__init__lambda_0_prog
        (initDecJvmState [(0, .ext (.slotMapRef 0)), (1, .ext (.keyVal ck))]
          { hp with slotMaps := #[slots] } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.slotMaps[0]? = some (sceneSetupOnPop slots ck) := by
  have h5 :
      Jvm.runJvmRes decBaseHooks 20 SceneSetupNavEntryDecorator__init__lambda_0_prog
        (initDecJvmState [(0, .ext (.slotMapRef 0)), (1, .ext (.keyVal ck))]
          { hp with slotMaps := #[slots] } {}) =
      Jvm.runJvmRes decBaseHooks 14 SceneSetupNavEntryDecorator__init__lambda_0_prog
        { pc := 6
          stack := [match assocLookup slots ck with | some s0 => .ext (.movableSlot s0) | none => .null]
          locals := (initDecJvmState [(0, .ext (.slotMapRef 0)), (1, .ext (.keyVal ck))]
            { hp with slotMaps := #[slots] } {}).locals
          jvmHeap := {}
          heap := { hp with slotMaps := #[sceneSetupOnPop slots ck] } } := rfl
  rw [h5]
  cases assocLookup slots ck with
  | none => exact ⟨_, rfl, rfl⟩
  | some s0 => exact ⟨_, rfl, rfl⟩

theorem sceneSetupNavEntryDecorator_lambda1_1_exec_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50 SceneSetupNavEntryDecorator__init__lambda_1_1_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := true, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.skippedToGroupEnd = false :=
  ⟨_, rfl, rfl, rfl⟩

theorem sceneSetupNavEntryDecorator_lambda1_1_skip_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 50 SceneSetupNavEntryDecorator__init__lambda_1_1_prog
        (initDecJvmState [(0, .ext (.navEntry eid (.key ck) [])), (1, .ext (.composer compId)), (2, .i32 0)]
          { hp with shouldExecute := false, contentRendered := none, skippedToGroupEnd := false } {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

private def sceneSetupLocs71 (base : Nat → DecVal) (ck compId : Nat) (excl : List Nat) : Nat → DecVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    (setLocal base 4 (.i32 0)) 4 (.i32 2))
    5 (.ext (.keyVal ck)))
    7 (.ext (.compositionLocal sceneSetupLocalDefaultTag)))
    8 (.ext (.composer compId))) 9 (.i32 6)) 10 (.i32 0))
    11 (.ext (.keySet excl))) 6 (.ext (.keySet excl))

private def sceneSetupLocs115 (base : Nat → DecVal) (ck compId : Nat) (excl : List Nat)
    (v18 : DecVal) : Nat → DecVal :=
  setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    (sceneSetupLocs71 base ck compId excl)
    9 (.ext (.composer compId))) 10 (.i32 0)) 11 (.i32 0))
    12 (.ext .composerEmpty)) 13 (.i32 0)) 14 (.i32 0))
    15 (.ext (.slotMapRef 0))) 16 (.ext (.keyVal ck))) 17 (.i32 0))
    18 v18

private theorem sceneSetup_lambda1_prefix (slots : List (Nat × Nat)) (excl : List Nat)
    (eid ck compId : Nat) (hp : DecHeap) (hse : hp.shouldExecute = true) (hch : hp.changedFlag = false)
    (hm : hp.slotMaps = #[slots]) (he : hp.entriesToExclude = excl) :
    let st0 := initDecJvmState
      [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
       (2, .ext (.composer compId)), (3, .i32 0)]
      hp sceneSetupInitializedHeap
    Jvm.runJvmRes sceneSetupHooks 200 SceneSetupNavEntryDecorator__init__lambda_1_prog st0 =
    Jvm.runJvmRes sceneSetupHooks 137 SceneSetupNavEntryDecorator__init__lambda_1_prog
      { pc := 71
        stack := [.bool (excl.contains ck)]
        locals := sceneSetupLocs71 st0.locals ck compId excl
        jvmHeap := sceneSetupInitializedHeap
        heap := hp } := by
  cases hp; simp only at hse hch hm he; subst hse; subst hch; subst hm; subst he
  rfl

/-- Verifies `SceneSetupNavEntryDecorator.decorate` skips rendering and leaves `movableContentMap`
unchanged whenever `contentKey ∈ entriesToExclude` (matching `sceneSetupDecorate`). -/
theorem sceneSetupNavEntryDecorator_decorate_excluded_equiv
    (slots : List (Nat × Nat)) (excl : List Nat) (eid ck compId : Nat) (hp : DecHeap)
    (hexcl : excl.contains ck = true) :
    let hp0 := { hp with
      slotMaps := #[slots]
      entriesToExclude := excl
      shouldExecute := true
      changedFlag := false
      contentRendered := none
      usedMovableSlot := none }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 200 SceneSetupNavEntryDecorator__init__lambda_1_prog
        (initDecJvmState
          [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          hp0 sceneSetupInitializedHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.contentRendered = none ∧
      endSt.heap.usedMovableSlot = none ∧
      endSt.heap.slotMaps[0]? = some slots := by
  intro hp0
  have hpre := sceneSetup_lambda1_prefix slots excl eid ck compId hp0 rfl rfl rfl rfl
  rw [hpre, hexcl]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Verifies `SceneSetupNavEntryDecorator.decorate` reuses a remembered movable slot when included. -/
theorem sceneSetupNavEntryDecorator_decorate_remembered_equiv
    (slots : List (Nat × Nat)) (excl : List Nat) (eid ck compId slotId : Nat) (hp : DecHeap)
    (hnotExcl : excl.contains ck = false) :
    let hp0 := { hp with
      slotMaps := #[slots]
      entriesToExclude := excl
      rememberedVal := .ext (.movableSlot slotId)
      shouldExecute := true
      changedFlag := false }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 200 SceneSetupNavEntryDecorator__init__lambda_1_prog
        (initDecJvmState
          [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          hp0 sceneSetupInitializedHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.usedMovableSlot = some slotId ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.movableGroupKey = some ck ∧
      endSt.heap.slotMaps[0]? = some slots := by
  intro hp0
  have hpre := sceneSetup_lambda1_prefix slots excl eid ck compId hp0 rfl rfl rfl rfl
  rw [hpre, hnotExcl]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Verifies `SceneSetupNavEntryDecorator.decorate` hits an existing `movableContentMap` entry
on `remember` cache miss, updates the remembered slot, and renders `entry.Content()`. -/
theorem sceneSetupNavEntryDecorator_decorate_mapHit_equiv
    (slots : List (Nat × Nat)) (excl : List Nat) (eid ck compId slotId : Nat) (hp : DecHeap)
    (hnotExcl : excl.contains ck = false)
    (hmapHit : assocLookup slots ck = some slotId) :
    let hp0 := { hp with
      slotMaps := #[slots]
      entriesToExclude := excl
      rememberedVal := .ext .composerEmpty
      shouldExecute := true
      changedFlag := false }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 200 SceneSetupNavEntryDecorator__init__lambda_1_prog
        (initDecJvmState
          [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          hp0 sceneSetupInitializedHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.usedMovableSlot = some slotId ∧
      endSt.heap.updatedRememberedVal = some (.ext (.movableSlot slotId)) ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.slotMaps[0]? = some slots := by
  intro hp0
  have hpre := sceneSetup_lambda1_prefix slots excl eid ck compId hp0 rfl rfl rfl rfl
  rw [hpre, hnotExcl]
  let st0 := initDecJvmState
    [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
     (2, .ext (.composer compId)), (3, .i32 0)]
    hp0 sceneSetupInitializedHeap
  have hmid :
      Jvm.runJvmRes sceneSetupHooks 137 SceneSetupNavEntryDecorator__init__lambda_1_prog
        { pc := 71, stack := [.bool false], locals := sceneSetupLocs71 st0.locals ck compId excl,
          jvmHeap := sceneSetupInitializedHeap, heap := hp0 } =
      Jvm.runJvmRes sceneSetupHooks 91 SceneSetupNavEntryDecorator__init__lambda_1_prog
        { pc := 117
          stack := [match assocLookup slots ck with | some s => .ext (.movableSlot s) | none => .null]
          locals := sceneSetupLocs115 st0.locals ck compId excl
            (match assocLookup slots ck with | some s => .ext (.movableSlot s) | none => .null)
          jvmHeap := sceneSetupInitializedHeap
          heap := { hp0 with movableGroupKey := some ck } } := rfl
  rw [hmid, hmapHit]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Verifies `SceneSetupNavEntryDecorator.decorate` allocates a fresh movable slot via
`movableContentOf`, stores it in `movableContentMap` (`assocPut`), remembers it, and renders `entry.Content()`
when `contentKey` is neither excluded nor cached. -/
theorem sceneSetupNavEntryDecorator_decorate_mapMiss_equiv
    (slots : List (Nat × Nat)) (excl : List Nat) (eid ck compId nextSid : Nat) (hp : DecHeap)
    (hnotExcl : excl.contains ck = false)
    (hmapMiss : assocLookup slots ck = none) :
    let hp0 := { hp with
      slotMaps := #[slots]
      nextSlotId := nextSid
      entriesToExclude := excl
      rememberedVal := .ext .composerEmpty
      shouldExecute := true
      changedFlag := false }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 200 SceneSetupNavEntryDecorator__init__lambda_1_prog
        (initDecJvmState
          [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          hp0 sceneSetupInitializedHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.usedMovableSlot = some nextSid ∧
      endSt.heap.updatedRememberedVal = some (.ext (.movableSlot nextSid)) ∧
      endSt.heap.contentRendered = some eid ∧
      endSt.heap.slotMaps[0]? = some (assocPut slots ck nextSid) := by
  intro hp0
  have hpre := sceneSetup_lambda1_prefix slots excl eid ck compId hp0 rfl rfl rfl rfl
  rw [hpre, hnotExcl]
  let st0 := initDecJvmState
    [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
     (2, .ext (.composer compId)), (3, .i32 0)]
    hp0 sceneSetupInitializedHeap
  have hmid :
      Jvm.runJvmRes sceneSetupHooks 137 SceneSetupNavEntryDecorator__init__lambda_1_prog
        { pc := 71, stack := [.bool false], locals := sceneSetupLocs71 st0.locals ck compId excl,
          jvmHeap := sceneSetupInitializedHeap, heap := hp0 } =
      Jvm.runJvmRes sceneSetupHooks 91 SceneSetupNavEntryDecorator__init__lambda_1_prog
        { pc := 117
          stack := [match assocLookup slots ck with | some s => .ext (.movableSlot s) | none => .null]
          locals := sceneSetupLocs115 st0.locals ck compId excl
            (match assocLookup slots ck with | some s => .ext (.movableSlot s) | none => .null)
          jvmHeap := sceneSetupInitializedHeap
          heap := { hp0 with movableGroupKey := some ck } } := rfl
  rw [hmid, hmapMiss]
  have hput :
      Jvm.runJvmRes sceneSetupHooks 91 SceneSetupNavEntryDecorator__init__lambda_1_prog
        { pc := 117
          stack := [.null]
          locals := sceneSetupLocs115 st0.locals ck compId excl .null
          jvmHeap := sceneSetupInitializedHeap
          heap := { hp0 with movableGroupKey := some ck } } =
      Jvm.runJvmRes sceneSetupHooks 80 SceneSetupNavEntryDecorator__init__lambda_1_prog
        { pc := 128
          stack := [match assocLookup slots ck with | some s => .ext (.movableSlot s) | none => .null]
          locals := setLocal (setLocal (sceneSetupLocs115 st0.locals ck compId excl .null) 19 (.i32 0))
            19 (.ext (.movableSlot nextSid))
          jvmHeap := sceneSetupInitializedHeap
          heap := { hp0 with
            movableGroupKey := some ck
            nextSlotId := nextSid + 1
            slotMaps := #[assocPut slots ck nextSid] } } := rfl
  rw [hput, hmapMiss]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem sceneSetupNavEntryDecorator_decorate_skip_equiv (eid ck compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 50 SceneSetupNavEntryDecorator__init__lambda_1_prog
        (initDecJvmState
          [(0, .ext (.slotMapRef 0)), (1, .ext (.navEntry eid (.key ck) [])),
           (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with shouldExecute := false, changedFlag := false, contentRendered := none, skippedToGroupEnd := false }
          sceneSetupInitializedHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.contentRendered = none :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### `SceneSetupNavEntryDecoratorKt` (4 progs) -/

theorem sceneSetupNavEntryDecoratorKt_remember_miss_equiv (compId : Nat) (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 80 SceneSetupNavEntryDecoratorKt_rememberSceneSetupNavEntryDecorator_prog
        (initDecJvmState [(0, .ext (.composer compId)), (1, .i32 0)]
          { hp with rememberedVal := .ext .composerEmpty, slotMaps := #[] } {}) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.updatedRememberedVal = some (.heapRef 0) ∧
      getDecField? endSt.jvmHeap 0 "movableContentMap" = some (.ext (.slotMapRef 0)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem sceneSetupNavEntryDecoratorKt_remember_hit_equiv (compId mid : Nat) (hp : DecHeap) :
    let jh : Jvm.JvmHeap DecExt :=
      { objects := #[.instance sceneSetupCls [("movableContentMap", .ext (.slotMapRef mid))]] }
    ∃ endSt,
      Jvm.runJvmRes sceneSetupHooks 80 SceneSetupNavEntryDecoratorKt_rememberSceneSetupNavEntryDecorator_prog
        (initDecJvmState [(0, .ext (.composer compId)), (1, .i32 0)]
          { hp with rememberedVal := .heapRef 0, updatedRememberedVal := none } jh) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.updatedRememberedVal = none :=
  ⟨_, rfl, rfl⟩

theorem sceneSetupNavEntryDecoratorKt_getLocalEntriesToExclude_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 10 SceneSetupNavEntryDecoratorKt_getLocalEntriesToExcludeFromCurrentScene_prog
      (initDecJvmState [] hp sceneSetupInitializedHeap) =
    some (.ext (.compositionLocal sceneSetupLocalDefaultTag)) := rfl

theorem sceneSetupNavEntryDecoratorKt_localDefaultLambda_equiv (hp : DecHeap) :
    Jvm.runJvm decBaseHooks 10 SceneSetupNavEntryDecoratorKt_LocalEntriesToExcludeFromCurrentScene_lambda_0_prog
      (initDecJvmState [] hp {}) =
    some (.ext (.keySet [])) := rfl

theorem sceneSetupNavEntryDecoratorKt_clinit_equiv (hp : DecHeap) :
    ∃ endSt,
      Jvm.runJvmRes decBaseHooks 15 SceneSetupNavEntryDecoratorKt_clinit_prog
        (initDecJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? sceneSetupKtCls "LocalEntriesToExcludeFromCurrentScene" =
        some (.ext (.compositionLocal sceneSetupLocalDefaultTag)) :=
  ⟨_, rfl, rfl⟩

end Navigation.KotlinJvmVerification
