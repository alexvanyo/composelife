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

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Local JVM Semantics & Hooks for `BrowserHistory_desktopKt` -/

/-- Exact AndroidX Compose `RecomposeScopeImplKt.updateChangedFlags(int)` bitmask formula:
maps each 2-bit `(high, low)` parameter slot as `00 -> 00`, `01 -> 01`, `10 -> 01`, `11 -> 11`
while preserving all other bits (including the force-recompose bit 0). -/
def bhdUpdateChangedFlags (flags : UInt32) : UInt32 :=
  let lowMask : UInt32 := 0x12492492
  let highMask : UInt32 := 0x24924924
  let lowBits := flags &&& lowMask
  let highBits := flags &&& highMask
  (flags &&& (~~~(lowMask ||| highMask))) ||| lowBits ||| (highBits >>> 1) ||| ((lowBits <<< 1) &&& highBits)

private theorem bhd_uint32_and_one_cases (u : UInt32) : u &&& 1 = 0 ∨ u &&& 1 = 1 := by
  have hlt : (u &&& 1).toNat < 2 := by
    rw [UInt32.toNat_and]
    change u.toNat &&& 1 < 2
    rw [Nat.and_one_is_mod]
    omega
  have hcases : (u &&& 1).toNat = 0 ∨ (u &&& 1).toNat = 1 := by omega
  rcases hcases with h0 | h1
  · left
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
  · right
    exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)

private theorem bhdUpdateChangedFlags_or_one_and_one (changed : UInt32) :
    bhdUpdateChangedFlags (changed ||| 1) &&& 1 = 1 := by
  unfold bhdUpdateChangedFlags
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero =>
    simp [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
      UInt32.toBitVec_shiftLeft, UInt32.toBitVec_shiftRight]
  | succ k =>
    simp [UInt32.toBitVec_and]

private abbrev bhdDefaultGetFragTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/BrowserHistory_desktopKt.BindToBrowserNavigation$lambda$0$0:(Lcom/alexvanyo/composelife/navigation/BackstackEntry;)Ljava/lang/String;"

private abbrev bhdDefaultParseFragTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/BrowserHistory_desktopKt.BindToBrowserNavigation$lambda$1$0:(Ljava/lang/String;)Ljava/util/List;"

private abbrev bhdRecomposeLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/BrowserHistory_desktopKt.BindToBrowserNavigation$lambda$2:(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

/-- Domain extension values for `BrowserHistory_desktopKt` (`BindToBrowserNavigation` and lambdas). -/
inductive BhdExt where
  | unitObj
  | controller (id : Nat)
  | serializer (id : Nat)
  | backstackEntry (id : Nat)
  | fn1 (tag : String)
  | recomposeLambda
      (tag : String)
      (ctrl : Jvm.JvmVal BhdExt)
      (ser : Jvm.JvmVal BhdExt)
      (getFrag : Jvm.JvmVal BhdExt)
      (parseFrag : Jvm.JvmVal BhdExt)
      (changed : UInt32)
      (defaultMask : UInt32)
  | composer (id : Nat)
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope (groupKey : UInt32)
  deriving Inhabited

abbrev BhdVal := Jvm.JvmVal BhdExt

/-- Composer slot table and side-effect audit state for `BrowserHistory_desktopKt`. -/
structure BhdHeap where
  /-- Return value of `Composer.shouldExecute(ZI)Z`. -/
  shouldExecute : Bool := true
  /-- Whether `Composer.endRestartGroup()` returns a non-null `ScopeUpdateScope`. -/
  returnRestartScope : Bool := true
  /-- Return value of `ComposerKt.isTraceInProgress()`. -/
  traceInProgress : Bool := false
  /-- Sequential slot-table queue returned by `Composer.rememberedValue()`; empty yields `Composer.Empty`. -/
  rememberedSlots : List BhdVal := []
  /-- Values written via `Composer.updateRememberedValue(Object)` in call order. -/
  updatedRemembered : List BhdVal := []
  /-- Restart group keys opened via `Composer.startRestartGroup(int)`. -/
  startedRestartGroups : List UInt32 := []
  /-- Whether `Composer.skipToGroupEnd()` was called. -/
  skippedToGroupEnd : Bool := false
  /-- Last `(nonZero, dirty)` arguments passed to `Composer.shouldExecute(ZI)Z`. -/
  lastShouldExecuteArgs : Option (UInt32 × UInt32) := none
  /-- Recomposition lambda registered via `ScopeUpdateScope.updateScope(Function2)`. -/
  registeredScopeLambda : Option BhdVal := none
  /-- Count of UI nodes emitted by the composable (remains `0` — desktop no-op). -/
  emittedNodes : Nat := 0
  /-- Count of navigation state mutations performed (remains `0` — desktop no-op). -/
  navMutations : Nat := 0
  /-- Recorded `(changed, defaultMask)` arguments passed by `lambda$2` into `BindToBrowserNavigation`. -/
  recomposeCalls : List (UInt32 × UInt32) := []
  deriving Inhabited

abbrev BhdState := Jvm.JvmState BhdExt BhdHeap

def bhdInitState (slots : List (Nat × BhdVal))
    (hp : BhdHeap := {}) (jh : Jvm.JvmHeap BhdExt := {}) : BhdState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private theorem bhdInitState_heap (slots : List (Nat × BhdVal)) (hp : BhdHeap) (jh : Jvm.JvmHeap BhdExt) :
    (bhdInitState slots hp jh).heap = hp := rfl

private theorem bhdInitState_jvmHeap (slots : List (Nat × BhdVal)) (hp : BhdHeap) (jh : Jvm.JvmHeap BhdExt) :
    (bhdInitState slots hp jh).jvmHeap = jh := rfl

private def bhdBeqExt : BhdExt → BhdExt → Bool
  | .unitObj, .unitObj => true
  | .composerEmpty, .composerEmpty => true
  | .controller a, .controller b => a == b
  | .serializer a, .serializer b => a == b
  | .backstackEntry a, .backstackEntry b => a == b
  | .fn1 a, .fn1 b => a == b
  | _, _ => false

private def bhdBeqRefExt : BhdExt → BhdExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def bhdCheckInstanceOf (cls : String) (v : BhdVal) : Bool :=
  match cls, v with
  | "kotlin/Unit", .ext .unitObj => true
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", .ext (.controller _) => true
  | "kotlinx/serialization/KSerializer", .ext (.serializer _) => true
  | "com/alexvanyo/composelife/navigation/BackstackEntry", .ext (.backstackEntry _) => true
  | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => true
  | "kotlin/jvm/functions/Function2", .ext (.recomposeLambda _ _ _ _ _ _ _) => true
  | "androidx/compose/runtime/Composer", .ext (.composer _) => true
  | "androidx/compose/runtime/Composer$Companion", .ext .composerCompanion => true
  | "androidx/compose/runtime/ScopeUpdateScope", .ext (.scopeUpdateScope _) => true
  | "java/lang/Object", .ext _ => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def bhdCheckCast (cls : String) (v : BhdVal) : Option BhdVal :=
  match cls, v with
  | "kotlin/Unit", .ext .unitObj => some v
  | "com/alexvanyo/composelife/navigation/MutableBackstackNavigationController", .ext (.controller _) => some v
  | "kotlinx/serialization/KSerializer", .ext (.serializer _) => some v
  | "com/alexvanyo/composelife/navigation/BackstackEntry", .ext (.backstackEntry _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.fn1 _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.recomposeLambda _ _ _ _ _ _ _) => some v
  | "androidx/compose/runtime/Composer", .ext (.composer _) => some v
  | "androidx/compose/runtime/ScopeUpdateScope", .ext (.scopeUpdateScope _) => some v
  | "java/lang/Object", .ext _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def bhdMkHooks
    (runInvokeStatic : BhdState → String → String → String →
      Option (Option BhdState ⊕ Option BhdVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks BhdExt BhdHeap where
  beqExt := bhdBeqExt
  beqRefExt := bhdBeqRefExt
  extDisjointFromHeap := fun e => match e with | .composerEmpty => true | _ => false
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  checkInstanceOf := bhdCheckInstanceOf
  checkCast := bhdCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepInvokeDynamic st bsmKind bsmArg _desc :=
    match bsmKind, st.stack with
    | "LambdaMetafactory",
        .i32 defMask :: .i32 changed :: parseFrag :: getFrag :: ser :: ctrl :: rest =>
      let lam := .ext (.recomposeLambda bsmArg ctrl ser getFrag parseFrag changed defMask)
      .inl (some { st with pc := st.pc + 1, stack := lam :: rest })
    | "LambdaMetafactory", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 bsmArg) :: rest })
    | _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer", "startRestartGroup",
        "(I)Landroidx/compose/runtime/Composer;", .i32 groupKey :: .ext (.composer cid) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.composer cid) :: rest
        heap := { st.heap with startedRestartGroups := st.heap.startedRestartGroups ++ [groupKey] } })
    | "androidx/compose/runtime/Composer", "shouldExecute", "(ZI)Z",
        .i32 dirty :: .i32 nonZero :: .ext (.composer _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.shouldExecute then 1 else 0) :: rest
        heap := { st.heap with lastShouldExecuteArgs := some (nonZero, dirty) } })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext (.composer _) :: rest =>
      match st.heap.rememberedSlots with
      | v :: remaining =>
        .inl (some { st with
          pc := st.pc + 1
          stack := v :: rest
          heap := { st.heap with rememberedSlots := remaining } })
      | [] =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext .composerEmpty :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext (.composer _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with updatedRemembered := st.heap.updatedRemembered ++ [v] } })
    | "androidx/compose/runtime/Composer", "skipToGroupEnd", "()V",
        .ext (.composer _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with skippedToGroupEnd := true } })
    | "androidx/compose/runtime/Composer", "endRestartGroup",
        "()Landroidx/compose/runtime/ScopeUpdateScope;", .ext (.composer _) :: rest =>
      let scopeVal : BhdVal :=
        if st.heap.returnRestartScope then
          .ext (.scopeUpdateScope (st.heap.startedRestartGroups.getLast?.getD 0))
        else .null
      .inl (some { st with pc := st.pc + 1, stack := scopeVal :: rest })
    | "androidx/compose/runtime/ScopeUpdateScope", "updateScope",
        "(Lkotlin/jvm/functions/Function2;)V", lam :: .ext (.scopeUpdateScope _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with registeredScopeLambda := some lam } })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter",
          "(Ljava/lang/Object;Ljava/lang/String;)V", .str _ :: obj :: rest =>
        match obj with
        | .null => .inr none
        | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/ComposerKt", "sourceInformation",
          "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V", .str _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
          "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
          .str _ :: .i32 _ :: .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
          "(Landroidx/compose/runtime/Composer;)V", .ext (.composer _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .i32 (if st.heap.traceInProgress then 1 else 0) :: rest })
      | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
          .str _ :: .i32 _ :: .i32 _ :: .i32 _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/runtime/RecomposeScopeImplKt", "updateChangedFlags", "(I)I",
          .i32 flags :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (bhdUpdateChangedFlags flags) :: rest })
      | _, _, _, _ => .inr none

/-- Base hooks for `BindToBrowserNavigation` and its default argument lambdas. -/
def bhdBaseHooks : Jvm.JvmHooks BhdExt BhdHeap := bhdMkHooks

/-- Compositional hooks executing lifted `BrowserHistory_desktopKt.BindToBrowserNavigation`
    when invoked recursively from `BindToBrowserNavigation$lambda$2`. -/
def bhdHooks : Jvm.JvmHooks BhdExt BhdHeap :=
  bhdMkHooks
    (runInvokeStatic := fun st cls method _desc =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/navigation/BrowserHistory_desktopKt",
          "BindToBrowserNavigation",
          .i32 defMask :: .i32 changed :: comp :: parseFrag :: getFrag :: ser :: ctrl :: rest =>
        let hpCall := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [(changed, defMask)] }
        let subSt := bhdInitState
          [(0, ctrl), (1, ser), (2, getFrag), (3, parseFrag),
           (4, comp), (5, .i32 changed), (6, .i32 defMask)]
          hpCall st.jvmHeap
        some (match Jvm.runJvmRes bhdBaseHooks 180 BrowserHistory_desktopKt_BindToBrowserNavigation_prog subSt with
          | some (.unit, endSt) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := endSt.jvmHeap
              heap := endSt.heap })
          | _ => .inr none)
      | _, _, _ => none)

/-! ### 1. Default Argument Lambdas (`lambda$0$0`, `lambda$1$0`) -/

/-- Default `getBackstackFragment` lambda checks non-null parameter `it` and returns `null`
    with zero heap or navigation state mutation. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_lambda_0_0_equiv
    (entryId : Nat) (hp : BhdHeap) (jh : Jvm.JvmHeap BhdExt) :
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 10 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_0_0_prog
        (bhdInitState [(0, .ext (.backstackEntry entryId))] hp jh) =
        some (.null, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl⟩

/-- Default `parseFragment` lambda checks non-null parameter `it` and returns `null`
    with zero heap or navigation state mutation. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_lambda_1_0_equiv
    (fragment : String) (hp : BhdHeap) (jh : Jvm.JvmHeap BhdExt) :
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 10 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_1_0_prog
        (bhdInitState [(0, .str fragment)] hp jh) =
        some (.null, endSt) ∧
      endSt.heap = hp ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### 2. `BindToBrowserNavigation` Composable (Desktop No-op) -/

/-- Shared prefix of `BindToBrowserNavigation` through `shouldExecute` (PC 0 -> PC 25),
    valid for any `changed : UInt32` given its low bit `b = changed &&& 1`. -/
private theorem bhd_bind_prefix_to_shouldExecute
    (ctrlId serId compId : Nat) (getFrag parseFrag : BhdVal) (changed defMask b : UInt32)
    (hb : changed &&& 1 = b) (hbCase : b = 0 ∨ b = 1)
    (hp : BhdHeap) (jh : Jvm.JvmHeap BhdExt) (remFuel : Nat) :
    let st0 := bhdInitState
      [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
       (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
       (5, .i32 changed), (6, .i32 defMask)] hp jh
    let hp' := { hp with
      startedRestartGroups := hp.startedRestartGroups ++ [3740401670]
      lastShouldExecuteArgs := some (b, b) }
    Jvm.runJvmRes bhdBaseHooks (remFuel + (if b = 0 then 23 else 24))
      BrowserHistory_desktopKt_BindToBrowserNavigation_prog st0 =
    Jvm.runJvmRes bhdBaseHooks remFuel
      BrowserHistory_desktopKt_BindToBrowserNavigation_prog
      { st0 with
        pc := 25
        locals := Jvm.setLocal st0.locals 4 (.ext (.composer compId))
        stack := [.i32 (if hp.shouldExecute then 1 else 0)]
        heap := hp' } := by
  rcases hbCase with rfl | rfl
  · simp only [↓reduceIte]
    have h0_17 : ∀ r,
        Jvm.runJvmRes bhdBaseHooks (r + 17)
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          (bhdInitState
            [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
             (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
             (5, .i32 changed), (6, .i32 defMask)] hp jh) =
        Jvm.runJvmRes bhdBaseHooks r
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          { (bhdInitState
              [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
               (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
               (5, .i32 changed), (6, .i32 defMask)] hp jh) with
            pc := 17
            locals := Jvm.setLocal
              (bhdInitState
                [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
                 (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
                 (5, .i32 changed), (6, .i32 defMask)] hp jh).locals
              4 (.ext (.composer compId))
            stack := [.i32 (changed &&& 1), .ext (.composer compId)]
            heap := { hp with startedRestartGroups := hp.startedRestartGroups ++ [3740401670] } } :=
      fun _ => rfl
    have hf1 : remFuel + 23 = (remFuel + 6) + 17 := by omega
    rw [hf1, h0_17, hb]
    have h17_24 : ∀ r,
        Jvm.runJvmRes bhdBaseHooks (r + 5)
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          { (bhdInitState
              [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
               (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
               (5, .i32 changed), (6, .i32 defMask)] hp jh) with
            pc := 17
            locals := Jvm.setLocal
              (bhdInitState
                [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
                 (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
                 (5, .i32 changed), (6, .i32 defMask)] hp jh).locals
              4 (.ext (.composer compId))
            stack := [.i32 0, .ext (.composer compId)]
            heap := { hp with startedRestartGroups := hp.startedRestartGroups ++ [3740401670] } } =
        Jvm.runJvmRes bhdBaseHooks r
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          { (bhdInitState
              [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
               (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
               (5, .i32 changed), (6, .i32 defMask)] hp jh) with
            pc := 24
            locals := Jvm.setLocal
              (bhdInitState
                [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
                 (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
                 (5, .i32 changed), (6, .i32 defMask)] hp jh).locals
              4 (.ext (.composer compId))
            stack := [.i32 (changed &&& 1), .i32 0, .ext (.composer compId)]
            heap := { hp with startedRestartGroups := hp.startedRestartGroups ++ [3740401670] } } :=
      fun _ => rfl
    have hf2 : remFuel + 6 = (remFuel + 1) + 5 := by omega
    rw [hf2, h17_24, hb]
    rfl
  · simp only [show ((1 : UInt32) = 0) = False from by decide, ↓reduceIte]
    have h0_17 : ∀ r,
        Jvm.runJvmRes bhdBaseHooks (r + 17)
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          (bhdInitState
            [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
             (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
             (5, .i32 changed), (6, .i32 defMask)] hp jh) =
        Jvm.runJvmRes bhdBaseHooks r
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          { (bhdInitState
              [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
               (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
               (5, .i32 changed), (6, .i32 defMask)] hp jh) with
            pc := 17
            locals := Jvm.setLocal
              (bhdInitState
                [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
                 (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
                 (5, .i32 changed), (6, .i32 defMask)] hp jh).locals
              4 (.ext (.composer compId))
            stack := [.i32 (changed &&& 1), .ext (.composer compId)]
            heap := { hp with startedRestartGroups := hp.startedRestartGroups ++ [3740401670] } } :=
      fun _ => rfl
    have hf1 : remFuel + 24 = (remFuel + 7) + 17 := by omega
    rw [hf1, h0_17, hb]
    have h17_24 : ∀ r,
        Jvm.runJvmRes bhdBaseHooks (r + 6)
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          { (bhdInitState
              [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
               (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
               (5, .i32 changed), (6, .i32 defMask)] hp jh) with
            pc := 17
            locals := Jvm.setLocal
              (bhdInitState
                [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
                 (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
                 (5, .i32 changed), (6, .i32 defMask)] hp jh).locals
              4 (.ext (.composer compId))
            stack := [.i32 1, .ext (.composer compId)]
            heap := { hp with startedRestartGroups := hp.startedRestartGroups ++ [3740401670] } } =
        Jvm.runJvmRes bhdBaseHooks r
          BrowserHistory_desktopKt_BindToBrowserNavigation_prog
          { (bhdInitState
              [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
               (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
               (5, .i32 changed), (6, .i32 defMask)] hp jh) with
            pc := 24
            locals := Jvm.setLocal
              (bhdInitState
                [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
                 (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
                 (5, .i32 changed), (6, .i32 defMask)] hp jh).locals
              4 (.ext (.composer compId))
            stack := [.i32 (changed &&& 1), .i32 1, .ext (.composer compId)]
            heap := { hp with startedRestartGroups := hp.startedRestartGroups ++ [3740401670] } } :=
      fun _ => rfl
    have hf2 : remFuel + 7 = (remFuel + 1) + 6 := by omega
    rw [hf2, h17_24, hb]
    rfl

/-- `BindToBrowserNavigation` with `shouldExecute = true` and `defaultMask = 0` (both lambdas
    explicitly supplied): executes cleanly as a desktop no-op (zero UI nodes, zero nav mutations,
    zero `remember` writes, unchanged JVM heap) and registers its `endRestartGroup` recomposition lambda. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_default0_equiv
    (ctrlId serId compId : Nat) (getTag parseTag : String) (changed : UInt32) (jh : Jvm.JvmHeap BhdExt) :
    let hp0 : BhdHeap := { shouldExecute := true, returnRestartScope := true, traceInProgress := false }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 60 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .ext (.fn1 getTag)), (3, .ext (.fn1 parseTag)),
           (4, .ext (.composer compId)), (5, .i32 changed), (6, .i32 0)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.startedRestartGroups = [3740401670] ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.updatedRemembered = [] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 getTag)) (.ext (.fn1 parseTag)) changed 0)) ∧
      endSt.jvmHeap = jh := by
  rcases bhd_uint32_and_one_cases changed with h0 | h1
  · have hpre := bhd_bind_prefix_to_shouldExecute ctrlId serId compId
      (.ext (.fn1 getTag)) (.ext (.fn1 parseTag)) changed 0 0 h0 (.inl rfl)
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false } jh 37
    simp only [↓reduceIte] at hpre
    dsimp only
    rw [show (60 : Nat) = 37 + 23 from rfl, hpre]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hpre := bhd_bind_prefix_to_shouldExecute ctrlId serId compId
      (.ext (.fn1 getTag)) (.ext (.fn1 parseTag)) changed 0 1 h1 (.inr rfl)
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false } jh 36
    simp only [show ((1 : UInt32) = 0) = False from by decide, ↓reduceIte] at hpre
    dsimp only
    rw [show (60 : Nat) = 36 + 24 from rfl, hpre]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` with `shouldExecute = true`, `defaultMask = 2`, cold `remember` slot:
    instantiates and caches default `getBackstackFragment` (`lambda$0$0`), preserves explicit `parseFragment`,
    emits zero UI nodes, mutates zero nav state, and registers the recomposition lambda with resolved defaults. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_default2_cold_equiv
    (ctrlId serId compId : Nat) (parseTag : String) (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap :=
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false, rememberedSlots := [] }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 110 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .null), (3, .ext (.fn1 parseTag)),
           (4, .ext (.composer compId)), (5, .i32 0), (6, .i32 2)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.updatedRemembered = [.ext (.fn1 bhdDefaultGetFragTag)] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 bhdDefaultGetFragTag)) (.ext (.fn1 parseTag)) 0 2)) ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` with `shouldExecute = true`, `defaultMask = 2`, warm `remember` slot:
    reuses the cached `getBackstackFragment` lambda without calling `updateRememberedValue`. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_default2_warm_equiv
    (ctrlId serId compId : Nat) (cachedGetTag parseTag : String) (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap :=
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false,
        rememberedSlots := [.ext (.fn1 cachedGetTag)] }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 110 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .null), (3, .ext (.fn1 parseTag)),
           (4, .ext (.composer compId)), (5, .i32 0), (6, .i32 2)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.updatedRemembered = [] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 cachedGetTag)) (.ext (.fn1 parseTag)) 0 2)) ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` with `shouldExecute = true`, `defaultMask = 4`, cold `remember` slot:
    preserves explicit `getBackstackFragment`, instantiates and caches default `parseFragment` (`lambda$1$0`),
    emits zero UI nodes, mutates zero nav state, and registers the recomposition lambda. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_default4_cold_equiv
    (ctrlId serId compId : Nat) (getTag : String) (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap :=
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false, rememberedSlots := [] }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 110 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .ext (.fn1 getTag)), (3, .null),
           (4, .ext (.composer compId)), (5, .i32 0), (6, .i32 4)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.updatedRemembered = [.ext (.fn1 bhdDefaultParseFragTag)] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 getTag)) (.ext (.fn1 bhdDefaultParseFragTag)) 0 4)) ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` with `shouldExecute = true`, `defaultMask = 4`, warm `remember` slot:
    reuses the cached `parseFragment` lambda without calling `updateRememberedValue`. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_default4_warm_equiv
    (ctrlId serId compId : Nat) (getTag cachedParseTag : String) (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap :=
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false,
        rememberedSlots := [.ext (.fn1 cachedParseTag)] }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 110 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .ext (.fn1 getTag)), (3, .null),
           (4, .ext (.composer compId)), (5, .i32 0), (6, .i32 4)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.updatedRemembered = [] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 getTag)) (.ext (.fn1 cachedParseTag)) 0 4)) ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` with `shouldExecute = true`, `defaultMask = 6` (`2 | 4`), cold `remember` slots:
    instantiates and caches both default lambdas (`lambda$0$0` and `lambda$1$0`) in order,
    emits zero UI nodes, mutates zero nav state, and registers the recomposition lambda. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_default6_cold_equiv
    (ctrlId serId compId : Nat) (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap :=
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false, rememberedSlots := [] }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 150 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .null), (3, .null),
           (4, .ext (.composer compId)), (5, .i32 0), (6, .i32 6)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.updatedRemembered = [.ext (.fn1 bhdDefaultGetFragTag), .ext (.fn1 bhdDefaultParseFragTag)] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 bhdDefaultGetFragTag)) (.ext (.fn1 bhdDefaultParseFragTag)) 0 6)) ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` with `shouldExecute = true`, `defaultMask = 6` (`2 | 4`), warm `remember` slots:
    reuses both cached default lambdas without calling `updateRememberedValue`. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_default6_warm_equiv
    (ctrlId serId compId : Nat) (cachedGetTag cachedParseTag : String) (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap :=
      { shouldExecute := true, returnRestartScope := true, traceInProgress := false,
        rememberedSlots := [.ext (.fn1 cachedGetTag), .ext (.fn1 cachedParseTag)] }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 150 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .null), (3, .null),
           (4, .ext (.composer compId)), (5, .i32 0), (6, .i32 6)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.updatedRemembered = [] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 cachedGetTag)) (.ext (.fn1 cachedParseTag)) 0 6)) ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` with `shouldExecute = false`: for ANY `changed` and ANY `defaultMask`,
    skips both default-arg `remember` blocks via `Composer.skipToGroupEnd()`, emits zero UI nodes,
    mutates zero navigation state, and still registers its `endRestartGroup` recomposition lambda. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_skip_equiv
    (ctrlId serId compId : Nat) (getFrag parseFrag : BhdVal)
    (changed defMask : UInt32) (jh : Jvm.JvmHeap BhdExt) :
    let hp0 : BhdHeap := { shouldExecute := false, returnRestartScope := true, traceInProgress := false }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 50 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, getFrag), (3, parseFrag), (4, .ext (.composer compId)),
           (5, .i32 changed), (6, .i32 defMask)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.startedRestartGroups = [3740401670] ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.updatedRemembered = [] ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          getFrag parseFrag changed defMask)) ∧
      endSt.jvmHeap = jh := by
  rcases bhd_uint32_and_one_cases changed with h0 | h1
  · have hpre := bhd_bind_prefix_to_shouldExecute ctrlId serId compId
      getFrag parseFrag changed defMask 0 h0 (.inl rfl)
      { shouldExecute := false, returnRestartScope := true, traceInProgress := false } jh 27
    simp only [↓reduceIte] at hpre
    dsimp only
    rw [show (50 : Nat) = 27 + 23 from rfl, hpre]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hpre := bhd_bind_prefix_to_shouldExecute ctrlId serId compId
      getFrag parseFrag changed defMask 1 h1 (.inr rfl)
      { shouldExecute := false, returnRestartScope := true, traceInProgress := false } jh 26
    simp only [show ((1 : UInt32) = 0) = False from by decide, ↓reduceIte] at hpre
    dsimp only
    rw [show (50 : Nat) = 26 + 24 from rfl, hpre]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation` when `endRestartGroup()` returns `null` (and tracing enabled):
    executes trace start/end, pops null restart scope without calling `updateScope`, emits zero UI nodes,
    and mutates zero navigation state. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_nullScope_trace_equiv
    (ctrlId serId compId : Nat) (getTag parseTag : String) (jh : Jvm.JvmHeap BhdExt) :
    let hp0 : BhdHeap := { shouldExecute := true, returnRestartScope := false, traceInProgress := true }
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 70 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .ext (.fn1 getTag)), (3, .ext (.fn1 parseTag)),
           (4, .ext (.composer compId)), (5, .i32 0), (6, .i32 0)] hp0 jh) =
        some (.unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.registeredScopeLambda = none ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.jvmHeap = jh :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. Recomposition Lambda (`BindToBrowserNavigation$lambda$2`) -/

private theorem bhd_bind_odd_default0
    (ctrlId serId compId : Nat) (getTag parseTag : String) (u : UInt32) (hu : u &&& 1 = 1)
    (hp : BhdHeap) (hse : hp.shouldExecute = true) (hrr : hp.returnRestartScope = true)
    (htr : hp.traceInProgress = false) (jh : Jvm.JvmHeap BhdExt) :
    let st0 := bhdInitState
      [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
       (2, .ext (.fn1 getTag)), (3, .ext (.fn1 parseTag)),
       (4, .ext (.composer compId)), (5, .i32 u), (6, .i32 0)] hp jh
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 180 BrowserHistory_desktopKt_BindToBrowserNavigation_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap =
        { hp with
          startedRestartGroups := hp.startedRestartGroups ++ [3740401670]
          lastShouldExecuteArgs := some (1, 1)
          registeredScopeLambda :=
            some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
              (.ext (.fn1 getTag)) (.ext (.fn1 parseTag)) u 0)) } ∧
      endSt.jvmHeap = jh := by
  dsimp only
  have hpre := bhd_bind_prefix_to_shouldExecute ctrlId serId compId
    (.ext (.fn1 getTag)) (.ext (.fn1 parseTag)) u 0 1 hu (.inr rfl) hp jh 156
  simp only [show ((1 : UInt32) = 0) = False from by decide, ↓reduceIte] at hpre
  rw [show (180 : Nat) = 156 + 24 from rfl, hpre]
  cases hp
  cases hse
  cases hrr
  cases htr
  exact ⟨_, rfl, rfl, rfl⟩

private theorem bhd_bind_odd_skip
    (ctrlId serId compId : Nat) (getFrag parseFrag : BhdVal) (u defMask : UInt32) (hu : u &&& 1 = 1)
    (hp : BhdHeap) (hse : hp.shouldExecute = false) (hrr : hp.returnRestartScope = true)
    (jh : Jvm.JvmHeap BhdExt) :
    let st0 := bhdInitState
      [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
       (2, getFrag), (3, parseFrag),
       (4, .ext (.composer compId)), (5, .i32 u), (6, .i32 defMask)] hp jh
    ∃ endSt,
      Jvm.runJvmRes bhdBaseHooks 180 BrowserHistory_desktopKt_BindToBrowserNavigation_prog st0 =
        some (.unit, endSt) ∧
      endSt.heap =
        { hp with
          startedRestartGroups := hp.startedRestartGroups ++ [3740401670]
          lastShouldExecuteArgs := some (1, 1)
          skippedToGroupEnd := true
          registeredScopeLambda :=
            some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
              getFrag parseFrag u defMask)) } ∧
      endSt.jvmHeap = jh := by
  dsimp only
  have hpre := bhd_bind_prefix_to_shouldExecute ctrlId serId compId
    getFrag parseFrag u defMask 1 hu (.inr rfl) hp jh 156
  simp only [show ((1 : UInt32) = 0) = False from by decide, ↓reduceIte] at hpre
  rw [show (180 : Nat) = 156 + 24 from rfl, hpre]
  cases hp
  cases hse
  cases hrr
  exact ⟨_, rfl, rfl, rfl⟩

private theorem stepInstr_bhd_bind (st : BhdState)
    (ctrl ser getFrag parseFrag comp : BhdVal) (changed defMask : UInt32) (rest : List BhdVal)
    (hStack : st.stack = .i32 defMask :: .i32 changed :: comp :: parseFrag :: getFrag :: ser :: ctrl :: rest) :
    Jvm.stepInstr bhdHooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BrowserHistory_desktopKt"
        "BindToBrowserNavigation"
        "(Lcom/alexvanyo/composelife/navigation/MutableBackstackNavigationController;Lkotlinx/serialization/KSerializer;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;II)V")
      st =
    match Jvm.runJvmRes bhdBaseHooks 180 BrowserHistory_desktopKt_BindToBrowserNavigation_prog
        (bhdInitState
          [(0, ctrl), (1, ser), (2, getFrag), (3, parseFrag),
           (4, comp), (5, .i32 changed), (6, .i32 defMask)]
          { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [(changed, defMask)] }
          st.jvmHeap) with
    | some (.unit, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | _ => .inr none := by
  cases st
  simp only at hStack
  subst hStack
  rfl

/-- `BindToBrowserNavigation$lambda$2` recomposition lambda for ANY `changed : UInt32`:
    computes `RecomposeScopeImplKt.updateChangedFlags(changed | 1)`, recursively executes the lifted
    `BindToBrowserNavigation` composable (zero UI nodes, zero nav mutations, re-registered restart scope
    with updated `changed` bitmask), and returns `Unit.INSTANCE`. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_lambda_2_equiv
    (ctrlId serId compId : Nat) (getTag parseTag : String) (changed force : UInt32)
    (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap := { shouldExecute := true, returnRestartScope := true, traceInProgress := false }
    let updatedChanged := bhdUpdateChangedFlags (changed ||| 1)
    ∃ endSt,
      Jvm.runJvmRes bhdHooks 20 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, .ext (.fn1 getTag)), (3, .ext (.fn1 parseTag)),
           (4, .i32 changed), (5, .i32 0),
           (6, .ext (.composer compId)), (7, .i32 force)] hp0 jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = [(updatedChanged, 0)] ∧
      endSt.heap.lastShouldExecuteArgs = some (1, 1) ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          (.ext (.fn1 getTag)) (.ext (.fn1 parseTag)) updatedChanged 0)) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  let jh : Jvm.JvmHeap BhdExt := { objects := objs }
  let u := bhdUpdateChangedFlags (changed ||| 1)
  have hu : u &&& 1 = 1 := bhdUpdateChangedFlags_or_one_and_one changed
  let hp0 : BhdHeap := { shouldExecute := true, returnRestartScope := true, traceInProgress := false }
  let st0 := bhdInitState
    [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
     (2, .ext (.fn1 getTag)), (3, .ext (.fn1 parseTag)),
     (4, .i32 changed), (5, .i32 0),
     (6, .ext (.composer compId)), (7, .i32 force)] hp0 jh
  have h0_10 :
      Jvm.runJvmRes bhdHooks 20 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog st0 =
      Jvm.runJvmRes bhdHooks 10 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        { st0 with
          pc := 10
          stack := [.i32 0, .i32 u, .ext (.composer compId), .ext (.fn1 parseTag),
                    .ext (.fn1 getTag), .ext (.serializer serId), .ext (.controller ctrlId)] } := rfl
  obtain ⟨subEnd, hSub, hSubHp, hSubJh⟩ := bhd_bind_odd_default0
    ctrlId serId compId getTag parseTag u hu
    { hp0 with recomposeCalls := [(u, 0)] } rfl rfl rfl jh
  rw [h0_10]
  have hStep10 :
      Jvm.runJvmRes bhdHooks 10 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        { st0 with
          pc := 10
          stack := [.i32 0, .i32 u, .ext (.composer compId), .ext (.fn1 parseTag),
                    .ext (.fn1 getTag), .ext (.serializer serId), .ext (.controller ctrlId)] } =
      Jvm.runJvmRes bhdHooks 9 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        { st0 with pc := 11, stack := [], jvmHeap := subEnd.jvmHeap, heap := subEnd.heap } := by
    have hnb := Jvm.runJvmRes_nonbranch bhdHooks 9 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
      { st0 with
        pc := 10
        stack := [.i32 0, .i32 u, .ext (.composer compId), .ext (.fn1 parseTag),
                  .ext (.fn1 getTag), .ext (.serializer serId), .ext (.controller ctrlId)] }
      _ rfl rfl
    rw [hnb, stepInstr_bhd_bind _ (.ext (.controller ctrlId)) (.ext (.serializer serId))
      (.ext (.fn1 getTag)) (.ext (.fn1 parseTag)) (.ext (.composer compId)) u 0 [] rfl]
    dsimp only [st0]
    rw [bhdInitState_heap, bhdInitState_jvmHeap]
    dsimp only [hp0, List.nil_append]
    rw [hSub]
  rw [hStep10, hSubHp, hSubJh]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `BindToBrowserNavigation$lambda$2` recomposition lambda on skip path for ANY `changed` and ANY
    `defaultMask`: forwards `bhdUpdateChangedFlags (changed ||| 1)` and `defaultMask` into
    `BindToBrowserNavigation`, skips to group end, re-registers the restart scope, and returns `Unit.INSTANCE`. -/
theorem browserHistory_desktopKt_bindToBrowserNavigation_lambda_2_skip_equiv
    (ctrlId serId compId : Nat) (getFrag parseFrag : BhdVal) (changed defMask force : UInt32)
    (objs : Array (Jvm.HeapObj BhdExt)) :
    let jh : Jvm.JvmHeap BhdExt := { objects := objs }
    let hp0 : BhdHeap := { shouldExecute := false, returnRestartScope := true, traceInProgress := false }
    let updatedChanged := bhdUpdateChangedFlags (changed ||| 1)
    ∃ endSt,
      Jvm.runJvmRes bhdHooks 20 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        (bhdInitState
          [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
           (2, getFrag), (3, parseFrag),
           (4, .i32 changed), (5, .i32 defMask),
           (6, .ext (.composer compId)), (7, .i32 force)] hp0 jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = [(updatedChanged, defMask)] ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.emittedNodes = 0 ∧
      endSt.heap.navMutations = 0 ∧
      endSt.heap.registeredScopeLambda =
        some (.ext (.recomposeLambda bhdRecomposeLambdaTag (.ext (.controller ctrlId)) (.ext (.serializer serId))
          getFrag parseFrag updatedChanged defMask)) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  let jh : Jvm.JvmHeap BhdExt := { objects := objs }
  let u := bhdUpdateChangedFlags (changed ||| 1)
  have hu : u &&& 1 = 1 := bhdUpdateChangedFlags_or_one_and_one changed
  let hp0 : BhdHeap := { shouldExecute := false, returnRestartScope := true, traceInProgress := false }
  let st0 := bhdInitState
    [(0, .ext (.controller ctrlId)), (1, .ext (.serializer serId)),
     (2, getFrag), (3, parseFrag),
     (4, .i32 changed), (5, .i32 defMask),
     (6, .ext (.composer compId)), (7, .i32 force)] hp0 jh
  have h0_10 :
      Jvm.runJvmRes bhdHooks 20 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog st0 =
      Jvm.runJvmRes bhdHooks 10 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        { st0 with
          pc := 10
          stack := [.i32 defMask, .i32 u, .ext (.composer compId), parseFrag,
                    getFrag, .ext (.serializer serId), .ext (.controller ctrlId)] } := rfl
  obtain ⟨subEnd, hSub, hSubHp, hSubJh⟩ := bhd_bind_odd_skip
    ctrlId serId compId getFrag parseFrag u defMask hu
    { hp0 with recomposeCalls := [(u, defMask)] } rfl rfl jh
  rw [h0_10]
  have hStep10 :
      Jvm.runJvmRes bhdHooks 10 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        { st0 with
          pc := 10
          stack := [.i32 defMask, .i32 u, .ext (.composer compId), parseFrag,
                    getFrag, .ext (.serializer serId), .ext (.controller ctrlId)] } =
      Jvm.runJvmRes bhdHooks 9 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
        { st0 with pc := 11, stack := [], jvmHeap := subEnd.jvmHeap, heap := subEnd.heap } := by
    have hnb := Jvm.runJvmRes_nonbranch bhdHooks 9 BrowserHistory_desktopKt_BindToBrowserNavigation_lambda_2_prog
      { st0 with
        pc := 10
        stack := [.i32 defMask, .i32 u, .ext (.composer compId), parseFrag,
                  getFrag, .ext (.serializer serId), .ext (.controller ctrlId)] }
      _ rfl rfl
    rw [hnb, stepInstr_bhd_bind _ (.ext (.controller ctrlId)) (.ext (.serializer serId))
      getFrag parseFrag (.ext (.composer compId)) u defMask [] rfl]
    dsimp only [st0]
    rw [bhdInitState_heap, bhdInitState_jvmHeap]
    dsimp only [hp0, List.nil_append]
    rw [hSub]
  rw [hStep10, hSubHp, hSubJh]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Navigation.KotlinJvmVerification
