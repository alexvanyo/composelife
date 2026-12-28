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
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode

/-!
# JVM Bytecode Verification for `SpatialController` (Non-Android / Desktop)

Proves exact behavioral equivalence across all 3 lifted `SpatialController` classes and all 6 lifted
bytecode programs:
- `com/alexvanyo/composelife/ui/mobile/SpatialController` (interface; 0 bytecode methods)
- `com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt`:
  - `rememberSpatialController`
- `com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt$rememberSpatialController$1$1`:
  - `<init>`, `getHasXrSpatialFeature`, `isSpatialUiEnabled`, `isFullSpaceMode`, `setFullSpaceMode`

Key behavioral guarantees proved end-to-end against real lifted JVM bytecode:
1. On initial composition (cache miss), `rememberSpatialController` allocates the non-XR
   `SpatialController_nonAndroidKt$rememberSpatialController$1$1` implementation, executes its
   real lifted `<init>()V`, caches it via `Composer.updateRememberedValue`, and balances all
   `sourceInformationMarkerStart`/`End` and `traceEventStart`/`End` calls.
2. On recomposition (cache hit), `rememberSpatialController` reuses the remembered instance without
   re-allocating or calling `updateRememberedValue`.
3. For the returned non-XR `SpatialController` instance:
   - `hasXrSpatialFeature == false`
   - `isSpatialUiEnabled == false`
   - `isFullSpaceMode == false`
   - `isFullSpaceMode = v` is a safe no-op for every `v : Bool`, preserving heap state and leaving
     all getters unchanged (`false`).
-/

private abbrev scImplCls : String :=
  "com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt$rememberSpatialController$1$1"

private abbrev scIfaceCls : String :=
  "com/alexvanyo/composelife/ui/mobile/SpatialController"

/-- Minimal Compose runtime sentinels for `SpatialController` bytecode execution. -/
private inductive ScExt where
  | composer
  | composerCompanion
  | composerEmpty
  deriving Repr, Inhabited

private abbrev ScVal := Jvm.JvmVal ScExt

/-- Compose slot-table and trace-bookkeeping heap for `rememberSpatialController`. -/
private structure ScHeap where
  traceEnabled : Bool := false
  remembered : Option ScVal := none
  updatedCount : Nat := 0
  traceDepth : Nat := 0
  markerDepth : Nat := 0
  deriving Inhabited

private abbrev ScState := Jvm.JvmState ScExt ScHeap

private def scInitState (slots : List (Nat × ScVal))
    (hp : ScHeap := {}) (jh : Jvm.JvmHeap ScExt := {}) : ScState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def scNextState (st : ScState) (stk : List ScVal)
    (hp : ScHeap := st.heap) (jh : Jvm.JvmHeap ScExt := st.jvmHeap) :
    Option ScState ⊕ Option ScVal :=
  .inl (some { st with pc := st.pc + 1, stack := stk, heap := hp, jvmHeap := jh })

private def scBeqRefExt : ScExt → ScExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | _, _ => none

private def scExtDisjointFromHeap : ScExt → Bool
  | .composerEmpty => true
  | _ => false

private def scIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls || supCls == "java/lang/Object" ||
    (subCls == scImplCls && supCls == scIfaceCls)

/-- Initial fields of a freshly allocated `SpatialController_nonAndroidKt$rememberSpatialController$1$1`
    instance (JVMS §2.3/§2.4 zero-initialization of declared `boolean` fields). -/
private def scDefaultInstanceFields : List (String × ScVal) :=
  [("hasXrSpatialFeature", .i32 0), ("isSpatialUiEnabled", .i32 0)]

private def scStepNewClass (st : ScState) (cls : String) : Option ScState ⊕ Option ScVal :=
  match cls with
  | "com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt$rememberSpatialController$1$1" =>
    let (addr, jh') := st.jvmHeap.alloc (.instance scImplCls scDefaultInstanceFields)
    scNextState st (.heapRef addr :: st.stack) st.heap jh'
  | _ => .inr none

private def scResolveStatic (_st : ScState) (cls field desc : String) : Option ScVal :=
  match cls with
  | "androidx/compose/runtime/Composer" =>
    match field, desc with
    | "Companion", "Landroidx/compose/runtime/Composer$Companion;" => some (.ext .composerCompanion)
    | _, _ => none
  | _ => none

private def scStepInvokeStatic (st : ScState) (cls method desc : String) :
    Option ScState ⊕ Option ScVal :=
  match cls with
  | "androidx/compose/runtime/ComposerKt" =>
    match method, desc, st.stack with
    | "sourceInformationMarkerStart", "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
        .str _ :: .i32 _ :: .ext .composer :: rest =>
      scNextState st rest { st.heap with markerDepth := st.heap.markerDepth + 1 }
    | "sourceInformationMarkerEnd", "(Landroidx/compose/runtime/Composer;)V",
        .ext .composer :: rest =>
      if st.heap.markerDepth > 0 then
        scNextState st rest { st.heap with markerDepth := st.heap.markerDepth - 1 }
      else .inr none
    | "isTraceInProgress", "()Z", rest =>
      scNextState st (.i32 (if st.heap.traceEnabled then 1 else 0) :: rest)
    | "traceEventStart", "(IIILjava/lang/String;)V",
        .str _ :: .i32 _ :: .i32 _ :: .i32 _ :: rest =>
      scNextState st rest { st.heap with traceDepth := st.heap.traceDepth + 1 }
    | "traceEventEnd", "()V", rest =>
      if st.heap.traceDepth > 0 then
        scNextState st rest { st.heap with traceDepth := st.heap.traceDepth - 1 }
      else .inr none
    | _, _, _ => .inr none
  | _ => .inr none

private def scStepInvokeVirtual (st : ScState) (cls method desc : String) :
    Option ScState ⊕ Option ScVal :=
  match cls with
  | "androidx/compose/runtime/Composer$Companion" =>
    match method, desc, st.stack with
    | "getEmpty", "()Ljava/lang/Object;", .ext .composerCompanion :: rest =>
      scNextState st (.ext .composerEmpty :: rest)
    | _, _, _ => .inr none
  | _ => .inr none

private def scStepInvokeInterface (st : ScState) (cls method desc : String) :
    Option ScState ⊕ Option ScVal :=
  match cls with
  | "androidx/compose/runtime/Composer" =>
    match method, desc, st.stack with
    | "rememberedValue", "()Ljava/lang/Object;", .ext .composer :: rest =>
      let v := st.heap.remembered.getD (.ext .composerEmpty)
      scNextState st (v :: rest)
    | "updateRememberedValue", "(Ljava/lang/Object;)V", v :: .ext .composer :: rest =>
      scNextState st rest
        { st.heap with remembered := some v, updatedCount := st.heap.updatedCount + 1 }
    | _, _, _ => .inr none
  | _ => .inr none

private def scBaseStepInvokeSpecial (_st : ScState) (_cls _method _desc : String) :
    Option ScState ⊕ Option ScVal :=
  .inr none

/-- Base hooks for leaf methods on `SpatialController_nonAndroidKt$rememberSpatialController$1$1`. -/
private def scBaseHooks : Jvm.JvmHooks ScExt ScHeap :=
  { beqRefExt := scBeqRefExt
    extDisjointFromHeap := scExtDisjointFromHeap
    isSubtypeOf := scIsSubtypeOf
    stepNewClass := scStepNewClass
    resolveStatic := scResolveStatic
    stepInvokeStatic := scStepInvokeStatic
    stepInvokeVirtual := scStepInvokeVirtual
    stepInvokeInterface := scStepInvokeInterface
    stepInvokeSpecial := scBaseStepInvokeSpecial }

private def scStepInvokeSpecial (st : ScState) (cls method desc : String) :
    Option ScState ⊕ Option ScVal :=
  match cls with
  | "com/alexvanyo/composelife/ui/mobile/SpatialController_nonAndroidKt$rememberSpatialController$1$1" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match Jvm.runJvmResFast scBaseHooks 10
          SpatialController_nonAndroidKt_rememberSpatialController_1_1_init_prog 0
          SpatialController_nonAndroidKt_rememberSpatialController_1_1_init_prog
          (scInitState [(0, .heapRef addr)] st.heap st.jvmHeap) with
      | some (.unit, initEnd) => scNextState st rest initEnd.heap initEnd.jvmHeap
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Compositional hooks executing lifted `SpatialController_nonAndroidKt$rememberSpatialController$1$1.<init>`
    inside `rememberSpatialController`. -/
private def scHooks : Jvm.JvmHooks ScExt ScHeap :=
  { scBaseHooks with stepInvokeSpecial := scStepInvokeSpecial }

/-! ### Leaf Method Proofs (`SpatialController_nonAndroidKt$rememberSpatialController$1$1`) -/

/-- `SpatialController_nonAndroidKt$rememberSpatialController$1$1.<init>()V` delegates cleanly to
    `java.lang.Object.<init>()V` on any allocated instance and leaves both the JVM heap and Compose
    heap unchanged. -/
theorem spatialController_impl_init_equiv
    (addr : Nat) (fields : List (String × ScVal)) (hp : ScHeap) (jh : Jvm.JvmHeap ScExt)
    (hObj : jh.get? addr = some (.instance scImplCls fields)) :
    ∃ endSt,
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_init_prog
        (scInitState [(0, .heapRef addr)] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp := by
  refine ⟨{ pc := 2, stack := [], locals := (scInitState [(0, .heapRef addr)] hp jh).locals,
            jvmHeap := jh, heap := hp }, ?_, rfl, rfl⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
  let locs := Jvm.setLocal (fun _ : Nat => (Jvm.JvmVal.i32 0 : ScVal)) 0 (.heapRef addr)
  change Jvm.runJvmResFast scBaseHooks 10
    [.aload 0, .invokespecial "java/lang/Object" "<init>" "()V", .vreturn] 0
    [.aload 0, .invokespecial "java/lang/Object" "<init>" "()V", .vreturn]
    { pc := 0, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
    some (.unit, { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp })
  have hStep0 :
      Jvm.stepInstr scBaseHooks (.aload 0)
        { pc := 0, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := 1, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp }) :=
    rfl
  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := scBaseHooks) rfl (by simp) hStep0 rfl]
  have hStep1 :
      Jvm.stepInstr scBaseHooks (.invokespecial "java/lang/Object" "<init>" "()V")
        { pc := 1, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } =
      .inl (some { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp }) := by
    unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
    simp [hObj]
  rw [Jvm.runJvmResFast_step_of_stepInstr (hooks := scBaseHooks) rfl (by simp) hStep1 rfl]
  rfl

/-- `SpatialController_nonAndroidKt$rememberSpatialController$1$1.getHasXrSpatialFeature()Z`
    reads the `hasXrSpatialFeature` boolean field from the receiver instance (`false` on every
    default-initialized instance) and leaves all heap state unchanged. -/
theorem spatialController_impl_getHasXrSpatialFeature_equiv
    (hasXr spatialUi : Bool) (hp : ScHeap) :
    let (_, jh) := (({} : Jvm.JvmHeap ScExt).alloc (.instance scImplCls
      [("hasXrSpatialFeature", .i32 (if hasXr then 1 else 0)),
       ("isSpatialUiEnabled", .i32 (if spatialUi then 1 else 0))]))
    ∃ endSt,
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_getHasXrSpatialFeature_prog
        (scInitState [(0, .heapRef 0)] hp jh) =
        some (.i32 (if hasXr then 1 else 0), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp := by
  cases hasXr <;> cases spatialUi <;>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- `SpatialController_nonAndroidKt$rememberSpatialController$1$1.isSpatialUiEnabled()Z`
    reads the `isSpatialUiEnabled` boolean field from the receiver instance (`false` on every
    default-initialized instance) and leaves all heap state unchanged. -/
theorem spatialController_impl_isSpatialUiEnabled_equiv
    (hasXr spatialUi : Bool) (hp : ScHeap) :
    let (_, jh) := (({} : Jvm.JvmHeap ScExt).alloc (.instance scImplCls
      [("hasXrSpatialFeature", .i32 (if hasXr then 1 else 0)),
       ("isSpatialUiEnabled", .i32 (if spatialUi then 1 else 0))]))
    ∃ endSt,
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_isSpatialUiEnabled_prog
        (scInitState [(0, .heapRef 0)] hp jh) =
        some (.i32 (if spatialUi then 1 else 0), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp := by
  cases hasXr <;> cases spatialUi <;>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- `SpatialController_nonAndroidKt$rememberSpatialController$1$1.isFullSpaceMode()Z`
    unconditionally returns `false` (`0`) and leaves all heap state unchanged. -/
theorem spatialController_impl_isFullSpaceMode_equiv
    (recv : ScVal) (hp : ScHeap) (jh : Jvm.JvmHeap ScExt) :
    ∃ endSt,
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_isFullSpaceMode_prog
        (scInitState [(0, recv)] hp jh) =
        some (.i32 0, endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- `SpatialController_nonAndroidKt$rememberSpatialController$1$1.setFullSpaceMode(Z)V`
    is an unconditional safe no-op for any boolean argument, returning `.unit` and preserving
    both `jvmHeap` and `heap`. -/
theorem spatialController_impl_setFullSpaceMode_equiv
    (recv : ScVal) (value : UInt32) (hp : ScHeap) (jh : Jvm.JvmHeap ScExt) :
    ∃ endSt,
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_setFullSpaceMode_prog
        (scInitState [(0, recv), (1, .i32 value)] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-! ### `SpatialController_nonAndroidKt.rememberSpatialController` Proofs -/

/-- On initial composition (`remembered = none`), `rememberSpatialController` allocates and
    initializes `SpatialController_nonAndroidKt$rememberSpatialController$1$1` (running its real
    lifted `<init>` bytecode), caches it via `Composer.updateRememberedValue`, checks cast to
    `SpatialController`, balances all markers/traces, and returns `.heapRef 0`. -/
theorem rememberSpatialController_cacheMiss_equiv
    (changed : UInt32) (traceEnabled : Bool) :
    let (_, jhExpected) :=
      (({} : Jvm.JvmHeap ScExt).alloc (.instance scImplCls scDefaultInstanceFields))
    ∃ endSt,
      Jvm.runJvmRes scHooks 80
        SpatialController_nonAndroidKt_rememberSpatialController_prog
        (scInitState [(0, .ext .composer), (1, .i32 changed)]
          { traceEnabled := traceEnabled, remembered := none }) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = jhExpected ∧
      endSt.jvmHeap.get? 0 = some (.instance scImplCls scDefaultInstanceFields) ∧
      endSt.heap = { traceEnabled := traceEnabled,
                     remembered := some (.heapRef 0),
                     updatedCount := 1,
                     traceDepth := 0,
                     markerDepth := 0 } := by
  dsimp only
  cases traceEnabled <;> jvm_prove

/-- On recomposition (`remembered = some (.heapRef 0)` pointing to a cached instance),
    `rememberSpatialController` hits the `remember` cache, returns the exact same `.heapRef 0`
    without re-allocating or calling `updateRememberedValue`, preserves `jvmHeap`, and balances
    all markers/traces. -/
theorem rememberSpatialController_cacheHit_equiv
    (changed : UInt32) (traceEnabled : Bool) (prevUpdates : Nat) :
    let (_, jh) := (({} : Jvm.JvmHeap ScExt).alloc (.instance scImplCls scDefaultInstanceFields))
    ∃ endSt,
      Jvm.runJvmRes scHooks 80
        SpatialController_nonAndroidKt_rememberSpatialController_prog
        (scInitState [(0, .ext .composer), (1, .i32 changed)]
          { traceEnabled := traceEnabled,
            remembered := some (.heapRef 0),
            updatedCount := prevUpdates } jh) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = { traceEnabled := traceEnabled,
                     remembered := some (.heapRef 0),
                     updatedCount := prevUpdates,
                     traceDepth := 0,
                     markerDepth := 0 } := by
  dsimp only
  cases traceEnabled <;> jvm_prove

/-! ### End-to-End Behavioral Equivalence Theorem -/

/-- **End-to-End Non-XR `SpatialController` Behavioral Equivalence**:
    For every `changed` bitmask, Compose `traceEnabled` flag, and `newFullSpaceMode : Bool`:
    1. Executing `SpatialController_nonAndroidKt.rememberSpatialController` on initial composition
       returns a `SpatialController` instance `ctrlRef` (`SpatialController_nonAndroidKt$rememberSpatialController$1$1`).
    2. On `ctrlRef`, `hasXrSpatialFeature == false`, `isSpatialUiEnabled == false`, and
       `isFullSpaceMode == false`.
    3. Setting `isFullSpaceMode = newFullSpaceMode` is a safe no-op that preserves `jvmHeap` and
       leaves `isFullSpaceMode == false`, `hasXrSpatialFeature == false`, and
       `isSpatialUiEnabled == false`.
    4. Re-invoking `rememberSpatialController` on the resulting composer heap hits the `remember`
       cache (`updatedCount = 1`) and returns the exact same `ctrlRef`. -/
theorem rememberSpatialController_endToEnd_nonXr_equiv
    (changed : UInt32) (traceEnabled : Bool) (newFullSpaceMode : Bool) :
    ∃ (ctrlRef : ScVal) (stRem stRecomp stHasXr stSpatialUi stFullBefore stSet stFullAfter : ScState),
      Jvm.runJvmRes scHooks 80
        SpatialController_nonAndroidKt_rememberSpatialController_prog
        (scInitState [(0, .ext .composer), (1, .i32 changed)]
          { traceEnabled := traceEnabled, remembered := none }) =
        some (ctrlRef, stRem) ∧
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_getHasXrSpatialFeature_prog
        (scInitState [(0, ctrlRef)] stRem.heap stRem.jvmHeap) =
        some (.i32 0, stHasXr) ∧
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_isSpatialUiEnabled_prog
        (scInitState [(0, ctrlRef)] stRem.heap stRem.jvmHeap) =
        some (.i32 0, stSpatialUi) ∧
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_isFullSpaceMode_prog
        (scInitState [(0, ctrlRef)] stRem.heap stRem.jvmHeap) =
        some (.i32 0, stFullBefore) ∧
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_setFullSpaceMode_prog
        (scInitState [(0, ctrlRef), (1, .i32 (if newFullSpaceMode then 1 else 0))]
          stRem.heap stRem.jvmHeap) =
        some (.unit, stSet) ∧
      stSet.jvmHeap = stRem.jvmHeap ∧
      Jvm.runJvmRes scBaseHooks 10
        SpatialController_nonAndroidKt_rememberSpatialController_1_1_isFullSpaceMode_prog
        (scInitState [(0, ctrlRef)] stSet.heap stSet.jvmHeap) =
        some (.i32 0, stFullAfter) ∧
      Jvm.runJvmRes scHooks 80
        SpatialController_nonAndroidKt_rememberSpatialController_prog
        (scInitState [(0, .ext .composer), (1, .i32 changed)] stRem.heap stRem.jvmHeap) =
        some (ctrlRef, stRecomp) ∧
      stRecomp.heap.updatedCount = 1 := by
  obtain ⟨stRem, hRem, hRemJh, _, hRemHp⟩ := rememberSpatialController_cacheMiss_equiv changed traceEnabled
  obtain ⟨stHasXr, hHasXr, _, _⟩ :=
    spatialController_impl_getHasXrSpatialFeature_equiv false false stRem.heap
  obtain ⟨stSpatialUi, hSpatialUi, _, _⟩ :=
    spatialController_impl_isSpatialUiEnabled_equiv false false stRem.heap
  obtain ⟨stFullBefore, hFullBefore, _, _⟩ :=
    spatialController_impl_isFullSpaceMode_equiv (.heapRef 0) stRem.heap stRem.jvmHeap
  obtain ⟨stSet, hSet, hSetJh, _⟩ :=
    spatialController_impl_setFullSpaceMode_equiv (.heapRef 0) (if newFullSpaceMode then 1 else 0)
      stRem.heap stRem.jvmHeap
  obtain ⟨stFullAfter, hFullAfter, _, _⟩ :=
    spatialController_impl_isFullSpaceMode_equiv (.heapRef 0) stSet.heap stSet.jvmHeap
  obtain ⟨stRecomp, hRecomp, _, hRecompHp⟩ :=
    rememberSpatialController_cacheHit_equiv changed traceEnabled 1
  refine ⟨.heapRef 0, stRem, stRecomp, stHasXr, stSpatialUi, stFullBefore, stSet, stFullAfter,
    hRem, ?_, ?_, hFullBefore, hSet, hSetJh, hFullAfter, ?_, ?_⟩
  · simpa [hRemJh, scDefaultInstanceFields] using hHasXr
  · simpa [hRemJh, scDefaultInstanceFields] using hSpatialUi
  · simpa [hRemJh, hRemHp] using hRecomp
  · simp [hRecompHp]

end UiMobile.KotlinJvmVerification
