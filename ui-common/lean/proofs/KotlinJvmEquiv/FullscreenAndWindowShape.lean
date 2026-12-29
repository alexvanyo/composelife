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
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 24000

/-!
# Direct JVM Bytecode Verification of `FullscreenModeManager` & `WindowShape` (13 Classes, 33 Methods)

Verifies all 33 lifted desktop JVM bytecode methods across the 13 `FullscreenModeManager` and
`WindowShape` classes in `:ui-common`:
1. `FullscreenModeManager` (interface)
2. `DesktopFullscreenModeManager` (6 methods):
   - `isImmersive` is always `false` (`0`)
   - `isFullscreen` reflects `windowState != null && windowState.placement == WindowPlacement.Fullscreen`
   - `requestEnterFullscreenMode()` transitions `windowState.placement` to `Fullscreen` and returns
     `CompletableDeferred(Result.success(Unit))`, or `CompletableDeferred(Result.failure(IllegalStateException))`
     when `windowState == null`
   - `requestExitFullscreenMode()` transitions `windowState.placement` to `Floating` and returns
     `CompletableDeferred(Result.success(Unit))`, or `CompletableDeferred(Result.failure(IllegalStateException))`
     when `windowState == null`
3. `FullscreenModeManagerKt` + `$enterFullscreenMode$1` + `$exitFullscreenMode$1` (6 methods):
   - Suspend coroutine state machine (`label = 0` initial call, immediate completion vs `COROUTINE_SUSPENDED`,
     `label = 1` resume with high-bit `0x80000000` mask/unmask and `Result.unbox-impl` / `Result.box-impl`,
     and invalid-label `IllegalStateException`)
4. `DesktopFullscreenModeManager$MetroFactory`, `$Companion`, `$MetroContribution...`, `$DefaultImpls`,
   and `metro/hints/...UiScopeKt` (15 methods)
5. `WindowShape` (interface), `LocalWindowShape_nonAndroidKt`, and `$currentWindowShape$1$1` (6 methods):
   - `currentWindowShape$lambda$0$0` builds an exact rectangular `Path` for viewport `(0, 0, w, h)`
   - `$currentWindowShape$1$1.getPath()` executes through `access$currentWindowShape$lambda$1` →
     `currentWindowShape$lambda$1` → `DerivedSnapshotState.getValue()` → `currentWindowShape$lambda$0$0`
     to return the exact rectangular `Path` matching `windowInfo.containerSize`
   - `LocalWindowShape_nonAndroidKt.currentWindowShape` consumes `LocalWindowInfo`, remembers
     `derivedStateOf` and `$currentWindowShape$1$1` across cold/warm/changed recompositions, and balances tracing.
-/

/-! ### Self-Contained Semantics, Domain Heap, and Multi-Tier Hooks -/

private abbrev fwClsDesktopManager : String :=
  "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager"
private abbrev fwClsManagerKt : String :=
  "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt"
private abbrev fwClsEnterCont : String :=
  "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$enterFullscreenMode$1"
private abbrev fwClsExitCont : String :=
  "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$exitFullscreenMode$1"
private abbrev fwClsMetroFactory : String :=
  "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory"
private abbrev fwClsMetroFactoryCompanion : String :=
  "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory$Companion"
private abbrev fwClsMetroContribution : String :=
  "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
private abbrev fwClsLocalWindowShapeKt : String :=
  "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt"
private abbrev fwClsWindowShapeImpl : String :=
  "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt$currentWindowShape$1$1"

private inductive FwWindowPlacement where
  | floating
  | maximized
  | fullscreen
  deriving DecidableEq, Inhabited

private inductive FwExt where
  | unitObj
  | coroutineSuspended
  | resultCompanion
  | windowPlacement (p : FwWindowPlacement)
  | provider (id : Nat)
  | continuation (id : Nat)
  | abstractManager (id : Nat)
  | composer (id : Nat)
  | composerCompanion
  | composerEmpty
  | localWindowInfo
  deriving Inhabited

private abbrev FwVal := Jvm.JvmVal FwExt

private structure FwHeap where
  providerValues : List (Nat × FwVal) := []
  awaitSuspends : Bool := false
  abstractEnterDeferred : Option FwVal := none
  abstractExitDeferred : Option FwVal := none
  traceInProgress : Bool := false
  traceStartCount : Nat := 0
  traceEndCount : Nat := 0
  consumedWindowInfo : FwVal := .null
  windowInfoChanged : Bool := false
  rememberSlots : List FwVal := [.ext .composerEmpty, .ext .composerEmpty]
  slotCursor : Nat := 0
  deriving Inhabited

private abbrev FwState := Jvm.JvmState FwExt FwHeap

private def fwInitState (slots : List (Nat × FwVal))
    (hp : FwHeap := {}) (jh : Jvm.JvmHeap FwExt := {}) : FwState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def fwLookupProvider : List (Nat × FwVal) → Nat → Option FwVal
  | [], _ => none
  | (k, v) :: rest, id => if k == id then some v else fwLookupProvider rest id

private def fwListSet : List FwVal → Nat → FwVal → List FwVal
  | [], _, v => [v]
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: fwListSet xs n v

private def fwResState : Option (FwVal × FwState) → FwState
  | some (_, s) => s
  | none => fwInitState []

private def packIntSize (w h : UInt32) : UInt64 :=
  (w.toUInt64 <<< 32) ||| h.toUInt64

private theorem unpackIntSize_width (w h : UInt32) :
    ((packIntSize w h) >>> 32).toUInt32 = w := by
  apply UInt32.eq_of_toBitVec_eq
  have hbit : (((w.toUInt64 <<< 32) ||| h.toUInt64) >>> 32).toBitVec.setWidth 32 = w.toBitVec := by
    ext i hi
    have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    have h3 : i < 64 := by omega
    simp [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight,
      UInt32.toBitVec_toUInt64, h1, h2, h3, hi]
  simpa [packIntSize, UInt64.toBitVec_toUInt32] using hbit

private theorem unpackIntSize_height (w h : UInt32) :
    (packIntSize w h).toUInt32 = h := by
  apply UInt32.eq_of_toBitVec_eq
  simp [packIntSize, UInt64.toBitVec_toUInt32,
    UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64]

private def fwBeqExt : FwExt → FwExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .resultCompanion, .resultCompanion => true
  | .windowPlacement a, .windowPlacement b => a == b
  | .provider a, .provider b => a == b
  | .continuation a, .continuation b => a == b
  | .abstractManager a, .abstractManager b => a == b
  | .composer a, .composer b => a == b
  | .composerCompanion, .composerCompanion => true
  | .composerEmpty, .composerEmpty => true
  | .localWindowInfo, .localWindowInfo => true
  | _, _ => false

private def fwBeqRefExt : FwExt → FwExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .windowPlacement a, .windowPlacement b => some (a == b)
  | .windowPlacement _, _ => some false
  | _, .windowPlacement _ => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def fwExtDisjointFromHeap : FwExt → Bool
  | .coroutineSuspended => true
  | .composerEmpty => true
  | .windowPlacement _ => true
  | .unitObj => true
  | .resultCompanion => true
  | .composerCompanion => true
  | .localWindowInfo => true
  | _ => false

private def fwIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager",
      "com/alexvanyo/composelife/ui/util/FullscreenModeManager"
  | "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$enterFullscreenMode$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$exitFullscreenMode$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt$currentWindowShape$1$1",
      "com/alexvanyo/composelife/ui/util/WindowShape"
  | "kotlinx/coroutines/CompletableDeferred", "kotlinx/coroutines/Deferred"
  | "androidx/compose/runtime/DerivedSnapshotState", "androidx/compose/runtime/State"
  | "androidx/compose/runtime/MutableState", "androidx/compose/runtime/State"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def fwCheckCast (cls : String) (v : FwVal) : Option FwVal :=
  match cls, v with
  | "androidx/compose/runtime/CompositionLocal", .ext .localWindowInfo => some v
  | "com/alexvanyo/composelife/ui/util/FullscreenModeManager", .ext (.abstractManager _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def fwCallVoid (hooks : Jvm.JvmHooks FwExt FwHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × FwVal))
    (st : FwState) (rest : List FwVal) :
    Option (Option FwState ⊕ Option FwVal) :=
  let subSt := fwInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def fwCallVal (hooks : Jvm.JvmHooks FwExt FwHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × FwVal))
    (st : FwState) (rest : List FwVal) :
    Option (Option FwState ⊕ Option FwVal) :=
  let subSt := fwInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def fwMkHooks
    (runInvokeSpecial : FwState → String → String → String →
      Option (Option FwState ⊕ Option FwVal) := fun _ _ _ _ => none)
    (runInvokeStatic : FwState → String → String → String →
      Option (Option FwState ⊕ Option FwVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : FwState → String → String → String →
      Option (Option FwState ⊕ Option FwVal) := fun _ _ _ _ => none)
    (runInvokeInterface : FwState → String → String → String →
      Option (Option FwState ⊕ Option FwVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks FwExt FwHeap where
  beqExt := fwBeqExt
  beqRefExt := fwBeqRefExt
  extDisjointFromHeap := fwExtDisjointFromHeap
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := fwIsSubtypeOf
  checkCast := fwCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "kotlin/Result", "Companion" => some (.ext .resultCompanion)
    | "androidx/compose/ui/window/WindowPlacement", "Fullscreen" =>
      some (.ext (.windowPlacement .fullscreen))
    | "androidx/compose/ui/window/WindowPlacement", "Floating" =>
      some (.ext (.windowPlacement .floating))
    | "androidx/compose/ui/window/WindowPlacement", "Maximized" =>
      some (.ext (.windowPlacement .maximized))
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let initFields : List (String × FwVal) :=
      match cls with
      | "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$enterFullscreenMode$1"
      | "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$exitFullscreenMode$1" =>
        [("label", .i32 0), ("result", .null), ("L$0", .null)]
      | _ => []
    let (addr, h') := st.jvmHeap.allocFast (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/lang/String;)V", msg :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "message" msg
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/coroutines/Continuation;)V", comp :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "completion" comp
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, desc, st.stack with
        | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: v :: rest =>
          if v.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/ResultKt" =>
        match method, desc, st.stack with
        | "createFailure", "(Ljava/lang/Throwable;)Ljava/lang/Object;", ex :: rest =>
          let (addr, jh') :=
            st.jvmHeap.allocFast (.instance "kotlin/Result$Failure" [("exception", ex)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | "throwOnFailure", "(Ljava/lang/Object;)V", v :: rest =>
          match v with
          | .heapRef addr =>
            match st.jvmHeap.get? addr with
            | some (.instance "kotlin/Result$Failure" _) => .inr none
            | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
          | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "kotlin/Result" =>
        match method, desc, st.stack with
        | "constructor-impl", "(Ljava/lang/Object;)Ljava/lang/Object;", v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | "box-impl", "(Ljava/lang/Object;)Lkotlin/Result;", v :: rest =>
          let (addr, jh') := st.jvmHeap.allocFast (.instance "kotlin/Result" [("value", v)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/CompletableDeferredKt" =>
        match method, desc, st.stack with
        | "CompletableDeferred", "(Ljava/lang/Object;)Lkotlinx/coroutines/CompletableDeferred;",
            v :: rest =>
          let (addr, jh') :=
            st.jvmHeap.allocFast (.instance "kotlinx/coroutines/CompletableDeferred" [("value", v)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
        match method, desc, st.stack with
        | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
        | _, _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SpillingKt" =>
        match method, desc, st.stack with
        | "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/ComposerKt" =>
        match method, desc, st.stack with
        | "sourceInformationMarkerStart", "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
            _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "sourceInformationMarkerEnd", "(Landroidx/compose/runtime/Composer;)V", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "isTraceInProgress", "()Z", rest =>
          let v : UInt32 := if st.heap.traceInProgress then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | "traceEventStart", "(IIILjava/lang/String;)V", _ :: _ :: _ :: _ :: rest =>
          let hp' := { st.heap with traceStartCount := st.heap.traceStartCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "traceEventEnd", "()V", rest =>
          let hp' := { st.heap with traceEndCount := st.heap.traceEndCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/platform/CompositionLocalsKt" =>
        match method, desc, st.stack with
        | "getLocalWindowInfo", "()Landroidx/compose/runtime/ProvidableCompositionLocal;", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .localWindowInfo :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, desc, st.stack with
        | "derivedStateOf", "(Lkotlin/jvm/functions/Function0;)Landroidx/compose/runtime/State;",
            fn :: rest =>
          let (addr, jh') :=
            st.jvmHeap.allocFast
              (.instance "androidx/compose/runtime/DerivedSnapshotState" [("calculation", fn)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/Path_nonAndroidKt" =>
        match method, desc, st.stack with
        | "Path", "()Landroidx/compose/ui/graphics/Path;", rest =>
          let (addr, jh') :=
            st.jvmHeap.allocFast (.instance "androidx/compose/ui/graphics/Path" [("rectCount", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/IntSizeKt" =>
        match method, desc, st.stack with
        | "toIntRect-ozmzZPI", "(J)Landroidx/compose/ui/unit/IntRect;", .i64 packed :: rest =>
          let w : UInt32 := (packed >>> 32).toUInt32
          let h : UInt32 := packed.toUInt32
          let (addr, jh') :=
            st.jvmHeap.allocFast
              (.instance "androidx/compose/ui/unit/IntRect"
                [("left", .i32 0), ("top", .i32 0), ("right", .i32 w), ("bottom", .i32 h)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/IntRectKt" =>
        match method, desc, st.stack with
        | "toRect", "(Landroidx/compose/ui/unit/IntRect;)Landroidx/compose/ui/geometry/Rect;",
            .heapRef irAddr :: rest =>
          match st.jvmHeap.readField? (.heapRef irAddr) "left",
                st.jvmHeap.readField? (.heapRef irAddr) "top",
                st.jvmHeap.readField? (.heapRef irAddr) "right",
                st.jvmHeap.readField? (.heapRef irAddr) "bottom" with
          | some (.i32 l), some (.i32 t), some (.i32 r), some (.i32 b) =>
            let (addr, jh') :=
              st.jvmHeap.allocFast
                (.instance "androidx/compose/ui/geometry/Rect"
                  [("left", .f32 (Jvm.i32ToFloat32 l)),
                   ("top", .f32 (Jvm.i32ToFloat32 t)),
                   ("right", .f32 (Jvm.i32ToFloat32 r)),
                   ("bottom", .f32 (Jvm.i32ToFloat32 b))])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
          | _, _, _, _ => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/graphics/Path" =>
        match method, desc, st.stack with
        | "addRect$default",
            "(Landroidx/compose/ui/graphics/Path;Landroidx/compose/ui/geometry/Rect;Landroidx/compose/ui/graphics/Path$Direction;ILjava/lang/Object;)V",
            .null :: .i32 mask :: dir :: .heapRef rectAddr :: .heapRef pathAddr :: rest =>
          match st.jvmHeap.readField? (.heapRef rectAddr) "left",
                st.jvmHeap.readField? (.heapRef rectAddr) "top",
                st.jvmHeap.readField? (.heapRef rectAddr) "right",
                st.jvmHeap.readField? (.heapRef rectAddr) "bottom",
                st.jvmHeap.readField? (.heapRef pathAddr) "rectCount" with
          | some l, some t, some r, some b, some (.i32 cnt) =>
            let effDir : FwVal := if (mask &&& 2) != 0 then .str "CounterClockwise" else dir
            let jh1 := st.jvmHeap.writeField pathAddr "rectCount" (.i32 (cnt + 1))
            let jh2 := jh1.writeField pathAddr "lastRect" (.heapRef rectAddr)
            let jh3 := jh2.writeField pathAddr "lastRectLeft" l
            let jh4 := jh3.writeField pathAddr "lastRectTop" t
            let jh5 := jh4.writeField pathAddr "lastRectRight" r
            let jh6 := jh5.writeField pathAddr "lastRectBottom" b
            let jh7 := jh6.writeField pathAddr "lastDirection" effDir
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh7 })
          | _, _, _, _, _ => .inr none
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "toString", "()Ljava/lang/String;", .str s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | _, _, _ => .inr none
      | "kotlin/Result" =>
        match method, desc, st.stack with
        | "unbox-impl", "()Ljava/lang/Object;", .heapRef addr :: rest =>
          match st.jvmHeap.readField? (.heapRef addr) "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, desc, st.stack with
        | "getEmpty", "()Ljava/lang/Object;", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match runInvokeInterface st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/ui/window/WindowState" =>
        match method, desc, st.stack with
        | "getPlacement", "()Landroidx/compose/ui/window/WindowPlacement;",
            .heapRef wsAddr :: rest =>
          match st.jvmHeap.readField? (.heapRef wsAddr) "placement" with
          | some p => .inl (some { st with pc := st.pc + 1, stack := p :: rest })
          | none => .inr none
        | "setPlacement", "(Landroidx/compose/ui/window/WindowPlacement;)V",
            p :: .heapRef wsAddr :: rest =>
          let jh' := st.jvmHeap.writeField wsAddr "placement" p
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "kotlinx/coroutines/Deferred" =>
        match method, desc, st.stack with
        | "await", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: .heapRef dAddr :: rest =>
          if st.heap.awaitSuspends then
            .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
          else
            match st.jvmHeap.readField? (.heapRef dAddr) "value" with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
        | _, _, _ => .inr none
      | "dev/zacsweers/metro/Provider" =>
        match method, desc, st.stack with
        | "invoke", "()Ljava/lang/Object;", .ext (.provider pid) :: rest =>
          match fwLookupProvider st.heap.providerValues pid with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/platform/WindowInfo" =>
        match method, desc, st.stack with
        | "getContainerSize-YbymL2g", "()J", .heapRef wiAddr :: rest =>
          match st.jvmHeap.readField? (.heapRef wiAddr) "containerSize" with
          | some sz => .inl (some { st with pc := st.pc + 1, stack := sz :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/runtime/State" =>
        match method, desc, st.stack with
        | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
          match st.jvmHeap.readField? (.heapRef addr) "value" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/runtime/Composer" =>
        match method, desc, st.stack with
        | "consume", "(Landroidx/compose/runtime/CompositionLocal;)Ljava/lang/Object;",
            .ext .localWindowInfo :: .ext (.composer _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.consumedWindowInfo :: rest })
        | "changed", "(Ljava/lang/Object;)Z", _ :: .ext (.composer _) :: rest =>
          let v : UInt32 := if st.heap.windowInfoChanged then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | "rememberedValue", "()Ljava/lang/Object;", .ext (.composer _) :: rest =>
          let idx := st.heap.slotCursor
          let v := st.heap.rememberSlots.getD idx (.ext .composerEmpty)
          let hp' := { st.heap with slotCursor := idx + 1 }
          .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := hp' })
        | "updateRememberedValue", "(Ljava/lang/Object;)V", v :: .ext (.composer _) :: rest =>
          let idx := st.heap.slotCursor - 1
          let hp' := { st.heap with rememberSlots := fwListSet st.heap.rememberSlots idx v }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/FullscreenModeManager" =>
        match method, desc, st.stack with
        | "requestEnterFullscreenMode", "()Lkotlinx/coroutines/Deferred;",
            .ext (.abstractManager _) :: rest =>
          match st.heap.abstractEnterDeferred with
          | some d => .inl (some { st with pc := st.pc + 1, stack := d :: rest })
          | none => .inr none
        | "requestExitFullscreenMode", "()Lkotlinx/coroutines/Deferred;",
            .ext (.abstractManager _) :: rest =>
          match st.heap.abstractExitDeferred with
          | some d => .inl (some { st with pc := st.pc + 1, stack := d :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeDynamic st bsm _target _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match st.stack with
      | windowInfo :: rest =>
        let (addr, jh') :=
          st.jvmHeap.allocFast (.instance "kotlin/jvm/functions/Function0" [("windowInfo", windowInfo)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
      | _ => .inr none
    | _ => .inr none

/-- Tier 0 hooks: external/runtime calls only. -/
private def fwHooks0 : Jvm.JvmHooks FwExt FwHeap := fwMkHooks

/-- Tier 1 dispatch: leaf constructors, `DesktopFullscreenModeManager` interface methods,
and `DerivedSnapshotState.getValue()` executing `LocalWindowShape_nonAndroidKt.currentWindowShape$lambda$0$0`. -/
private def fwDispatchTier1Special (st : FwState) (cls method desc : String) :
    Option (Option FwState ⊕ Option FwVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager" =>
    match method, desc, st.stack with
    | "<init>", "(Landroidx/compose/ui/window/WindowState;)V", ws :: thisRef :: rest =>
      fwCallVoid fwHooks0 15 DesktopFullscreenModeManager_init_prog
        [(0, thisRef), (1, ws)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", wp :: thisRef :: rest =>
      fwCallVoid fwHooks0 15 DesktopFullscreenModeManager_MetroFactory_init_prog
        [(0, thisRef), (1, wp)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", thisRef :: rest =>
      fwCallVoid fwHooks0 10 DesktopFullscreenModeManager_MetroFactory_Companion_init_prog
        [(0, thisRef)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$enterFullscreenMode$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: thisRef :: rest =>
      fwCallVoid fwHooks0 10 FullscreenModeManagerKt_enterFullscreenMode_1_init_prog
        [(0, thisRef), (1, cont)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt$exitFullscreenMode$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: thisRef :: rest =>
      fwCallVoid fwHooks0 10 FullscreenModeManagerKt_exitFullscreenMode_1_init_prog
        [(0, thisRef), (1, cont)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt$currentWindowShape$1$1" =>
    match method, desc, st.stack with
    | "<init>", "(Landroidx/compose/runtime/State;)V", stateRef :: thisRef :: rest =>
      fwCallVoid fwHooks0 15 LocalWindowShape_nonAndroidKt_currentWindowShape_1_1_init_prog
        [(0, thisRef), (1, stateRef)] st rest
    | _, _, _ => none
  | _ => none

private def fwDispatchTier1Interface (st : FwState) (cls method desc : String) :
    Option (Option FwState ⊕ Option FwVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/FullscreenModeManager" =>
    match method, desc, st.stack with
    | "requestEnterFullscreenMode", "()Lkotlinx/coroutines/Deferred;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager" _) =>
        fwCallVal fwHooks0 40 DesktopFullscreenModeManager_requestEnterFullscreenMode_prog
          [(0, .heapRef addr)] st rest
      | _ => none
    | "requestExitFullscreenMode", "()Lkotlinx/coroutines/Deferred;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager" _) =>
        fwCallVal fwHooks0 40 DesktopFullscreenModeManager_requestExitFullscreenMode_prog
          [(0, .heapRef addr)] st rest
      | _ => none
    | _, _, _ => none
  | "androidx/compose/runtime/State" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/compose/runtime/DerivedSnapshotState" _) =>
        match st.jvmHeap.readField? (.heapRef addr) "calculation" with
        | some (.heapRef fnAddr) =>
          match st.jvmHeap.readField? (.heapRef fnAddr) "windowInfo" with
          | some wi =>
            fwCallVal fwHooks0 35 LocalWindowShape_nonAndroidKt_currentWindowShape_lambda_0_0_prog
              [(0, wi)] st rest
          | none => some (.inr none)
        | _ => some (.inr none)
      | _ => none
    | _, _, _ => none
  | _ => none

/-- Tier 1 hooks: leaf constructors, `DesktopFullscreenModeManager` requests, and derived state evaluation. -/
private def fwHooks1 : Jvm.JvmHooks FwExt FwHeap :=
  fwMkHooks (runInvokeSpecial := fwDispatchTier1Special)
            (runInvokeInterface := fwDispatchTier1Interface)

/-- Tier 1b dispatch: synthetic `DefaultConstructorMarker` constructors, `FullscreenModeManagerKt`
top-level suspend functions, and `LocalWindowShape_nonAndroidKt.currentWindowShape$lambda$1`. -/
private def fwDispatchTier1bSpecial (st : FwState) (cls method desc : String) :
    Option (Option FwState ⊕ Option FwVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: wp :: thisRef :: rest =>
      fwCallVoid fwHooks1 15 DesktopFullscreenModeManager_MetroFactory_init_1_prog
        [(0, thisRef), (1, wp), (2, marker)] st rest
    | _, _, _ => fwDispatchTier1Special st cls method desc
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: thisRef :: rest =>
      fwCallVoid fwHooks1 15 DesktopFullscreenModeManager_MetroFactory_Companion_init_1_prog
        [(0, thisRef), (1, marker)] st rest
    | _, _, _ => fwDispatchTier1Special st cls method desc
  | _ => fwDispatchTier1Special st cls method desc

private def fwDispatchTier1bStatic (st : FwState) (cls method desc : String) :
    Option (Option FwState ⊕ Option FwVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/FullscreenModeManagerKt" =>
    match method, desc, st.stack with
    | "enterFullscreenMode",
        "(Lcom/alexvanyo/composelife/ui/util/FullscreenModeManager;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: mgr :: rest =>
      fwCallVal fwHooks1 60 FullscreenModeManagerKt_enterFullscreenMode_prog
        [(0, mgr), (1, cont)] st rest
    | "exitFullscreenMode",
        "(Lcom/alexvanyo/composelife/ui/util/FullscreenModeManager;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: mgr :: rest =>
      fwCallVal fwHooks1 60 FullscreenModeManagerKt_exitFullscreenMode_prog
        [(0, mgr), (1, cont)] st rest
    | _, _, _ => none
  | "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt" =>
    match method, desc, st.stack with
    | "currentWindowShape$lambda$1",
        "(Landroidx/compose/runtime/State;)Landroidx/compose/ui/graphics/Path;",
        stateRef :: rest =>
      fwCallVal fwHooks1 25 LocalWindowShape_nonAndroidKt_currentWindowShape_lambda_1_prog
        [(0, stateRef)] st rest
    | _, _, _ => none
  | _ => none

private def fwHooks1b : Jvm.JvmHooks FwExt FwHeap :=
  fwMkHooks (runInvokeSpecial := fwDispatchTier1bSpecial)
            (runInvokeStatic := fwDispatchTier1bStatic)
            (runInvokeInterface := fwDispatchTier1Interface)

/-- Tier 2 dispatch: `access$currentWindowShape$lambda$1` and `MetroFactory$Companion.{create,newInstance}`. -/
private def fwDispatchTier2Static (st : FwState) (cls method desc : String) :
    Option (Option FwState ⊕ Option FwVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt" =>
    match method, desc, st.stack with
    | "access$currentWindowShape$lambda$1",
        "(Landroidx/compose/runtime/State;)Landroidx/compose/ui/graphics/Path;",
        stateRef :: rest =>
      fwCallVal fwHooks1b 15 LocalWindowShape_nonAndroidKt_access_currentWindowShape_lambda_1_prog
        [(0, stateRef)] st rest
    | _, _, _ => fwDispatchTier1bStatic st cls method desc
  | _ => fwDispatchTier1bStatic st cls method desc

private def fwDispatchTier2Virtual (st : FwState) (cls method desc : String) :
    Option (Option FwState ⊕ Option FwVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory;",
        wp :: compRef :: rest =>
      fwCallVal fwHooks1b 25 DesktopFullscreenModeManager_MetroFactory_Companion_create_prog
        [(0, compRef), (1, wp)] st rest
    | "newInstance",
        "(Landroidx/compose/ui/window/WindowState;)Lcom/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager;",
        ws :: compRef :: rest =>
      fwCallVal fwHooks1b 25 DesktopFullscreenModeManager_MetroFactory_Companion_newInstance_prog
        [(0, compRef), (1, ws)] st rest
    | _, _, _ => none
  | _ => none

private def fwHooks2 : Jvm.JvmHooks FwExt FwHeap :=
  fwMkHooks (runInvokeSpecial := fwDispatchTier1bSpecial)
            (runInvokeStatic := fwDispatchTier2Static)
            (runInvokeVirtual := fwDispatchTier2Virtual)
            (runInvokeInterface := fwDispatchTier1Interface)

/-- Tier 3 dispatch: synthetic `MetroFactory.invoke()Object` bridge to typed `invoke()`. -/
private def fwDispatchTier3Virtual (st : FwState) (cls method desc : String) :
    Option (Option FwState ⊕ Option FwVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager;",
        thisRef :: rest =>
      fwCallVal fwHooks2 30 DesktopFullscreenModeManager_MetroFactory_invoke_prog
        [(0, thisRef)] st rest
    | _, _, _ => fwDispatchTier2Virtual st cls method desc
  | _ => fwDispatchTier2Virtual st cls method desc

private def fwHooks3 : Jvm.JvmHooks FwExt FwHeap :=
  fwMkHooks (runInvokeSpecial := fwDispatchTier1bSpecial)
            (runInvokeStatic := fwDispatchTier2Static)
            (runInvokeVirtual := fwDispatchTier3Virtual)
            (runInvokeInterface := fwDispatchTier1Interface)

local instance : Jvm.HasDefaultIsZero fwHooks0 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero fwHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero fwHooks1b := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero fwHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero fwHooks3 := ⟨rfl⟩

/-- Forwarding bridge hooks for Metro `$jd` / `DefaultImpls` binding bridges. -/
private def fwBridgeHooks0 : Jvm.JvmHooks FwExt FwHeap :=
  { fwHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, desc, st.stack with
        | "bindsAsFullscreenModeManager",
            "(Lcom/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager;)Lcom/alexvanyo/composelife/ui/util/FullscreenModeManager;",
            inst :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := inst :: rest })
        | _, _, _ => fwHooks0.stepInvokeSpecial st cls method desc
      | _ => fwHooks0.stepInvokeSpecial st cls method desc }

private def fwBridgeHooks : Jvm.JvmHooks FwExt FwHeap :=
  { fwBridgeHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014" =>
        match method, desc, st.stack with
        | "access$bindsAsFullscreenModeManager$jd",
            "(Lcom/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014;Lcom/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager;)Lcom/alexvanyo/composelife/ui/util/FullscreenModeManager;",
            inst :: recv :: rest =>
          (fwCallVal fwBridgeHooks0 10
            DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsFullscreenModeManager_jd_prog
            [(0, recv), (1, inst)] st rest).getD (.inr none)
        | _, _, _ => fwBridgeHooks0.stepInvokeStatic st cls method desc
      | _ => fwBridgeHooks0.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero fwBridgeHooks0 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero fwBridgeHooks := ⟨rfl⟩

/-- Throw hooks executing the real lifted `MetroContribution.bindsAsFullscreenModeManager` /
`access$bindsAsFullscreenModeManager$jd` bytecode to propagate `IllegalStateException("Never called")`. -/
private def fwThrowOnBindsAsSpecial : Jvm.JvmThrowHook FwExt FwHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokespecial
        "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "bindsAsFullscreenModeManager" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers fwHooks0 [] (fun _ _ => none) 20
          DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsFullscreenModeManager_prog
          (fwInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

private def fwThrowOnBindsAsAccessStatic : Jvm.JvmThrowHook FwExt FwHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokestatic
        "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroContributionToComalexvanyocomposelifescopesuiScopeh3014"
        "access$bindsAsFullscreenModeManager$jd" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers fwHooks0 [] fwThrowOnBindsAsSpecial 20
          DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsFullscreenModeManager_jd_prog
          (fwInitState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-! ### Section 1: `DesktopFullscreenModeManager` Core Behavior (6 methods) -/

theorem desktopFullscreenModeManager_clinit_equiv (hp : FwHeap) :
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 5 DesktopFullscreenModeManager_clinit_prog
        (fwInitState [] hp {}) = some (.unit, endSt) := by
  jvm_prove

theorem desktopFullscreenModeManager_init_equiv (hp : FwHeap) (ws : FwVal) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsDesktopManager []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 10 DesktopFullscreenModeManager_init_prog
        (fwInitState [(0, .heapRef 0), (1, ws)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "windowState" = some ws := by
  jvm_prove

/-- On desktop, `DesktopFullscreenModeManager.isImmersive` is always `false` (`0`),
regardless of whether `windowState` is null or in any `WindowPlacement`. -/
theorem desktopFullscreenModeManager_isImmersive_always_false (hp : FwHeap) (ws : FwVal) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [("windowState", ws)]] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 10 DesktopFullscreenModeManager_isImmersive_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.i32 0, endSt) := by
  jvm_prove

/-- `DesktopFullscreenModeManager.isFullscreen` returns `false` (`0`) when `windowState == null`. -/
theorem desktopFullscreenModeManager_isFullscreen_null_false (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [("windowState", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 20 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.i32 0, endSt) := by
  jvm_prove

/-- `DesktopFullscreenModeManager.isFullscreen` returns `true` (`1`) if and only if
`windowState.placement == WindowPlacement.Fullscreen`, for every `FwWindowPlacement`. -/
theorem desktopFullscreenModeManager_isFullscreen_reflects_placement
    (hp : FwHeap) (p : FwWindowPlacement) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) =
        some (.i32 (if p == .fullscreen then 1 else 0), endSt) := by
  cases p <;> jvm_prove

/-- When `windowState == null`, `requestEnterFullscreenMode()` returns a `CompletableDeferred`
wrapping a boxed `Result.failure(IllegalStateException("No window state to control"))`. -/
theorem desktopFullscreenModeManager_requestEnterFullscreenMode_null_fails (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [("windowState", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestEnterFullscreenMode_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "value" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "exception" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" = some (.str "No window state to control") := by
  jvm_prove

/-- When `windowState != null`, `requestEnterFullscreenMode()` transitions `windowState.placement`
to `WindowPlacement.Fullscreen`, returns `CompletableDeferred(Result.success(Unit))`,
and `isFullscreen` immediately observes `1` (`true`). -/
theorem desktopFullscreenModeManager_requestEnterFullscreenMode_transitions_to_fullscreen
    (hp : FwHeap) (p : FwWindowPlacement) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
        ] }
    ∃ endSt endSt2,
      Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestEnterFullscreenMode_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .fullscreen)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.ext .unitObj) ∧
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] endSt.heap endSt.jvmHeap) = some (.i32 1, endSt2) := by
  have h1 :
      let jh0 : Jvm.JvmHeap FwExt :=
        { objects := #[
            .instance fwClsDesktopManager [("windowState", .heapRef 1)],
            .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
          ] }
      ∃ endSt,
        Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestEnterFullscreenMode_prog
          (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 3, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "placement" =
          some (.ext (.windowPlacement .fullscreen)) ∧
        endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.heapRef 2) ∧
        endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.ext .unitObj) := by
    cases p <;> jvm_prove
  obtain ⟨endSt, hrun, hpl, hv3, hv2⟩ := h1
  have hend : endSt = fwResState (Jvm.runJvmRes fwHooks0 35
      DesktopFullscreenModeManager_requestEnterFullscreenMode_prog
      (fwInitState [(0, .heapRef 0)] hp
        { objects := #[
            .instance fwClsDesktopManager [("windowState", .heapRef 1)],
            .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
          ] })) := by rw [hrun]; rfl
  have h2 : ∃ endSt2,
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] endSt.heap endSt.jvmHeap) = some (.i32 1, endSt2) := by
    rw [hend]
    cases p <;> jvm_prove
  obtain ⟨endSt2, hfs⟩ := h2
  exact ⟨endSt, endSt2, hrun, hpl, hv3, hv2, hfs⟩

/-- When `windowState == null`, `requestExitFullscreenMode()` returns a `CompletableDeferred`
wrapping a boxed `Result.failure(IllegalStateException("No window state to control"))`. -/
theorem desktopFullscreenModeManager_requestExitFullscreenMode_null_fails (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [("windowState", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestExitFullscreenMode_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "value" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "exception" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" = some (.str "No window state to control") := by
  jvm_prove

/-- When `windowState != null`, `requestExitFullscreenMode()` transitions `windowState.placement`
to `WindowPlacement.Floating`, returns `CompletableDeferred(Result.success(Unit))`,
and `isFullscreen` immediately observes `0` (`false`). -/
theorem desktopFullscreenModeManager_requestExitFullscreenMode_transitions_to_floating
    (hp : FwHeap) (p : FwWindowPlacement) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
        ] }
    ∃ endSt endSt2,
      Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestExitFullscreenMode_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .floating)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.ext .unitObj) ∧
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] endSt.heap endSt.jvmHeap) = some (.i32 0, endSt2) := by
  have h1 :
      let jh0 : Jvm.JvmHeap FwExt :=
        { objects := #[
            .instance fwClsDesktopManager [("windowState", .heapRef 1)],
            .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
          ] }
      ∃ endSt,
        Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestExitFullscreenMode_prog
          (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 3, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "placement" =
          some (.ext (.windowPlacement .floating)) ∧
        endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.heapRef 2) ∧
        endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.ext .unitObj) := by
    cases p <;> jvm_prove
  obtain ⟨endSt, hrun, hpl, hv3, hv2⟩ := h1
  have hend : endSt = fwResState (Jvm.runJvmRes fwHooks0 35
      DesktopFullscreenModeManager_requestExitFullscreenMode_prog
      (fwInitState [(0, .heapRef 0)] hp
        { objects := #[
            .instance fwClsDesktopManager [("windowState", .heapRef 1)],
            .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
          ] })) := by rw [hrun]; rfl
  have h2 : ∃ endSt2,
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] endSt.heap endSt.jvmHeap) = some (.i32 0, endSt2) := by
    rw [hend]
    cases p <;> jvm_prove
  obtain ⟨endSt2, hfs⟩ := h2
  exact ⟨endSt, endSt2, hrun, hpl, hv3, hv2, hfs⟩

/-- Full state-machine round-trip: `Floating` → `requestEnterFullscreenMode` → `Fullscreen` (`isFullscreen = 1`)
→ `requestExitFullscreenMode` → `Floating` (`isFullscreen = 0`), with `isImmersive = 0` throughout. -/
theorem desktopFullscreenModeManager_enter_then_exit_roundtrip (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState"
            [("placement", .ext (.windowPlacement .floating))]
        ] }
    ∃ s1 s2 s3 s4 s5,
      Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestEnterFullscreenMode_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 3, s1) ∧
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] s1.heap s1.jvmHeap) = some (.i32 1, s2) ∧
      Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestExitFullscreenMode_prog
        (fwInitState [(0, .heapRef 0)] s2.heap s2.jvmHeap) = some (.heapRef 5, s3) ∧
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] s3.heap s3.jvmHeap) = some (.i32 0, s4) ∧
      Jvm.runJvmRes fwHooks0 10 DesktopFullscreenModeManager_isImmersive_prog
        (fwInitState [(0, .heapRef 0)] s4.heap s4.jvmHeap) = some (.i32 0, s5) ∧
      s3.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .floating)) := by
  obtain ⟨s1, s2, h1, _, _, _, h2⟩ :=
    desktopFullscreenModeManager_requestEnterFullscreenMode_transitions_to_fullscreen hp .floating
  have hs1 : s1 = fwResState (Jvm.runJvmRes fwHooks0 35
      DesktopFullscreenModeManager_requestEnterFullscreenMode_prog
      (fwInitState [(0, .heapRef 0)] hp
        { objects := #[
            .instance fwClsDesktopManager [("windowState", .heapRef 1)],
            .instance "androidx/compose/ui/window/WindowState"
              [("placement", .ext (.windowPlacement .floating))]
          ] })) := by rw [h1]; rfl
  have hs2 : s2 = fwResState (Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
      (fwInitState [(0, .heapRef 0)] s1.heap s1.jvmHeap)) := by rw [h2]; rfl
  have h3ex : ∃ s3,
      Jvm.runJvmRes fwHooks0 35 DesktopFullscreenModeManager_requestExitFullscreenMode_prog
        (fwInitState [(0, .heapRef 0)] s2.heap s2.jvmHeap) = some (.heapRef 5, s3) ∧
      s3.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .floating)) := by
    rw [hs2, hs1]; jvm_prove
  obtain ⟨s3, h3, hpl⟩ := h3ex
  have hs3 : s3 = fwResState (Jvm.runJvmRes fwHooks0 35
      DesktopFullscreenModeManager_requestExitFullscreenMode_prog
      (fwInitState [(0, .heapRef 0)] s2.heap s2.jvmHeap)) := by rw [h3]; rfl
  have h4ex : ∃ s4,
      Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
        (fwInitState [(0, .heapRef 0)] s3.heap s3.jvmHeap) = some (.i32 0, s4) := by
    rw [hs3, hs2, hs1]; jvm_prove
  obtain ⟨s4, h4⟩ := h4ex
  have hs4 : s4 = fwResState (Jvm.runJvmRes fwHooks0 25 DesktopFullscreenModeManager_isFullscreen_prog
      (fwInitState [(0, .heapRef 0)] s3.heap s3.jvmHeap)) := by rw [h4]; rfl
  have h5ex : ∃ s5,
      Jvm.runJvmRes fwHooks0 10 DesktopFullscreenModeManager_isImmersive_prog
        (fwInitState [(0, .heapRef 0)] s4.heap s4.jvmHeap) = some (.i32 0, s5) := by
    rw [hs4, hs3, hs2, hs1]; jvm_prove
  obtain ⟨s5, h5⟩ := h5ex
  exact ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, hpl⟩

/-! ### Section 2: `FullscreenModeManagerKt` Suspend Extensions & Continuations (6 methods) -/

theorem fullscreenModeManagerKt_enterFullscreenMode_1_init_equiv (hp : FwHeap) (cid : Nat) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsEnterCont []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 10 FullscreenModeManagerKt_enterFullscreenMode_1_init_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation cid)) := by
  jvm_prove

theorem fullscreenModeManagerKt_exitFullscreenMode_1_init_equiv (hp : FwHeap) (cid : Nat) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsExitCont []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 10 FullscreenModeManagerKt_exitFullscreenMode_1_init_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation cid)) := by
  jvm_prove

/-- End-to-end `FullscreenModeManager.enterFullscreenMode()` on `DesktopFullscreenModeManager`
with a `WindowState`: sets placement to `Fullscreen`, awaits the `CompletableDeferred`,
and returns unboxed `Unit` (`Result.success(Unit)`). -/
theorem fullscreenModeManagerKt_enterFullscreenMode_desktop_immediate_success
    (cid : Nat) (p : FwWindowPlacement) :
    let hp : FwHeap := { awaitSuspends := false }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 60 FullscreenModeManagerKt_enterFullscreenMode_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .fullscreen)) := by
  cases p <;> jvm_prove

/-- End-to-end `FullscreenModeManager.enterFullscreenMode()` on `DesktopFullscreenModeManager(null)`:
returns unboxed `Result$Failure(IllegalStateException("No window state to control"))`. -/
theorem fullscreenModeManagerKt_enterFullscreenMode_desktop_null_failure (cid : Nat) :
    let hp : FwHeap := { awaitSuspends := false }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [("windowState", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 60 FullscreenModeManagerKt_enterFullscreenMode_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "exception" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" = some (.str "No window state to control") := by
  jvm_prove

/-- When `Deferred.await` suspends, `enterFullscreenMode` allocates `$enterFullscreenMode$1`
with `label = 1` and returns `COROUTINE_SUSPENDED`. -/
theorem fullscreenModeManagerKt_enterFullscreenMode_suspends (cid : Nat) :
    let hp : FwHeap := { awaitSuspends := true }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState"
            [("placement", .ext (.windowPlacement .floating))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 60 FullscreenModeManagerKt_enterFullscreenMode_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .fullscreen)) := by
  jvm_prove

/-- Resuming `$enterFullscreenMode$1` via `invokeSuspend(Result.box(Unit))` sets `result`,
sets high-bit `0x80000000` on `label`, re-enters `enterFullscreenMode`, clears high-bit to `label = 1`,
unboxes `Result`, and re-boxes it in `invokeSuspend`. -/
theorem fullscreenModeManagerKt_enterFullscreenMode_1_invokeSuspend_resumes (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsEnterCont [("label", .i32 1), ("result", .null), ("L$0", .null)],
          .instance "kotlin/Result" [("value", .ext .unitObj)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1b 30 FullscreenModeManagerKt_enterFullscreenMode_1_invokeSuspend_prog
        (fwInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.ext .unitObj) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) := by
  jvm_prove

/-- Invalid coroutine `label = 2` in `enterFullscreenMode` throws `IllegalStateException`. -/
theorem fullscreenModeManagerKt_enterFullscreenMode_invalid_label_throws (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsEnterCont [("label", .i32 2147483650), ("result", .null), ("L$0", .null)]
        ] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers fwHooks1 [] (fun _ _ => none) 60
        FullscreenModeManagerKt_enterFullscreenMode_prog
        (fwInitState [(0, .null), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  refine ⟨1, ?_⟩
  jvm_prove

/-- End-to-end `FullscreenModeManager.exitFullscreenMode()` on `DesktopFullscreenModeManager`
with a `WindowState`: sets placement to `Floating`, awaits the `CompletableDeferred`,
and returns unboxed `Unit` (`Result.success(Unit)`). -/
theorem fullscreenModeManagerKt_exitFullscreenMode_desktop_immediate_success
    (cid : Nat) (p : FwWindowPlacement) :
    let hp : FwHeap := { awaitSuspends := false }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 60 FullscreenModeManagerKt_exitFullscreenMode_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .floating)) := by
  cases p <;> jvm_prove

/-- End-to-end `FullscreenModeManager.exitFullscreenMode()` on `DesktopFullscreenModeManager(null)`:
returns unboxed `Result$Failure(IllegalStateException("No window state to control"))`. -/
theorem fullscreenModeManagerKt_exitFullscreenMode_desktop_null_failure (cid : Nat) :
    let hp : FwHeap := { awaitSuspends := false }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [("windowState", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 60 FullscreenModeManagerKt_exitFullscreenMode_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "exception" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" = some (.str "No window state to control") := by
  jvm_prove

/-- When `Deferred.await` suspends, `exitFullscreenMode` allocates `$exitFullscreenMode$1`
with `label = 1` and returns `COROUTINE_SUSPENDED`. -/
theorem fullscreenModeManagerKt_exitFullscreenMode_suspends (cid : Nat) :
    let hp : FwHeap := { awaitSuspends := true }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsDesktopManager [("windowState", .heapRef 1)],
          .instance "androidx/compose/ui/window/WindowState"
            [("placement", .ext (.windowPlacement .fullscreen))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 60 FullscreenModeManagerKt_exitFullscreenMode_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.continuation cid))] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "placement" =
        some (.ext (.windowPlacement .floating)) := by
  jvm_prove

/-- Resuming `$exitFullscreenMode$1` via `invokeSuspend(Result.box(Unit))` re-enters
`exitFullscreenMode` at `label = 1` and returns the re-boxed `Result`. -/
theorem fullscreenModeManagerKt_exitFullscreenMode_1_invokeSuspend_resumes (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsExitCont [("label", .i32 1), ("result", .null), ("L$0", .null)],
          .instance "kotlin/Result" [("value", .ext .unitObj)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1b 30 FullscreenModeManagerKt_exitFullscreenMode_1_invokeSuspend_prog
        (fwInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.ext .unitObj) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) := by
  jvm_prove

/-- Invalid coroutine `label = 2` in `exitFullscreenMode` throws `IllegalStateException`. -/
theorem fullscreenModeManagerKt_exitFullscreenMode_invalid_label_throws (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsExitCont [("label", .i32 2147483650), ("result", .null), ("L$0", .null)]
        ] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers fwHooks1 [] (fun _ _ => none) 60
        FullscreenModeManagerKt_exitFullscreenMode_prog
        (fwInitState [(0, .null), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  refine ⟨1, ?_⟩
  jvm_prove

/-! ### Section 3: `DesktopFullscreenModeManager` Metro DI Factory, Contribution & Hint (15 methods) -/

theorem desktopFullscreenModeManager_metroFactory_companion_init_equiv (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 10 DesktopFullscreenModeManager_MetroFactory_Companion_init_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_companion_init_1_equiv (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 10 DesktopFullscreenModeManager_MetroFactory_Companion_init_1_prog
        (fwInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_init_equiv (hp : FwHeap) (pid : Nat) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsMetroFactory []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 15 DesktopFullscreenModeManager_MetroFactory_init_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.provider pid))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "windowState" = some (.ext (.provider pid)) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_init_1_equiv (hp : FwHeap) (pid : Nat) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsMetroFactory []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1 15 DesktopFullscreenModeManager_MetroFactory_init_1_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.provider pid)), (2, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "windowState" = some (.ext (.provider pid)) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_clinit_equiv (hp : FwHeap) :
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 20 DesktopFullscreenModeManager_MetroFactory_clinit_prog
        (fwInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? fwClsMetroFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? fwClsMetroFactory "$stable" = some (.i32 8) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_companion_create_equiv
    (hp : FwHeap) (pid : Nat) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1b 20 DesktopFullscreenModeManager_MetroFactory_Companion_create_prog
        (fwInitState [(0, .heapRef 0), (1, .ext (.provider pid))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "windowState" = some (.ext (.provider pid)) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_companion_newInstance_equiv
    (hp : FwHeap) (ws : FwVal) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsMetroFactoryCompanion []] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1b 20 DesktopFullscreenModeManager_MetroFactory_Companion_newInstance_prog
        (fwInitState [(0, .heapRef 0), (1, ws)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "windowState" = some ws := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_create_equiv (hp : FwHeap) (pid : Nat) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsMetroFactoryCompanion []]
        statics := [(fwClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 20 DesktopFullscreenModeManager_MetroFactory_create_prog
        (fwInitState [(0, .ext (.provider pid))] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "windowState" = some (.ext (.provider pid)) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_newInstance_equiv (hp : FwHeap) (ws : FwVal) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsMetroFactoryCompanion []]
        statics := [(fwClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 20 DesktopFullscreenModeManager_MetroFactory_newInstance_prog
        (fwInitState [(0, ws)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "windowState" = some ws := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_invoke_equiv (p : FwWindowPlacement) :
    let hp : FwHeap := { providerValues := [(0, .heapRef 2)] }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsMetroFactoryCompanion [],
          .instance fwClsMetroFactory [("windowState", .ext (.provider 0))],
          .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
        ]
        statics := [(fwClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 25 DesktopFullscreenModeManager_MetroFactory_invoke_prog
        (fwInitState [(0, .heapRef 1)] hp jh0) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "windowState" = some (.heapRef 2) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_invoke_null_windowState_equiv :
    let hp : FwHeap := { providerValues := [(0, .null)] }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsMetroFactoryCompanion [],
          .instance fwClsMetroFactory [("windowState", .ext (.provider 0))]
        ]
        statics := [(fwClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 25 DesktopFullscreenModeManager_MetroFactory_invoke_prog
        (fwInitState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "windowState" = some .null := by
  jvm_prove

theorem desktopFullscreenModeManager_metroFactory_invoke_1_equiv (p : FwWindowPlacement) :
    let hp : FwHeap := { providerValues := [(0, .heapRef 2)] }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsMetroFactoryCompanion [],
          .instance fwClsMetroFactory [("windowState", .ext (.provider 0))],
          .instance "androidx/compose/ui/window/WindowState" [("placement", .ext (.windowPlacement p))]
        ]
        statics := [(fwClsMetroFactory, "Companion", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks3 20 DesktopFullscreenModeManager_MetroFactory_invoke_1_prog
        (fwInitState [(0, .heapRef 1)] hp jh0) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "windowState" = some (.heapRef 2) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroContribution_bindsAs_throws (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers fwHooks0 [] (fun _ _ => none) 20
        DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_bindsAsFullscreenModeManager_prog
        (fwInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopFullscreenModeManager_metroContribution_access_bindsAs_jd_forwards (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes fwBridgeHooks 10
        DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsFullscreenModeManager_jd_prog
        (fwInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroContribution_access_bindsAs_jd_throws (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers fwHooks0 [] fwThrowOnBindsAsSpecial 15
        DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_access_bindsAsFullscreenModeManager_jd_prog
        (fwInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem desktopFullscreenModeManager_metroContribution_defaultImpls_bindsAs_forwards (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [], .instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes fwBridgeHooks 15
        DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsFullscreenModeManager_prog
        (fwInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem desktopFullscreenModeManager_metroContribution_defaultImpls_bindsAs_throws (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[.instance fwClsDesktopManager [], .instance "java/lang/Object" []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers fwHooks0 [] fwThrowOnBindsAsAccessStatic 20
        DesktopFullscreenModeManager_MetroContributionToComalexvanyocomposelifescopesuiScopeh3014_DefaultImpls_bindsAsFullscreenModeManager_prog
        (fwInitState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨2, ?_⟩
  jvm_prove

theorem metroHint_desktopFullscreenModeManager_uiScope_throws (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt := { objects := #[.instance fwClsDesktopManager []] }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers fwHooks0 [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeUiUtilDesktopFullscreenModeManagerCom_alexvanyo_composelife_scopes_UiScopeKt_com_alexvanyo_composelife_scopes_UiScope_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef exAddr) "message" = some (.str "Never called") := by
  refine ⟨1, ?_⟩
  jvm_prove

/-! ### Section 4: `WindowShape` & `LocalWindowShape_nonAndroidKt` (6 methods) -/

/-- `currentWindowShape$lambda$0$0(windowInfo)` constructs an exact rectangular `Path`
matching `(0, 0, width, height)` for arbitrary viewport dimensions `(w, h : UInt32)`. -/
theorem localWindowShape_lambda_0_0_rect_path_bounds (hp : FwHeap) (w h : UInt32) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance "androidx/compose/ui/platform/WindowInfo"
            [("containerSize", .i64 (packIntSize w h))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 30 LocalWindowShape_nonAndroidKt_currentWindowShape_lambda_0_0_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "rectCount" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "lastRectLeft" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "lastRectTop" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "lastRectRight" = some (.f32 (Jvm.i32ToFloat32 w)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "lastRectBottom" = some (.f32 (Jvm.i32ToFloat32 h)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "lastDirection" = some (.str "CounterClockwise") := by
  have hraw :
      let jh0 : Jvm.JvmHeap FwExt :=
        { objects := #[
            .instance "androidx/compose/ui/platform/WindowInfo"
              [("containerSize", .i64 (packIntSize w h))]
          ] }
      ∃ endSt,
        Jvm.runJvmRes fwHooks0 30 LocalWindowShape_nonAndroidKt_currentWindowShape_lambda_0_0_prog
          (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "rectCount" = some (.i32 1) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "lastRectLeft" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "lastRectTop" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "lastRectRight" =
          some (.f32 (Jvm.i32ToFloat32 ((packIntSize w h >>> 32).toUInt32))) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "lastRectBottom" =
          some (.f32 (Jvm.i32ToFloat32 ((packIntSize w h).toUInt32))) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "lastDirection" = some (.str "CounterClockwise") := by
    jvm_prove
  simpa [unpackIntSize_width, unpackIntSize_height] using hraw

theorem localWindowShape_lambda_1_reads_path_state (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance "androidx/compose/runtime/State" [("value", .heapRef 1)],
          .instance "androidx/compose/ui/graphics/Path" [("rectCount", .i32 1)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 20 LocalWindowShape_nonAndroidKt_currentWindowShape_lambda_1_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) := by
  jvm_prove

theorem localWindowShape_access_lambda_1_forwards (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance "androidx/compose/runtime/State" [("value", .heapRef 1)],
          .instance "androidx/compose/ui/graphics/Path" [("rectCount", .i32 1)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks1b 15 LocalWindowShape_nonAndroidKt_access_currentWindowShape_lambda_1_prog
        (fwInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) := by
  jvm_prove

theorem localWindowShape_1_1_init_stores_delegate (hp : FwHeap) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance fwClsWindowShapeImpl [],
          .instance "androidx/compose/runtime/State" []
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks0 15 LocalWindowShape_nonAndroidKt_currentWindowShape_1_1_init_prog
        (fwInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$path$delegate" = some (.heapRef 1) := by
  jvm_prove

/-- `LocalWindowShape_nonAndroidKt$currentWindowShape$1$1.getPath()` executes the full
delegation chain (`access$currentWindowShape$lambda$1` → `currentWindowShape$lambda$1` →
`DerivedSnapshotState.getValue()` → `currentWindowShape$lambda$0$0`) and returns an exact
rectangular `Path` matching viewport bounds `(0, 0, w, h)` for arbitrary `(w, h : UInt32)`. -/
theorem localWindowShape_1_1_getPath_returns_exact_viewport_rect (hp : FwHeap) (w h : UInt32) :
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance "androidx/compose/ui/platform/WindowInfo"
            [("containerSize", .i64 (packIntSize w h))],
          .instance "kotlin/jvm/functions/Function0" [("windowInfo", .heapRef 0)],
          .instance "androidx/compose/runtime/DerivedSnapshotState" [("calculation", .heapRef 1)],
          .instance fwClsWindowShapeImpl [("$path$delegate", .heapRef 2)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 20 LocalWindowShape_nonAndroidKt_currentWindowShape_1_1_getPath_prog
        (fwInitState [(0, .heapRef 3)] hp jh0) = some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "rectCount" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "lastRectLeft" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "lastRectTop" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "lastRectRight" = some (.f32 (Jvm.i32ToFloat32 w)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "lastRectBottom" = some (.f32 (Jvm.i32ToFloat32 h)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "lastDirection" = some (.str "CounterClockwise") := by
  have hraw :
      let jh0 : Jvm.JvmHeap FwExt :=
        { objects := #[
            .instance "androidx/compose/ui/platform/WindowInfo"
              [("containerSize", .i64 (packIntSize w h))],
            .instance "kotlin/jvm/functions/Function0" [("windowInfo", .heapRef 0)],
            .instance "androidx/compose/runtime/DerivedSnapshotState" [("calculation", .heapRef 1)],
            .instance fwClsWindowShapeImpl [("$path$delegate", .heapRef 2)]
          ] }
      ∃ endSt,
        Jvm.runJvmRes fwHooks2 20 LocalWindowShape_nonAndroidKt_currentWindowShape_1_1_getPath_prog
          (fwInitState [(0, .heapRef 3)] hp jh0) = some (.heapRef 4, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "rectCount" = some (.i32 1) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "lastRectLeft" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "lastRectTop" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "lastRectRight" =
          some (.f32 (Jvm.i32ToFloat32 ((packIntSize w h >>> 32).toUInt32))) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "lastRectBottom" =
          some (.f32 (Jvm.i32ToFloat32 ((packIntSize w h).toUInt32))) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "lastDirection" = some (.str "CounterClockwise") := by
    jvm_prove
  simpa [unpackIntSize_width, unpackIntSize_height] using hraw

/-- Cold composition of `LocalWindowShape_nonAndroidKt.currentWindowShape(composer, 0)` consumes
`LocalWindowInfo`, remembers `derivedStateOf` in slot 0 and `$currentWindowShape$1$1` in slot 1,
and calling `getPath()` on the returned `WindowShape` produces the exact rectangular `Path`
for `(0, 0, w, h)`. -/
theorem localWindowShape_currentWindowShape_cold_and_getPath (w h : UInt32) :
    let hp : FwHeap :=
      { consumedWindowInfo := .heapRef 0
        windowInfoChanged := false
        traceInProgress := false
        rememberSlots := [.ext .composerEmpty, .ext .composerEmpty]
        slotCursor := 0 }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance "androidx/compose/ui/platform/WindowInfo"
            [("containerSize", .i64 (packIntSize w h))]
        ] }
    ∃ endSt pathSt,
      Jvm.runJvmRes fwHooks2 140 LocalWindowShape_nonAndroidKt_currentWindowShape_prog
        (fwInitState [(0, .ext (.composer 0)), (1, .i32 0)] hp jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.heap.rememberSlots = [.heapRef 2, .heapRef 3] ∧
      endSt.jvmHeap.readField? (.heapRef 3) "$path$delegate" = some (.heapRef 2) ∧
      Jvm.runJvmRes fwHooks2 20 LocalWindowShape_nonAndroidKt_currentWindowShape_1_1_getPath_prog
        (fwInitState [(0, .heapRef 3)] endSt.heap endSt.jvmHeap) =
        some (.heapRef 4, pathSt) ∧
      pathSt.jvmHeap.readField? (.heapRef 4) "rectCount" = some (.i32 1) ∧
      pathSt.jvmHeap.readField? (.heapRef 4) "lastRectLeft" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
      pathSt.jvmHeap.readField? (.heapRef 4) "lastRectTop" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
      pathSt.jvmHeap.readField? (.heapRef 4) "lastRectRight" = some (.f32 (Jvm.i32ToFloat32 w)) ∧
      pathSt.jvmHeap.readField? (.heapRef 4) "lastRectBottom" = some (.f32 (Jvm.i32ToFloat32 h)) ∧
      pathSt.jvmHeap.readField? (.heapRef 4) "lastDirection" = some (.str "CounterClockwise") := by
  have hcomp :
      let hp : FwHeap :=
        { consumedWindowInfo := .heapRef 0
          windowInfoChanged := false
          traceInProgress := false
          rememberSlots := [.ext .composerEmpty, .ext .composerEmpty]
          slotCursor := 0 }
      let jh0 : Jvm.JvmHeap FwExt :=
        { objects := #[
            .instance "androidx/compose/ui/platform/WindowInfo"
              [("containerSize", .i64 (packIntSize w h))]
          ] }
      ∃ endSt,
        Jvm.runJvmRes fwHooks2 140 LocalWindowShape_nonAndroidKt_currentWindowShape_prog
          (fwInitState [(0, .ext (.composer 0)), (1, .i32 0)] hp jh0) =
          some (.heapRef 3, endSt) ∧
        endSt.heap.rememberSlots = [.heapRef 2, .heapRef 3] ∧
        endSt.jvmHeap.readField? (.heapRef 3) "$path$delegate" = some (.heapRef 2) := by
    jvm_prove
  obtain ⟨endSt, h1, hslots, hdel⟩ := hcomp
  have hend : endSt = fwResState (Jvm.runJvmRes fwHooks2 140
      LocalWindowShape_nonAndroidKt_currentWindowShape_prog
      (fwInitState [(0, .ext (.composer 0)), (1, .i32 0)]
        { consumedWindowInfo := .heapRef 0
          windowInfoChanged := false
          traceInProgress := false
          rememberSlots := [.ext .composerEmpty, .ext .composerEmpty]
          slotCursor := 0 }
        { objects := #[
            .instance "androidx/compose/ui/platform/WindowInfo"
              [("containerSize", .i64 (packIntSize w h))]
          ] })) := by rw [h1]; rfl
  have hpath :
      ∃ pathSt,
        Jvm.runJvmRes fwHooks2 20 LocalWindowShape_nonAndroidKt_currentWindowShape_1_1_getPath_prog
          (fwInitState [(0, .heapRef 3)] endSt.heap endSt.jvmHeap) =
          some (.heapRef 4, pathSt) ∧
        pathSt.jvmHeap.readField? (.heapRef 4) "rectCount" = some (.i32 1) ∧
        pathSt.jvmHeap.readField? (.heapRef 4) "lastRectLeft" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
        pathSt.jvmHeap.readField? (.heapRef 4) "lastRectTop" = some (.f32 (Jvm.i32ToFloat32 0)) ∧
        pathSt.jvmHeap.readField? (.heapRef 4) "lastRectRight" =
          some (.f32 (Jvm.i32ToFloat32 ((packIntSize w h >>> 32).toUInt32))) ∧
        pathSt.jvmHeap.readField? (.heapRef 4) "lastRectBottom" =
          some (.f32 (Jvm.i32ToFloat32 ((packIntSize w h).toUInt32))) ∧
        pathSt.jvmHeap.readField? (.heapRef 4) "lastDirection" = some (.str "CounterClockwise") := by
    rw [hend]
    jvm_prove
  obtain ⟨pathSt, hp1, hrc, hl, ht, hr, hb, hd⟩ := hpath
  rw [unpackIntSize_width] at hr
  rw [unpackIntSize_height] at hb
  exact ⟨endSt, pathSt, h1, hslots, hdel, hp1, hrc, hl, ht, hr, hb, hd⟩

/-- Warm recomposition of `currentWindowShape` with unchanged `windowInfo` reuses both
remembered slots without allocating new objects. -/
theorem localWindowShape_currentWindowShape_warm_recomposition (w h : UInt32) :
    let hp : FwHeap :=
      { consumedWindowInfo := .heapRef 0
        windowInfoChanged := false
        traceInProgress := false
        rememberSlots := [.heapRef 2, .heapRef 3]
        slotCursor := 0 }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance "androidx/compose/ui/platform/WindowInfo"
            [("containerSize", .i64 (packIntSize w h))],
          .instance "kotlin/jvm/functions/Function0" [("windowInfo", .heapRef 0)],
          .instance "androidx/compose/runtime/DerivedSnapshotState" [("calculation", .heapRef 1)],
          .instance fwClsWindowShapeImpl [("$path$delegate", .heapRef 2)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 140 LocalWindowShape_nonAndroidKt_currentWindowShape_prog
        (fwInitState [(0, .ext (.composer 0)), (1, .i32 0)] hp jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.objects.size = 4 ∧
      endSt.heap.rememberSlots = [.heapRef 2, .heapRef 3] := by
  jvm_prove

/-- When `windowInfo` changes (`Composer.changed(windowInfo) == true`), `currentWindowShape`
recreates slot 0's `derivedStateOf` for the new `WindowInfo` and balances tracing when active. -/
theorem localWindowShape_currentWindowShape_changed_windowInfo_and_tracing (w h : UInt32) :
    let hp : FwHeap :=
      { consumedWindowInfo := .heapRef 0
        windowInfoChanged := true
        traceInProgress := true
        rememberSlots := [.heapRef 2, .heapRef 3]
        slotCursor := 0 }
    let jh0 : Jvm.JvmHeap FwExt :=
      { objects := #[
          .instance "androidx/compose/ui/platform/WindowInfo"
            [("containerSize", .i64 (packIntSize w h))],
          .instance "kotlin/jvm/functions/Function0" [("windowInfo", .heapRef 0)],
          .instance "androidx/compose/runtime/DerivedSnapshotState" [("calculation", .heapRef 1)],
          .instance fwClsWindowShapeImpl [("$path$delegate", .heapRef 2)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes fwHooks2 140 LocalWindowShape_nonAndroidKt_currentWindowShape_prog
        (fwInitState [(0, .ext (.composer 0)), (1, .i32 0)] hp jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.heap.rememberSlots = [.heapRef 5, .heapRef 3] ∧
      endSt.heap.traceStartCount = 1 ∧
      endSt.heap.traceEndCount = 1 := by
  jvm_prove

/-- On non-Android/desktop, `WindowInsets.Companion.isImeAnimating` always returns `false` (`0`)
    for both tracing-disabled and tracing-enabled compositions, balancing trace events cleanly. -/
theorem windowInsetsExtensions_nonAndroid_isImeAnimating_equiv (changed : UInt32) :
    (let hp0 : FwHeap := { traceInProgress := false }
     ∃ endSt,
       Jvm.runJvmRes fwHooks2 30 WindowInsetsExtensions_nonAndroidKt_isImeAnimating_prog
         (fwInitState [(0, .heapRef 0), (1, .ext (.composer 0)), (2, .i32 changed)] hp0 {}) =
         some (.i32 0, endSt) ∧
       endSt.heap.traceStartCount = 0 ∧
       endSt.heap.traceEndCount = 0) ∧
    (let hp1 : FwHeap := { traceInProgress := true }
     ∃ endSt,
       Jvm.runJvmRes fwHooks2 30 WindowInsetsExtensions_nonAndroidKt_isImeAnimating_prog
         (fwInitState [(0, .heapRef 0), (1, .ext (.composer 0)), (2, .i32 changed)] hp1 {}) =
         some (.i32 0, endSt) ∧
       endSt.heap.traceStartCount = 1 ∧
       endSt.heap.traceEndCount = 1) := by
  jvm_prove

end UiCommon.KotlinJvmVerification
