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
# Formal JVM Bytecode Verification of `CellWindowImplKt` & Inner Classes

Covers all 47 lifted JVM programs across 7 classes:
1. `CellWindowImplKt` (28 methods: `CellWindowImpl`, `rememberOnGesture`, `isEditable`,
   `getSelectionCellState`, `CellWindowViewportVectorConverter` lambdas + `<clinit>`,
   all Compose/semantics/disposable/gesture lambdas, and synthetic access bridges)
2. `CellWindowImplKt$CellWindowImpl$2$2$2$2$1` (3 methods: `<init>`, `invoke`, bridge `invoke`)
3. `CellWindowImplKt$CellWindowImpl$2$navigableModifier$2$1` (5 methods)
4. `CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1` (2 methods)
5. `CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1$1` (5 methods)
6. `CellWindowImplKt$CellWindowImpl__2aneaI$lambda$3$0$$inlined$onDispose$1` (2 methods)
7. `CellWindowImplKt$CellWindowImpl__2aneaI$lambda$7$1$0$$inlined$onDispose$1` (2 methods)
-/

private abbrev cwiClsKt : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImplKt"
private abbrev cwiClsViewport : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
private abbrev cwiClsFnRef : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$2$2$2$1"
private abbrev cwiClsNav21 : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$2$1"
private abbrev cwiClsNav31 : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1"
private abbrev cwiClsNav311 : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1$1"
private abbrev cwiClsDisp3 : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl__2aneaI$lambda$3$0$$inlined$onDispose$1"
private abbrev cwiClsDisp7 : String :=
  "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl__2aneaI$lambda$7$1$0$$inlined$onDispose$1"

/-- Pack two `Float32` values into a Compose `Offset` `UInt64` matching JVM `i2l`/shift/mask. -/
private def cwiPackOffsetF32 (fx fy : Float32) : UInt64 :=
  ((UInt64.ofBitVec (fx.toBits.toBitVec.signExtend 64)) <<< (32 : UInt64)) |||
    ((UInt64.ofBitVec (fy.toBits.toBitVec.signExtend 64)) &&& (4294967295 : UInt64))

private def cwiOffsetPlus (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  ((ax + bx).toBits.toUInt64 <<< 32) ||| (ay + by_).toBits.toUInt64

private def cwiOffsetMinus (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  ((ax - bx).toBits.toUInt64 <<< 32) ||| (ay - by_).toBits.toUInt64

private def cwiOffsetTimes (a : UInt64) (s : Float32) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  ((ax * s).toBits.toUInt64 <<< 32) ||| (ay * s).toBits.toUInt64

private def cwiOffsetDiv (a : UInt64) (s : Float32) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  ((ax / s).toBits.toUInt64 <<< 32) ||| (ay / s).toBits.toUInt64

inductive CwiExt where
  | composer
  | composerCompanion
  | composerEmpty
  | applier
  | compLocalMap
  | uiNodeCompanion
  | alignCompanion
  | alignVal
  | boxScope
  | measurePolicy
  | modCompanion
  | offsetCompanion
  | ptrTypeCompanion
  | ptrEventTypeCompanion
  | localDensity
  | density (pxPerDp : Float32)
  | scopeUpdate
  | unitObj
  | coroSuspended
  | coroContext (active : Bool)
  | continuation (id : Nat)
  | nicCtx
  | icCtx
  | prefsHolder
  | prefs (touchPan stylusPan mousePan : Bool)
  | toolPan
  | toolOther
  | parser
  | selOverlayCtx
  | modifier (tags : List String)
  | boxConstraintsScope (maxW maxH : UInt32) (maxWDp maxHDp : Float32)
  | golState (csId : Nat)
  | cellState (id : Nat)
  | cellWindow
  | uiStateThumb (cfgKind : Nat) -- 0=Fixed, 1=Navigable, 2=Tracking
  | uiStateInteractable (cfgKind : Nat)
  | uiStateMutable (cfgKind : Nat) (editable : Bool)
  | uiStateUnknown
  | interState (cfgKind : Nat)
  | cfgFixed
  | cfgNavigable
  | cfgTracking (isSnapZero : Bool)
  | vpState (off : UInt64) (scale : Float32)
  | mutVpState (id : Nat)
  | trackVpState
  | viewport (off : UInt64) (scale : Float32)
  | animVec3 (v1 v2 v3 : Float32)
  | twoWayConverter
  | snapSpec (delay : UInt32)
  | springSpec
  | isEditableFn (res : Bool)
  | onGestureFn
  | stateBox (slotId : Nat)
  | mutState (slotId : Nat)
  | boxedOffset (off : UInt64)
  | boxedFloat (f : Float32)
  | ptrType (code : UInt32)
  | ptrSet (sz : Nat)
  | syncList (ids : List Nat)
  | syncIter (ids : List Nat)
  | dispScope
  | semReceiver
  | selNoSelection
  | selFixedBox (id : Nat)
  | selTransientBox
  | selSelection (csId : Nat)
  | selUnknown
  | sessionVal (id : Nat)
  | ptrInputScope
  | awaitPtrScope
  | ptrEvent (evType : UInt32) (changes : List (UInt64 × UInt64))
  | ptrChangeList (changes : List (UInt64 × UInt64))
  | ptrChangeIter (changes : List (UInt64 × UInt64))
  | ptrChange (pos : UInt64) (scrollDelta : UInt64)
  | lambda (tag : String)
  | composableLambda
  deriving Repr, Inhabited

abbrev CwiVal := Jvm.JvmVal CwiExt

structure CwiHeap where
  shouldExecute : Bool := true
  inserting : Bool := true
  mutVpOff : UInt64 := 0
  mutVpScale : Float32 := 1.0
  syncedCount : Nat := 0
  dispEffectCount : Nat := 0
  boxWithConstraintsCalls : Nat := 0
  nicCalls : Nat := 0
  icCalls : Nat := 0
  selOverlayCalls : Nat := 0
  updateScopeCalls : Nat := 0
  recomposeCalls : Nat := 0
  setSelectionCalls : Nat := 0
  semAxisCount : Nat := 0
  semScrollByCount : Nat := 0
  semScrollToIdxCount : Nat := 0
  detectTransformCalls : Nat := 0
  detectTransformSuspends : Bool := false
  awaitScopeSuspends : Bool := false
  awaitEventSuspends : Bool := false
  awaitEventsLeft : List CwiVal := []
  onGestureCalls : Nat := 0
  lastGestureZoom : Option Float32 := none
  stateVals : List (Nat × CwiVal) := []
  deriving Inhabited

abbrev CwiState := Jvm.JvmState CwiExt CwiHeap

def initCwiState (slots : List (Nat × CwiVal))
    (hp : CwiHeap := {}) (jh : Jvm.JvmHeap CwiExt := {}) : CwiState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def cwiReadSlot (hp : CwiHeap) (slotId : Nat) : Option CwiVal :=
  match hp.stateVals.find? (fun p => p.1 == slotId) with
  | some (_, v) => some v
  | none => none

private def cwiWriteSlot (hp : CwiHeap) (slotId : Nat) (v : CwiVal) : CwiHeap :=
  { hp with stateVals := (slotId, v) :: hp.stateVals }

private def cwiBeqRefExt : CwiExt → CwiExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | .toolPan, .toolPan => some true
  | .toolPan, .toolOther => some false
  | .toolOther, .toolPan => some false
  | .selNoSelection, .selNoSelection => some true
  | .selNoSelection, _ => some false
  | _, .selNoSelection => some false
  | _, _ => none

private def cwiIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "androidx/compose/runtime/DisposableEffectResult" =>
    subCls == cwiClsDisp3 || subCls == cwiClsDisp7
  | "androidx/compose/ui/input/pointer/PointerInputEventHandler" =>
    subCls == cwiClsNav21 || subCls == cwiClsNav31
  | "kotlin/jvm/functions/Function2" => subCls == cwiClsNav311
  | "kotlin/coroutines/Continuation" => subCls == cwiClsNav311
  | "kotlin/reflect/KFunction" => subCls == cwiClsFnRef
  | "kotlin/jvm/functions/Function1" => subCls == cwiClsFnRef
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def cwiCheckInstanceOf (cls : String) (e : CwiExt) : Bool :=
  match cls, e with
  | "androidx/compose/runtime/Applier", .applier => true
  | "androidx/compose/animation/core/SnapSpec", .snapSpec _ => true
  | "androidx/compose/ui/input/pointer/PointerType", .ptrType _ => true
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed", .cfgFixed => true
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable", .cfgNavigable => true
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking", .cfgTracking _ => true
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState", .uiStateThumb _ => true
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState", .uiStateInteractable _ => true
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$ThumbnailState", .uiStateThumb _ => true
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$ImmutableCellWindowUiState$InteractableState", .uiStateInteractable _ => true
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$MutableState", .uiStateMutable _ _ => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox", .selFixedBox _ => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox", .selTransientBox => true
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection", .selSelection _ => true
  | _, _ => false

private def cwiCheckCast (cls : String) (v : CwiVal) : Option CwiVal :=
  match cls, v with
  | "androidx/compose/ui/Modifier", .ext .modCompanion => some (.ext (.modifier ["Companion"]))
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
  | "androidx/compose/foundation/layout/BoxScope", .ext .boxScope => some v
  | "androidx/compose/runtime/CompositionLocal", .ext .localDensity => some v
  | "androidx/compose/ui/unit/Density", .ext (.density _) => some v
  | "androidx/compose/runtime/State", .ext (.mutState _) => some v
  | "androidx/compose/runtime/State", .ext (.stateBox _) => some v
  | "androidx/compose/runtime/MutableState", .ext (.mutState _) => some v
  | "androidx/compose/animation/core/AnimationSpec", .ext (.snapSpec _) => some v
  | "androidx/compose/animation/core/AnimationSpec", .ext .springSpec => some v
  | "androidx/compose/animation/core/SnapSpec", .ext (.snapSpec _) => some v
  | "androidx/compose/ui/input/pointer/AwaitPointerEventScope", .ext .awaitPtrScope => some v
  | "androidx/compose/ui/input/pointer/PointerEvent", .ext (.ptrEvent _ _) => some v
  | "androidx/compose/ui/input/pointer/PointerInputChange", .ext (.ptrChange _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState", .ext (.uiStateMutable _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState", .ext (.uiStateThumb _) => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState", .ext (.uiStateInteractable _) => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$MutableState", .ext (.uiStateMutable _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", .ext (.viewport _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", .heapRef _ => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewportState", .ext (.mutVpState _) => some v
  | "com/alexvanyo/composelife/ui/cells/CellWindowViewportState", .ext (.vpState _ _) => some v
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState", .ext (.mutVpState _) => some v
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed", .ext .cfgFixed => some v
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable", .ext .cfgNavigable => some v
  | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking", .ext (.cfgTracking _) => some v
  | "com/alexvanyo/composelife/ui/cells/SelectionState", .ext .selNoSelection => some v
  | "com/alexvanyo/composelife/ui/cells/SelectionState", .ext (.selFixedBox _) => some v
  | "com/alexvanyo/composelife/ui/cells/SelectionState", .ext .selTransientBox => some v
  | "com/alexvanyo/composelife/ui/cells/SelectionState", .ext (.selSelection _) => some v
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox", .ext (.selFixedBox _) => some v
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection", .ext (.selSelection _) => some v
  | "java/lang/Iterable", .ext (.syncList _) => some v
  | "java/lang/Iterable", .ext (.ptrChangeList _) => some v
  | "java/util/Collection", .ext (.ptrChangeList _) => some v
  | "java/lang/Number", .ext (.boxedFloat _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlin/coroutines/Continuation", .heapRef _ => some v
  | "kotlin/jvm/functions/Function1", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function1", .heapRef _ => some v
  | "kotlin/jvm/functions/Function2", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function3", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function3", .ext .composableLambda => some v
  | "kotlin/jvm/functions/Function4", .ext (.lambda _) => some v
  | "kotlin/jvm/functions/Function4", .ext .onGestureFn => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def cwiCfgOf (k : Nat) : CwiExt :=
  match k with
  | 0 => .cfgFixed
  | 1 => .cfgNavigable
  | _ => .cfgTracking true

private def cwiBeqExt : CwiExt → CwiExt → Bool
  | .toolPan, .toolPan => true
  | .toolOther, .toolOther => true
  | .selNoSelection, .selNoSelection => true
  | .selFixedBox a, .selFixedBox b => a == b
  | .selTransientBox, .selTransientBox => true
  | .selSelection a, .selSelection b => a == b
  | .selUnknown, .selUnknown => true
  | _, _ => false

private def cwiMkHooks
    (runInvokeStatic : CwiState → String → String → String →
      Option (Option CwiState ⊕ Option CwiVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : CwiState → String → String → String →
      Option (Option CwiState ⊕ Option CwiVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : CwiState → String → String → String →
      Option (Option CwiState ⊕ Option CwiVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks CwiExt CwiHeap where
  beqExt := cwiBeqExt
  beqRefExt := cwiBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := cwiIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf cwiCheckInstanceOf
  checkCast := cwiCheckCast
  resolveStatic st cls field _desc :=
    if field == "$stable" then some (.i32 0)
    else
      match cls with
      | "androidx/compose/runtime/Composer" =>
        match field with | "Companion" => some (.ext .composerCompanion) | _ => none
      | "androidx/compose/ui/Modifier" =>
        match field with | "Companion" => some (.ext .modCompanion) | _ => none
      | "androidx/compose/ui/Alignment" =>
        match field with | "Companion" => some (.ext .alignCompanion) | _ => none
      | "androidx/compose/ui/node/ComposeUiNode" =>
        match field with | "Companion" => some (.ext .uiNodeCompanion) | _ => none
      | "androidx/compose/foundation/layout/BoxScopeInstance" =>
        match field with | "INSTANCE" => some (.ext .boxScope) | _ => none
      | "androidx/compose/ui/geometry/Offset" =>
        match field with | "Companion" => some (.ext .offsetCompanion) | _ => none
      | "androidx/compose/ui/input/pointer/PointerType" =>
        match field with | "Companion" => some (.ext .ptrTypeCompanion) | _ => none
      | "androidx/compose/ui/input/pointer/PointerEventType" =>
        match field with | "Companion" => some (.ext .ptrEventTypeCompanion) | _ => none
      | "com/alexvanyo/composelife/preferences/ToolConfig$Pan" =>
        match field with | "INSTANCE" => some (.ext .toolPan) | _ => none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
        match field with | "INSTANCE" => some (.ext .selNoSelection) | _ => none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" =>
        match field with | "CellWindowViewportVectorConverter" => some (.ext .twoWayConverter) | _ => none
      | "kotlin/Unit" =>
        match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
      | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsm _name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      match st.stack with
      -- CellWindowImpl$lambda$8 (12 args above ScopeUpdateScope)
      | .i32 _ :: .i32 _ :: _ :: .i32 _ :: .i64 _ :: .f32 _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ext .scopeUpdate :: _ =>
        Jvm.stepInvokeDynamicPopN st 12 (fun _ => .ext (.lambda "l12"))
      -- CellWindowImpl$lambda$7 (10 args above Composer/BoxWithConstraints)
      | .i32 _ :: .ext .icCtx :: .ext .nicCtx :: .ext .selOverlayCtx :: _ :: .ext (.mutState _) ::
        .ext (.ptrSet _) :: .i64 _ :: .f32 _ :: _ :: _ =>
        Jvm.stepInvokeDynamicPopN st 10 (fun _ => .ext (.lambda "l10"))
      -- rememberOnGesture$lambda$0$0 (3 args: mutVpState, Float, Long)
      | .i64 _ :: .f32 _ :: .ext (.mutVpState _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda "l3"))
      -- lambda$7$1$0 (2 args: syncList, viewport)
      | .ext (.viewport _ _) :: .ext (.syncList _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda "l2"))
      -- lambda$7$4$0 (2 args: viewport, mutVpState)
      | .ext (.mutVpState _) :: .ext (.viewport _ _) :: _ =>
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda "l2"))
      -- 1-arg captures
      | .ext (.mutState _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "l1"))
      | .ext (.stateBox _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "l1"))
      | .ext (.viewport _ _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "l1"))
      | .ext (.mutVpState _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "l1"))
      | .ext (.uiStateMutable _ _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda "l1"))
      -- 0-arg lambdas
      | _ => Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lambda "l0"))
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match method with
      | "checkNotNullParameter" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "sourceInformation" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "sourceInformationMarkerStart" =>
        match st.stack with
        | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "sourceInformationMarkerEnd" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "isTraceInProgress" =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: st.stack })
      | "updateChangedFlags" =>
        match st.stack with
        | .i32 f :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 f :: rest })
        | _ => .inr none
      | "getCOROUTINE_SUSPENDED" =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroSuspended :: st.stack })
      | "throwOnFailure" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "wrapContinuation" =>
        match st.stack with
        | cont :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
        | _ => .inr none
      | _ =>
        match cls with
        | "java/lang/Float" =>
          match method, st.stack with
          | "valueOf", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
          | _, _ => .inr none
        | "kotlin/coroutines/jvm/internal/Boxing" =>
          match method, st.stack with
          | "boxFloat", .f32 f :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
          | _, _ => .inr none
        | "java/lang/Long" =>
          match method, st.stack with
          | "hashCode", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
          | _, _ => .inr none
        | "java/lang/Math" =>
          match method, st.stack with
          | "ceil", .f64 d :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .f64 d :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/geometry/Offset" =>
          match method, st.stack with
          | "constructor-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | "box-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset v) :: rest })
          | "plus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (cwiOffsetPlus a b) :: rest })
          | "minus-MK-Hz9U", .i64 b :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (cwiOffsetMinus a b) :: rest })
          | "times-tuRUvjQ", .f32 s :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (cwiOffsetTimes a s) :: rest })
          | "div-tuRUvjQ", .f32 s :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (cwiOffsetDiv a s) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/Dp" =>
          match method, st.stack with
          | "constructor-impl", .f32 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/IntOffset" =>
          match method, st.stack with
          | "constructor-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | "getX-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
          | "getY-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
          | "plus-qkQi6aY", .i64 b :: .i64 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (a + b) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/IntSize" =>
          match method, st.stack with
          | "constructor-impl", .i64 v :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/IntRectKt" =>
          match method, st.stack with
          | "IntRect-VbeCjmY", .i64 _ :: .i64 _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .cellWindow :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/unit/Constraints" =>
          match method, st.stack with
          | "getMaxWidth-impl", .i64 c :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (c >>> 32).toUInt32 :: rest })
          | "getMaxHeight-impl", .i64 c :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 c.toUInt32 :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/geometry/GeometryExtensionsKt" =>
          match method, st.stack with
          | "floor-k-4lQ0M", .i64 _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/geometry/OffsetExtensionsKt" =>
          match method, st.stack with
          | "toRingOffset", .i32 idx :: rest =>
            let packed := (idx.toUInt64 <<< 32) ||| idx.toUInt64
            .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/model/CellStateKt" =>
          match method with
          | "emptyCellState" =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState 0) :: st.stack })
          | _ => .inr none
        | "com/alexvanyo/composelife/model/CellWindow" =>
          match method, st.stack with
          | "constructor-impl", cw :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := cw :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/CellWindowKt" =>
          match method, st.stack with
          | "getSelectedCellState", .ext (.selFixedBox boxId) :: .ext (.cellState csId) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState (csId + boxId)) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt" =>
          match method, st.stack with
          | "getOffset", .ext (.mutVpState _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.mutVpOff :: rest })
          | "getScale", .ext (.mutVpState _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .f32 st.heap.mutVpScale :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/input/pointer/PointerType" =>
          match method, st.stack with
          | "box-impl", .i32 c :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrType c) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/input/pointer/PointerEventType" =>
          match method, st.stack with
          | "equals-impl0", .i32 b :: .i32 a :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/input/pointer/AwaitPointerEventScope" =>
          match method, st.stack with
          | "awaitPointerEvent$default", _ :: _ :: _ :: _ :: _ :: rest =>
            if st.heap.awaitEventSuspends then
              .inl (some { st with pc := st.pc + 1, stack := .ext .coroSuspended :: rest })
            else
              match st.heap.awaitEventsLeft with
              | ev :: evRest =>
                .inl (some { st with
                  pc := st.pc + 1, stack := ev :: rest,
                  heap := { st.heap with awaitEventsLeft := evRest } })
              | [] =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .coroSuspended :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/input/pointer/SuspendingPointerInputFilterKt" =>
          match method, st.stack with
          | "pointerInput", _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["pointerInput"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/semantics/SemanticsModifierKt" =>
          match method, st.stack with
          | "semantics$default", _ :: _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["semantics"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/semantics/SemanticsPropertiesKt" =>
          match method, st.stack with
          | "setHorizontalScrollAxisRange", _ :: .ext .semReceiver :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with semAxisCount := st.heap.semAxisCount + 1 } })
          | "setVerticalScrollAxisRange", _ :: .ext .semReceiver :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with semAxisCount := st.heap.semAxisCount + 1 } })
          | "scrollBy$default", _ :: _ :: _ :: _ :: .ext .semReceiver :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with semScrollByCount := st.heap.semScrollByCount + 1 } })
          | "scrollToIndex$default", _ :: _ :: _ :: _ :: .ext .semReceiver :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with semScrollToIdxCount := st.heap.semScrollToIdxCount + 1 } })
          | _, _ => .inr none
        | "androidx/compose/ui/platform/CompositionLocalsKt" =>
          match method with
          | "getLocalDensity" =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .localDensity :: st.stack })
          | _ => .inr none
        | "androidx/compose/runtime/SnapshotStateKt" =>
          match method, st.stack with
          | "mutableStateOf$default", _ :: _ :: _ :: initVal :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := .ext (.mutState 0) :: rest,
              heap := cwiWriteSlot st.heap 0 initVal })
          | "rememberUpdatedState", _ :: _ :: v :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := .ext (.stateBox 1) :: rest,
              heap := cwiWriteSlot st.heap 1 v })
          | _, _ => .inr none
        | "androidx/compose/runtime/EffectsKt" =>
          match method, st.stack with
          | "DisposableEffect", _ :: _ :: _ :: _ :: rest =>
            if desc == "(Ljava/lang/Object;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)V" then
              .inl (some { st with
                pc := st.pc + 1, stack := rest,
                heap := { st.heap with dispEffectCount := st.heap.dispEffectCount + 1 } })
            else match rest with
              | _ :: rest2 =>
                .inl (some { st with
                  pc := st.pc + 1, stack := rest2,
                  heap := { st.heap with dispEffectCount := st.heap.dispEffectCount + 1 } })
              | _ => .inr none
          | _, _ => .inr none
        | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
          match method, st.stack with
          | "rememberComposableLambda", _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .composableLambda :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/BoxWithConstraintsKt" =>
          match method, st.stack with
          | "BoxWithConstraints", _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with boxWithConstraintsCalls := st.heap.boxWithConstraintsCalls + 1 } })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/BoxKt" =>
          match method, st.stack with
          | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/SizeKt" =>
          match method, st.stack with
          | "fillMaxSize$default", _ :: _ :: _ :: .ext (.modifier tags) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["fillMaxSize"])) :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/ComposablesKt" =>
          match method, st.stack with
          | "getCurrentCompositeKeyHashCode", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 1 :: rest })
          | "invalidApplier", rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "androidx/compose/ui/ComposedModifierKt" =>
          match method, st.stack with
          | "materializeModifier", m :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := m :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/Updater" =>
          match method, st.stack with
          | "constructor-impl", c :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := c :: rest })
          | "set-impl", _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | "reconcile-impl", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest })
          | _, _ => .inr none
        | "androidx/compose/animation/core/AnimationSpecKt" =>
          match method, st.stack with
          | "spring$default", _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .springSpec :: rest })
          | "snap$default", _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.snapSpec 0) :: rest })
          | _, _ => .inr none
        | "androidx/compose/animation/core/AnimationVectorsKt" =>
          match method, st.stack with
          | "AnimationVector", .f32 v3 :: .f32 v2 :: .f32 v1 :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.animVec3 v1 v2 v3) :: rest })
          | _, _ => .inr none
        | "androidx/compose/animation/core/VectorConvertersKt" =>
          match method, st.stack with
          | "TwoWayConverter", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .twoWayConverter :: rest })
          | _, _ => .inr none
        | "androidx/compose/animation/core/AnimateAsStateKt" =>
          match method, st.stack with
          | "animateValueAsState", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: tv :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := .ext (.stateBox 2) :: rest,
              heap := cwiWriteSlot st.heap 2 tv })
          | _, _ => .inr none
        | "kotlin/collections/SetsKt" =>
          match method, st.stack with
          | "setOfNotNull", .heapRef arrAddr :: rest =>
            let sz := match st.jvmHeap.objects[arrAddr]? with
              | some (.objArray _ elems) => elems.size
              | _ => 0
            .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrSet sz) :: rest })
          | _, _ => .inr none
        | "kotlin/collections/CollectionsKt" =>
          match method, st.stack with
          | "first", .ext (.ptrChangeList ((pos, sd) :: _)) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrChange pos sd) :: rest })
          | _, _ => .inr none
        | "kotlinx/coroutines/JobKt" =>
          match method, st.stack with
          | "isActive", .ext (.coroContext active) :: rest =>
            let stillActive := active && (!st.heap.awaitEventsLeft.isEmpty || st.heap.awaitEventSuspends)
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if stillActive then 1 else 0) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt" =>
          match method, st.stack with
          | "detectTransformGestures$default", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            let res := if st.heap.detectTransformSuspends then .ext .coroSuspended else .ext .unitObj
            .inl (some { st with
              pc := st.pc + 1, stack := res :: rest,
              heap := { st.heap with detectTransformCalls := st.heap.detectTransformCalls + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" =>
          match method, st.stack with
          | "NonInteractableCells-obcjm7k", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with nicCalls := st.heap.nicCalls + 1 } })
          | "InteractableCells--pZOy9I", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with icCalls := st.heap.icCalls + 1 } })
          | "SelectionOverlay-Dwb_CSg", _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with selOverlayCalls := st.heap.selOverlayCalls + 1 } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt" =>
          match method, st.stack with
          | "CellWindowImpl-_2aneaI",
            _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with
              pc := st.pc + 1, stack := rest,
              heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 } })
          | "CellWindowImpl__2aneaI$lambda$7$0", .ext (.stateBox sid) :: rest =>
            match cwiReadSlot st.heap sid with
            | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
            | none => .inr none
          | "CellWindowImpl__2aneaI$lambda$1", .ext (.mutState sid) :: rest =>
            let b := match cwiReadSlot st.heap sid with
              | some (.boxedBool true) => 1
              | _ => 0
            .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
          | "rememberOnGesture-YqVAtuI", _ :: _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.stateBox 1) :: rest })
          | "isEditable", .f32 _ :: .i32 _ :: ui :: rest =>
            let ed := match ui with | .ext (.uiStateMutable _ true) => 1 | _ => 0
            .inl (some { st with pc := st.pc + 1, stack := .i32 ed :: rest })
          | _, _ => .inr none
        | _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, st.stack with
        | "<init>", _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/RestrictedSuspendLambda" =>
        match method, st.stack with
        | "<init>", cont :: .i32 arity :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
          let h2 := h1.writeField addr "completion" cont
          let h3 := h2.writeField addr "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
        | _, _ => .inr none
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match method, st.stack with
        | "<init>", _ :: .str sig :: .str name :: .classRef owner :: recv :: .i32 arity :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "receiver" recv
          let h2 := h1.writeField addr "arity" (.i32 arity)
          let h3 := h2.writeField addr "owner" (.str owner)
          let h4 := h3.writeField addr "name" (.str name)
          let h5 := h4.writeField addr "signature" (.str sig)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h5 })
        | _, _ => .inr none
      | "java/lang/IllegalArgumentException" =>
        match method, st.stack with
        | "<init>", .str msg :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "java/lang/IllegalStateException" =>
        match method, st.stack with
        | "<init>", .str msg :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewport" =>
        match method, st.stack with
        | "<init>", _marker :: .f32 sc :: .i64 off :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "offset" (.i64 off)
          let h2 := h1.writeField addr "scale" (.f32 sc)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | _, _ => .inr none
      | "androidx/compose/ui/semantics/ScrollAxisRange" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: _ :: _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$2$2$2$1" =>
        match method, st.stack with
        | "<init>", recv :: .heapRef addr :: rest =>
          let h1 := st.jvmHeap.writeField addr "receiver" recv
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h1 })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$2$1" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1" =>
        match method, st.stack with
        | "<init>", _ :: .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/Composer$Companion" =>
        match method, st.stack with
        | "getEmpty", .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/Alignment$Companion" =>
        match method, st.stack with
        | "getTopStart", .ext .alignCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .alignVal :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
        match method, st.stack with
        | "getConstructor", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "ctor") :: rest })
        | "getSetMeasurePolicy", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setMP") :: rest })
        | "getSetResolvedCompositionLocals", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setCL") :: rest })
        | "getSetCompositeKeyHash", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setCKH") :: rest })
        | "getApplyOnDeactivatedNodeAssertion", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "applyDeact") :: rest })
        | "getSetModifier", .ext .uiNodeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "setMod") :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset$Companion" =>
        match method, st.stack with
        | "getZero-F1C5BW0", .ext .offsetCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/geometry/Offset" =>
        match method, st.stack with
        | "unbox-impl", .ext (.boxedOffset off) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/input/pointer/PointerType" =>
        match method, st.stack with
        | "unbox-impl", .ext (.ptrType c) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 c :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/input/pointer/PointerType$Companion" =>
        match method, st.stack with
        | "getTouch-T8wyACA", .ext .ptrTypeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
        | "getMouse-T8wyACA", .ext .ptrTypeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 2 :: rest })
        | "getStylus-T8wyACA", .ext .ptrTypeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
        | "getEraser-T8wyACA", .ext .ptrTypeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 4 :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/input/pointer/PointerEventType$Companion" =>
        match method, st.stack with
        | "getScroll-7fucELk", .ext .ptrEventTypeCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 6 :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/input/pointer/PointerEvent" =>
        match method, st.stack with
        | "getType-7fucELk", .ext (.ptrEvent t _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 t :: rest })
        | "getChanges", .ext (.ptrEvent _ cs) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrChangeList cs) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/input/pointer/PointerInputChange" =>
        match method, st.stack with
        | "getPosition-F1C5BW0", .ext (.ptrChange pos _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
        | "getScrollDelta-F1C5BW0", .ext (.ptrChange _ sd) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 sd :: rest })
        | _, _ => .inr none
      | "androidx/compose/animation/core/AnimationVector3D" =>
        match method, st.stack with
        | "getV1", .ext (.animVec3 v1 _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 v1 :: rest })
        | "getV2", .ext (.animVec3 _ v2 _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 v2 :: rest })
        | "getV3", .ext (.animVec3 _ _ v3) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 v3 :: rest })
        | _, _ => .inr none
      | "androidx/compose/animation/core/SnapSpec" =>
        match method, st.stack with
        | "getDelay", .ext (.snapSpec d) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 d :: rest })
        | _, _ => .inr none
      | "java/lang/Number" =>
        match method, st.stack with
        | "floatValue", .ext (.boxedFloat f) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
        | _, _ => .inr none
      | "java/lang/Object" =>
        match method, st.stack with
        | "toString", .str s :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        | "toString", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str "obj" :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
        match method, st.stack with
        | "getTouchToolConfig", .ext (.prefs tp _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (if tp then .toolPan else .toolOther) :: rest })
        | "getStylusToolConfig", .ext (.prefs _ sp _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (if sp then .toolPan else .toolOther) :: rest })
        | "getMouseToolConfig", .ext (.prefs _ _ mp) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (if mp then .toolPan else .toolOther) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowViewport" =>
        match method, st.stack with
        | "getOffset-F1C5BW0", .ext (.viewport off _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
        | "getScale", .ext (.viewport _ sc) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 sc :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellWindowUiState$MutableState" =>
        match method, st.stack with
        | "isEditable", .ext (.uiStateMutable _ ed) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.isEditableFn ed) :: rest })
        | "getCellWindowInteractionState", .ext (.uiStateMutable k _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.interState k) :: rest })
        | "getGameOfLifeState", .ext (.uiStateMutable _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.golState 5) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
        match method, st.stack with
        | "getCellState", .ext (.selSelection csId) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState csId) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Fixed" =>
        match method, st.stack with
        | "getCellWindowViewportState", .ext .cfgFixed :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.vpState 0 1.0) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Navigable" =>
        match method, st.stack with
        | "getMutableCellWindowViewportState", .ext .cfgNavigable :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutVpState 0) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking" =>
        match method, st.stack with
        | "getTrackingCellWindowViewportState", .ext (.cfgTracking _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .trackVpState :: rest })
        | "getTrackingAnimationSpec", .ext (.cfgTracking isSnap) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (if isSnap then .snapSpec 0 else .springSpec) :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
      | "startReplaceGroup", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | "shouldExecute", _ :: _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.shouldExecute then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endRestartGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdate :: rest })
      | "rememberedValue", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "consume", .ext .localDensity :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.density 2.0) :: rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "startReusableNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getInserting", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | "createNode", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "useNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, st.stack with
      | "updateScope", _ :: .ext .scopeUpdate :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with updateScopeCalls := st.heap.updateScopeCalls + 1 } })
      | _, _ => .inr none
    | "androidx/compose/foundation/layout/BoxWithConstraintsScope" =>
      match method, st.stack with
      | "getConstraints-msEJaDk", .ext (.boxConstraintsScope mw mh _ _) :: rest =>
        let packed := (mw.toUInt64 <<< 32) ||| mh.toUInt64
        .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
      | "getMaxWidth-D9Ej5fM", .ext (.boxConstraintsScope _ _ mwd _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 mwd :: rest })
      | "getMaxHeight-D9Ej5fM", .ext (.boxConstraintsScope _ _ _ mhd) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 mhd :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/Density" =>
      match method, st.stack with
      | "toPx-0680j_4", .f32 dp :: .ext (.density d) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (dp * d) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.stateBox sid) :: rest =>
        match cwiReadSlot st.heap sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "getValue", .ext (.mutState sid) :: rest =>
        match cwiReadSlot st.heap sid with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, st.stack with
      | "setValue", v :: .ext (.mutState sid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := cwiWriteSlot st.heap sid v })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
      match method, st.stack with
      | "getPreferences", .ext .prefsHolder :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.prefs true false true) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/CellWindowUiState" =>
      match method, st.stack with
      | "getCellWindowInteractionState", .ext (.uiStateThumb k) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.interState k) :: rest })
      | "getCellWindowInteractionState", .ext (.uiStateInteractable k) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.interState k) :: rest })
      | "getCellWindowInteractionState", .ext (.uiStateMutable k _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.interState k) :: rest })
      | "getGameOfLifeState", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.golState 5) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/CellWindowInteractionState" =>
      match method, st.stack with
      | "getViewportInteractionConfig", .ext (.interState k) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (cwiCfgOf k) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState" =>
      match method, st.stack with
      | "getSelectionSessionState", .ext (.interState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionVal 1) :: rest })
      | "setSelectionSessionState", _ :: .ext (.interState _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with setSelectionCalls := st.heap.setSelectionCalls + 1 } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig" =>
      match method, st.stack with
      | "getSyncableMutableCellWindowViewportStates", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.syncList [0]) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/CellWindowViewportState" =>
      match method, st.stack with
      | "getCellWindowViewport", .ext (.vpState off sc) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.viewport off sc) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState" =>
      match method, st.stack with
      | "getCellWindowViewport", .ext (.mutVpState _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.viewport st.heap.mutVpOff st.heap.mutVpScale) :: rest })
      | "setCellWindowViewport", _ :: .ext (.mutVpState _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with syncedCount := st.heap.syncedCount + 1 } })
      | "setOffset-k-4lQ0M", .i64 off :: .ext (.mutVpState _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with mutVpOff := off } })
      | "setScale", .f32 sc :: .ext (.mutVpState _) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with mutVpScale := sc } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState" =>
      match method, st.stack with
      | "calculateCellWindowViewport-0AR0LA0", .i64 _ :: .f32 _ :: .f32 _ :: .ext .trackVpState :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.viewport 0 1.0) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/GameOfLifeState" =>
      match method, st.stack with
      | "getCellState", .ext (.golState csId) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState csId) :: rest })
      | _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, st.stack with
      | "iterator", .ext (.syncList ids) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.syncIter ids) :: rest })
      | "iterator", .ext (.ptrChangeList cs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrChangeIter cs) :: rest })
      | _, _ => .inr none
    | "java/util/Collection" =>
      match method, st.stack with
      | "isEmpty", .ext (.ptrChangeList cs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if cs.isEmpty then 1 else 0) :: rest })
      | _, _ => .inr none
    | "java/util/Iterator" =>
      match method, st.stack with
      | "hasNext", .ext (.syncIter ids) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if ids.isEmpty then 0 else 1) :: rest })
      | "hasNext", .ext (.ptrChangeIter cs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if cs.isEmpty then 0 else 1) :: rest })
      | "next", .ext (.syncIter (id :: _)) :: rest =>
        -- Note: local variable holding iterator is overwritten only when using mutable ref,
        -- so model 1-element iteration cleanly via a heapRef or single-element check below.
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mutVpState id) :: rest })
      | "next", .ext (.ptrChangeIter ((pos, sd) :: _)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrChange pos sd) :: rest })
      | "hasNext", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "items" with
        | some (.ext (.syncIter [])) => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | some (.ext (.syncIter (_ :: _))) => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
        | some (.ext (.ptrChangeIter [])) => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
        | some (.ext (.ptrChangeIter (_ :: _))) => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
        | _ => .inr none
      | "next", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "items" with
        | some (.ext (.syncIter (id :: tail))) =>
          let h1 := st.jvmHeap.writeField addr "items" (.ext (.syncIter tail))
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutVpState id) :: rest, jvmHeap := h1 })
        | some (.ext (.ptrChangeIter ((pos, sd) :: tail))) =>
          let h1 := st.jvmHeap.writeField addr "items" (.ext (.ptrChangeIter tail))
          .inl (some { st with pc := st.pc + 1, stack := .ext (.ptrChange pos sd) :: rest, jvmHeap := h1 })
        | _ => .inr none
      | _, _ => .inr none
    | "kotlin/coroutines/Continuation" =>
      match method, st.stack with
      | "getContext", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.coroContext true) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/input/pointer/PointerInputScope" =>
      match method, st.stack with
      | "awaitPointerEventScope", _ :: _ :: .ext .ptrInputScope :: rest =>
        let res := if st.heap.awaitScopeSuspends then .ext .coroSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function2" =>
      match method, st.stack with
      | "invoke", _ :: _ :: .ext (.isEditableFn res) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool res :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function4" =>
      match method, st.stack with
      | "invoke", _ :: .ext (.boxedFloat zoom) :: _ :: _ :: .ext .onGestureFn :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := .ext .unitObj :: rest,
          heap := { st.heap with
            onGestureCalls := st.heap.onGestureCalls + 1,
            lastGestureZoom := some zoom } })
      | _, _ => .inr none
    | _ => .inr none

-- Stateful heap-backed iterators so `forEach`/`fold` loops terminate cleanly!
private def cwiIterHooks
    (runInvokeStatic : CwiState → String → String → String →
      Option (Option CwiState ⊕ Option CwiVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : CwiState → String → String → String →
      Option (Option CwiState ⊕ Option CwiVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : CwiState → String → String → String →
      Option (Option CwiState ⊕ Option CwiVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks CwiExt CwiHeap :=
  let base := cwiMkHooks runInvokeStatic runInvokeSpecial runInvokeVirtual
  { base with
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, st.stack with
      | "java/lang/Iterable", "iterator", .ext (.syncList ids) :: rest =>
        let (addr, h1) := st.jvmHeap.allocFast (.instance "Iter" [("items", .ext (.syncIter ids))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h1 })
      | "java/lang/Iterable", "iterator", .ext (.ptrChangeList cs) :: rest =>
        let (addr, h1) := st.jvmHeap.allocFast (.instance "Iter" [("items", .ext (.ptrChangeIter cs))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h1 })
      | _, _, _ => base.stepInvokeInterface st cls method desc }

private def cwiBaseHooks : Jvm.JvmHooks CwiExt CwiHeap := cwiIterHooks

private def cwiL1Hooks : Jvm.JvmHooks CwiExt CwiHeap :=
  cwiIterHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt", "CellWindowImpl__2aneaI$lambda$2", b :: ms :: rest =>
        match Jvm.runJvmRes cwiBaseHooks 25 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_2_prog
            (initCwiState [(0, ms), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt", "CellWindowImpl__2aneaI$lambda$7$3", sb :: rest =>
        match Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_3_prog
            (initCwiState [(0, sb)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt", "getSelectionCellState", sel :: ui :: rest =>
        match Jvm.runJvmRes cwiBaseHooks 45 CellWindowImplKt_getSelectionCellState_prog
            (initCwiState [(0, ui), (1, sel)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)
    (runInvokeSpecial := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl__2aneaI$lambda$3$0$$inlined$onDispose$1",
        "<init>", self :: rest =>
        match Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_3_0__inlined_onDispose_1_init_prog
            (initCwiState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl__2aneaI$lambda$7$1$0$$inlined$onDispose$1",
        "<init>", self :: rest =>
        match Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_1_0__inlined_onDispose_1_init_prog
            (initCwiState [(0, self)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1$1",
        "<init>", cont :: og :: ctx :: self :: rest =>
        match Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_init_prog
            (initCwiState [(0, self), (1, ctx), (2, og), (3, cont)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def cwiL2Hooks : Jvm.JvmHooks CwiExt CwiHeap :=
  cwiIterHooks
    (runInvokeStatic := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt", "access$CellWindowImpl__2aneaI$lambda$2", b :: ms :: rest =>
        match Jvm.runJvmRes cwiL1Hooks 15 CellWindowImplKt_access_CellWindowImpl__2aneaI_lambda_2_prog
            (initCwiState [(0, ms), (1, b)] st.heap st.jvmHeap) with
        | some (_, s') => some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt", "access$CellWindowImpl__2aneaI$lambda$7$3", sb :: rest =>
        match Jvm.runJvmRes cwiL1Hooks 15 CellWindowImplKt_access_CellWindowImpl__2aneaI_lambda_7_3_prog
            (initCwiState [(0, sb)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt", "access$getSelectionCellState", sel :: ui :: rest =>
        match Jvm.runJvmRes cwiL1Hooks 15 CellWindowImplKt_access_getSelectionCellState_prog
            (initCwiState [(0, ui), (1, sel)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def cwiL3Hooks : Jvm.JvmHooks CwiExt CwiHeap :=
  cwiIterHooks
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$2$2$2$1",
        "invoke", sel :: self :: rest =>
        match Jvm.runJvmRes cwiL2Hooks 25 CellWindowImplKt_CellWindowImpl_2_2_2_2_1_invoke_prog
            (initCwiState [(0, self), (1, sel)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1$1",
        "create", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes cwiL1Hooks 25 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_create_prog
            (initCwiState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1$1",
        "invokeSuspend", res :: self :: rest =>
        match Jvm.runJvmRes cwiL2Hooks 220 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_invokeSuspend_prog
            (initCwiState [(0, self), (1, res)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

private def cwiL4Hooks : Jvm.JvmHooks CwiExt CwiHeap :=
  cwiIterHooks
    (runInvokeVirtual := fun st cls method _ =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/cells/CellWindowImplKt$CellWindowImpl$2$navigableModifier$3$1$1",
        "invoke", cont :: scope :: self :: rest =>
        match Jvm.runJvmRes cwiL3Hooks 25 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_invoke_prog
            (initCwiState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
        | some (ret, s') => some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := s'.heap, jvmHeap := s'.jvmHeap }))
        | none => some (.inr none)
      | _, _, _ => none)

/-- Formal JVM bytecode equivalence for `CellWindowImplKt.CellWindowImpl-_2aneaI` composable
    (Fixed, Navigable, Skip, and out-of-range `centerOffset` validation) and its recompose lambda. -/
theorem cellWindowImpl_outer_composable_equiv :
    let halfOff : UInt64 := cwiPackOffsetF32 0.5 0.5
    let badOff : UInt64 := cwiPackOffsetF32 1.5 0.5
    let mkArgs (ui : CwiExt) (off : UInt64) : List (Nat × CwiVal) :=
      [(0, .ext .nicCtx), (1, .ext .icCtx), (2, .ext .prefsHolder), (3, .ext .parser),
       (4, .ext .selOverlayCtx), (5, .ext ui), (6, .f32 16.0), (7, .i64 off),
       (9, .i32 0), (10, .null), (11, .ext .composer), (12, .i32 0), (13, .i32 256)]
    -- Fixed config: DisposableEffect cancels gesturing + invokes BoxWithConstraints + updateScope
    (∃ s, Jvm.runJvmRes cwiBaseHooks 700 CellWindowImplKt_CellWindowImpl_prog
      (initCwiState (mkArgs (.uiStateMutable 0 true) halfOff) { shouldExecute := true } {}) = some (.unit, s) ∧
      s.heap.dispEffectCount = 1 ∧ s.heap.boxWithConstraintsCalls = 1 ∧ s.heap.updateScopeCalls = 1) ∧
    -- Navigable config: skips DisposableEffect + invokes BoxWithConstraints
    (∃ s, Jvm.runJvmRes cwiBaseHooks 700 CellWindowImplKt_CellWindowImpl_prog
      (initCwiState (mkArgs (.uiStateMutable 1 true) halfOff) { shouldExecute := true } {}) = some (.unit, s) ∧
      s.heap.dispEffectCount = 0 ∧ s.heap.boxWithConstraintsCalls = 1 ∧ s.heap.updateScopeCalls = 1) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes cwiBaseHooks 220 CellWindowImplKt_CellWindowImpl_prog
      (initCwiState (mkArgs (.uiStateMutable 1 true) halfOff) { shouldExecute := false } {}) = some (.unit, s) ∧
      s.heap.boxWithConstraintsCalls = 0 ∧ s.heap.updateScopeCalls = 1) ∧
    -- Out-of-range centerOffset throws IllegalArgumentException
    (∃ s, Jvm.runJvmResWithHandlers cwiBaseHooks [] (fun _ _ => none) 300 CellWindowImplKt_CellWindowImpl_prog
      (initCwiState (mkArgs (.uiStateMutable 1 true) badOff) { shouldExecute := true } {}) =
      some (.thrown (.heapRef 0), s)) ∧
    -- Recompose lambda
    (∃ s, Jvm.runJvmRes cwiBaseHooks 30 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_8_prog
      (initCwiState [(0, .ext .nicCtx), (1, .ext .icCtx), (2, .ext .prefsHolder), (3, .ext .parser),
                     (4, .ext .selOverlayCtx), (5, .ext (.uiStateMutable 1 true)), (6, .f32 16.0),
                     (7, .i64 halfOff), (9, .i32 0), (10, .ext (.modifier [])), (11, .i32 0), (12, .i32 0),
                     (13, .ext .composer)] {} {}) = some (.ext .unitObj, s) ∧
      s.heap.recomposeCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `CellWindowImplKt.CellWindowImpl__2aneaI$lambda$7`
    (`BoxWithConstraints` body) across Navigable+Mutable+Editable, Fixed+Thumbnail, Tracking, and Skip. -/
theorem cellWindowImpl_boxWithConstraints_body_equiv :
    let halfOff : UInt64 := cwiPackOffsetF32 0.5 0.5
    let mkArgs (cfg ui : CwiExt) : List (Nat × CwiVal) :=
      [(0, .ext cfg), (1, .f32 16.0), (2, .i64 halfOff), (4, .ext (.ptrSet 1)),
       (5, .ext (.mutState 0)), (6, .ext ui), (7, .ext .selOverlayCtx),
       (8, .ext .nicCtx), (9, .ext .icCtx), (10, .i32 0),
       (11, .ext (.boxConstraintsScope 400 300 200.0 150.0)), (12, .ext .composer), (13, .i32 0)]
    let hpBase : CwiHeap := { shouldExecute := true, inserting := true, stateVals := [(0, .boxedBool false)] }
    -- Navigable + Mutable + Editable: emits NonInteractableCells, InteractableCells, and SelectionOverlay
    (∃ s, Jvm.runJvmRes cwiBaseHooks 1800 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_prog
      (initCwiState (mkArgs .cfgNavigable (.uiStateMutable 1 true)) hpBase {}) = some (.ext .unitObj, s) ∧
      s.heap.dispEffectCount = 1 ∧ s.heap.nicCalls = 1 ∧ s.heap.icCalls = 1 ∧ s.heap.selOverlayCalls = 1) ∧
    -- Fixed + Thumbnail: emits NonInteractableCells only (no InteractableCells, no SelectionOverlay)
    (∃ s, Jvm.runJvmRes cwiBaseHooks 1800 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_prog
      (initCwiState (mkArgs .cfgFixed (.uiStateThumb 0)) hpBase {}) = some (.ext .unitObj, s) ∧
      s.heap.dispEffectCount = 1 ∧ s.heap.nicCalls = 1 ∧ s.heap.icCalls = 0 ∧ s.heap.selOverlayCalls = 0) ∧
    -- Tracking + InteractableState: emits NonInteractableCells only
    (∃ s, Jvm.runJvmRes cwiBaseHooks 1800 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_prog
      (initCwiState (mkArgs (.cfgTracking true) (.uiStateInteractable 2)) hpBase {}) = some (.ext .unitObj, s) ∧
      s.heap.nicCalls = 1 ∧ s.heap.icCalls = 0 ∧ s.heap.selOverlayCalls = 0) ∧
    -- Skip path
    (∃ s, Jvm.runJvmRes cwiBaseHooks 80 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_prog
      (initCwiState (mkArgs .cfgNavigable (.uiStateMutable 1 true)) { shouldExecute := false } {}) =
      some (.ext .unitObj, s) ∧ s.heap.nicCalls = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `CellWindowImplKt` helpers, `rememberOnGesture`,
    `isEditable`, `getSelectionCellState`, `CellWindowViewportVectorConverter`, and semantics lambdas. -/
theorem cellWindowImpl_helpers_and_lambdas_equiv (off : UInt64) (v1 v2 sc : Float32) :
    let hpInit : CwiHeap :=
      { mutVpOff := 0, mutVpScale := 2.0,
        stateVals := [(0, .boxedBool true), (1, .ext .onGestureFn), (2, .ext (.viewport off sc))] }
    -- <clinit> initializes CellWindowViewportVectorConverter
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_clinit_prog
      (initCwiState [] {} {}) = some (.unit, s) ∧
      s.jvmHeap.getStatic? cwiClsKt "CellWindowViewportVectorConverter" = some (.ext .twoWayConverter)) ∧
    -- CellWindowViewportVectorConverter lambdas
    (∃ s, Jvm.runJvmRes cwiBaseHooks 60 CellWindowImplKt_CellWindowViewportVectorConverter_lambda_0_prog
      (initCwiState [(0, .ext (.viewport off sc))] {} {}) =
      some (.ext (.animVec3 (Float32.ofBits (UInt64.ofBitVec (off.toBitVec.sshiftRight 32)).toUInt32)
                            (Float32.ofBits (off &&& 4294967295).toUInt32) sc), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 55 CellWindowImplKt_CellWindowViewportVectorConverter_lambda_1_prog
      (initCwiState [(0, .ext (.animVec3 v1 v2 sc))] {} {}) = some (.heapRef 0, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "offset" = some (.i64 (cwiPackOffsetF32 v1 v2)) ∧
      s.jvmHeap.readField? (.heapRef 0) "scale" = some (.f32 sc)) ∧
    -- isEditable across Immutable, Mutable(true/false), unknown
    (∃ s, Jvm.runJvmRes cwiBaseHooks 40 CellWindowImplKt_isEditable_prog
      (initCwiState [(0, .ext (.uiStateThumb 0)), (1, .i32 0), (2, .f32 sc)] {} {}) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 40 CellWindowImplKt_isEditable_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .i32 0), (2, .f32 sc)] {} {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 40 CellWindowImplKt_isEditable_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 false)), (1, .i32 1), (2, .f32 sc)] {} {}) = some (.i32 0, s)) ∧
    (Jvm.runJvmRes cwiBaseHooks 40 CellWindowImplKt_isEditable_prog
      (initCwiState [(0, .ext .uiStateUnknown), (1, .i32 0), (2, .f32 sc)] {} {}) = none) ∧
    -- getSelectionCellState across all 4 SelectionState variants + unknown
    (∃ s, Jvm.runJvmRes cwiBaseHooks 45 CellWindowImplKt_getSelectionCellState_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext .selNoSelection)] {} {}) =
      some (.ext (.cellState 0), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 45 CellWindowImplKt_getSelectionCellState_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext (.selFixedBox 3))] {} {}) =
      some (.ext (.cellState 8), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 45 CellWindowImplKt_getSelectionCellState_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext .selTransientBox)] {} {}) =
      some (.ext (.cellState 0), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 45 CellWindowImplKt_getSelectionCellState_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext (.selSelection 9))] {} {}) =
      some (.ext (.cellState 9), s)) ∧
    (Jvm.runJvmRes cwiBaseHooks 45 CellWindowImplKt_getSelectionCellState_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext .selUnknown)] {} {}) = none) ∧
    -- rememberOnGesture + its lambda_0_0 (pan/zoom math updates scale & offset)
    (∃ s, Jvm.runJvmRes cwiBaseHooks 150 CellWindowImplKt_rememberOnGesture_prog
      (initCwiState [(0, .f32 16.0), (1, .i64 0), (3, .ext (.mutVpState 0)),
                     (4, .ext .composer), (5, .i32 0)] {} {}) = some (.ext (.stateBox 1), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 70 CellWindowImplKt_rememberOnGesture_YqVAtuI_lambda_0_0_prog
      (initCwiState [(0, .ext (.mutVpState 0)), (1, .f32 16.0), (2, .i64 0),
                     (4, .ext (.boxedOffset 0)), (5, .ext (.boxedOffset 0)),
                     (6, .f32 1.5), (7, .f32 0.0)] hpInit {}) = some (.ext .unitObj, s) ∧
      s.heap.mutVpScale = (2.0 : Float32) * (1.5 : Float32)) ∧
    -- State delegate accessors (lambda_1, lambda_7_0)
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_1_prog
      (initCwiState [(0, .ext (.mutState 0))] hpInit {}) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_0_prog
      (initCwiState [(0, .ext (.stateBox 2))] hpInit {}) = some (.ext (.viewport off sc), s)) ∧
    -- DisposableEffect lambdas (lambda_3_0, lambda_7_1_0) and their onDispose callbacks
    (∃ s, Jvm.runJvmRes cwiL1Hooks 35 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_3_0_prog
      (initCwiState [(0, .ext (.mutState 0)), (1, .ext .dispScope)] hpInit {}) = some (.heapRef 0, s) ∧
      cwiReadSlot s.heap 0 = some (.boxedBool false)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_3_0__inlined_onDispose_1_dispose_prog
      (initCwiState [(0, .heapRef 0)] {} {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL1Hooks 80 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_1_0_prog
      (initCwiState [(0, .ext (.syncList [0, 1])), (1, .ext (.viewport off sc)), (2, .ext .dispScope)] {} {}) =
      some (.heapRef 1, s) ∧ s.heap.syncedCount = 2) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_1_0__inlined_onDispose_1_dispose_prog
      (initCwiState [(0, .heapRef 0)] {} {}) = some (.unit, s)) ∧
    -- Semantics lambda_7_4_0 + all 6 sub-lambdas
    (∃ s, Jvm.runJvmRes cwiBaseHooks 60 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_4_0_prog
      (initCwiState [(0, .ext (.viewport off sc)), (1, .ext (.mutVpState 0)), (2, .ext .semReceiver)] {} {}) =
      some (.ext .unitObj, s) ∧
      s.heap.semAxisCount = 2 ∧ s.heap.semScrollByCount = 1 ∧ s.heap.semScrollToIdxCount = 1) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 30 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_4_0_0_prog
      (initCwiState [(0, .ext (.viewport off sc))] {} {}) =
      some (.f32 (Float32.ofBits (UInt64.ofBitVec (off.toBitVec.sshiftRight 32)).toUInt32), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_4_0_1_prog
      (initCwiState [] {} {}) = some (.f32 (Float32.ofBits 2139095040), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 30 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_4_0_2_prog
      (initCwiState [(0, .ext (.viewport off sc))] {} {}) =
      some (.f32 (Float32.ofBits (off &&& 4294967295).toUInt32), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_4_0_3_prog
      (initCwiState [] {} {}) = some (.f32 (Float32.ofBits 2139095040), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 50 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_4_0_4_prog
      (initCwiState [(0, .ext (.mutVpState 0)), (1, .f32 v1), (2, .f32 v2)] hpInit {}) = some (.i32 1, s) ∧
      s.heap.mutVpOff = cwiOffsetPlus 0 (cwiPackOffsetF32 v1 v2)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 55 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_4_0_5_prog
      (initCwiState [(0, .ext (.mutVpState 0)), (1, .i32 3)] hpInit {}) = some (.i32 1, s)) ∧
    -- Selection session setters (lambda_7_7_0_1_0_0 & lambda_7_7_1_0_0)
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_7_0_1_0_0_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext (.sessionVal 1))] {} {}) =
      some (.ext .unitObj, s) ∧ s.heap.setSelectionCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_7_1_0_0_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext (.sessionVal 1))] {} {}) =
      some (.ext .unitObj, s) ∧ s.heap.setSelectionCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Formal JVM bytecode equivalence for `CellWindowImplKt` inner classes:
    `$2$2$2$2$1`, `$2$navigableModifier$2$1`, `$2$navigableModifier$3$1`, and `$3$1$1` (15 methods). -/
theorem cellWindowImpl_inner_classes_equiv :
    let jhFnBlank : Jvm.JvmHeap CwiExt := { objects := #[.instance cwiClsFnRef []] }
    let jhFnInit : Jvm.JvmHeap CwiExt :=
      { objects := #[.instance cwiClsFnRef [("receiver", .ext (.uiStateMutable 1 true))]] }
    let jhNav21Blank : Jvm.JvmHeap CwiExt := { objects := #[.instance cwiClsNav21 []] }
    let jhNav21Init : Jvm.JvmHeap CwiExt :=
      { objects := #[.instance cwiClsNav21
          [("$panExcludedPointerTypes", .ext (.ptrSet 1)),
           ("$isGesturing$delegate", .ext (.mutState 0)),
           ("$currentOnGesture$delegate", .ext (.stateBox 1))]] }
    let jhNav31Blank : Jvm.JvmHeap CwiExt := { objects := #[.instance cwiClsNav31 []] }
    let jhNav31Init : Jvm.JvmHeap CwiExt :=
      { objects := #[.instance cwiClsNav31 [("$currentOnGesture$delegate", .ext (.stateBox 1))]] }
    let jhNav311 : Jvm.JvmHeap CwiExt :=
      { objects := #[.instance cwiClsNav311
          [("$coroutineContext", .ext (.coroContext true)),
           ("$currentOnGesture$delegate", .ext (.stateBox 1)),
           ("L$0", .ext .awaitPtrScope), ("label", .i32 0)]] }
    let jhNav311Bad : Jvm.JvmHeap CwiExt :=
      { objects := #[.instance cwiClsNav311
          [("L$0", .ext .awaitPtrScope), ("label", .i32 2)]] }
    let scrollDownEv : CwiVal := .ext (.ptrEvent 6 [(0, cwiPackOffsetF32 0.0 1.0)])
    let hpGesture : CwiHeap := { stateVals := [(0, .boxedBool false), (1, .ext .onGestureFn)] }
    -- $2$2$2$2$1 <init> & bridge invoke_1 -> invoke -> access$getSelectionCellState -> getSelectionCellState
    (∃ s, Jvm.runJvmRes cwiBaseHooks 15 CellWindowImplKt_CellWindowImpl_2_2_2_2_1_init_prog
      (initCwiState [(0, .heapRef 0), (1, .ext (.uiStateMutable 1 true))] {} jhFnBlank) = some (.unit, s) ∧
      s.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.uiStateMutable 1 true))) ∧
    (∃ s, Jvm.runJvmRes cwiL3Hooks 20 CellWindowImplKt_CellWindowImpl_2_2_2_2_1_invoke_1_prog
      (initCwiState [(0, .heapRef 0), (1, .ext (.selFixedBox 4))] {} jhFnInit) = some (.ext (.cellState 9), s)) ∧
    -- $2$navigableModifier$2$1 <init>, invoke (completing & suspending), lambda_0, lambda_1, lambda_2
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl_2_navigableModifier_2_1_init_prog
      (initCwiState [(0, .heapRef 0), (1, .ext (.ptrSet 1)), (2, .ext (.mutState 0)), (3, .ext (.stateBox 1))]
        {} jhNav21Blank) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 70 CellWindowImplKt_CellWindowImpl_2_navigableModifier_2_1_invoke_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { detectTransformSuspends := false } jhNav21Init) = some (.ext .unitObj, s) ∧
      s.heap.detectTransformCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 70 CellWindowImplKt_CellWindowImpl_2_navigableModifier_2_1_invoke_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { detectTransformSuspends := true } jhNav21Init) = some (.ext .coroSuspended, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL2Hooks 25 CellWindowImplKt_CellWindowImpl_2_navigableModifier_2_1_invoke_lambda_0_prog
      (initCwiState [(0, .ext (.mutState 0))] hpGesture {}) = some (.ext .unitObj, s) ∧
      cwiReadSlot s.heap 0 = some (.boxedBool true)) ∧
    (∃ s, Jvm.runJvmRes cwiL2Hooks 25 CellWindowImplKt_CellWindowImpl_2_navigableModifier_2_1_invoke_lambda_1_prog
      (initCwiState [(0, .ext (.mutState 0))] { stateVals := [(0, .boxedBool true)] } {}) = some (.ext .unitObj, s) ∧
      cwiReadSlot s.heap 0 = some (.boxedBool false)) ∧
    (∃ s, Jvm.runJvmRes cwiL2Hooks 25 CellWindowImplKt_CellWindowImpl_2_navigableModifier_2_1_invoke_lambda_2_prog
      (initCwiState [(0, .ext (.stateBox 1)), (1, .ext (.boxedOffset 0)), (2, .ext (.boxedOffset 0)),
                     (3, .f32 2.0), (4, .f32 0.0)] hpGesture {}) = some (.ext .unitObj, s) ∧
      s.heap.onGestureCalls = 1 ∧ s.heap.lastGestureZoom = some 2.0) ∧
    -- $2$navigableModifier$3$1 <init> & invoke (completing & suspending)
    (∃ s, Jvm.runJvmRes cwiBaseHooks 15 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_init_prog
      (initCwiState [(0, .heapRef 0), (1, .ext (.stateBox 1))] {} jhNav31Blank) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL1Hooks 80 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_invoke_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { awaitScopeSuspends := false } jhNav31Init) = some (.ext .unitObj, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL1Hooks 80 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_invoke_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .ptrInputScope), (2, .ext (.continuation 0))]
        { awaitScopeSuspends := true } jhNav31Init) = some (.ext .coroSuspended, s)) ∧
    -- $2$navigableModifier$3$1$1 invoke_1 -> invoke -> create + invokeSuspend (scroll event computes zoom 9/10) + bad label
    (∃ s, Jvm.runJvmRes cwiL4Hooks 30 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_invoke_1_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .awaitPtrScope), (2, .ext (.continuation 0))]
        { hpGesture with awaitEventSuspends := false, awaitEventsLeft := [scrollDownEv] } jhNav311) =
      some (.ext .unitObj, s) ∧
      s.heap.onGestureCalls = 1 ∧ s.heap.lastGestureZoom = some ((1.0 : Float32) * Float32.ofBits 1063675494)) ∧
    (∃ s, Jvm.runJvmResWithHandlers cwiL2Hooks [] (fun _ _ => none) 40
      CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_invokeSuspend_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhNav311Bad) = some (.thrown (.heapRef 1), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- Direct JVM bytecode equivalence for the 12 `CellWindowImplKt` delegate/bridge accessors,
    `onDispose` constructors, `$2$2$2$2$1.invoke`, and `$navigableModifier$3$1$1` coroutine
    lifecycle methods. -/
theorem cellWindowImpl_direct_inits_and_bridges_equiv :
    let jhBlank (cls : String) : Jvm.JvmHeap CwiExt := { objects := #[.instance cls []] }
    let jhFnInit : Jvm.JvmHeap CwiExt :=
      { objects := #[.instance cwiClsFnRef [("receiver", .ext (.uiStateMutable 1 true))]] }
    let jhNav311 : Jvm.JvmHeap CwiExt :=
      { objects := #[.instance cwiClsNav311
          [("$coroutineContext", .ext (.coroContext true)),
           ("$currentOnGesture$delegate", .ext (.stateBox 1)),
           ("L$0", .ext .awaitPtrScope), ("label", .i32 0)]] }
    let scrollDownEv : CwiVal := .ext (.ptrEvent 6 [(0, cwiPackOffsetF32 0.0 1.0)])
    let hpGesture : CwiHeap := { stateVals := [(0, .boxedBool false), (1, .ext .onGestureFn)] }
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_2_prog
      (initCwiState [(0, .ext (.mutState 0)), (1, .i32 1)] hpGesture {}) = some (.unit, s) ∧
      cwiReadSlot s.heap 0 = some (.boxedBool true)) ∧
    (∃ s, Jvm.runJvmRes cwiL1Hooks 15 CellWindowImplKt_access_CellWindowImpl__2aneaI_lambda_2_prog
      (initCwiState [(0, .ext (.mutState 0)), (1, .i32 1)] hpGesture {}) = some (.unit, s) ∧
      cwiReadSlot s.heap 0 = some (.boxedBool true)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_3_prog
      (initCwiState [(0, .ext (.stateBox 1))] hpGesture {}) = some (.ext .onGestureFn, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL1Hooks 15 CellWindowImplKt_access_CellWindowImpl__2aneaI_lambda_7_3_prog
      (initCwiState [(0, .ext (.stateBox 1))] hpGesture {}) = some (.ext .onGestureFn, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL1Hooks 15 CellWindowImplKt_access_getSelectionCellState_prog
      (initCwiState [(0, .ext (.uiStateMutable 1 true)), (1, .ext (.selFixedBox 4))] {} {}) =
      some (.ext (.cellState 9), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_3_0__inlined_onDispose_1_init_prog
      (initCwiState [(0, .heapRef 0)] {} (jhBlank cwiClsOnDispose3)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 10 CellWindowImplKt_CellWindowImpl__2aneaI_lambda_7_1_0__inlined_onDispose_1_init_prog
      (initCwiState [(0, .heapRef 0)] {} (jhBlank cwiClsOnDispose7)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL2Hooks 25 CellWindowImplKt_CellWindowImpl_2_2_2_2_1_invoke_prog
      (initCwiState [(0, .heapRef 0), (1, .ext (.selFixedBox 4))] {} jhFnInit) =
      some (.ext (.cellState 9), s)) ∧
    (∃ s, Jvm.runJvmRes cwiBaseHooks 20 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_init_prog
      (initCwiState [(0, .heapRef 0), (1, .ext (.coroContext true)), (2, .ext (.stateBox 1)),
                     (3, .ext (.continuation 0))] {} (jhBlank cwiClsNav311)) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL1Hooks 30 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_create_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .awaitPtrScope), (2, .ext (.continuation 0))] {} jhNav311) =
      some (.heapRef 1, s)) ∧
    (∃ s, Jvm.runJvmRes cwiL3Hooks 30 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_invoke_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .awaitPtrScope), (2, .ext (.continuation 0))]
        { hpGesture with awaitEventSuspends := false, awaitEventsLeft := [scrollDownEv] } jhNav311) =
      some (.ext .unitObj, s) ∧ s.heap.onGestureCalls = 1) ∧
    (∃ s, Jvm.runJvmRes cwiL2Hooks 160 CellWindowImplKt_CellWindowImpl_2_navigableModifier_3_1_1_invokeSuspend_prog
      (initCwiState [(0, .heapRef 0), (1, .ext .unitObj)]
        { hpGesture with awaitEventSuspends := false, awaitEventsLeft := [scrollDownEv] } jhNav311) =
      some (.ext .unitObj, s) ∧ s.heap.onGestureCalls = 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

end UiCells.KotlinJvmVerification
