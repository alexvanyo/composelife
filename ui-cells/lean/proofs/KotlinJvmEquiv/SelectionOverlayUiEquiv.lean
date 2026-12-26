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
# Formal JVM Bytecode Verification of `SelectionOverlayKt` Composable UI Methods

Covers the 3 `@Composable` / recompose methods of `SelectionOverlayKt` using lean,
zero-overhead direct `JvmHooks` (no `DecidableEq` deriving, `Jvm.composeStdStaticStep`,
and O(1) stack-shape `Jvm.stepInvokeDynamicPopN`):
1. `SelectionOverlayKt.SelectionOverlay_lp7fDWU$lambda$11` (all 4 `SelectionState` variants:
   `NoSelection`, `FixedSelectingBox`, `TransientSelectingBox`, `Selection`)
2. `SelectionOverlayKt.SelectionOverlay` (active composition with full 6-modifier pipeline,
   session-value holder, drop-state holder, and `AnimatedContent`)
3. `SelectionOverlayKt.SelectionOverlay_lp7fDWU$lambda$12` (recompose scope lambda)
-/

private abbrev soUiCls611 : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$1$1"
private abbrev soUiCls651 : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$5$1"
private abbrev soUiClsTargetSingle : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$Single"

inductive SoUiExt where
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | unitObj
  | modifier (tags : List String)
  | modifierCompanion
  | alignmentCompanion
  | alignmentCenter
  | materialTheme
  | colorScheme
  | mutableState
  | cellStateParser
  | selectionBoxOverlay
  | sessionValue (selKind : String)
  | selectionState (kind : String)
  | sessionValueHolder (selKind : String)
  | localSessionInfo
  | uuid
  | fn1 (tag : String)
  | lambda (name : String)
  | composableLambda (name : String)
  | cellWindow (w h : UInt32)
  | localDensity
  | density (dBits : UInt32)
  | dropHolder
  | windowShape
  | selStateCompanion
  | kSerializer
  deriving Repr, Inhabited

abbrev SoUiVal := Jvm.JvmVal SoUiExt

structure SoUiHeap where
  dispatchedOverlay : Option String := none
  spacerEmitted : Bool := false
  animatedContentMods : List String := []
  animatedContentKeyLam : Option String := none
  animatedContentBodyLam : Option String := none
  recomposeCalls : Nat := 0
  deriving Inhabited

abbrev SoUiState := Jvm.JvmState SoUiExt SoUiHeap

def initSoUiState (slots : List (Nat × SoUiVal))
    (hp : SoUiHeap := {}) (jh : Jvm.JvmHeap SoUiExt := {}) : SoUiState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def soUiBeqExt : SoUiExt → SoUiExt → Bool
  | .selectionState k1, .selectionState k2 => k1 == k2
  | .composerEmpty, .composerEmpty => true
  | .unitObj, .unitObj => true
  | _, _ => false

private def soUiRefEq? : SoUiExt → SoUiExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | _, _ => none

private def soUiInstanceOf (cls : String) (e : SoUiExt) : Bool :=
  match cls with
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox" =>
    match e with | .selectionState "FixedSelectingBox" => true | _ => false
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
    match e with | .selectionState "TransientSelectingBox" => true | _ => false
  | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
    match e with | .selectionState "Selection" => true | _ => false
  | _ => false

private def soUiCheckCast (cls : String) (v : SoUiVal) : Option SoUiVal :=
  match cls with
  | "androidx/compose/ui/Modifier" =>
    match v with
    | .ext .modifierCompanion => some (.ext (.modifier []))
    | .ext (.modifier _) => some v
    | _ => none
  | "androidx/compose/runtime/CompositionLocal" =>
    match v with | .ext .localDensity => some v | _ => none
  | "androidx/compose/runtime/MutableState" =>
    match v with | .ext .mutableState => some v | _ => none
  | "androidx/compose/ui/unit/Density" =>
    match v with | .ext (.density _) => some v | _ => none
  | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
    match v with | .ext (.sessionValue _) => some v | _ => none
  | "com/alexvanyo/composelife/ui/cells/SelectionState" =>
    match v with | .ext (.selectionState _) => some v | _ => none
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox" =>
    match v with | .ext (.selectionState "TransientSelectingBox") => some v | _ => none
  | "kotlin/jvm/functions/Function0" =>
    match v with | .ext (.lambda _) => some v | _ => none
  | "kotlin/jvm/functions/Function1" =>
    match v with
    | .ext (.lambda _) | .ext (.fn1 _) => some v
    | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  | "kotlin/jvm/functions/Function2" =>
    match v with | .ext (.lambda _) => some v | _ => none
  | "kotlin/jvm/functions/Function3" =>
    match v with | .ext (.composableLambda _) | .ext (.lambda _) => some v | _ => none
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def soUiIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "kotlin/jvm/functions/Function1" => subCls == soUiCls611 || subCls == soUiCls651
  | "com/alexvanyo/composelife/ui/util/TargetState" => subCls == soUiClsTargetSingle
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def soUiStepInvokeDynamic (st : SoUiState) (name _desc : String) :
    Option SoUiState ⊕ Option SoUiVal :=
  match st.stack with
  -- SelectionOverlay_lp7fDWU$lambda$11$1$0 / $11$5$0 (2 captured args)
  | .ext (.selectionState _) :: .ext (.fn1 _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$11 (5 captured args)
  | .f32 _ :: .ext .selectionBoxOverlay :: .ext (.cellWindow _ _) ::
      .ext (.fn1 _) :: .ext (.sessionValueHolder _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 5 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$7$0 (4 captured args)
  | .ext .mutableState :: .i64 _ :: .ext .windowShape :: .ext .dropHolder :: _ =>
    Jvm.stepInvokeDynamicPopN st 4 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$2$0 (3 captured args)
  | .f32 _ :: .ext (.cellWindow _ _) :: .ext (.fn1 _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$9$0 (3 captured args)
  | .i64 _ :: .f32 _ :: .ext .dropHolder :: _ =>
    Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$0$0 (1 captured arg: Function1)
  | .ext (.fn1 _) :: _ =>
    Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$6$0 (1 captured arg: MutableState)
  | .ext .mutableState :: _ =>
    Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$8$0 (1 captured arg: pixelOffsetFromCenter : J)
  | .i64 _ :: _ =>
    Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$12 (11 captured args above ScopeUpdateScope)
  | .i32 _ :: .i32 _ :: _ :: .i64 _ :: _ :: .f32 _ :: _ :: _ :: _ :: _ :: _ ::
      .ext .scopeUpdateScope :: _ =>
    Jvm.stepInvokeDynamicPopN st 11 (fun _ => .ext (.lambda name))
  -- SelectionOverlay_lp7fDWU$lambda$10$0 (0 captured args)
  | _ =>
    Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lambda name))

def soUiHooks : Jvm.JvmHooks SoUiExt SoUiHeap where
  beqExt := soUiBeqExt
  beqRefExt := soUiRefEq?
  isSubtypeOf := soUiIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf soUiInstanceOf
  checkCast := soUiCheckCast
  resolveStatic st cls field _desc :=
    match cls with
    | "kotlin/Unit" =>
      match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
    | "androidx/compose/runtime/Composer" =>
      match field with | "Companion" => some (.ext .composerCompanion) | _ => none
    | "androidx/compose/ui/Modifier" =>
      match field with | "Companion" => some (.ext .modifierCompanion) | _ => none
    | "androidx/compose/ui/Alignment" =>
      match field with | "Companion" => some (.ext .alignmentCompanion) | _ => none
    | "androidx/compose/material3/MaterialTheme" =>
      match field with | "INSTANCE" => some (.ext .materialTheme) | _ => none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
      match field with | "INSTANCE" => some (.ext (.selectionState "NoSelection")) | _ => none
    | "com/alexvanyo/composelife/ui/cells/SelectionState" =>
      match field with | "Companion" => some (.ext .selStateCompanion) | _ => none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue"
    | "com/alexvanyo/composelife/model/CellStateParser"
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
    | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection" =>
      match field with | "$stable" => some (.i32 0) | _ => none
    | _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$1$1" =>
      match method, st.stack with
      | "<init>", recvArg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "receiver" recvArg
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt$SelectionOverlay$6$5$1" =>
      match method, st.stack with
      | "<init>", recvArg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "receiver" recvArg
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
      match method, st.stack with
      | "<init>", target :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "current" target
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, st.stack with
      | "getEmpty", .ext .composerCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/Alignment$Companion" =>
      match method, st.stack with
      | "getCenter", .ext .alignmentCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .alignmentCenter :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/MaterialTheme" =>
      match method, st.stack with
      | "getColorScheme", .i32 _ :: .ext .composer :: .ext .materialTheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .colorScheme :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/ColorScheme" =>
      match method, st.stack with
      | "getSecondary-0d7_KjU", .ext .colorScheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 0xFF625B7100000000 :: rest })
      | "getTertiary-0d7_KjU", .ext .colorScheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 0xFF7D526000000000 :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match method, st.stack with
      | "getValue", .ext (.sessionValue k) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.selectionState k) :: rest })
      | _, _ => .inr none
    | "kotlin/Pair" =>
      match method, st.stack with
      | "component1", .pair a _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := a :: rest })
      | "component2", .pair _ b :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := b :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$Companion" =>
      match method, st.stack with
      | "serializer", .ext .selStateCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .kSerializer :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
      | "endRestartGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
      | "startReplaceGroup", .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "changed", _ :: .ext .composer :: rest
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | "shouldExecute", .i32 _ :: .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | "rememberedValue", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "consume", .ext .localDensity :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.density 1065353216) :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, st.stack with
      | "updateScope", _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/Density" =>
      match method, st.stack with
      | "toPx-0680j_4", .f32 dp :: .ext (.density dBits) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (dp * Float32.ofBits dBits) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" =>
      match method, st.stack with
      | "getSessionValue", .ext (.sessionValueHolder k) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue k) :: rest })
      | "getInfo", .ext (.sessionValueHolder _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .localSessionInfo :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/RecomposeScopeImplKt" =>
        match method, st.stack with
        | "updateChangedFlags", .i32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 f :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, st.stack with
        | "mutableStateOf$default", _ :: .i32 _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .mutableState :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
        match method, st.stack with
        | "rememberComposableLambda",
            .i32 _ :: .ext .composer :: .ext (.lambda nm) :: .i32 _ :: .i32 _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLambda nm) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/platform/CompositionLocalsKt" =>
        match method, st.stack with
        | "getLocalDensity", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .localDensity :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/unit/Dp" =>
        match method, st.stack with
        | "constructor-impl", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/SizeKt" =>
        match method, st.stack with
        | "fillMaxSize$default", _ :: .i32 _ :: .f32 _ :: .ext (.modifier tags) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["fillMaxSize"])) :: rest })
        | "requiredSize-VpY3zN4", .f32 _ :: .f32 _ :: .ext (.modifier tags) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["requiredSize"])) :: rest })
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/SpacerKt" =>
        match method, st.stack with
        | "Spacer", .i32 _ :: .ext .composer :: .ext (.modifier _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with spacerEmitted := true } })
        | _, _ => .inr none
      | "androidx/compose/ui/layout/OnLayoutRectChangedModifierKt" =>
        match method, st.stack with
        | "onLayoutRectChanged", _ :: .i64 _ :: .i64 _ :: .ext (.modifier tags) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["onLayoutRectChanged"])) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/draw/DrawModifierKt" =>
        match method, st.stack with
        | "drawWithContent", _ :: .ext (.modifier tags) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["drawWithContent"])) :: rest })
        | _, _ => .inr none
      | "androidx/compose/ui/graphics/GraphicsLayerModifierKt" =>
        match method, st.stack with
        | "graphicsLayer", _ :: .ext (.modifier tags) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["graphicsLayer"])) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/model/CellWindow" =>
        match method, st.stack with
        | "getWidth-impl", .ext (.cellWindow w _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
        | "getHeight-impl", .ext (.cellWindow _ h) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" =>
        match method, st.stack with
        | "rememberSessionValueHolder",
            .i32 _ :: .ext .composer :: _ :: _ :: .ext (.sessionValue k) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValueHolder k) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueLeanKt" =>
        match method, st.stack with
        | "getPreLocalSessionId", .ext .localSessionInfo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .uuid :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellStateDropStateKt" =>
        match method, st.stack with
        | "rememberMutableCellStateDropStateHolder", .i32 _ :: .ext .composer :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .dropHolder :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/CellStateDragAndDropKt" =>
        match method, st.stack with
        | "cellStateDragAndDropTarget", .i32 _ :: .ext .composer :: .ext .dropHolder :: .ext (.modifier tags) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tags ++ ["cellStateDragAndDropTarget"])) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt" =>
        match method, st.stack with
        | "currentWindowShape", .i32 _ :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .windowShape :: rest })
        | _, _ => .inr none
      | "kotlin/TuplesKt" =>
        match method, st.stack with
        | "to", b :: a :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/FixedSelectingBoxOverlayKt" =>
        match method, st.stack with
        | "FixedSelectingBoxOverlay-L6O1Gz0",
            .i32 _ :: .i32 _ :: .ext .composer :: .ext (.modifier _) ::
            .ext (.cellWindow _ _) :: .f32 _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with dispatchedOverlay := some "FixedSelectingBoxOverlay" } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/TransientSelectingBoxOverlayKt" =>
        match method, st.stack with
        | "TransientSelectingBoxOverlay-0ghyQm8",
            .i32 _ :: .i32 _ :: .ext .composer :: .ext (.modifier _) ::
            .ext (.cellWindow _ _) :: .f32 _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with dispatchedOverlay := some "TransientSelectingBoxOverlay" } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/__GENERATED__CALLABLES__Kt" =>
        match method, st.stack with
        | "SelectionBoxOverlay-eOIv308",
            .i32 _ :: .ext .composer :: .ext (.modifier _) :: .ext (.cellWindow _ _) ::
            .f32 _ :: _ :: _ :: _ :: .ext .selectionBoxOverlay :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with dispatchedOverlay := some "SelectionBoxOverlay" } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" =>
        match method, st.stack with
        | "AnimatedContent",
            .i32 _ :: .i32 _ :: .ext .composer :: .ext (.composableLambda bodyNm) :: _ ::
            .ext (.lambda keyNm) :: _ :: _ :: _ :: _ :: _ :: .ext (.modifier tags) ::
            .heapRef _ :: rest =>
          let hp' := { st.heap with
            animatedContentMods := tags
            animatedContentKeyLam := some keyNm
            animatedContentBodyLam := some bodyNm }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/cells/SelectionOverlayKt" =>
        match method, st.stack with
        | "SelectionOverlay-lp7fDWU",
            .i32 _ :: .i32 _ :: .ext .composer :: _ :: .i64 _ :: _ :: .f32 _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with recomposeCalls := st.heap.recomposeCalls + 1 } })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeDynamic st bsm name desc :=
    match bsm with
    | "LambdaMetafactory" => soUiStepInvokeDynamic st name desc
    | _ => .inr none

/-- **Exact 4-Way Dispatch Verification (`selectionOverlay_lambda_11_all_4_branches_equiv`)**:
    Executing the real lifted `SelectionOverlayKt.SelectionOverlay_lp7fDWU$lambda$11` bytecode
    dispatches all 4 `SelectionState` variants to the exact UI overlay:
    - `NoSelection` → `Spacer(Modifier.fillMaxSize())`
    - `FixedSelectingBox` → `FixedSelectingBoxOverlay`
    - `TransientSelectingBox` → `TransientSelectingBoxOverlay`
    - `Selection` → `SelectionBoxOverlay`. -/
theorem selectionOverlay_lambda_11_all_4_branches_equiv (dp : Float32) (cwW cwH : UInt32) :
    (∃ endSt,
      Jvm.runJvmRes soUiHooks 120 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_11_prog
        (initSoUiState
          [(0, .ext (.sessionValueHolder "NoSelection")),
           (1, .ext (.fn1 "getSelectionCellState")),
           (2, .ext (.cellWindow cwW cwH)),
           (3, .ext .selectionBoxOverlay),
           (4, .f32 dp),
           (5, .pair (.ext (.sessionValue "NoSelection")) (.ext .uuid)),
           (6, .ext .composer), (7, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.spacerEmitted = true) ∧
    (∃ endSt,
      Jvm.runJvmRes soUiHooks 260 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_11_prog
        (initSoUiState
          [(0, .ext (.sessionValueHolder "FixedSelectingBox")),
           (1, .ext (.fn1 "getSelectionCellState")),
           (2, .ext (.cellWindow cwW cwH)),
           (3, .ext .selectionBoxOverlay),
           (4, .f32 dp),
           (5, .pair (.ext (.sessionValue "FixedSelectingBox")) (.ext .uuid)),
           (6, .ext .composer), (7, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dispatchedOverlay = some "FixedSelectingBoxOverlay") ∧
    (∃ endSt,
      Jvm.runJvmRes soUiHooks 260 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_11_prog
        (initSoUiState
          [(0, .ext (.sessionValueHolder "TransientSelectingBox")),
           (1, .ext (.fn1 "getSelectionCellState")),
           (2, .ext (.cellWindow cwW cwH)),
           (3, .ext .selectionBoxOverlay),
           (4, .f32 dp),
           (5, .pair (.ext (.sessionValue "TransientSelectingBox")) (.ext .uuid)),
           (6, .ext .composer), (7, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dispatchedOverlay = some "TransientSelectingBoxOverlay") ∧
    (∃ endSt,
      Jvm.runJvmRes soUiHooks 260 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_11_prog
        (initSoUiState
          [(0, .ext (.sessionValueHolder "Selection")),
           (1, .ext (.fn1 "getSelectionCellState")),
           (2, .ext (.cellWindow cwW cwH)),
           (3, .ext .selectionBoxOverlay),
           (4, .f32 dp),
           (5, .pair (.ext (.sessionValue "Selection")) (.ext .uuid)),
           (6, .ext .composer), (7, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.dispatchedOverlay = some "SelectionBoxOverlay") := by
  jvm_prove

/-- **Active Compose Execution Verification (`selectionOverlay_active_equiv`)**:
    Executing the real lifted `SelectionOverlayKt.SelectionOverlay` JVM bytecode attaches the exact
    6-modifier pipeline (`onLayoutRectChanged`, `drawWithContent`, `graphicsLayer`, `requiredSize`,
    `cellStateDragAndDropTarget`, `drawWithContent`) and emits `AnimatedContent` wired to
    `SelectionOverlay_lp7fDWU$lambda$10$0` (contentKey) and `$lambda$11` (content). -/
theorem selectionOverlay_active_equiv (dp : Float32) (cwW cwH : UInt32) (pixOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes soUiHooks 900 SelectionOverlayKt_SelectionOverlay_prog
        (initSoUiState
          [(0, .ext .cellStateParser),
           (1, .ext .selectionBoxOverlay),
           (2, .ext (.sessionValue "NoSelection")),
           (3, .ext (.fn1 "setSelectionSessionState")),
           (4, .ext (.fn1 "getSelectionCellState")),
           (5, .f32 dp),
           (6, .ext (.cellWindow cwW cwH)),
           (7, .i64 pixOff),
           (9, .null),
           (10, .ext .composer),
           (11, .i32 0),
           (12, .i32 64)]) = some (.unit, endSt) ∧
      endSt.heap.animatedContentMods =
        ["onLayoutRectChanged", "drawWithContent", "graphicsLayer",
         "requiredSize", "cellStateDragAndDropTarget", "drawWithContent"] ∧
      endSt.heap.animatedContentKeyLam =
        some "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionOverlayKt.SelectionOverlay_lp7fDWU$lambda$10$0:(Lkotlin/Pair;)Ljava/lang/Object;" ∧
      endSt.heap.animatedContentBodyLam =
        some "REF_invokeStatic com/alexvanyo/composelife/ui/cells/SelectionOverlayKt.SelectionOverlay_lp7fDWU$lambda$11:(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/unit/IntRect;Lcom/alexvanyo/composelife/ui/cells/SelectionBoxOverlay;FLkotlin/Pair;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" := by
  jvm_prove

theorem selectionOverlay_recompose_lambda_12_equiv (dp : Float32) (cwW cwH : UInt32) (pixOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes soUiHooks 30 SelectionOverlayKt_SelectionOverlay_lp7fDWU_lambda_12_prog
        (initSoUiState
          [(0, .ext .cellStateParser),
           (1, .ext .selectionBoxOverlay),
           (2, .ext (.sessionValue "NoSelection")),
           (3, .ext (.fn1 "setSelectionSessionState")),
           (4, .ext (.fn1 "getSelectionCellState")),
           (5, .f32 dp),
           (6, .ext (.cellWindow cwW cwH)),
           (7, .i64 pixOff),
           (9, .ext (.modifier [])),
           (10, .i32 0), (11, .i32 0),
           (12, .ext .composer), (13, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

end UiCells.KotlinJvmVerification
