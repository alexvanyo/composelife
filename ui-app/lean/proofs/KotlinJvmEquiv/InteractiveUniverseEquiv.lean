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
import JvmSemantics
import KotlinJvmBytecode
import ComposeLife.UiApp.InteractiveUniverseModel
import ComposeLife.UiCells.Model
import ComposeLife.Algorithm.Model

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiCells.Model
open ComposeLife.Algorithm.Model

set_option maxRecDepth 4000
set_option maxHeartbeats 400000

/-! ### Packed Coordinate, Float Offset, and Key Code Helpers -/

/-- `Int` value within signed 32-bit JVM `int` bounds `[-2^31, 2^31 - 1]`. -/
def IuInInt32 (n : Int) : Prop :=
  -2147483648 ≤ n ∧ n ≤ 2147483647

/-- Pack an unbounded `Coord` into Compose's 64-bit `IntOffset` representation via `Int32`. -/
def iuPackCoord (c : Coord) : UInt64 :=
  packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)

/-- Exact model of Compose `IntOffset.plus(a, b)`: component-wise wrapping 32-bit addition. -/
def iuIntOffsetPlus (a b : UInt64) : UInt64 :=
  let (ax, ay) := unpackCoord32 a
  let (bx, by_) := unpackCoord32 b
  packCoord32 (ax + bx) (ay + by_)

/-- Exact model of Compose `IntOffset.minus(a, b)`: component-wise wrapping 32-bit subtraction. -/
def iuIntOffsetMinus (a b : UInt64) : UInt64 :=
  let (ax, ay) := unpackCoord32 a
  let (bx, by_) := unpackCoord32 b
  packCoord32 (ax - bx) (ay - by_)

/-- Pack two `Float32` components `(x, y)` into Compose's 64-bit `Offset` bit representation. -/
def iuPackFloatOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| y.toBits.toUInt64

/-- Unpack Compose's 64-bit `Offset` into `(x, y : Float32)`. -/
def iuUnpackFloatOffset (p : UInt64) : Float32 × Float32 :=
  (Float32.ofBits (p >>> 32).toUInt32, Float32.ofBits p.toUInt32)

/-- Exact model of Compose `Offset.div(offset, operand)`. -/
def iuOffsetDiv (p : UInt64) (d : Float32) : UInt64 :=
  let (x, y) := iuUnpackFloatOffset p
  iuPackFloatOffset (x / d) (y / d)

/-- Exact model of Compose `Offset.minus(a, b)`. -/
def iuOffsetMinus (a b : UInt64) : UInt64 :=
  let (ax, ay) := iuUnpackFloatOffset a
  let (bx, by_) := iuUnpackFloatOffset b
  iuPackFloatOffset (ax - bx) (ay - by_)

/-- Pure `Float32` rounding to signed 32-bit integer matching Kotlin `Float.roundToInt()`. -/
def iuRoundF32 (f : Float32) : Int32 :=
  (Jvm.floatToI32 (f.toFloat + 0.5).floor).toInt32

/-- Exact model of Compose `Offset.round(): IntOffset`. -/
def iuRoundOffset (p : UInt64) : UInt64 :=
  let (x, y) := iuUnpackFloatOffset p
  packCoord32 (iuRoundF32 x) (iuRoundF32 y)

/-- Pure centering formula computed by `editingState.setSelectionToCellState(cellState)`:
    `(viewportOffset - Offset(bb.width - 1f, bb.height - 1f) / 2f).round()`. -/
def iuCenteredPasteOffset (vpOffset : UInt64) (cells : CellGrid) : Coord :=
  let bb := boundingBoxCells cells
  let bbW := Int32.ofInt (bb.2.2.1 - bb.1)
  let bbH := Int32.ofInt (bb.2.2.2 - bb.2.1)
  let wf := Jvm.i32ToFloat32 bbW.toUInt32 - (1.0 : Float32)
  let hf := Jvm.i32ToFloat32 bbH.toUInt32 - (1.0 : Float32)
  let halfOff := iuOffsetDiv (iuPackFloatOffset wf hf) (2.0 : Float32)
  unpackCoord (iuRoundOffset (iuOffsetMinus vpOffset halfOff))

/-- Distinct 64-bit `Key` codes for the 6 keyboard shortcuts handled in `InteractiveCellUniverse.kt`. -/
def iuKeyCodeSpacebar : UInt64 := (62 : UInt64) <<< 32
def iuKeyCodeA : UInt64 := (29 : UInt64) <<< 32
def iuKeyCodeC : UInt64 := (31 : UInt64) <<< 32
def iuKeyCodeV : UInt64 := (50 : UInt64) <<< 32
def iuKeyCodeX : UInt64 := (52 : UInt64) <<< 32
def iuKeyCodeEscape : UInt64 := (111 : UInt64) <<< 32

/-- Canonical `KeyEventType.KeyDown` integer code (`2`). -/
def iuKeyEventTypeKeyDown : UInt32 := 2

/-- Canonical `KeyEventType.KeyUp` integer code (`1`). -/
def iuKeyEventTypeKeyUp : UInt32 := 1

/-- Map `InteractiveUniverseModel.AppKey` to its 64-bit JVM `Key` code. -/
def iuAppKeyCode : AppKey → UInt64
  | .spacebar => iuKeyCodeSpacebar
  | .keyA => iuKeyCodeA
  | .keyC => iuKeyCodeC
  | .keyV => iuKeyCodeV
  | .keyX => iuKeyCodeX
  | .escape => iuKeyCodeEscape
  | .other kc => kc

/-- Predicate stating that an `AppKey.other` code does not collide with the 6 shortcut key codes. -/
def IuValidAppKey : AppKey → Prop
  | .other kc =>
    kc ≠ iuKeyCodeSpacebar ∧ kc ≠ iuKeyCodeA ∧ kc ≠ iuKeyCodeC ∧
    kc ≠ iuKeyCodeV ∧ kc ≠ iuKeyCodeX ∧ kc ≠ iuKeyCodeEscape
  | _ => True

/-! ### Domain Extension & Heap for InteractiveCellUniverse and InteractiveCellUniverseState -/

/-- Domain extension values for all 49 Wave 3B methods.
    Reuses canonical `:ui-app`, `:ui-cells`, and `:algorithm` models directly. -/
inductive IuExt where
  | focusRequester (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | coroutineSuspended
  | resultFailure (code : Nat)
  | keyEventTypeCompanion
  | keyCompanion
  | uuidCompanion
  | rawKeyEvent (ev : KeyEventModel)
  | boxedKeyEvent (ev : KeyEventModel)
  | temporalState
  | universeState
  | editingStateHandle
  | selectionHolder
  | clipboardRw (id : Nat)
  | cellStateParser (id : Nat)
  | mutableViewportState
  | trackingViewportState (id : Nat)
  | viewport (vpOffset : UInt64) (scale : Float32)
  | infoCardStateObj (id : Nat)
  | actionCardStateObj (id : Nat)
  | isActionCardExpandedState
  | isInfoCardExpandedState
  | isActionCardTopCardState
  | viewportConfig (id : Nat)
  | viewportConfigState (cfgId : Nat)
  | interactionStateObj (id : Nat)
  | interactionStateLambda (cfgId : Nat)
  | derivedInteractionState (cfgId : Nat)
  | cellState (cells : CellGrid)
  | intRect (left top right bottom : Int)
  | coordSet (cells : CellGrid)
  | coordIter
  | boxedIntOffset (packed : UInt64)
  | selState (sel : SelectionStateModel)
  | sessionVal (sid vid : Nat) (sel : SelectionStateModel)
  | uuidVal (id : Nat)
  | jobVal (id : Nat)
  | sceneKeyPair (id : Nat) (label : String) (hash : UInt32)
  | otherObj (tag : Nat)
  deriving Repr, Inhabited

/-- Linear-time structural equality on `IuExt` (avoids quadratic `deriving DecidableEq`). -/
def iuBeqExt : IuExt → IuExt → Bool
  | .focusRequester a, .focusRequester b => a == b
  | .coroutineScope a, .coroutineScope b => a == b
  | .continuation a, .continuation b => a == b
  | .coroutineSuspended, .coroutineSuspended => true
  | .resultFailure a, .resultFailure b => a == b
  | .keyEventTypeCompanion, .keyEventTypeCompanion => true
  | .keyCompanion, .keyCompanion => true
  | .uuidCompanion, .uuidCompanion => true
  | .rawKeyEvent a, .rawKeyEvent b => a == b
  | .boxedKeyEvent a, .boxedKeyEvent b => a == b
  | .temporalState, .temporalState => true
  | .universeState, .universeState => true
  | .editingStateHandle, .editingStateHandle => true
  | .selectionHolder, .selectionHolder => true
  | .clipboardRw a, .clipboardRw b => a == b
  | .cellStateParser a, .cellStateParser b => a == b
  | .mutableViewportState, .mutableViewportState => true
  | .trackingViewportState a, .trackingViewportState b => a == b
  | .viewport o1 s1, .viewport o2 s2 => o1 == o2 && s1.toBits == s2.toBits
  | .infoCardStateObj a, .infoCardStateObj b => a == b
  | .actionCardStateObj a, .actionCardStateObj b => a == b
  | .isActionCardExpandedState, .isActionCardExpandedState => true
  | .isInfoCardExpandedState, .isInfoCardExpandedState => true
  | .isActionCardTopCardState, .isActionCardTopCardState => true
  | .viewportConfig a, .viewportConfig b => a == b
  | .viewportConfigState a, .viewportConfigState b => a == b
  | .interactionStateObj a, .interactionStateObj b => a == b
  | .interactionStateLambda a, .interactionStateLambda b => a == b
  | .derivedInteractionState a, .derivedInteractionState b => a == b
  | .cellState a, .cellState b => a == b
  | .intRect l1 t1 r1 b1, .intRect l2 t2 r2 b2 => l1 == l2 && t1 == t2 && r1 == r2 && b1 == b2
  | .coordSet a, .coordSet b => a == b
  | .coordIter, .coordIter => true
  | .boxedIntOffset a, .boxedIntOffset b => a == b
  | .selState a, .selState b => a == b
  | .sessionVal s1 v1 x1, .sessionVal s2 v2 x2 => s1 == s2 && v1 == v2 && x1 == x2
  | .uuidVal a, .uuidVal b => a == b
  | .jobVal a, .jobVal b => a == b
  | .sceneKeyPair i1 l1 h1, .sceneKeyPair i2 l2 h2 => i1 == i2 && l1 == l2 && h1 == h2
  | .otherObj a, .otherObj b => a == b
  | _, _ => false

instance : BEq IuExt := ⟨iuBeqExt⟩

abbrev IuVal := Jvm.JvmVal IuExt

/-- Domain heap holding live `UniverseEditingState`, `InteractiveCardsState`, viewport offset,
    focus request log, launched coroutine records, active iterator cells, and UUID counter. -/
structure IuHeap where
  editing : UniverseEditingState :=
    { board := [], selection := .noSelection, isRunning := false, clipboard := none }
  cards : InteractiveCardsState := initialCardsState
  pasteOffset : Int × Int := (0, 0)
  vpOffset : UInt64 := 0
  vpScale : Float32 := 1.0
  focusRequests : List Nat := []
  launchedCopy : Option (CellGrid × Nat) := none
  launchedPaste : Option (Nat × Nat × Nat) := none
  iterCells : List Coord := []
  nextUuid : Nat := 1
  sessionId : Nat := 0
  valueId : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev IuState := Jvm.JvmState IuExt IuHeap

/-! ### Internal JVM Class Names -/

private def iuClsFocusLambda : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$1$1"
private def iuClsKeyEventLambda : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseKt$InteractiveCellUniverse$3$1"
private def iuClsEditingStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1"
private def iuClsOnCopyCoro : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1$onCopy$1"
private def iuClsOnPasteCoro : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1$onPaste$1"
private def iuClsActionCardRef : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$actionCardState$4$1"
private def iuClsInfoCardRef : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$infoCardState$1$1"
private def iuClsUniverseStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1"
private def iuClsInteractionStateImpl : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$3$1$cellWindowInteractionState$2$1"
private def iuClsInfoCardNavInfo : String :=
  "com/alexvanyo/composelife/ui/app/InfoCardNavigationEventInfo"
private def iuClsActionCardNavInfo : String :=
  "com/alexvanyo/composelife/ui/app/ActionCardNavigationEventInfo"
private def iuClsActionCardSceneNavInfo : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardNavigationEventInfo"

private def iuClsSelState : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState"
private def iuClsSelNoSelection : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection"
private def iuClsSelSelectingBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox"
private def iuClsSelTransientBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox"
private def iuClsSelFixedBox : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$FixedSelectingBox"
private def iuClsSelSelection : String :=
  "com/alexvanyo/composelife/ui/cells/SelectionState$Selection"
private def iuClsSessionValue : String :=
  "com/alexvanyo/composelife/sessionvalue/SessionValue"

/-! ### Live-Classpath-Aligned Subtyping & Fast Method-First Execution Hooks -/

/-- Supertype-first subtyping table avoiding repeated comparisons on long inner-class prefixes. -/
private def iuIsSubtypeOf (subCls supCls : String) : Bool :=
  match supCls with
  | "kotlin/coroutines/Continuation" =>
    subCls == iuClsFocusLambda || subCls == iuClsOnCopyCoro || subCls == iuClsOnPasteCoro
  | "kotlin/jvm/functions/Function2" =>
    subCls == iuClsFocusLambda || subCls == iuClsOnCopyCoro || subCls == iuClsOnPasteCoro
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    subCls == iuClsFocusLambda || subCls == iuClsOnCopyCoro || subCls == iuClsOnPasteCoro
  | "kotlin/jvm/functions/Function1" =>
    subCls == iuClsKeyEventLambda || subCls == iuClsActionCardRef || subCls == iuClsInfoCardRef
  | "kotlin/jvm/internal/FunctionReferenceImpl" =>
    subCls == iuClsActionCardRef || subCls == iuClsInfoCardRef
  | "androidx/navigationevent/NavigationEventInfo" =>
    subCls == iuClsInfoCardNavInfo || subCls == iuClsActionCardNavInfo ||
    subCls == iuClsActionCardSceneNavInfo
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState" =>
    subCls == iuClsEditingStateImpl
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState" =>
    subCls == iuClsUniverseStateImpl
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState"
  | "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder" =>
    subCls == iuClsInteractionStateImpl
  | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox" =>
    subCls == iuClsSelFixedBox || subCls == iuClsSelTransientBox
  | "com/alexvanyo/composelife/ui/cells/SelectionState" =>
    subCls == iuClsSelNoSelection || subCls == iuClsSelSelectingBox ||
    subCls == iuClsSelFixedBox || subCls == iuClsSelTransientBox || subCls == iuClsSelSelection
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def iuExtInstanceOf (cls : String) (e : IuExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .focusRequester _ => cls == "androidx/compose/ui/focus/FocusRequester"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .continuation _ => cls == "kotlin/coroutines/Continuation"
  | .coroutineSuspended => false
  | .resultFailure _ => cls == "kotlin/Result$Failure"
  | .keyEventTypeCompanion => cls == "androidx/compose/ui/input/key/KeyEventType$Companion"
  | .keyCompanion => cls == "androidx/compose/ui/input/key/Key$Companion"
  | .uuidCompanion => cls == "kotlin/uuid/Uuid$Companion"
  | .rawKeyEvent _ => false
  | .boxedKeyEvent _ => cls == "androidx/compose/ui/input/key/KeyEvent"
  | .temporalState => cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState"
  | .universeState => cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseState"
  | .editingStateHandle => cls == "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseEditingState"
  | .selectionHolder => cls == "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder"
  | .clipboardRw _ => cls == "com/alexvanyo/composelife/ui/util/ClipboardReaderWriter"
  | .cellStateParser _ => cls == "com/alexvanyo/composelife/model/CellStateParser"
  | .mutableViewportState => cls == "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportState"
  | .trackingViewportState _ => cls == "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState"
  | .viewport _ _ => cls == "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
  | .infoCardStateObj _ => cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState"
  | .actionCardStateObj _ => cls == "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardState"
  | .isActionCardExpandedState | .isInfoCardExpandedState | .isActionCardTopCardState =>
    cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
  | .viewportConfig _ => cls == "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig"
  | .viewportConfigState _ => cls == "androidx/compose/runtime/State"
  | .interactionStateObj _ =>
    cls == "com/alexvanyo/composelife/ui/cells/MutableCellWindowInteractionState" ||
    cls == "com/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder"
  | .interactionStateLambda _ => cls == "kotlin/jvm/functions/Function0"
  | .derivedInteractionState _ => cls == "androidx/compose/runtime/State"
  | .cellState _ => cls == "com/alexvanyo/composelife/model/CellState"
  | .intRect _ _ _ _ => cls == "androidx/compose/ui/unit/IntRect"
  | .coordSet _ => cls == "java/util/Set" || cls == "java/util/Collection" || cls == "java/lang/Iterable"
  | .coordIter => cls == "java/util/Iterator"
  | .boxedIntOffset _ => cls == "androidx/compose/ui/unit/IntOffset"
  | .selState .noSelection => cls == iuClsSelNoSelection || cls == iuClsSelState
  | .selState .transientSelectingBox =>
    cls == iuClsSelTransientBox || cls == iuClsSelSelectingBox || cls == iuClsSelState
  | .selState (.fixedSelectingBox _ _ _) =>
    cls == iuClsSelFixedBox || cls == iuClsSelSelectingBox || cls == iuClsSelState
  | .selState (.selection _ _) => cls == iuClsSelSelection || cls == iuClsSelState
  | .sessionVal _ _ _ => cls == iuClsSessionValue
  | .uuidVal _ => cls == "kotlin/uuid/Uuid"
  | .jobVal _ => cls == "kotlinx/coroutines/Job"
  | .sceneKeyPair _ _ _ => cls == "kotlin/Pair"
  | .otherObj _ => false

private def iuExtCheckCast (cls : String) (e : IuExt) : Option IuVal :=
  if iuExtInstanceOf cls e then some (.ext e) else none

private def iuFormatConcatArg (_jh : Jvm.JvmHeap IuExt) (_hp : IuHeap) : IuVal → Option String
  | .ext (.sceneKeyPair _ label _) => some label
  | _ => none

private def iuResolveStatic (st : IuState) (cls field _desc : String) : Option IuVal :=
  match field with
  | "INSTANCE" =>
    if cls == "kotlin/Unit" then some .unit
    else if cls == iuClsSelNoSelection then some (.ext (.selState .noSelection))
    else st.jvmHeap.getStatic? cls field
  | "Companion" =>
    if cls == "androidx/compose/ui/input/key/Key" then some (.ext .keyCompanion)
    else if cls == "androidx/compose/ui/input/key/KeyEventType" then some (.ext .keyEventTypeCompanion)
    else if cls == "kotlin/uuid/Uuid" then some (.ext .uuidCompanion)
    else st.jvmHeap.getStatic? cls field
  | _ => st.jvmHeap.getStatic? cls field

private def iuStepNewClass : IuState → String → Option IuState ⊕ Option IuVal
  | ⟨pc, stack, locals, jh, hp⟩, cls =>
    let (addr, jh') := jh.alloc (.instance cls [])
    .inl (some ⟨pc + 1, .heapRef addr :: stack, locals, jh', hp⟩)

private def iuExtractSelectionFromVal (jh : Jvm.JvmHeap IuExt) (v : IuVal) : Option SelectionStateModel :=
  match v with
  | .ext (.selState s) => some s
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls fields) =>
      if cls == iuClsSelFixedBox then
        match fields.lookup "topLeft", fields.lookup "width", fields.lookup "height" with
        | some (.i64 tl), some (.i32 w), some (.i32 h) =>
          some (.fixedSelectingBox (unpackCoord tl) w.toInt32.toInt h.toInt32.toInt)
        | _, _, _ => none
      else if cls == iuClsSelSelection then
        match fields.lookup "cellState", fields.lookup "offset" with
        | some (.ext (.cellState cells)), some (.i64 off) =>
          some (.selection cells (unpackCoord off))
        | _, _ => none
      else none
    | _ => none
  | _ => none

private def iuStepInvokeDynamic (st : IuState) (bsmKind bsmArg desc : String) :
    Option IuState ⊕ Option IuVal :=
  if bsmKind != "LambdaMetafactory" then .inr none
  else
    match st.stack with
    | .ext (.viewportConfigState cfgId) :: .ext .selectionHolder :: rest =>
      if bsmArg != "" &&
          desc == "(Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder;Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function0;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.interactionStateLambda cfgId) :: rest })
      else .inr none
    | _ => .inr none

private def iuStepInvokeSpecial (st : IuState) (cls method desc : String) :
    Option IuState ⊕ Option IuVal :=
  match method with
  | "onCopy" =>
    match desc, st.stack with
    | "(Z)Z", .i32 isCutBits :: .heapRef _addr :: rest =>
      if cls == iuClsEditingStateImpl then
        let (ok, ed') := editingOnCopyCut (isCutBits != 0) st.heap.editing
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .i32 (if ok then 1 else 0) :: rest
          heap := { st.heap with editing := ed' }
        })
      else .inr none
    | _, _ => .inr none
  | "<init>" =>
    match desc, st.stack with
    | "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if cls == "java/lang/Object" || cls == "androidx/navigationevent/NavigationEventInfo" ||
            cls == "kotlin/NoWhenBranchMatchedException" ||
            ((cls == iuClsInfoCardNavInfo || cls == iuClsActionCardNavInfo) && objCls == cls) then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      if cls == "java/lang/IllegalStateException" then
        match st.jvmHeap.get? addr with
        | some (.instance "java/lang/IllegalStateException" _) =>
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
          })
        | _ => .inr none
      else .inr none
    | "(Lkotlin/Pair;)V", sceneKeyVal :: .heapRef addr :: rest =>
      if cls == iuClsActionCardSceneNavInfo && !sceneKeyVal.isNull then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsActionCardSceneNavInfo then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsActionCardSceneNavInfo [("sceneKey", sceneKeyVal)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | "(ILkotlin/coroutines/Continuation;)V", contVal :: .i32 arity :: .heapRef addr :: rest =>
      if cls == "kotlin/coroutines/jvm/internal/SuspendLambda" then
        match st.jvmHeap.get? addr with
        | some (.instance objCls fields) =>
          let fields' :=
            ("label", .i32 0) :: ("arity", .i32 arity) :: ("completion", contVal) ::
            fields.filter (fun (f, _) => f != "label" && f != "arity" && f != "completion")
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr (.instance objCls fields')
          })
        | _ => .inr none
      else .inr none
    | "(ILjava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
        .i32 flags :: .str sig :: .str name :: .classRef owner :: .i32 arity :: .heapRef addr :: rest =>
      if cls == "kotlin/jvm/internal/FunctionReferenceImpl" then
        match st.jvmHeap.get? addr with
        | some (.instance objCls fields) =>
          let fields' :=
            ("arity", .i32 arity) :: ("owner", .classRef owner) :: ("name", .str name) ::
            ("signature", .str sig) :: ("flags", .i32 flags) ::
            fields.filter (fun (f, _) =>
              f != "arity" && f != "owner" && f != "name" && f != "signature" && f != "flags")
          .inl (some {
            st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := st.jvmHeap.set addr (.instance objCls fields')
          })
        | _ => .inr none
      else .inr none
    | "(Landroidx/compose/ui/focus/FocusRequester;Lkotlin/coroutines/Continuation;)V",
        contVal :: frVal :: .heapRef addr :: rest =>
      if cls == iuClsFocusLambda then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsFocusLambda then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsFocusLambda
                [("label", .i32 0), ("arity", .i32 2), ("completion", contVal), ("$focusRequester", frVal)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
        valObj :: .ext (.uuidVal vid) :: .ext (.uuidVal sid) :: .heapRef addr :: rest =>
      if cls == iuClsSessionValue then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsSessionValue then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsSessionValue
                [("sessionId", .ext (.uuidVal sid)), ("valueId", .ext (.uuidVal vid)), ("value", valObj)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | "(JIILcom/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox$TransientSelectingBox;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: prevVal :: .i32 h :: .i32 w :: .i64 tl :: .heapRef addr :: rest =>
      if cls == iuClsSelFixedBox then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsSelFixedBox then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsSelFixedBox
                [("topLeft", .i64 tl), ("width", .i32 w), ("height", .i32 h), ("previous", prevVal)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | "(Lcom/alexvanyo/composelife/model/CellState;JLkotlin/jvm/internal/DefaultConstructorMarker;)V",
        .null :: .i64 off :: .ext (.cellState cells) :: .heapRef addr :: rest =>
      if cls == iuClsSelSelection then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsSelSelection then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsSelSelection
                [("cellState", .ext (.cellState cells)), ("offset", .i64 off)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/ui/util/ClipboardReaderWriter;Lkotlin/coroutines/Continuation;)V",
        contVal :: .ext (.clipboardRw rwId) :: .ext (.cellState cells) :: .heapRef addr :: rest =>
      if cls == iuClsOnCopyCoro then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsOnCopyCoro then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsOnCopyCoro
                [("$selectedCellState", .ext (.cellState cells)),
                 ("$clipboardReaderWriter", .ext (.clipboardRw rwId)),
                 ("completion", contVal)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | "(Lcom/alexvanyo/composelife/model/CellStateParser;Lcom/alexvanyo/composelife/ui/util/ClipboardReaderWriter;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1;Lkotlin/coroutines/Continuation;)V",
        contVal :: .heapRef editingAddr :: .ext (.clipboardRw rwId) :: .ext (.cellStateParser pId) :: .heapRef addr :: rest =>
      if cls == iuClsOnPasteCoro then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsOnPasteCoro then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsOnPasteCoro
                [("$cellStateParser", .ext (.cellStateParser pId)),
                 ("$clipboardReaderWriter", .ext (.clipboardRw rwId)),
                 ("this$0", .heapRef editingAddr),
                 ("completion", contVal)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | "(Lcom/alexvanyo/composelife/ui/cells/MutableSelectionStateHolder;Landroidx/compose/runtime/State;)V",
        .ext (.viewportConfigState cfgId) :: .ext .selectionHolder :: .heapRef addr :: rest =>
      if cls == iuClsInteractionStateImpl then
        match st.jvmHeap.get? addr with
        | some (.instance objCls _) =>
          if objCls == iuClsInteractionStateImpl then
            .inl (some {
              st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := st.jvmHeap.set addr (.instance iuClsInteractionStateImpl
                [("viewportInteractionConfig", .ext (.viewportConfig cfgId)),
                 ("$$delegate_0", .ext .selectionHolder)])
            })
          else .inr none
        | _ => .inr none
      else .inr none
    | _, _ => .inr none
  | _ => .inr none

private def iuStepInvokeStatic (st : IuState) (_cls method desc : String) :
    Option IuState ⊕ Option IuVal :=
  match method with
  | "equals-impl0" =>
    match desc, st.stack with
    | "(JJ)Z", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | "(II)Z", .i32 b :: .i32 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | _, _ => .inr none
  | "getType-ZmokQxo" =>
    match st.stack with
    | .ext (.rawKeyEvent ev) :: rest =>
      let ty : UInt32 := if ev.isKeyDown then iuKeyEventTypeKeyDown else iuKeyEventTypeKeyUp
      .inl (some { st with pc := st.pc + 1, stack := .i32 ty :: rest })
    | _ => .inr none
  | "getKey-ZmokQxo" =>
    match st.stack with
    | .ext (.rawKeyEvent ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuAppKeyCode ev.key) :: rest })
    | _ => .inr none
  | "isCtrlPressed-ZmokQxo" =>
    match st.stack with
    | .ext (.rawKeyEvent ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if ev.isCtrlPressed then 1 else 0) :: rest })
    | _ => .inr none
  | "isRunning" =>
    match st.stack with
    | .ext .temporalState :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.editing.isRunning then 1 else 0) :: rest })
    | _ => .inr none
  | "plus-qkQi6aY" =>
    match st.stack with
    | .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuIntOffsetPlus a b) :: rest })
    | _ => .inr none
  | "minus-qkQi6aY" =>
    match st.stack with
    | .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuIntOffsetMinus a b) :: rest })
    | _ => .inr none
  | "getTopLeft-nOcc-ac" =>
    match st.stack with
    | .ext (.intRect l t _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuPackCoord (l, t)) :: rest })
    | _ => .inr none
  | "getWidth-impl" =>
    match st.stack with
    | .ext (.intRect l _ r _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (Int32.ofInt (r - l)).toUInt32 :: rest })
    | _ => .inr none
  | "getHeight-impl" =>
    match st.stack with
    | .ext (.intRect _ t _ b) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (Int32.ofInt (b - t)).toUInt32 :: rest })
    | _ => .inr none
  | "getSize-YbymL2g" =>
    match st.stack with
    | .ext (.intRect l t r b) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i64 (packCoord32 (Int32.ofInt (r - l)) (Int32.ofInt (b - t))) :: rest
      })
    | _ => .inr none
  | "constructor-impl" =>
    match st.stack with
    | .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _ => .inr none
  | "div-tuRUvjQ" =>
    match st.stack with
    | .f32 d :: .i64 off :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuOffsetDiv off d) :: rest })
    | _ => .inr none
  | "minus-MK-Hz9U" =>
    match st.stack with
    | .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuOffsetMinus a b) :: rest })
    | _ => .inr none
  | "round-k-4lQ0M" =>
    match st.stack with
    | .i64 off :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuRoundOffset off) :: rest })
    | _ => .inr none
  | "getSelectedCellState" =>
    match st.stack with
    | .ext (.selState (.fixedSelectingBox topLeft w h)) :: .ext (.cellState board) :: rest =>
      let selected := getSelectedCellsModel board (.fixedSelectingBox topLeft w h)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState selected) :: rest })
    | _ => .inr none
  | "launch$default" =>
    match st.stack with
    | .null :: .i32 _mask :: .heapRef blockAddr :: _start :: _ctx :: .ext (.coroutineScope _sid) :: rest =>
      match st.jvmHeap.get? blockAddr with
      | some (.instance bCls fields) =>
        if bCls == iuClsOnCopyCoro then
          match fields.lookup "$selectedCellState", fields.lookup "$clipboardReaderWriter" with
          | some (.ext (.cellState selCells)), some (.ext (.clipboardRw rwId)) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .ext (.jobVal blockAddr) :: rest
              heap := {
                st.heap with
                editing := { st.heap.editing with clipboard := some selCells }
                launchedCopy := some (selCells, rwId)
              }
            })
          | _, _ => .inr none
        else if bCls == iuClsOnPasteCoro then
          match fields.lookup "$cellStateParser", fields.lookup "$clipboardReaderWriter", fields.lookup "this$0" with
          | some (.ext (.cellStateParser pId)), some (.ext (.clipboardRw rwId)), some (.heapRef edAddr) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .ext (.jobVal blockAddr) :: rest
              heap := { st.heap with launchedPaste := some (pId, rwId, edAddr) }
            })
          | _, _, _ => .inr none
        else .inr none
      | _ => .inr none
    | _ => .inr none
  | "getCOROUTINE_SUSPENDED" =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: st.stack })
  | "throwOnFailure" =>
    match st.stack with
    | .ext (.resultFailure _) :: _ => .inr none
    | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
    | [] => .inr none
  | "requestFocus-3ESFkO8$default" =>
    match st.stack with
    | .null :: .i32 _mask :: .i32 _dir :: .ext (.focusRequester frId) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 1 :: rest
        heap := { st.heap with focusRequests := frId :: st.heap.focusRequests }
      })
    | _ => .inr none
  | "derivedStateOf" =>
    match st.stack with
    | .ext (.interactionStateLambda cfgId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.derivedInteractionState cfgId) :: rest })
    | _ => .inr none
  | "access$rememberInteractiveCellUniverseStateInternal$setIsActionCardExpanded" =>
    match st.stack with
    | .i32 v :: .ext .isActionCardTopCardState :: .ext .isInfoCardExpandedState ::
        .ext .isActionCardExpandedState :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with cards := setIsActionCardExpanded st.heap.cards (v != 0) }
      })
    | _ => .inr none
  | "access$rememberInteractiveCellUniverseStateInternal$setIsInfoCardExpanded" =>
    match st.stack with
    | .i32 v :: .ext .isActionCardTopCardState :: .ext .isActionCardExpandedState ::
        .ext .isInfoCardExpandedState :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with cards := setIsInfoCardExpanded st.heap.cards (v != 0) }
      })
    | _ => .inr none
  | "access$rememberInteractiveCellUniverseStateInternal$lambda$4" =>
    match st.stack with
    | .ext .isActionCardTopCardState :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.cards.isActionCardTopCard then 1 else 0) :: rest
      })
    | _ => .inr none
  | "access$rememberInteractiveCellUniverseStateInternal$lambda$18" =>
    match st.stack with
    | .ext (.viewportConfigState cfgId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.viewportConfig cfgId) :: rest })
    | _ => .inr none
  | _ => .inr none

private def iuStepInvokeVirtual (st : IuState) (cls method desc : String) :
    Option IuState ⊕ Option IuVal :=
  match method with
  | "getKeyDown-CS__XNY" =>
    match st.stack with
    | .ext .keyEventTypeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 iuKeyEventTypeKeyDown :: rest })
    | _ => .inr none
  | "getSpacebar-EK5gGoQ" =>
    match st.stack with
    | .ext .keyCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 iuKeyCodeSpacebar :: rest })
    | _ => .inr none
  | "getA-EK5gGoQ" =>
    match st.stack with
    | .ext .keyCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 iuKeyCodeA :: rest })
    | _ => .inr none
  | "getC-EK5gGoQ" =>
    match st.stack with
    | .ext .keyCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 iuKeyCodeC :: rest })
    | _ => .inr none
  | "getV-EK5gGoQ" =>
    match st.stack with
    | .ext .keyCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 iuKeyCodeV :: rest })
    | _ => .inr none
  | "getX-EK5gGoQ" =>
    match st.stack with
    | .ext .keyCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 iuKeyCodeX :: rest })
    | _ => .inr none
  | "getEscape-EK5gGoQ" =>
    match st.stack with
    | .ext .keyCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 iuKeyCodeEscape :: rest })
    | _ => .inr none
  | "unbox-impl" =>
    match st.stack with
    | .ext (.boxedIntOffset p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | .ext (.boxedKeyEvent ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rawKeyEvent ev) :: rest })
    | _ => .inr none
  | "getValue" =>
    match st.stack with
    | .ext (.sessionVal _ _ sel) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.selState sel) :: rest })
    | _ => .inr none
  | "getWidth" =>
    match st.stack with
    | .ext (.selState (.fixedSelectingBox _ w _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (Int32.ofInt w).toUInt32 :: rest })
    | _ => .inr none
  | "getHeight" =>
    match st.stack with
    | .ext (.selState (.fixedSelectingBox _ _ h)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (Int32.ofInt h).toUInt32 :: rest })
    | _ => .inr none
  | "getCellState" =>
    match st.stack with
    | .ext (.selState (.selection cells _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState cells) :: rest })
    | _ => .inr none
  | "getOffset-nOcc-ac" =>
    match st.stack with
    | .ext (.selState (.selection _ off)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (iuPackCoord off) :: rest })
    | _ => .inr none
  | "getOffset-F1C5BW0" =>
    match st.stack with
    | .ext (.viewport vpOff _sc) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 vpOff :: rest })
    | _ => .inr none
  | "subtract" =>
    match st.stack with
    | .ext (.cellState sub) :: .ext (.cellState base) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState (subtractCells base sub)) :: rest })
    | _ => .inr none
  | "getAliveCells" =>
    match st.stack with
    | .ext (.cellState cells) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coordSet cells) :: rest })
    | _ => .inr none
  | "getBoundingBox-wpbbTek" =>
    match st.stack with
    | .ext (.cellState cells) :: rest =>
      let bb := boundingBoxCells cells
      .inl (some { st with pc := st.pc + 1, stack := .ext (.intRect bb.1 bb.2.1 bb.2.2.1 bb.2.2.2) :: rest })
    | _ => .inr none
  | "withCell-ar5cAso" =>
    match st.stack with
    | .i32 aliveBits :: .i64 packedPos :: .ext (.cellState cells) :: rest =>
      let cells' := withCell cells (unpackCoord packedPos) (aliveBits != 0)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState cells') :: rest })
    | _ => .inr none
  | "random" =>
    match st.stack with
    | .ext .uuidCompanion :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.uuidVal st.heap.nextUuid) :: rest
        heap := { st.heap with nextUuid := st.heap.nextUuid + 1 }
      })
    | _ => .inr none
  | "hashCode" =>
    match st.stack with
    | .ext (.sceneKeyPair _ _ h) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | _ => .inr none
  | "copy" =>
    match st.stack with
    | sceneKeyVal :: .heapRef _selfAddr :: rest =>
      if cls == iuClsActionCardSceneNavInfo && !sceneKeyVal.isNull then
        let (newAddr, jh') := st.jvmHeap.alloc (.instance iuClsActionCardSceneNavInfo [("sceneKey", sceneKeyVal)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      else .inr none
    | _ => .inr none
  | "invoke-ZmokQxo" =>
    match st.stack with
    | .ext (.rawKeyEvent ev) :: .heapRef _addr :: rest =>
      let (consumed, ed') := handleKeyEvent st.heap.editing ev st.heap.pasteOffset
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .boxedBool consumed :: rest
        heap := { st.heap with editing := ed' }
      })
    | _ => .inr none
  | "create" =>
    match st.stack with
    | contVal :: _scopeVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        if objCls == iuClsFocusLambda then
          match fields.lookup "$focusRequester" with
          | some frVal =>
            let (newAddr, jh') := st.jvmHeap.alloc (.instance iuClsFocusLambda
              [("label", .i32 0), ("arity", .i32 2), ("completion", contVal), ("$focusRequester", frVal)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
          | none => .inr none
        else .inr none
      | _ => .inr none
    | _ => .inr none
  | "invokeSuspend" =>
    match st.stack with
    | .ext (.resultFailure _) :: _ => .inr none
    | _resVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        if objCls == iuClsFocusLambda then
          match fields.lookup "label", fields.lookup "$focusRequester" with
          | some (.i32 0), some (.ext (.focusRequester frId)) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .unit :: rest
              heap := { st.heap with focusRequests := frId :: st.heap.focusRequests }
            })
          | _, _ => .inr none
        else .inr none
      | _ => .inr none
    | _ => .inr none
  | "invoke" =>
    match desc, st.stack with
    | "(Z)V", .i32 v :: .heapRef _addr :: rest =>
      if cls == iuClsActionCardRef then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with cards := setIsActionCardExpanded st.heap.cards (v != 0) }
        })
      else if cls == iuClsInfoCardRef then
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with cards := setIsInfoCardExpanded st.heap.cards (v != 0) }
        })
      else .inr none
    | "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _contVal :: .ext (.coroutineScope _sid) :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        if objCls == iuClsFocusLambda then
          match fields.lookup "$focusRequester" with
          | some (.ext (.focusRequester frId)) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := .unit :: rest
              heap := { st.heap with focusRequests := frId :: st.heap.focusRequests }
            })
          | _ => .inr none
        else .inr none
      | _ => .inr none
    | _, _ => .inr none
  | _ => .inr none

private def iuStepInvokeInterface (st : IuState) (_cls method _desc : String) :
    Option IuState ⊕ Option IuVal :=
  match method with
  | "hasNext" =>
    match st.stack with
    | .ext .coordIter :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.iterCells.isEmpty then 0 else 1) :: rest
      })
    | _ => .inr none
  | "next" =>
    match st.stack with
    | .ext .coordIter :: rest =>
      match st.heap.iterCells with
      | c :: cs =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .ext (.boxedIntOffset (iuPackCoord c)) :: rest
          heap := { st.heap with iterCells := cs }
        })
      | [] => .inr none
    | _ => .inr none
  | "iterator" =>
    match st.stack with
    | .ext (.coordSet cells) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext .coordIter :: rest
        heap := { st.heap with iterCells := cells }
      })
    | _ => .inr none
  | "setIsRunning" =>
    match st.stack with
    | .i32 v :: .ext .temporalState :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with editing := { st.heap.editing with isRunning := v != 0 } }
      })
    | _ => .inr none
  | "getCellState" =>
    match st.stack with
    | .ext .temporalState :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState st.heap.editing.board) :: rest })
    | _ => .inr none
  | "setCellState" =>
    match st.stack with
    | .ext (.cellState cells) :: .ext .temporalState :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with editing := { st.heap.editing with board := cells } }
      })
    | _ => .inr none
  | "getEditingState" =>
    match st.stack with
    | .ext .universeState :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .editingStateHandle :: rest })
    | _ => .inr none
  | "onSelectAll" =>
    match st.stack with
    | .ext .editingStateHandle :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with editing := editingOnSelectAll st.heap.editing }
      })
    | _ => .inr none
  | "onCopy" =>
    match st.stack with
    | .ext .editingStateHandle :: rest =>
      let (ok, ed') := editingOnCopy st.heap.editing
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 (if ok then 1 else 0) :: rest
        heap := { st.heap with editing := ed' }
      })
    | _ => .inr none
  | "onPaste" =>
    match st.stack with
    | .ext .editingStateHandle :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with editing := editingOnPaste st.heap.editing st.heap.pasteOffset }
      })
    | _ => .inr none
  | "onCut" =>
    match st.stack with
    | .ext .editingStateHandle :: rest =>
      let (ok, ed') := editingOnCut st.heap.editing
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 (if ok then 1 else 0) :: rest
        heap := { st.heap with editing := ed' }
      })
    | _ => .inr none
  | "onClearSelection" =>
    match st.stack with
    | .ext .editingStateHandle :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with editing := editingOnClearSelection st.heap.editing }
      })
    | _ => .inr none
  | "getSelectionSessionState" =>
    match st.stack with
    | .ext .selectionHolder :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.sessionVal st.heap.sessionId st.heap.valueId st.heap.editing.selection) :: rest
      })
    | _ => .inr none
  | "setSelectionSessionState" =>
    match st.stack with
    | svVal :: .ext .selectionHolder :: rest =>
      match svVal with
      | .ext (.sessionVal sid vid sel) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := {
            st.heap with
            editing := { st.heap.editing with selection := sel }
            sessionId := sid
            valueId := vid
          }
        })
      | .heapRef svAddr =>
        match st.jvmHeap.get? svAddr with
        | some (.instance svCls fields) =>
          if svCls == iuClsSessionValue then
            match fields.lookup "sessionId", fields.lookup "valueId", fields.lookup "value" with
            | some (.ext (.uuidVal sid)), some (.ext (.uuidVal vid)), some innerVal =>
              match iuExtractSelectionFromVal st.jvmHeap innerVal with
              | some sel =>
                .inl (some {
                  st with
                  pc := st.pc + 1
                  stack := rest
                  heap := {
                    st.heap with
                    editing := { st.heap.editing with selection := sel }
                    sessionId := sid
                    valueId := vid
                  }
                })
              | none => .inr none
            | _, _, _ => .inr none
          else .inr none
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "getCellWindowViewport" =>
    match st.stack with
    | .ext .mutableViewportState :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.viewport st.heap.vpOffset st.heap.vpScale) :: rest
      })
    | _ => .inr none
  | "getValue" =>
    match st.stack with
    | .ext (.derivedInteractionState cfgId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.interactionStateObj cfgId) :: rest })
    | _ => .inr none
  | _ => .inr none

/-- JVM execution hooks for all Wave 3B `InteractiveCellUniverse` and `InteractiveCellUniverseState` proofs. -/
def iuHooks : Jvm.JvmHooks IuExt IuHeap where
  isSubtypeOf := iuIsSubtypeOf
  beqExt := iuBeqExt
  beqRefExt := fun a b => some (iuBeqExt a b)
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf iuExtInstanceOf
  checkCast := Jvm.defaultCheckCast iuExtCheckCast
  resolveStatic := iuResolveStatic
  stepNewClass := iuStepNewClass
  stepInvokeDynamic := iuStepInvokeDynamic
  stepInvokeSpecial := iuStepInvokeSpecial
  stepInvokeStatic := iuStepInvokeStatic
  stepInvokeVirtual := iuStepInvokeVirtual
  stepInvokeInterface := iuStepInvokeInterface
  formatConcatArgExt := iuFormatConcatArg

local instance : Jvm.HasDefaultIsZero iuHooks := ⟨rfl⟩

def initIuSt (slots : List (Nat × IuVal)) (jh : Jvm.JvmHeap IuExt := {})
    (hp : IuHeap := {}) : IuState :=
  Jvm.initJvmState slots .null hp jh

/-- Canonical `InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1`
    heap object at address `0`. -/
def mkIuEditingStateHeap (scopeId rwId parserId : Nat) : Jvm.JvmHeap IuExt :=
  { objects := #[.instance iuClsEditingStateImpl
      [("$selectionStateHolder", .ext .selectionHolder),
       ("$temporalGameOfLifeState", .ext .temporalState),
       ("$coroutineScope", .ext (.coroutineScope scopeId)),
       ("$clipboardReaderWriter", .ext (.clipboardRw rwId)),
       ("$cellStateParser", .ext (.cellStateParser parserId)),
       ("$mutableCellWindowViewportState", .ext .mutableViewportState)]] }

/-- Canonical `InteractiveCellUniverseKt$InteractiveCellUniverse$3$1` heap object at address `0`. -/
def mkIuKeyEventLambdaHeap : Jvm.JvmHeap IuExt :=
  { objects := #[.instance iuClsKeyEventLambda
      [("$temporalGameOfLifeState", .ext .temporalState),
       ("$resolvedInteractiveCellUniverseState", .ext .universeState)]] }

/-! ### Private Algebraic & Step Helper Lemmas -/

private theorem iuBeqExt_refl (e : IuExt) : iuBeqExt e e = true := by
  cases e <;> simp [iuBeqExt]

private theorem iuExt_equalsModeled (jh : Jvm.JvmHeap IuExt) (e : IuExt) :
    (Jvm.JvmVal.ext e).equalsModeled jh (fun x => iuHooks.beqExt x x) = true :=
  iuBeqExt_refl e

private theorem iuExt_beqVal_eq (e1 e2 : IuExt) :
    Jvm.JvmVal.beqVal iuHooks.beqExt (.ext e1) (.ext e2) = iuBeqExt e1 e2 := rfl

private theorem iuInt32_ofInt_toInt {n : Int} (h : IuInInt32 n) :
    (Int32.ofInt n).toInt = n :=
  Int32.toInt_ofInt_of_le (by rcases h with ⟨hlo, _⟩; omega) (by rcases h with ⟨_, hhi⟩; omega)

private theorem iuInt32_ofInt_toUInt32_eq_zero_iff {n : Int} (h : IuInInt32 n) :
    (Int32.ofInt n).toUInt32 = 0 ↔ n = 0 := by
  constructor
  · intro hz
    have h0 : Int32.ofInt n = 0 := by
      cases hval : Int32.ofInt n with
      | ofUInt32 u =>
        rw [hval] at hz
        have hu : u = 0 := hz
        subst hu
        rfl
    have ht := congrArg Int32.toInt h0
    rw [iuInt32_ofInt_toInt h] at ht
    exact ht
  · intro hn
    subst hn
    rfl

private theorem iuInt32_ofInt_add {a b : Int} :
    Int32.ofInt a + Int32.ofInt b = Int32.ofInt (a + b) :=
  (Int32.ofInt_add a b).symm

private theorem iuInt32_ofInt_sub {a b : Int} :
    Int32.ofInt a - Int32.ofInt b = Int32.ofInt (a - b) :=
  (Int32.ofInt_sub a b).symm

private theorem iuPackCoord_unpack_of_inInt32 {c : Coord}
    (hx : IuInInt32 c.1) (hy : IuInInt32 c.2) :
    unpackCoord (iuPackCoord c) = c := by
  rcases c with ⟨x, y⟩
  dsimp only [iuPackCoord]
  rw [unpackCoord_packCoord32, iuInt32_ofInt_toInt hx, iuInt32_ofInt_toInt hy]

private theorem iuIntOffset_plus_minus_unpack (c offset bbTopLeft : Coord)
    (hx : IuInInt32 (c.1 + (offset.1 - bbTopLeft.1)))
    (hy : IuInInt32 (c.2 + (offset.2 - bbTopLeft.2))) :
    unpackCoord (iuIntOffsetMinus (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset))
      (iuPackCoord bbTopLeft)) =
    (c.1 + (offset.1 - bbTopLeft.1), c.2 + (offset.2 - bbTopLeft.2)) := by
  dsimp only [iuIntOffsetMinus, iuIntOffsetPlus, iuPackCoord]
  rw [unpackCoord32_packCoord32, unpackCoord32_packCoord32, unpackCoord32_packCoord32,
      unpackCoord32_packCoord32, unpackCoord_packCoord32]
  have h1 : Int32.ofInt c.1 + Int32.ofInt offset.1 - Int32.ofInt bbTopLeft.1 =
      Int32.ofInt (c.1 + (offset.1 - bbTopLeft.1)) := by
    rw [iuInt32_ofInt_add, iuInt32_ofInt_sub]
    congr 1; omega
  have h2 : Int32.ofInt c.2 + Int32.ofInt offset.2 - Int32.ofInt bbTopLeft.2 =
      Int32.ofInt (c.2 + (offset.2 - bbTopLeft.2)) := by
    rw [iuInt32_ofInt_add, iuInt32_ofInt_sub]
    congr 1; omega
  rw [h1, h2, iuInt32_ofInt_toInt hx, iuInt32_ofInt_toInt hy]

private theorem iuTableswitch_zero_ne (lbl : UInt32) (hne : lbl ≠ 0) :
    Jvm.tableswitchTarget lbl 0 [5] 16 = 16 := by
  unfold Jvm.tableswitchTarget
  have hzero : lbl.toBitVec.toInt ≠ 0 := by
    intro h
    apply hne
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toInt_eq
    simpa using h
  have hlow : (0 : Int32).toInt = 0 := rfl
  rw [hlow, Int.sub_zero]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd]
  have hcond : ¬ (0 ≤ lbl.toBitVec.toInt ∧ lbl.toBitVec.toInt < 1) := by omega
  simp [hcond]

private theorem iuPackCoord32_sshiftRight32_toUInt32 (w h : Int32) :
    (UInt64.ofBitVec ((packCoord32 w h).toBitVec.sshiftRight 32)).toUInt32 = w.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  change (((w.toUInt32.toBitVec.setWidth 64 <<< (32 : Nat) |||
    h.toUInt32.toBitVec.setWidth 64).sshiftRight 32).setWidth 32)[i] = w.toUInt32.toBitVec[i]
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  have h3 : 32 + i - 32 = i := by omega
  simp [BitVec.getElem_setWidth, BitVec.getLsbD_sshiftRight, h1, h2, h3, hi]
  intro _; omega

private theorem iuPackCoord32_and_mask_toUInt32 (w h : Int32) :
    ((packCoord32 w h) &&& 4294967295).toUInt32 = h.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  change (((w.toUInt32.toBitVec.setWidth 64 <<< (32 : Nat) |||
    h.toUInt32.toBitVec.setWidth 64) &&& 4294967295#64).setWidth 32)[i] = h.toUInt32.toBitVec[i]
  have hmask : (4294967295#32)[i]'(by omega) = true := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    have hval : 4294967295 % 2 ^ 32 = 2 ^ 32 - 1 := rfl
    rw [hval, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  simp [hmask]

private theorem iuSignExtend_shl32 (x : UInt32) :
    (UInt64.ofBitVec (x.toBitVec.signExtend 64)) <<< ((32 : UInt32) &&& 63).toUInt64 =
    x.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  change (BitVec.signExtend 64 x.toBitVec <<< (32 : Nat)) = (BitVec.setWidth 64 x.toBitVec <<< (32 : Nat))
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hsub : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, hlt, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hsub]

private theorem iuFloat32_one_bits : Float32.ofBits 1065353216 = (1.0 : Float32) := rfl
private theorem iuFloat32_two_bits : Float32.ofBits 1073741824 = (2.0 : Float32) := rfl

private theorem iuFoldWithCell_eq_unionCells (board cells : CellGrid) (dx dy : Int) :
    cells.foldl (fun acc c => withCell acc (c.1 + dx, c.2 + dy) true) board =
    unionCells board (translateCells dx dy cells) := by
  unfold unionCells translateCells
  rw [List.foldl_map]
  rfl


private theorem iuBoolI32_ne_zero (b : Bool) :
    ((if b then (1 : UInt32) else 0) != 0) = b := by
  cases b <;> rfl

/-- Generic O(1) `.aload idx` stepping helper avoiding `simp [Jvm.stepInstr]` unfolding `iuHooks`. -/
private theorem iuStep_aload
    {f pc pc0 idx : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List IuVal} {locs : Nat → IuVal} {jh : Jvm.JvmHeap IuExt} {hp : IuHeap} {v : IuVal}
    (hloc : locs idx = v) :
    Jvm.runJvmResFast iuHooks (f + 1) prog pc (.aload idx :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast iuHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  exact Jvm.runJvmResFast_step_of_stepInstr iuHooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hloc]) rfl

private theorem iuShift32_mask : ((32 : UInt32) &&& 63).toNat = 32 := rfl

/-! ### Group 1: `InteractiveCellUniverseKt$InteractiveCellUniverse$1$1` (5 progs — focus request coroutine) -/

theorem focusCoroutine_init_equiv (frId contId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_init_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.focusRequester frId)), (2, .ext (.continuation contId))]
          { objects := #[.instance iuClsFocusLambda []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance iuClsFocusLambda
        [("label", .i32 0),
         ("arity", .i32 2),
         ("completion", .ext (.continuation contId)),
         ("$focusRequester", .ext (.focusRequester frId))]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- `invokeSuspend` at `label = 0` calls `focusRequester.requestFocus()` and returns `Unit.INSTANCE`. -/
theorem focusCoroutine_invokeSuspend_label0_equiv (frId : Nat) (priorReqs : List Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 25 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invokeSuspend_prog
        (initIuSt [(0, .heapRef 0), (1, .unit)]
          { objects := #[.instance iuClsFocusLambda
              [("label", .i32 0), ("$focusRequester", .ext (.focusRequester frId))]] }
          { focusRequests := priorReqs }) =
        some (.unit, endSt) ∧
      endSt.heap.focusRequests = frId :: priorReqs :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- `invokeSuspend` at any `label ≠ 0` hits the `tableswitch` default branch and throws
    `IllegalStateException("call to 'resume' before 'invoke' with coroutine")`. -/
theorem focusCoroutine_invokeSuspend_badLabel_throws (frId : Nat) (lbl : UInt32) (hne : lbl ≠ 0) :
    Jvm.runJvmRes iuHooks 25 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invokeSuspend_prog
      (initIuSt [(0, .heapRef 0), (1, .unit)]
        { objects := #[.instance iuClsFocusLambda
            [("label", .i32 lbl), ("$focusRequester", .ext (.focusRequester frId))]] }) =
      none := by
  have h0 : Jvm.runJvmRes iuHooks 25 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invokeSuspend_prog
      (initIuSt [(0, .heapRef 0), (1, .unit)]
        { objects := #[.instance iuClsFocusLambda
            [("label", .i32 lbl), ("$focusRequester", .ext (.focusRequester frId))]] }) =
      Jvm.runJvmRes iuHooks 21 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invokeSuspend_prog
        ⟨4, [.i32 lbl],
          (initIuSt [(0, .heapRef 0), (1, .unit)]
            { objects := #[.instance iuClsFocusLambda
                [("label", .i32 lbl), ("$focusRequester", .ext (.focusRequester frId))]] }).locals,
          { objects := #[.instance iuClsFocusLambda
              [("label", .i32 lbl), ("$focusRequester", .ext (.focusRequester frId))]] },
          {}⟩ := rfl
  rw [h0]
  unfold Jvm.runJvmRes
  dsimp only [InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invokeSuspend_prog,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.JvmVal.asI32?_i32]
  rw [iuTableswitch_zero_ne lbl hne]
  rfl

/-- `invokeSuspend` propagates `Result.Failure` via `ResultKt.throwOnFailure` without requesting focus. -/
theorem focusCoroutine_invokeSuspend_failure_throws (frId errCode : Nat) :
    Jvm.runJvmRes iuHooks 25 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invokeSuspend_prog
      (initIuSt [(0, .heapRef 0), (1, .ext (.resultFailure errCode))]
        { objects := #[.instance iuClsFocusLambda
            [("label", .i32 0), ("$focusRequester", .ext (.focusRequester frId))]] }) =
      none := rfl

theorem focusCoroutine_create_equiv (frId contId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_create_prog
        (initIuSt [(0, .heapRef 0), (1, .unit), (2, .ext (.continuation contId))]
          { objects := #[.instance iuClsFocusLambda [("$focusRequester", .ext (.focusRequester frId))]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance iuClsFocusLambda
        [("label", .i32 0),
         ("arity", .i32 2),
         ("completion", .ext (.continuation contId)),
         ("$focusRequester", .ext (.focusRequester frId))]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem focusCoroutine_invoke_equiv (frId scopeId contId : Nat) (priorReqs : List Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          { objects := #[.instance iuClsFocusLambda [("$focusRequester", .ext (.focusRequester frId))]] }
          { focusRequests := priorReqs }) =
        some (.unit, endSt) ∧
      endSt.heap.focusRequests = frId :: priorReqs :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem focusCoroutine_invoke1_bridge_equiv (frId scopeId contId : Nat) (priorReqs : List Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20 InteractiveCellUniverseKt_InteractiveCellUniverse_1_1_invoke_1_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          { objects := #[.instance iuClsFocusLambda [("$focusRequester", .ext (.focusRequester frId))]] }
          { focusRequests := priorReqs }) =
        some (.unit, endSt) ∧
      endSt.heap.focusRequests = frId :: priorReqs :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-! ### Group 2: `InteractiveCellUniverseKt$InteractiveCellUniverse$3$1` (3 progs — `onKeyEvent`, 107 instrs) -/

theorem onKeyEvent_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_init_prog
        (initIuSt [(0, .heapRef 0), (1, .ext .temporalState), (2, .ext .universeState)]
          { objects := #[.instance iuClsKeyEventLambda []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance iuClsKeyEventLambda
        [("$resolvedInteractiveCellUniverseState", .ext .universeState),
         ("$temporalGameOfLifeState", .ext .temporalState)]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- Helper: stepping a single `Key.equals-impl0` when the two 64-bit key codes differ. -/
private theorem iuStep_keyEquals_ne
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {a b : UInt64}
    {stk : List IuVal} {locs : Nat → IuVal} {jh : Jvm.JvmHeap IuExt} {hp : IuHeap}
    (hne : a ≠ b) :
    Jvm.runJvmResFast iuHooks (f + 1) prog pc
      (.invokestatic "androidx/compose/ui/input/key/Key" "equals-impl0" "(JJ)Z" :: rest)
      ⟨pc0, .i64 b :: .i64 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast iuHooks f prog (pc + 1) rest
      ⟨pc + 1, .i32 0 :: stk, locs, jh, hp⟩ := by
  apply Jvm.runJvmResFast_invokestatic_step iuHooks
  have hbeq : (a == b) = false := beq_false_of_ne hne
  have h : Jvm.stepInvokeStaticGeneric iuHooks
      (⟨pc, .i64 b :: .i64 a :: stk, locs, jh, hp⟩ : IuState)
      "androidx/compose/ui/input/key/Key" "equals-impl0" "(JJ)Z" =
      .inl (some (⟨pc + 1, .i32 (if a == b then 1 else 0) :: stk, locs, jh, hp⟩ : IuState)) := rfl
  rw [h, hbeq]
  rfl

/-- Non-`KeyDown` events are never consumed and leave the editing state completely untouched. -/
theorem onKeyEvent_notKeyDown_equiv
    (st : UniverseEditingState) (key : AppKey) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨false, key, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- Shortcut 1 (`Spacebar`): toggles `isRunning` and returns `true`, matching `handleKeyEvent`. -/
theorem onKeyEvent_spacebar_equiv
    (st : UniverseEditingState) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨true, .spacebar, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 := by
  rcases st with ⟨board, sel, run, clip⟩
  cases run <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- Shortcut 2 (`Ctrl+A` vs plain `A`): triggers `onSelectAll` iff `isCtrlPressed = true`. -/
theorem onKeyEvent_keyA_equiv
    (st : UniverseEditingState) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨true, .keyA, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 := by
  cases ctrl <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- Shortcut 3 (`Ctrl+C` vs plain `C`): triggers `onCopy` and returns its boolean result iff `isCtrlPressed`. -/
theorem onKeyEvent_keyC_equiv
    (st : UniverseEditingState) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨true, .keyC, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 := by
  cases ctrl with
  | false => exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩
  | true =>
    let endSt : IuState :=
      ⟨106, [.boxedBool ((if (editingOnCopy st).1 then (1 : UInt32) else 0) != 0)],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (.rawKeyEvent ⟨true, .keyC, true⟩))) 2 (.i64 iuKeyCodeC),
        mkIuKeyEventLambdaHeap,
        { editing := (editingOnCopy st).2, pasteOffset := pasteOff }⟩
    have hrun := Jvm.runJvmRes_of_runJvmResFast0 iuHooks 120
      InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
      (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ⟨true, .keyC, true⟩))] mkIuKeyEventLambdaHeap
        { editing := st, pasteOffset := pasteOff })
      (.boxedBool ((if (editingOnCopy st).1 then (1 : UInt32) else 0) != 0), endSt)
      rfl rfl
    exact ⟨endSt, by simpa [handleKeyEvent, iuBoolI32_ne_zero] using hrun, rfl⟩

/-- Shortcut 4 (`Ctrl+V` vs plain `V`): triggers `onPaste` and returns `true` iff `isCtrlPressed`. -/
theorem onKeyEvent_keyV_equiv
    (st : UniverseEditingState) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨true, .keyV, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 := by
  cases ctrl <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- Shortcut 5 (`Ctrl+X` vs plain `X`): triggers `onCut` and returns its boolean result iff `isCtrlPressed`. -/
theorem onKeyEvent_keyX_equiv
    (st : UniverseEditingState) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨true, .keyX, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 := by
  cases ctrl with
  | false => exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩
  | true =>
    let endSt : IuState :=
      ⟨106, [.boxedBool ((if (editingOnCut st).1 then (1 : UInt32) else 0) != 0)],
        Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (.rawKeyEvent ⟨true, .keyX, true⟩))) 2 (.i64 iuKeyCodeX),
        mkIuKeyEventLambdaHeap,
        { editing := (editingOnCut st).2, pasteOffset := pasteOff }⟩
    have hrun := Jvm.runJvmRes_of_runJvmResFast0 iuHooks 120
      InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
      (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ⟨true, .keyX, true⟩))] mkIuKeyEventLambdaHeap
        { editing := st, pasteOffset := pasteOff })
      (.boxedBool ((if (editingOnCut st).1 then (1 : UInt32) else 0) != 0), endSt)
      rfl rfl
    exact ⟨endSt, by simpa [handleKeyEvent, iuBoolI32_ne_zero] using hrun, rfl⟩

/-- Shortcut 6 (`Escape`): triggers `onClearSelection` and returns `true`, matching `handleKeyEvent`. -/
theorem onKeyEvent_escape_equiv
    (st : UniverseEditingState) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨true, .escape, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

private def iuKeyEqInstr : Jvm.JvmInstr :=
  .invokestatic "androidx/compose/ui/input/key/Key" "equals-impl0" "(JJ)Z"

private theorem onKeyEvent_other_seg1 (K : Nat) (st : UniverseEditingState) (kc : UInt64) (ctrl : Bool) (pasteOff : Int × Int) :
    let ev : KeyEventModel := ⟨true, .other kc, ctrl⟩
    let locs2 : Nat → IuVal :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (IuExt.rawKeyEvent ev))) 2 (.i64 kc)
    let hp0 : IuHeap := { editing := st, pasteOffset := pasteOff }
    let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
    Jvm.runJvmResFast iuHooks (K + 15) prog 0 prog
      (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap hp0) =
    Jvm.runJvmResFast iuHooks K prog 15 (iuKeyEqInstr :: prog.drop 16)
      ⟨15, [.i64 iuKeyCodeSpacebar, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl

private theorem onKeyEvent_other_seg2 (K : Nat) (locs2 : Nat → IuVal) (kc : UInt64) (hp0 : IuHeap)
    (h2 : locs2 2 = .i64 kc) :
    let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
    Jvm.runJvmResFast iuHooks (K + 4) prog 16 (prog.drop 16)
      ⟨16, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
    Jvm.runJvmResFast iuHooks K prog 32 (iuKeyEqInstr :: prog.drop 33)
      ⟨32, [.i64 iuKeyCodeA, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := by
  let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
  have ha : Jvm.runJvmResFast iuHooks (K + 4) prog 16 (prog.drop 16) ⟨16, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 3) prog 29 (prog.drop 29) ⟨29, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  have hb : Jvm.runJvmResFast iuHooks (K + 3) prog 29 (prog.drop 29) ⟨29, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 2) prog 30 (prog.drop 30) ⟨30, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr iuHooks rfl (by simp) (by dsimp only [Jvm.stepInstr]; rw [h2]) rfl
  have hc : Jvm.runJvmResFast iuHooks (K + 2) prog 30 (prog.drop 30) ⟨30, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks K prog 32 (iuKeyEqInstr :: prog.drop 33)
        ⟨32, [.i64 iuKeyCodeA, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  exact ha.trans (hb.trans hc)

private theorem onKeyEvent_other_seg3 (K : Nat) (locs2 : Nat → IuVal) (kc : UInt64) (hp0 : IuHeap)
    (h2 : locs2 2 = .i64 kc) :
    let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
    Jvm.runJvmResFast iuHooks (K + 4) prog 33 (prog.drop 33)
      ⟨33, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
    Jvm.runJvmResFast iuHooks K prog 48 (iuKeyEqInstr :: prog.drop 49)
      ⟨48, [.i64 iuKeyCodeC, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := by
  let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
  have ha : Jvm.runJvmResFast iuHooks (K + 4) prog 33 (prog.drop 33) ⟨33, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 3) prog 45 (prog.drop 45) ⟨45, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  have hb : Jvm.runJvmResFast iuHooks (K + 3) prog 45 (prog.drop 45) ⟨45, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 2) prog 46 (prog.drop 46) ⟨46, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr iuHooks rfl (by simp) (by dsimp only [Jvm.stepInstr]; rw [h2]) rfl
  have hc : Jvm.runJvmResFast iuHooks (K + 2) prog 46 (prog.drop 46) ⟨46, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks K prog 48 (iuKeyEqInstr :: prog.drop 49)
        ⟨48, [.i64 iuKeyCodeC, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  exact ha.trans (hb.trans hc)

private theorem onKeyEvent_other_seg4 (K : Nat) (locs2 : Nat → IuVal) (kc : UInt64) (hp0 : IuHeap)
    (h2 : locs2 2 = .i64 kc) :
    let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
    Jvm.runJvmResFast iuHooks (K + 4) prog 49 (prog.drop 49)
      ⟨49, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
    Jvm.runJvmResFast iuHooks K prog 63 (iuKeyEqInstr :: prog.drop 64)
      ⟨63, [.i64 iuKeyCodeV, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := by
  let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
  have ha : Jvm.runJvmResFast iuHooks (K + 4) prog 49 (prog.drop 49) ⟨49, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 3) prog 60 (prog.drop 60) ⟨60, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  have hb : Jvm.runJvmResFast iuHooks (K + 3) prog 60 (prog.drop 60) ⟨60, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 2) prog 61 (prog.drop 61) ⟨61, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr iuHooks rfl (by simp) (by dsimp only [Jvm.stepInstr]; rw [h2]) rfl
  have hc : Jvm.runJvmResFast iuHooks (K + 2) prog 61 (prog.drop 61) ⟨61, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks K prog 63 (iuKeyEqInstr :: prog.drop 64)
        ⟨63, [.i64 iuKeyCodeV, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  exact ha.trans (hb.trans hc)

private theorem onKeyEvent_other_seg5 (K : Nat) (locs2 : Nat → IuVal) (kc : UInt64) (hp0 : IuHeap)
    (h2 : locs2 2 = .i64 kc) :
    let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
    Jvm.runJvmResFast iuHooks (K + 4) prog 64 (prog.drop 64)
      ⟨64, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
    Jvm.runJvmResFast iuHooks K prog 79 (iuKeyEqInstr :: prog.drop 80)
      ⟨79, [.i64 iuKeyCodeX, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := by
  let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
  have ha : Jvm.runJvmResFast iuHooks (K + 4) prog 64 (prog.drop 64) ⟨64, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 3) prog 76 (prog.drop 76) ⟨76, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  have hb : Jvm.runJvmResFast iuHooks (K + 3) prog 76 (prog.drop 76) ⟨76, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 2) prog 77 (prog.drop 77) ⟨77, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr iuHooks rfl (by simp) (by dsimp only [Jvm.stepInstr]; rw [h2]) rfl
  have hc : Jvm.runJvmResFast iuHooks (K + 2) prog 77 (prog.drop 77) ⟨77, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks K prog 79 (iuKeyEqInstr :: prog.drop 80)
        ⟨79, [.i64 iuKeyCodeX, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  exact ha.trans (hb.trans hc)

private theorem onKeyEvent_other_seg6 (K : Nat) (locs2 : Nat → IuVal) (kc : UInt64) (hp0 : IuHeap)
    (h2 : locs2 2 = .i64 kc) :
    let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
    Jvm.runJvmResFast iuHooks (K + 4) prog 80 (prog.drop 80)
      ⟨80, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
    Jvm.runJvmResFast iuHooks K prog 94 (iuKeyEqInstr :: prog.drop 95)
      ⟨94, [.i64 iuKeyCodeEscape, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := by
  let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
  have ha : Jvm.runJvmResFast iuHooks (K + 4) prog 80 (prog.drop 80) ⟨80, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 3) prog 91 (prog.drop 91) ⟨91, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  have hb : Jvm.runJvmResFast iuHooks (K + 3) prog 91 (prog.drop 91) ⟨91, [], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks (K + 2) prog 92 (prog.drop 92) ⟨92, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr iuHooks rfl (by simp) (by dsimp only [Jvm.stepInstr]; rw [h2]) rfl
  have hc : Jvm.runJvmResFast iuHooks (K + 2) prog 92 (prog.drop 92) ⟨92, [.i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
      Jvm.runJvmResFast iuHooks K prog 94 (iuKeyEqInstr :: prog.drop 95)
        ⟨94, [.i64 iuKeyCodeEscape, .i64 kc], locs2, mkIuKeyEventLambdaHeap, hp0⟩ := rfl
  exact ha.trans (hb.trans hc)

private theorem onKeyEvent_other_seg7 (locs2 : Nat → IuVal) (hp0 : IuHeap) :
    let prog := InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
    Jvm.runJvmResFast iuHooks 79 prog 95 (prog.drop 95)
      ⟨95, [.i32 0], locs2, mkIuKeyEventLambdaHeap, hp0⟩ =
    some (.boxedBool false, ⟨106, [.boxedBool false], locs2, mkIuKeyEventLambdaHeap, hp0⟩) := rfl

/-- Unhandled key codes (distinct from Spacebar, A, C, V, X, Escape) return `false` without mutating state. -/
theorem onKeyEvent_otherKey_equiv
    (st : UniverseEditingState) (kc : UInt64) (ctrl : Bool) (pasteOff : Int × Int)
    (hvalid : IuValidAppKey (.other kc)) :
    let ev : KeyEventModel := ⟨true, .other kc, ctrl⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 := by
  rcases hvalid with ⟨hsp, hA, hC, hV, hX, hEsc⟩
  let ev : KeyEventModel := ⟨true, .other kc, ctrl⟩
  let locs2 : Nat → IuVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (IuExt.rawKeyEvent ev))) 2 (.i64 kc)
  let hp0 : IuHeap := { editing := st, pasteOffset := pasteOff }
  have hl2 : locs2 2 = .i64 kc := rfl
  refine ⟨⟨106, [.boxedBool false], locs2, mkIuKeyEventLambdaHeap, hp0⟩, ?_, rfl⟩
  refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
  calc
    Jvm.runJvmResFast iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog 0
        InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap hp0)
      = _ := onKeyEvent_other_seg1 105 st kc ctrl pasteOff
    _ = _ := iuStep_keyEquals_ne hsp
    _ = _ := onKeyEvent_other_seg2 100 locs2 kc hp0 hl2
    _ = _ := iuStep_keyEquals_ne hA
    _ = _ := onKeyEvent_other_seg3 95 locs2 kc hp0 hl2
    _ = _ := iuStep_keyEquals_ne hC
    _ = _ := onKeyEvent_other_seg4 90 locs2 kc hp0 hl2
    _ = _ := iuStep_keyEquals_ne hV
    _ = _ := onKeyEvent_other_seg5 85 locs2 kc hp0 hl2
    _ = _ := iuStep_keyEquals_ne hX
    _ = _ := onKeyEvent_other_seg6 80 locs2 kc hp0 hl2
    _ = _ := iuStep_keyEquals_ne hEsc
    _ = _ := onKeyEvent_other_seg7 locs2 hp0

/-- Unified behavioral equivalence for `InteractiveCellUniverse$3$1.invoke-ZmokQxo`:
    for EVERY `UniverseEditingState`, EVERY valid `KeyEventModel`, and EVERY `pasteOffset`,
    the 107-instruction JVM method matches `InteractiveUniverseModel.handleKeyEvent` identically! -/
theorem onKeyEvent_invoke_matches_handleKeyEvent
    (st : UniverseEditingState) (ev : KeyEventModel) (pasteOff : Int × Int)
    (hvalid : IuValidAppKey ev.key) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 120 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.rawKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 := by
  rcases ev with ⟨down, key, ctrl⟩
  cases down with
  | false => exact onKeyEvent_notKeyDown_equiv st key ctrl pasteOff
  | true =>
    cases key with
    | spacebar => exact onKeyEvent_spacebar_equiv st ctrl pasteOff
    | keyA => exact onKeyEvent_keyA_equiv st ctrl pasteOff
    | keyC => exact onKeyEvent_keyC_equiv st ctrl pasteOff
    | keyV => exact onKeyEvent_keyV_equiv st ctrl pasteOff
    | keyX => exact onKeyEvent_keyX_equiv st ctrl pasteOff
    | escape => exact onKeyEvent_escape_equiv st ctrl pasteOff
    | other kc => exact onKeyEvent_otherKey_equiv st kc ctrl pasteOff hvalid

theorem onKeyEvent_invoke1_bridge_equiv
    (st : UniverseEditingState) (ev : KeyEventModel) (pasteOff : Int × Int) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20 InteractiveCellUniverseKt_InteractiveCellUniverse_3_1_invoke_1_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.boxedKeyEvent ev))] mkIuKeyEventLambdaHeap
          { editing := st, pasteOffset := pasteOff }) =
        some (.boxedBool (handleKeyEvent st ev pasteOff).1, endSt) ∧
      endSt.heap.editing = (handleKeyEvent st ev pasteOff).2 :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-! ### Group 3: `InteractiveCellUniverseStateKt$rememberInteractiveCellUniverseStateInternal$editingState$1$1` (10 progs) -/

theorem editingState_init_equiv (scopeId rwId parserId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_init_prog
        (initIuSt
          [(0, .heapRef 0),
           (1, .ext .selectionHolder),
           (2, .ext .temporalState),
           (3, .ext (.coroutineScope scopeId)),
           (4, .ext (.clipboardRw rwId)),
           (5, .ext (.cellStateParser parserId)),
           (6, .ext .mutableViewportState)]
          { objects := #[.instance iuClsEditingStateImpl []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance iuClsEditingStateImpl
        [("$mutableCellWindowViewportState", .ext .mutableViewportState),
         ("$cellStateParser", .ext (.cellStateParser parserId)),
         ("$clipboardReaderWriter", .ext (.clipboardRw rwId)),
         ("$coroutineScope", .ext (.coroutineScope scopeId)),
         ("$temporalGameOfLifeState", .ext .temporalState),
         ("$selectionStateHolder", .ext .selectionHolder)]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem editingState_getSelectionState_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_getSelectionState_prog
        (initIuSt [(0, .heapRef 0)] (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.ext (.selState st.selection), endSt) := by
  rcases st with ⟨board, sel, run, clip⟩
  cases sel <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem editingState_onCopy_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_prog
        (initIuSt [(0, .heapRef 0)] (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 (if (editingOnCopy st).1 then 1 else 0), endSt) ∧
      endSt.heap.editing = (editingOnCopy st).2 :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem editingState_onCut_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCut_prog
        (initIuSt [(0, .heapRef 0)] (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 (if (editingOnCut st).1 then 1 else 0), endSt) ∧
      endSt.heap.editing = (editingOnCut st).2 :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- Helper: stepping `Intrinsics.areEqual` comparing `.ext (.selState sel)` with `.ext (.selState .noSelection)`. -/
private theorem iuStep_areEqual_noSelection
    {f pc pc0 : Nat} {prog rest : List Jvm.JvmInstr} {sel : SelectionStateModel}
    {stk : List IuVal} {locs : Nat → IuVal} {jh : Jvm.JvmHeap IuExt} {hp : IuHeap} :
    Jvm.runJvmResFast iuHooks (f + 1) prog pc
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
      ⟨pc0, .ext (.selState .noSelection) :: .ext (.selState sel) :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast iuHooks f prog (pc + 1) rest
      ⟨pc + 1, .bool (sel == .noSelection) :: stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_step_of_stepInstr iuHooks rfl (by simp)
    (Jvm.stepInstr_areEqual iuHooks
      (iuExt_equalsModeled jh (.selState sel)) (iuExt_equalsModeled jh (.selState .noSelection))) rfl]
  rfl

private def iuAreEqualInstr : Jvm.JvmInstr :=
  .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"

private theorem editingState_onCopy1_pre
    (K : Nat) (scopeId rwId parserId : Nat) (isCut : Bool) (board : CellGrid)
    (sel : SelectionStateModel) (run : Bool) (clip : Option CellGrid) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let cutV : IuVal := .i32 (if isCut then 1 else 0)
    let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
    let locs2 : Nat → IuVal :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 cutV) 2 (.ext (IuExt.selState sel))
    Jvm.runJvmResFast iuHooks (K + 8) prog 0 prog (initIuSt [(0, .heapRef 0), (1, cutV)] jh0 hp0) =
    Jvm.runJvmResFast iuHooks K prog 8 (iuAreEqualInstr :: prog.drop 9)
      ⟨8, [.ext (.selState .noSelection), .ext (.selState sel)], locs2, jh0, hp0⟩ := by
  cases sel <;> rfl

private theorem editingState_onCopy1_noSel
    (scopeId rwId parserId : Nat) (isCut : Bool) (board : CellGrid) (run : Bool) (clip : Option CellGrid) :
    let st : UniverseEditingState := ⟨board, .noSelection, run, clip⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 90
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if isCut then 1 else 0))]
          (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 0, endSt) ∧
      endSt.heap.editing = st ∧ endSt.heap.launchedCopy = none :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

private theorem editingState_onCopy1_transient
    (scopeId rwId parserId : Nat) (isCut : Bool) (board : CellGrid) (run : Bool) (clip : Option CellGrid) :
    let st : UniverseEditingState := ⟨board, .transientSelectingBox, run, clip⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 90
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if isCut then 1 else 0))]
          (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 0, endSt) ∧
      endSt.heap.editing = st ∧ endSt.heap.launchedCopy = none :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

private theorem editingState_onCopy1_selection
    (scopeId rwId parserId : Nat) (isCut : Bool) (board cells : CellGrid) (offset : Coord)
    (run : Bool) (clip : Option CellGrid) :
    let st : UniverseEditingState := ⟨board, .selection cells offset, run, clip⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 90
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if isCut then 1 else 0))]
          (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 0, endSt) ∧
      endSt.heap.editing = st ∧ endSt.heap.launchedCopy = none := by
  let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
  let jh0 := mkIuEditingStateHeap scopeId rwId parserId
  let cutV : IuVal := .i32 (if isCut then 1 else 0)
  let sel : SelectionStateModel := .selection cells offset
  let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
  let locs2 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 cutV) 2 (.ext (IuExt.selState sel))
  have hpost : Jvm.runJvmResFast iuHooks 81 prog 9 (prog.drop 9) ⟨9, [.bool false], locs2, jh0, hp0⟩ =
      some (.i32 0, ⟨70, [.i32 0], locs2, jh0, hp0⟩) := rfl
  refine ⟨⟨70, [.i32 0], locs2, jh0, hp0⟩, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
  exact (editingState_onCopy1_pre 82 scopeId rwId parserId isCut board sel run clip).trans
    ((iuStep_areEqual_noSelection).trans hpost)

private theorem editingState_onCopy1_fixed_w0
    (scopeId rwId parserId : Nat) (isCut : Bool) (board : CellGrid) (topLeft : Coord) (h : Int)
    (run : Bool) (clip : Option CellGrid) :
    let st : UniverseEditingState := ⟨board, .fixedSelectingBox topLeft 0 h, run, clip⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 90
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if isCut then 1 else 0))]
          (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 0, endSt) ∧
      endSt.heap.editing = st ∧ endSt.heap.launchedCopy = none := by
  let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
  let jh0 := mkIuEditingStateHeap scopeId rwId parserId
  let cutV : IuVal := .i32 (if isCut then 1 else 0)
  let sel : SelectionStateModel := .fixedSelectingBox topLeft 0 h
  let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
  let locs2 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 cutV) 2 (.ext (IuExt.selState sel))
  have hpost : Jvm.runJvmResFast iuHooks 81 prog 9 (prog.drop 9) ⟨9, [.bool false], locs2, jh0, hp0⟩ =
      some (.i32 0, ⟨70, [.i32 0], locs2, jh0, hp0⟩) := rfl
  refine ⟨⟨70, [.i32 0], locs2, jh0, hp0⟩, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
  exact (editingState_onCopy1_pre 82 scopeId rwId parserId isCut board sel run clip).trans
    ((iuStep_areEqual_noSelection).trans hpost)

private theorem editingState_onCopy1_fixed_to24
    (K : Nat) (scopeId rwId parserId : Nat) (isCut : Bool) (board : CellGrid) (topLeft : Coord) (w h : Int)
    (run : Bool) (clip : Option CellGrid) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let cutV : IuVal := .i32 (if isCut then 1 else 0)
    let sel : SelectionStateModel := .fixedSelectingBox topLeft w h
    let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
    let locs2 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 cutV) 2 (.ext (IuExt.selState sel))
    Jvm.runJvmResFast iuHooks (K + 13) prog 9 (prog.drop 9) ⟨9, [.bool false], locs2, jh0, hp0⟩ =
    Jvm.runJvmResFast iuHooks K prog 24 (.ifeq 64 :: prog.drop 25)
      ⟨24, [.i32 (Int32.ofInt w).toUInt32], locs2, jh0, hp0⟩ := rfl

private theorem editingState_onCopy1_fixed_h0
    (scopeId rwId parserId : Nat) (isCut : Bool) (board : CellGrid) (topLeft : Coord) (w : Int)
    (run : Bool) (clip : Option CellGrid) (hwU : ((Int32.ofInt w).toUInt32 == 0) = false) :
    let st : UniverseEditingState := ⟨board, .fixedSelectingBox topLeft w 0, run, clip⟩
    ∃ endSt,
      Jvm.runJvmRes iuHooks 90
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if isCut then 1 else 0))]
          (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 0, endSt) ∧
      endSt.heap.editing = st ∧ endSt.heap.launchedCopy = none := by
  let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
  let jh0 := mkIuEditingStateHeap scopeId rwId parserId
  let cutV : IuVal := .i32 (if isCut then 1 else 0)
  let sel : SelectionStateModel := .fixedSelectingBox topLeft w 0
  let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
  let locs2 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 cutV) 2 (.ext (IuExt.selState sel))
  have hpost : Jvm.runJvmResFast iuHooks 67 prog 25 (prog.drop 25) ⟨25, [], locs2, jh0, hp0⟩ =
      some (.i32 0, ⟨70, [.i32 0], locs2, jh0, hp0⟩) := rfl
  refine ⟨⟨70, [.i32 0], locs2, jh0, hp0⟩, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl, rfl⟩
  exact (editingState_onCopy1_pre 82 scopeId rwId parserId isCut board sel run clip).trans
    ((iuStep_areEqual_noSelection).trans
      ((editingState_onCopy1_fixed_to24 68 scopeId rwId parserId isCut board topLeft w 0 run clip).trans
        ((Jvm.runJvmResFast_ifeq_fallthrough iuHooks hwU).trans hpost)))

private theorem editingState_onCopy1_fixed_25to28
    (K : Nat) (scopeId rwId parserId : Nat) (isCut : Bool) (board : CellGrid) (topLeft : Coord) (w h : Int)
    (run : Bool) (clip : Option CellGrid) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let cutV : IuVal := .i32 (if isCut then 1 else 0)
    let sel : SelectionStateModel := .fixedSelectingBox topLeft w h
    let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
    let locs2 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 cutV) 2 (.ext (IuExt.selState sel))
    Jvm.runJvmResFast iuHooks (K + 3) prog 25 (prog.drop 25) ⟨25, [], locs2, jh0, hp0⟩ =
    Jvm.runJvmResFast iuHooks K prog 28 (.ifeq 64 :: prog.drop 29)
      ⟨28, [.i32 (Int32.ofInt h).toUInt32], locs2, jh0, hp0⟩ := rfl

private theorem editingState_onCopy1_fixed_copy_post
    (scopeId rwId parserId : Nat) (board : CellGrid) (topLeft : Coord) (w h : Int)
    (run : Bool) (clip : Option CellGrid) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let sel : SelectionStateModel := .fixedSelectingBox topLeft w h
    let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
    let locs2 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.i32 0)) 2 (.ext (IuExt.selState sel))
    ∃ endSt,
      Jvm.runJvmResFast iuHooks 63 prog 29 (prog.drop 29) ⟨29, [], locs2, jh0, hp0⟩ = some (.i32 1, endSt) ∧
      endSt.heap.editing = ⟨board, sel, run, some (getSelectedCellsModel board sel)⟩ ∧
      endSt.heap.launchedCopy = some (getSelectedCellsModel board sel, rwId) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem editingState_onCopy1_fixed_cut_post
    (scopeId rwId parserId : Nat) (board : CellGrid) (topLeft : Coord) (w h : Int)
    (run : Bool) (clip : Option CellGrid) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let sel : SelectionStateModel := .fixedSelectingBox topLeft w h
    let hp0 : IuHeap := { editing := ⟨board, sel, run, clip⟩ }
    let locs2 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.i32 1)) 2 (.ext (IuExt.selState sel))
    ∃ endSt,
      Jvm.runJvmResFast iuHooks 63 prog 29 (prog.drop 29) ⟨29, [], locs2, jh0, hp0⟩ = some (.i32 1, endSt) ∧
      endSt.heap.editing =
        ⟨subtractCells board (getSelectedCellsModel board sel), sel, run,
         some (getSelectedCellsModel board sel)⟩ ∧
      endSt.heap.launchedCopy = some (getSelectedCellsModel board sel, rwId) :=
  ⟨_, rfl, rfl, rfl⟩

/-- Full behavioral equivalence for `editingState$1$1.onCopy(isCut: Boolean)` (71 instrs):
    covers ALL 4 `SelectionStateModel` variants (`NoSelection`, `TransientSelectingBox`, `Selection`,
    `FixedSelectingBox`), degenerate `width = 0` / `height = 0`, `isCut = false` (read-only board),
    and `isCut = true` (exact `subtractCells`), matching `InteractiveUniverseModel.editingOnCopyCut`! -/
theorem editingState_onCopy1_equiv
    (scopeId rwId parserId : Nat) (isCut : Bool) (st : UniverseEditingState)
    (hbounds : ∀ tl w h, st.selection = .fixedSelectingBox tl w h → IuInInt32 w ∧ IuInInt32 h) :
    let res := editingOnCopyCut isCut st
    ∃ endSt,
      Jvm.runJvmRes iuHooks 90
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onCopy_1_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if isCut then 1 else 0))]
          (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 (if res.1 then 1 else 0), endSt) ∧
      endSt.heap.editing = res.2 ∧
      (res.1 = true → endSt.heap.launchedCopy = some (getSelectedCellsModel st.board st.selection, rwId)) ∧
      (res.1 = false → endSt.heap.launchedCopy = none) := by
  rcases st with ⟨board, sel, run, clip⟩
  cases sel with
  | noSelection =>
    obtain ⟨endSt, h1, h2, h3⟩ := editingState_onCopy1_noSel scopeId rwId parserId isCut board run clip
    exact ⟨endSt, h1, h2, (fun hc => by cases hc), (fun _ => h3)⟩
  | transientSelectingBox =>
    obtain ⟨endSt, h1, h2, h3⟩ := editingState_onCopy1_transient scopeId rwId parserId isCut board run clip
    exact ⟨endSt, h1, h2, (fun hc => by cases hc), (fun _ => h3)⟩
  | selection cells offset =>
    obtain ⟨endSt, h1, h2, h3⟩ := editingState_onCopy1_selection scopeId rwId parserId isCut board cells offset run clip
    exact ⟨endSt, h1, h2, (fun hc => by cases hc), (fun _ => h3)⟩
  | fixedSelectingBox topLeft w h =>
    obtain ⟨hwB, hhB⟩ := hbounds topLeft w h rfl
    by_cases hw0 : w = 0
    · subst hw0
      dsimp only [editingOnCopyCut]
      simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨endSt, h1, h2, h3⟩ := editingState_onCopy1_fixed_w0 scopeId rwId parserId isCut board topLeft h run clip
      exact ⟨endSt, h1, h2, (fun hc => by cases hc), (fun _ => h3)⟩
    · have hwU : ((Int32.ofInt w).toUInt32 == 0) = false :=
        beq_false_of_ne (fun hz => hw0 ((iuInt32_ofInt_toUInt32_eq_zero_iff hwB).mp hz))
      by_cases hh0 : h = 0
      · subst hh0
        dsimp only [editingOnCopyCut]
        simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨endSt, h1, h2, h3⟩ := editingState_onCopy1_fixed_h0 scopeId rwId parserId isCut board topLeft w run clip hwU
        exact ⟨endSt, h1, h2, (fun hc => by cases hc), (fun _ => h3)⟩
      · have hhU : ((Int32.ofInt h).toUInt32 == 0) = false :=
          beq_false_of_ne (fun hz => hh0 ((iuInt32_ofInt_toUInt32_eq_zero_iff hhB).mp hz))
        have hwb : (w != 0) = true := bne_iff_ne.mpr hw0
        have hhb : (h != 0) = true := bne_iff_ne.mpr hh0
        dsimp only [editingOnCopyCut]
        simp only [hwb, hhb, Bool.and_self, ↓reduceIte]
        cases isCut with
        | false =>
          obtain ⟨endSt, hend, hed, hlc⟩ := editingState_onCopy1_fixed_copy_post scopeId rwId parserId board topLeft w h run clip
          refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, hed, (fun _ => hlc), (fun hc => by cases hc)⟩
          exact (editingState_onCopy1_pre 82 scopeId rwId parserId false board (.fixedSelectingBox topLeft w h) run clip).trans
            ((iuStep_areEqual_noSelection).trans
              ((editingState_onCopy1_fixed_to24 68 scopeId rwId parserId false board topLeft w h run clip).trans
                ((Jvm.runJvmResFast_ifeq_fallthrough iuHooks hwU).trans
                  ((editingState_onCopy1_fixed_25to28 64 scopeId rwId parserId false board topLeft w h run clip).trans
                    ((Jvm.runJvmResFast_ifeq_fallthrough iuHooks hhU).trans hend)))))
        | true =>
          obtain ⟨endSt, hend, hed, hlc⟩ := editingState_onCopy1_fixed_cut_post scopeId rwId parserId board topLeft w h run clip
          refine ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, hed, (fun _ => hlc), (fun hc => by cases hc)⟩
          exact (editingState_onCopy1_pre 82 scopeId rwId parserId true board (.fixedSelectingBox topLeft w h) run clip).trans
            ((iuStep_areEqual_noSelection).trans
              ((editingState_onCopy1_fixed_to24 68 scopeId rwId parserId true board topLeft w h run clip).trans
                ((Jvm.runJvmResFast_ifeq_fallthrough iuHooks hwU).trans
                  ((editingState_onCopy1_fixed_25to28 64 scopeId rwId parserId true board topLeft w h run clip).trans
                    ((Jvm.runJvmResFast_ifeq_fallthrough iuHooks hhU).trans hend)))))

theorem editingState_onPaste_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onPaste_prog
        (initIuSt [(0, .heapRef 0)] (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.unit, endSt) ∧
      endSt.heap.launchedPaste = some (parserId, rwId, 0) ∧
      endSt.heap.editing = st :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl⟩

private theorem iuOnApplyPaste_loop_nil_tail
    (scopeId rwId parserId : Nat) (cells : CellGrid) (offset : Coord)
    (acc : CellGrid) (run : Bool) (clip : Option CellGrid)
    (pasteOff : Int × Int) (vpOff : UInt64) (vpSc : Float32)
    (fReqs : List Nat) (lCopy : Option (CellGrid × Nat)) (lPaste : Option (Nat × Nat × Nat))
    (nextU sid vid : Nat) (locs : Nat → IuVal) (extraFuel : Nat) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let hpAfterBoard : IuHeap :=
      ⟨⟨acc, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
        fReqs, lCopy, lPaste, [], nextU, sid, vid⟩
    ∃ endSt,
      Jvm.runJvmResFast iuHooks ((extraFuel + 4) + 13) prog 74 (prog.drop 74)
        ⟨74, [.heapRef 0], locs, jh0, hpAfterBoard⟩ = some (.i32 1, endSt) ∧
      endSt.heap.editing = ⟨acc, .noSelection, run, clip⟩ :=
  ⟨_, rfl, rfl⟩

private theorem iuOnApplyPaste_loop_nil
    (scopeId rwId parserId : Nat) (cells : CellGrid) (offset : Coord)
    (acc board0 : CellGrid) (run : Bool) (clip : Option CellGrid)
    (pasteOff : Int × Int) (vpOff : UInt64) (vpSc : Float32)
    (fReqs : List Nat) (lCopy : Option (CellGrid × Nat)) (lPaste : Option (Nat × Nat × Nat))
    (nextU sid vid : Nat) (locs : Nat → IuVal) (extraFuel : Nat)
    (h0 : locs 0 = .heapRef 0) (h6 : locs 6 = .ext (.cellState acc))
    (h7 : locs 7 = .ext .coordIter) (h13 : locs 13 = .ext .temporalState) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let hpNil : IuHeap :=
      ⟨⟨board0, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
        fReqs, lCopy, lPaste, [], nextU, sid, vid⟩
    ∃ endSt,
      Jvm.runJvmResFast iuHooks (extraFuel + 25) prog 40 (prog.drop 40)
        ⟨40, [], locs, jh0, hpNil⟩ = some (.i32 1, endSt) ∧
      endSt.heap.editing = ⟨acc, .noSelection, run, clip⟩ := by
  let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
  let jh0 := mkIuEditingStateHeap scopeId rwId parserId
  let hpNil : IuHeap :=
    ⟨⟨board0, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
      fReqs, lCopy, lPaste, [], nextU, sid, vid⟩
  let hpAfterBoard : IuHeap :=
    ⟨⟨acc, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
      fReqs, lCopy, lPaste, [], nextU, sid, vid⟩
  have hfuel : extraFuel + 25 = (extraFuel + 4) + 21 := by omega
  have h41 : ∀ M, Jvm.runJvmResFast iuHooks (M + 2) prog 41 (prog.drop 41)
      ⟨41, [.ext .coordIter], locs, jh0, hpNil⟩ =
      Jvm.runJvmResFast iuHooks M prog 69 (prog.drop 69)
        ⟨69, [], locs, jh0, hpNil⟩ := fun _ => rfl
  have h71 : ∀ M, Jvm.runJvmResFast iuHooks (M + 2) prog 71 (prog.drop 71)
      ⟨71, [.ext .temporalState, .ext (.cellState acc)], locs, jh0, hpNil⟩ =
      Jvm.runJvmResFast iuHooks M prog 73 (prog.drop 73)
        ⟨73, [], locs, jh0, hpAfterBoard⟩ := fun _ => rfl
  obtain ⟨endSt, hend, hed⟩ := iuOnApplyPaste_loop_nil_tail scopeId rwId parserId cells offset acc run clip
    pasteOff vpOff vpSc fReqs lCopy lPaste nextU sid vid locs extraFuel
  refine ⟨endSt, ?_, hed⟩
  rw [hfuel]
  exact (iuStep_aload h7).trans ((h41 ((extraFuel + 4) + 18)).trans ((iuStep_aload h6).trans ((iuStep_aload h13).trans
    ((h71 ((extraFuel + 4) + 14)).trans ((iuStep_aload h0).trans hend)))))

private theorem iuOnApplyPaste_loop_cons_s47
    (scopeId rwId parserId : Nat) (c : Coord) (acc : CellGrid) (locs1 : Nat → IuVal)
    (hpPost : IuHeap) (M : Nat)
    (h8 : locs1 8 = .ext (.boxedIntOffset (iuPackCoord c))) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let locs2 := Jvm.setLocal locs1 9 (.i64 (iuPackCoord c))
    let locs3 := Jvm.setLocal locs2 11 (.ext (.cellState acc))
    let locs4 := Jvm.setLocal locs3 12 (.i32 0)
    Jvm.runJvmResFast iuHooks (M + 9) prog 47 (prog.drop 47) ⟨47, [.ext (.cellState acc)], locs1, jh0, hpPost⟩ =
    Jvm.runJvmResFast iuHooks M prog 56 (prog.drop 56)
      ⟨56, [.i64 (iuPackCoord c), .ext (.cellState acc)], locs4, jh0, hpPost⟩ := by
  let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
  let jh0 := mkIuEditingStateHeap scopeId rwId parserId
  have ha : Jvm.runJvmResFast iuHooks (M + 9) prog 47 (prog.drop 47) ⟨47, [.ext (.cellState acc)], locs1, jh0, hpPost⟩ =
      Jvm.runJvmResFast iuHooks (M + 8) prog 48 (prog.drop 48)
        ⟨48, [.ext (.boxedIntOffset (iuPackCoord c)), .ext (.cellState acc)], locs1, jh0, hpPost⟩ :=
    iuStep_aload h8
  have hb : Jvm.runJvmResFast iuHooks (M + 8) prog 48 (prog.drop 48)
      ⟨48, [.ext (.boxedIntOffset (iuPackCoord c)), .ext (.cellState acc)], locs1, jh0, hpPost⟩ =
      Jvm.runJvmResFast iuHooks M prog 56 (prog.drop 56)
        ⟨56, [.i64 (iuPackCoord c), .ext (.cellState acc)],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 9 (.i64 (iuPackCoord c))) 11 (.ext (.cellState acc))) 12 (.i32 0),
          jh0, hpPost⟩ := rfl
  exact ha.trans hb

private theorem iuOnApplyPaste_loop_cons_s61
    (scopeId rwId parserId : Nat) (cells : CellGrid) (c offset : Coord) (acc : CellGrid)
    (locs4 : Nat → IuVal) (hpPost : IuHeap) (M : Nat) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let bb := boundingBoxCells cells
    let acc' := withCell acc (unpackCoord (iuIntOffsetMinus (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset))
      (iuPackCoord (bb.1, bb.2.1)))) true
    let locs5 := Jvm.setLocal locs4 6 (.ext (.cellState acc'))
    Jvm.runJvmResFast iuHooks (M + 7) prog 61 (prog.drop 61)
      ⟨61, [.ext (.cellState cells), .i64 (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset)), .ext (.cellState acc)],
        locs4, jh0, hpPost⟩ =
    Jvm.runJvmResFast iuHooks M prog 68 (.goto 40 :: prog.drop 69)
      ⟨68, [], locs5, jh0, hpPost⟩ := rfl

private theorem iuOnApplyPaste_loop_cons_step
    (scopeId rwId parserId : Nat) (cells : CellGrid) (offset c : Coord) (cs : List Coord)
    (acc board0 : CellGrid) (run : Bool) (clip : Option CellGrid)
    (pasteOff : Int × Int) (vpOff : UInt64) (vpSc : Float32)
    (fReqs : List Nat) (lCopy : Option (CellGrid × Nat)) (lPaste : Option (Nat × Nat × Nat))
    (nextU sid vid : Nat) (locs : Nat → IuVal) (extraFuel : Nat)
    (h1 : locs 1 = .ext (.selState (.selection cells offset)))
    (h2 : locs 2 = .ext (.cellState cells))
    (h6 : locs 6 = .ext (.cellState acc))
    (h7 : locs 7 = .ext .coordIter) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let bb := boundingBoxCells cells
    let acc' := withCell acc (unpackCoord (iuIntOffsetMinus (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset))
      (iuPackCoord (bb.1, bb.2.1)))) true
    let locs1 := Jvm.setLocal locs 8 (.ext (.boxedIntOffset (iuPackCoord c)))
    let locs2 := Jvm.setLocal locs1 9 (.i64 (iuPackCoord c))
    let locs3 := Jvm.setLocal locs2 11 (.ext (.cellState acc))
    let locs4 := Jvm.setLocal locs3 12 (.i32 0)
    let locs5 := Jvm.setLocal locs4 6 (.ext (.cellState acc'))
    let hpPre : IuHeap :=
      ⟨⟨board0, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
        fReqs, lCopy, lPaste, c :: cs, nextU, sid, vid⟩
    let hpPost : IuHeap :=
      ⟨⟨board0, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
        fReqs, lCopy, lPaste, cs, nextU, sid, vid⟩
    Jvm.runJvmResFast iuHooks (extraFuel + 30 * (cs.length + 1) + 25) prog 40 (prog.drop 40)
      ⟨40, [], locs, jh0, hpPre⟩ =
    Jvm.runJvmResFast iuHooks ((extraFuel + 1) + 30 * cs.length + 25) prog 40 (prog.drop 40)
      ⟨40, [], locs5, jh0, hpPost⟩ := by
  let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
  let jh0 := mkIuEditingStateHeap scopeId rwId parserId
  let locs1 := Jvm.setLocal locs 8 (.ext (.boxedIntOffset (iuPackCoord c)))
  let locs2 := Jvm.setLocal locs1 9 (.i64 (iuPackCoord c))
  let locs3 := Jvm.setLocal locs2 11 (.ext (.cellState acc))
  let locs4 := Jvm.setLocal locs3 12 (.i32 0)
  let hpPre : IuHeap :=
    ⟨⟨board0, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
      fReqs, lCopy, lPaste, c :: cs, nextU, sid, vid⟩
  let hpPost : IuHeap :=
    ⟨⟨board0, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
      fReqs, lCopy, lPaste, cs, nextU, sid, vid⟩
  let K := (extraFuel + 1) + 30 * cs.length + 25
  have hfuel : extraFuel + 30 * (cs.length + 1) + 25 = K + 29 := by omega
  have h41 : ∀ M, Jvm.runJvmResFast iuHooks (M + 2) prog 41 (prog.drop 41) ⟨41, [.ext .coordIter], locs, jh0, hpPre⟩ =
      Jvm.runJvmResFast iuHooks M prog 43 (prog.drop 43) ⟨43, [], locs, jh0, hpPre⟩ := fun _ => rfl
  have h44 : ∀ M, Jvm.runJvmResFast iuHooks (M + 2) prog 44 (prog.drop 44) ⟨44, [.ext .coordIter], locs, jh0, hpPre⟩ =
      Jvm.runJvmResFast iuHooks M prog 46 (prog.drop 46) ⟨46, [], locs1, jh0, hpPost⟩ := fun _ => rfl
  have h6_1 : locs1 6 = .ext (.cellState acc) := by simp [locs1, Jvm.setLocal, h6]
  have h8_1 : locs1 8 = .ext (.boxedIntOffset (iuPackCoord c)) := by simp [locs1, Jvm.setLocal]
  have h1_4 : locs4 1 = .ext (.selState (.selection cells offset)) := by
    simp [locs4, locs3, locs2, locs1, Jvm.setLocal, h1]
  have h57 : ∀ M, Jvm.runJvmResFast iuHooks (M + 3) prog 57 (prog.drop 57)
      ⟨57, [.ext (.selState (.selection cells offset)), .i64 (iuPackCoord c), .ext (.cellState acc)], locs4, jh0, hpPost⟩ =
      Jvm.runJvmResFast iuHooks M prog 60 (prog.drop 60)
        ⟨60, [.i64 (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset)), .ext (.cellState acc)], locs4, jh0, hpPost⟩ := fun _ => rfl
  have h2_4 : locs4 2 = .ext (.cellState cells) := by
    simp [locs4, locs3, locs2, locs1, Jvm.setLocal, h2]
  rw [hfuel]
  exact (iuStep_aload h7).trans ((h41 (K + 26)).trans ((iuStep_aload h7).trans ((h44 (K + 23)).trans
    ((iuStep_aload h6_1).trans ((iuOnApplyPaste_loop_cons_s47 scopeId rwId parserId c acc locs1 hpPost (K + 13) h8_1).trans
      ((iuStep_aload h1_4).trans ((h57 (K + 9)).trans ((iuStep_aload h2_4).trans
        ((iuOnApplyPaste_loop_cons_s61 scopeId rwId parserId cells c offset acc locs4 hpPost (K + 1)).trans
          (Jvm.runJvmResFast_goto iuHooks))))))))))

/-- Loop invariant for the `aliveCells.fold` loop (PC 40..68) inside `onApplyPaste_prog`:
    folds every remaining coordinate `c` in `rem` via `withCell acc (unpackCoord ((c + offset) - bb.topLeft)) true`,
    then writes the resulting board, resets `selection` to `NoSelection`, and returns `1`. -/
private theorem iuOnApplyPaste_loop
    (scopeId rwId parserId : Nat)
    (cells : CellGrid) (offset : Coord)
    (rem : List Coord) (acc : CellGrid)
    (board0 : CellGrid) (run : Bool) (clip : Option CellGrid)
    (pasteOff : Int × Int) (vpOff : UInt64) (vpSc : Float32)
    (fReqs : List Nat) (lCopy : Option (CellGrid × Nat)) (lPaste : Option (Nat × Nat × Nat))
    (nextU sid vid : Nat) (locs : Nat → IuVal) (extraFuel : Nat)
    (h0 : locs 0 = .heapRef 0)
    (h1 : locs 1 = .ext (.selState (.selection cells offset)))
    (h2 : locs 2 = .ext (.cellState cells))
    (h6 : locs 6 = .ext (.cellState acc))
    (h7 : locs 7 = .ext .coordIter)
    (h13 : locs 13 = .ext .temporalState) :
    let bb := boundingBoxCells cells
    let stepFn := fun (a : CellGrid) (c : Coord) =>
      withCell a (unpackCoord (iuIntOffsetMinus (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset))
        (iuPackCoord (bb.1, bb.2.1)))) true
    let finalBoard := rem.foldl stepFn acc
    ∃ endSt,
      Jvm.runJvmResFast iuHooks (extraFuel + 30 * rem.length + 25)
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
        40
        (InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog.drop 40)
        ⟨40, [], locs, mkIuEditingStateHeap scopeId rwId parserId,
          ⟨⟨board0, .selection cells offset, run, clip⟩, initialCardsState, pasteOff, vpOff, vpSc,
            fReqs, lCopy, lPaste, rem, nextU, sid, vid⟩⟩ =
        some (.i32 1, endSt) ∧
      endSt.heap.editing = ⟨finalBoard, .noSelection, run, clip⟩ := by
  induction rem generalizing acc locs extraFuel with
  | nil =>
    exact iuOnApplyPaste_loop_nil scopeId rwId parserId cells offset acc board0 run clip
      pasteOff vpOff vpSc fReqs lCopy lPaste nextU sid vid locs extraFuel h0 h6 h7 h13
  | cons c cs ih =>
    dsimp only [List.foldl, List.length_cons]
    let bb := boundingBoxCells cells
    let acc' := withCell acc (unpackCoord (iuIntOffsetMinus (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset))
      (iuPackCoord (bb.1, bb.2.1)))) true
    let locs1 := Jvm.setLocal locs 8 (.ext (.boxedIntOffset (iuPackCoord c)))
    let locs2 := Jvm.setLocal locs1 9 (.i64 (iuPackCoord c))
    let locs3 := Jvm.setLocal locs2 11 (.ext (.cellState acc))
    let locs4 := Jvm.setLocal locs3 12 (.i32 0)
    let locs5 := Jvm.setLocal locs4 6 (.ext (.cellState acc'))
    have hstep := iuOnApplyPaste_loop_cons_step scopeId rwId parserId cells offset c cs acc board0 run clip
      pasteOff vpOff vpSc fReqs lCopy lPaste nextU sid vid locs extraFuel h1 h2 h6 h7
    rw [hstep]
    exact ih acc' locs5 (extraFuel + 1)
      (by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, h0])
      (by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, h1])
      (by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, h2])
      (by simp [locs5, Jvm.setLocal])
      (by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, h7])
      (by simp [locs5, locs4, locs3, locs2, locs1, Jvm.setLocal, h13])

private theorem iuOnApplyPaste_sel_pre2
    (scopeId rwId parserId : Nat) (board cells : CellGrid) (offset : Coord)
    (run : Bool) (clip : Option CellGrid) (K : Nat) :
    let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
    let jh0 := mkIuEditingStateHeap scopeId rwId parserId
    let hp0 : IuHeap := { editing := ⟨board, .selection cells offset, run, clip⟩ }
    let locs1 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (IuExt.selState (.selection cells offset)))
    ∃ locs40',
      Jvm.runJvmResFast iuHooks (K + 29) prog 9 (prog.drop 9)
        ⟨9, [.bool false], locs1, jh0, hp0⟩ =
      Jvm.runJvmResFast iuHooks K prog 40 (prog.drop 40)
        ⟨40, [], locs40', jh0, { hp0 with iterCells := cells }⟩ ∧
      locs40' 0 = .heapRef 0 ∧
      locs40' 1 = .ext (.selState (.selection cells offset)) ∧
      locs40' 2 = .ext (.cellState cells) ∧
      locs40' 6 = .ext (.cellState board) ∧
      locs40' 7 = .ext .coordIter ∧
      locs40' 13 = .ext .temporalState :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Full behavioral equivalence for `editingState$1$1.onApplyPaste()` (91 instrs):
    covers ALL 4 `SelectionStateModel` variants and proves the `withCell` iterator fold loop
    computes `offset + cur.offset - bb.topLeft` and matches `InteractiveUniverseModel.editingOnApplyPaste`! -/
theorem editingState_onApplyPaste_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState)
    (hbounds : ∀ cells offset, st.selection = .selection cells offset →
      let bb := boundingBoxCells cells
      ∀ c ∈ cells,
        IuInInt32 (c.1 + (offset.1 - bb.1)) ∧ IuInInt32 (c.2 + (offset.2 - bb.2.1))) :
    let res := editingOnApplyPaste st
    ∃ endSt,
      Jvm.runJvmRes iuHooks (30 * (match st.selection with | .selection cs _ => cs.length | _ => 0) + 80)
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
        (initIuSt [(0, .heapRef 0)] (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.i32 (if res.1 then 1 else 0), endSt) ∧
      endSt.heap.editing = res.2 := by
  rcases st with ⟨board, sel, run, clip⟩
  let prog := InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onApplyPaste_prog
  let jh0 := mkIuEditingStateHeap scopeId rwId parserId
  let eqInstr : Jvm.JvmInstr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z"
  cases sel with
  | noSelection =>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩
  | transientSelectingBox =>
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩
  | fixedSelectingBox topLeft w h =>
    dsimp only [editingOnApplyPaste]
    let selVal : SelectionStateModel := .fixedSelectingBox topLeft w h
    let hp0 : IuHeap := { editing := ⟨board, selVal, run, clip⟩ }
    let locs1 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (IuExt.selState selVal))
    have hpre : ∀ K, Jvm.runJvmResFast iuHooks (K + 8) prog 0 prog (initIuSt [(0, .heapRef 0)] jh0 hp0) =
        Jvm.runJvmResFast iuHooks K prog 8 (eqInstr :: prog.drop 9)
          ⟨8, [.ext (.selState .noSelection), .ext (.selState selVal)], locs1, jh0, hp0⟩ := fun _ => rfl
    have hpost : Jvm.runJvmResFast iuHooks 71 prog 9 (prog.drop 9)
        ⟨9, [.bool false], locs1, jh0, hp0⟩ =
        some (.i32 0, ⟨90, [.i32 0], locs1, jh0, hp0⟩) := rfl
    refine ⟨⟨90, [.i32 0], locs1, jh0, hp0⟩, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_, rfl⟩
    change Jvm.runJvmResFast iuHooks 80 prog 0 prog (initIuSt [(0, .heapRef 0)] jh0 hp0) = _
    rw [hpre 72, iuStep_areEqual_noSelection]
    exact hpost
  | selection cells offset =>
    have hb := hbounds cells offset rfl
    dsimp only [editingOnApplyPaste]
    let bb := boundingBoxCells cells
    let stepFn := fun (a : CellGrid) (c : Coord) =>
      withCell a (unpackCoord (iuIntOffsetMinus (iuIntOffsetPlus (iuPackCoord c) (iuPackCoord offset))
        (iuPackCoord (bb.1, bb.2.1)))) true
    have hfoldEq :
        cells.foldl stepFn board =
        unionCells board (translateCells (offset.1 - bb.1) (offset.2 - bb.2.1) cells) := by
      rw [← iuFoldWithCell_eq_unionCells]
      have hgen : ∀ (xs : List Coord) (acc : CellGrid),
          (∀ c ∈ xs, IuInInt32 (c.1 + (offset.1 - bb.1)) ∧ IuInInt32 (c.2 + (offset.2 - bb.2.1))) →
          xs.foldl stepFn acc =
            xs.foldl (fun a c => withCell a (c.1 + (offset.1 - bb.1), c.2 + (offset.2 - bb.2.1)) true) acc := by
        intro xs
        induction xs with
        | nil => intro acc _; rfl
        | cons x xs ih =>
          intro acc hxs
          simp only [List.foldl_cons]
          have hx := hxs x (by simp)
          have hstep : stepFn acc x =
              withCell acc (x.1 + (offset.1 - bb.1), x.2 + (offset.2 - bb.2.1)) true := by
            dsimp only [stepFn]
            rw [iuIntOffset_plus_minus_unpack x offset (bb.1, bb.2.1) hx.1 hx.2]
          rw [hstep]
          exact ih _ (fun c hc => hxs c (by simp [hc]))
      exact hgen cells board hb
    let hp0 : IuHeap := { editing := ⟨board, .selection cells offset, run, clip⟩ }
    let locs1 : Nat → IuVal := Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 (.ext (IuExt.selState (.selection cells offset)))
    let K := 17 + 30 * cells.length + 25
    have hfuel : 30 * cells.length + 80 = K + 38 := by omega
    have hpre1 : ∀ M, Jvm.runJvmResFast iuHooks (M + 8) prog 0 prog (initIuSt [(0, .heapRef 0)] jh0 hp0) =
        Jvm.runJvmResFast iuHooks M prog 8 (eqInstr :: prog.drop 9)
          ⟨8, [.ext (.selState .noSelection), .ext (.selState (.selection cells offset))], locs1, jh0, hp0⟩ := fun _ => rfl
    have hpre2 := iuOnApplyPaste_sel_pre2 scopeId rwId parserId board cells offset run clip K
    obtain ⟨locs40', hrunPre2, h0, h1, h2, h6, h7, h13⟩ := hpre2
    obtain ⟨endSt, hloop, hed⟩ :=
      iuOnApplyPaste_loop scopeId rwId parserId cells offset cells board board run clip
        (0, 0) 0 1.0 [] none none 1 0 0 locs40' 17 h0 h1 h2 h6 h7 h13
    refine ⟨endSt, ?_, ?_⟩
    · refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ?_
      change Jvm.runJvmResFast iuHooks (30 * cells.length + 80) prog 0 prog (initIuSt [(0, .heapRef 0)] jh0 hp0) = _
      rw [hfuel, hpre1 (K + 30), iuStep_areEqual_noSelection]
      change Jvm.runJvmResFast iuHooks (K + 29) prog 9 (prog.drop 9) ⟨9, [.bool false], locs1, jh0, hp0⟩ = _
      rw [hrunPre2]
      exact hloop
    · rw [hed, hfoldEq]

/-- `editingState$1$1.onSelectAll()` computes exact `width = bb.width + 1`, `height = bb.height + 1`,
    matching `InteractiveUniverseModel.editingOnSelectAll`! -/
theorem editingState_onSelectAll_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState)
    (hbounds :
      let bb := boundingBoxCells st.board
      IuInInt32 bb.1 ∧ IuInInt32 bb.2.1 ∧
      IuInInt32 (bb.2.2.1 - bb.1 + 1) ∧ IuInInt32 (bb.2.2.2 - bb.2.1 + 1)) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 40
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onSelectAll_prog
        (initIuSt [(0, .heapRef 0)] (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.unit, endSt) ∧
      endSt.heap.editing = editingOnSelectAll st := by
  obtain ⟨hbx, hby, hbw, hbh⟩ := hbounds
  let bb := boundingBoxCells st.board
  have htl : unpackCoord (iuPackCoord (bb.1, bb.2.1)) = (bb.1, bb.2.1) :=
    iuPackCoord_unpack_of_inInt32 hbx hby
  have hw : ((Int32.ofInt (bb.2.2.1 - bb.1)).toUInt32 + 1).toInt32.toInt = (bb.2.2.1 - bb.1) + 1 := by
    have hadd : ((Int32.ofInt (bb.2.2.1 - bb.1)).toUInt32 + 1).toInt32 =
        Int32.ofInt (bb.2.2.1 - bb.1) + Int32.ofInt 1 := rfl
    rw [hadd, iuInt32_ofInt_add, iuInt32_ofInt_toInt hbw]
  have hh : ((Int32.ofInt (bb.2.2.2 - bb.2.1)).toUInt32 + 1).toInt32.toInt = (bb.2.2.2 - bb.2.1) + 1 := by
    have hadd : ((Int32.ofInt (bb.2.2.2 - bb.2.1)).toUInt32 + 1).toInt32 =
        Int32.ofInt (bb.2.2.2 - bb.2.1) + Int32.ofInt 1 := rfl
    rw [hadd, iuInt32_ofInt_add, iuInt32_ofInt_toInt hbh]
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, ?_⟩
  dsimp only [initIuSt, Jvm.initJvmState, List.foldl, editingOnSelectAll]
  congr 1
  simp only [bb] at htl hw hh
  rw [htl, hw, hh]

theorem editingState_onClearSelection_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_onClearSelection_prog
        (initIuSt [(0, .heapRef 0)] (mkIuEditingStateHeap scopeId rwId parserId) { editing := st }) =
        some (.unit, endSt) ∧
      endSt.heap.editing = editingOnClearSelection st :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-- `editingState$1$1.setSelectionToCellState(cellState)` (89 instrs): proves the EXACT IEEE-754
    bit-packing and centering arithmetic `(viewportOffset - Offset(bb.w - 1f, bb.h - 1f) / 2f).round()`! -/
theorem editingState_setSelectionToCellState_equiv
    (scopeId rwId parserId : Nat) (st : UniverseEditingState)
    (cells : CellGrid) (vpOffset : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 100
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_editingState_1_1_setSelectionToCellState_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.cellState cells))]
          (mkIuEditingStateHeap scopeId rwId parserId)
          { editing := st, vpOffset := vpOffset }) =
        some (.unit, endSt) ∧
      endSt.heap.editing = editingSetSelectionToCellState st cells (iuCenteredPasteOffset vpOffset cells) := by
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, ?_⟩
  dsimp only [initIuSt, Jvm.initJvmState, List.foldl,
    editingSetSelectionToCellState, iuCenteredPasteOffset, iuPackFloatOffset]
  simp only [iuShift32_mask, iuPackCoord32_sshiftRight32_toUInt32, iuPackCoord32_and_mask_toUInt32,
    iuFloat32_one_bits, iuFloat32_two_bits, iuSignExtend_shl32, Jvm.signExtend_and_mask]

/-! ### Group 4: `actionCardState$4$1` & `infoCardState$1$1` (6 progs — card expansion references) -/

theorem actionCardStateRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_actionCardState_4_1_init_prog
        (initIuSt
          [(0, .heapRef 0),
           (1, .ext .isActionCardExpandedState),
           (2, .ext .isInfoCardExpandedState),
           (3, .ext .isActionCardTopCardState)]
          { objects := #[.instance iuClsActionCardRef []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance iuClsActionCardRef
        [("arity", .i32 1),
         ("owner", .classRef "kotlin/jvm/internal/Intrinsics$Kotlin"),
         ("name", .str "setIsActionCardExpanded"),
         ("signature", .str "rememberInteractiveCellUniverseStateInternal$setIsActionCardExpanded(Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Z)V"),
         ("flags", .i32 0),
         ("$isActionCardTopCard$delegate", .ext .isActionCardTopCardState),
         ("$isInfoCardExpandedState", .ext .isInfoCardExpandedState),
         ("$isActionCardExpandedState", .ext .isActionCardExpandedState)]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem actionCardStateRef_invoke_equiv (cards : InteractiveCardsState) (value : Bool) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_actionCardState_4_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if value then 1 else 0))]
          { objects := #[.instance iuClsActionCardRef
              [("$isActionCardExpandedState", .ext .isActionCardExpandedState),
               ("$isInfoCardExpandedState", .ext .isInfoCardExpandedState),
               ("$isActionCardTopCard$delegate", .ext .isActionCardTopCardState)]] }
          { cards := cards }) =
        some (.unit, endSt) ∧
      endSt.heap.cards = setIsActionCardExpanded cards value := by
  cases value <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem actionCardStateRef_invoke1_bridge_equiv (cards : InteractiveCardsState) (value : Bool) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_actionCardState_4_1_invoke_1_prog
        (initIuSt [(0, .heapRef 0), (1, .boxedBool value)]
          { objects := #[.instance iuClsActionCardRef []] }
          { cards := cards }) =
        some (.unit, endSt) ∧
      endSt.heap.cards = setIsActionCardExpanded cards value := by
  cases value <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem infoCardStateRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 25
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_infoCardState_1_1_init_prog
        (initIuSt
          [(0, .heapRef 0),
           (1, .ext .isInfoCardExpandedState),
           (2, .ext .isActionCardExpandedState),
           (3, .ext .isActionCardTopCardState)]
          { objects := #[.instance iuClsInfoCardRef []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance iuClsInfoCardRef
        [("arity", .i32 1),
         ("owner", .classRef "kotlin/jvm/internal/Intrinsics$Kotlin"),
         ("name", .str "setIsInfoCardExpanded"),
         ("signature", .str "rememberInteractiveCellUniverseStateInternal$setIsInfoCardExpanded(Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;Z)V"),
         ("flags", .i32 0),
         ("$isActionCardTopCard$delegate", .ext .isActionCardTopCardState),
         ("$isActionCardExpandedState", .ext .isActionCardExpandedState),
         ("$isInfoCardExpandedState", .ext .isInfoCardExpandedState)]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem infoCardStateRef_invoke_equiv (cards : InteractiveCardsState) (value : Bool) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_infoCardState_1_1_invoke_prog
        (initIuSt [(0, .heapRef 0), (1, .i32 (if value then 1 else 0))]
          { objects := #[.instance iuClsInfoCardRef
              [("$isInfoCardExpandedState", .ext .isInfoCardExpandedState),
               ("$isActionCardExpandedState", .ext .isActionCardExpandedState),
               ("$isActionCardTopCard$delegate", .ext .isActionCardTopCardState)]] }
          { cards := cards }) =
        some (.unit, endSt) ∧
      endSt.heap.cards = setIsInfoCardExpanded cards value := by
  cases value <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem infoCardStateRef_invoke1_bridge_equiv (cards : InteractiveCardsState) (value : Bool) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_infoCardState_1_1_invoke_1_prog
        (initIuSt [(0, .heapRef 0), (1, .boxedBool value)]
          { objects := #[.instance iuClsInfoCardRef []] }
          { cards := cards }) =
        some (.unit, endSt) ∧
      endSt.heap.cards = setIsInfoCardExpanded cards value := by
  cases value <;> exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

/-! ### Group 5: `rememberInteractiveCellUniverseStateInternal$3$1` & `$cellWindowInteractionState$2$1` (13 progs) -/

def mkIuUniverseStateHeap (trackId infoId actionId cfgId : Nat) : Jvm.JvmHeap IuExt :=
  { objects := #[.instance iuClsUniverseStateImpl
      [("editingState", .ext .editingStateHandle),
       ("actionCardState", .ext (.actionCardStateObj actionId)),
       ("infoCardState", .ext (.infoCardStateObj infoId)),
       ("cellWindowInteractionState$delegate", .ext (.derivedInteractionState cfgId)),
       ("trackingCellWindowViewportState", .ext (.trackingViewportState trackId)),
       ("mutableCellWindowViewportState", .ext .mutableViewportState),
       ("$isActionCardTopCard$delegate", .ext .isActionCardTopCardState)]] }

theorem universeStateImpl_init_equiv (trackId infoId actionId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 40
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_init_prog
        (initIuSt
          [(0, .heapRef 0),
           (1, .ext .mutableViewportState),
           (2, .ext (.trackingViewportState trackId)),
           (3, .ext (.infoCardStateObj infoId)),
           (4, .ext (.actionCardStateObj actionId)),
           (5, .ext .editingStateHandle),
           (6, .ext .selectionHolder),
           (7, .ext (.viewportConfigState cfgId)),
           (8, .ext .isActionCardTopCardState)]
          { objects := #[.instance iuClsUniverseStateImpl []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = (mkIuUniverseStateHeap trackId infoId actionId cfgId).get? 0 :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem universeStateImpl_getMutableCellWindowViewportState_equiv (trackId infoId actionId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_getMutableCellWindowViewportState_prog
        (initIuSt [(0, .heapRef 0)] (mkIuUniverseStateHeap trackId infoId actionId cfgId)) =
        some (.ext .mutableViewportState, endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem universeStateImpl_getTrackingCellWindowViewportState_equiv (trackId infoId actionId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_getTrackingCellWindowViewportState_prog
        (initIuSt [(0, .heapRef 0)] (mkIuUniverseStateHeap trackId infoId actionId cfgId)) =
        some (.ext (.trackingViewportState trackId), endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem universeStateImpl_getCellWindowInteractionState_equiv (trackId infoId actionId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_getCellWindowInteractionState_prog
        (initIuSt [(0, .heapRef 0)] (mkIuUniverseStateHeap trackId infoId actionId cfgId)) =
        some (.ext (.interactionStateObj cfgId), endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem universeStateImpl_isActionCardTopCard_equiv
    (trackId infoId actionId cfgId : Nat) (cards : InteractiveCardsState) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_isActionCardTopCard_prog
        (initIuSt [(0, .heapRef 0)] (mkIuUniverseStateHeap trackId infoId actionId cfgId) { cards := cards }) =
        some (.i32 (if cards.isActionCardTopCard then 1 else 0), endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem universeStateImpl_getInfoCardState_equiv (trackId infoId actionId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_getInfoCardState_prog
        (initIuSt [(0, .heapRef 0)] (mkIuUniverseStateHeap trackId infoId actionId cfgId)) =
        some (.ext (.infoCardStateObj infoId), endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem universeStateImpl_getActionCardState_equiv (trackId infoId actionId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_getActionCardState_prog
        (initIuSt [(0, .heapRef 0)] (mkIuUniverseStateHeap trackId infoId actionId cfgId)) =
        some (.ext (.actionCardStateObj actionId), endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem universeStateImpl_getEditingState_equiv (trackId infoId actionId cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_getEditingState_prog
        (initIuSt [(0, .heapRef 0)] (mkIuUniverseStateHeap trackId infoId actionId cfgId)) =
        some (.ext .editingStateHandle, endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem interactionState_delegateLambda0_equiv (cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_cellWindowInteractionState_delegate_lambda_0_prog
        (initIuSt [(0, .ext .selectionHolder), (1, .ext (.viewportConfigState cfgId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance iuClsInteractionStateImpl
        [("viewportInteractionConfig", .ext (.viewportConfig cfgId)),
         ("$$delegate_0", .ext .selectionHolder)]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem interactionState_init_equiv (cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 20
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_cellWindowInteractionState_2_1_init_prog
        (initIuSt [(0, .heapRef 0), (1, .ext .selectionHolder), (2, .ext (.viewportConfigState cfgId))]
          { objects := #[.instance iuClsInteractionStateImpl []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance iuClsInteractionStateImpl
        [("viewportInteractionConfig", .ext (.viewportConfig cfgId)),
         ("$$delegate_0", .ext .selectionHolder)]) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem interactionState_getViewportInteractionConfig_equiv (cfgId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_cellWindowInteractionState_2_1_getViewportInteractionConfig_prog
        (initIuSt [(0, .heapRef 0)]
          { objects := #[.instance iuClsInteractionStateImpl
              [("viewportInteractionConfig", .ext (.viewportConfig cfgId)),
               ("$$delegate_0", .ext .selectionHolder)]] }) =
        some (.ext (.viewportConfig cfgId), endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem interactionState_getSelectionSessionState_equiv
    (cfgId sid vid : Nat) (st : UniverseEditingState) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_cellWindowInteractionState_2_1_getSelectionSessionState_prog
        (initIuSt [(0, .heapRef 0)]
          { objects := #[.instance iuClsInteractionStateImpl
              [("viewportInteractionConfig", .ext (.viewportConfig cfgId)),
               ("$$delegate_0", .ext .selectionHolder)]] }
          { editing := st, sessionId := sid, valueId := vid }) =
        some (.ext (.sessionVal sid vid st.selection), endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem interactionState_setSelectionSessionState_equiv
    (cfgId sid vid : Nat) (st : UniverseEditingState) (newSel : SelectionStateModel) :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15
        InteractiveCellUniverseStateKt_rememberInteractiveCellUniverseStateInternal_3_1_cellWindowInteractionState_2_1_setSelectionSessionState_prog
        (initIuSt [(0, .heapRef 0), (1, .ext (.sessionVal sid vid newSel))]
          { objects := #[.instance iuClsInteractionStateImpl
              [("viewportInteractionConfig", .ext (.viewportConfig cfgId)),
               ("$$delegate_0", .ext .selectionHolder)]] }
          { editing := st }) =
        some (.unit, endSt) ∧
      endSt.heap.editing = { st with selection := newSel } ∧
      endSt.heap.sessionId = sid ∧
      endSt.heap.valueId = vid :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl, rfl, rfl⟩

/-! ### Group 6: `InfoCardNavigationEventInfo` & `ActionCardNavigationEventInfo` (4 progs) -/

theorem infoCardNavEventInfo_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10 InfoCardNavigationEventInfo_init_prog
        (initIuSt [(0, .heapRef 0)] { objects := #[.instance iuClsInfoCardNavInfo []] }) =
        some (.unit, endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem infoCardNavEventInfo_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15 InfoCardNavigationEventInfo_clinit_prog
        (initIuSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? iuClsInfoCardNavInfo "INSTANCE" = some (.heapRef 0) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

theorem actionCardNavEventInfo_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 10 ActionCardNavigationEventInfo_init_prog
        (initIuSt [(0, .heapRef 0)] { objects := #[.instance iuClsActionCardNavInfo []] }) =
        some (.unit, endSt) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl⟩

theorem actionCardNavEventInfo_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes iuHooks 15 ActionCardNavigationEventInfo_clinit_prog
        (initIuSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? iuClsActionCardNavInfo "INSTANCE" = some (.heapRef 0) :=
  ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl rfl, rfl⟩

end UiApp.KotlinJvmVerification
