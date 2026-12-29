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
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    Wave 9F — Part 2: `ClipboardCellStatePreviewKt` (15 progs)
    + `ComposableSingletons$ClipboardCellStatePreviewKt` (16 progs)
    + `Strings` (2 progs)
    + `InlineEditPaneKt` (9 progs)
    + `InlineEditPane_desktopKt` (1 prog)
    + `ClipboardWatchingState$ClipboardWatchingDisabled` (5 progs)
    Total: 48 progs
    ============================================================================ -/

private inductive W9F2Tool where
  | draw | erase | none | pan | select | unknown
  deriving DecidableEq, Repr, Inhabited

private inductive W9F2Deser where
  | successful (hasWarnings : Bool)
  | unsuccessful
  | unknown
  deriving DecidableEq, Repr, Inhabited

private inductive W9F2Ext where
  | arg (tag : Nat) (id : Nat)
  | toolConfig (t : W9F2Tool)
  | toolOption (t : W9F2Tool)
  | toolOptionComp
  | toolOptionList
  | immList
  | deser (d : W9F2Deser)
  | cellState (id : Nat)
  | golState (id : Nat)
  | trackingVpState
  | snapSpec
  | tweenSpec
  | enterTrans
  | exitTrans
  | contentTransform
  | animScope
  | animTransScope
  | previewCtx (id : Nat)
  | editPaneState (id : Nat)
  | clipWatchState (id : Nat)
  | scrollState (id : Nat)
  | fn0 (id : Nat)
  | fn1 (id : Nat)
  | listObj (isEmpty : Bool)
  | stringsInst
  | paramStr (name : String)
  | iconsInst
  | iconsFilled
  | imageVec (name : String)
  | tooltipDefaults
  | tooltipAnchorComp
  | tooltipPosProv
  | tooltipState
  | tooltipScope
  | composer
  | composerCompanion
  | composerEmpty
  | applier
  | compLocalMap
  | scopeUpdateScope
  | unitObj
  | modCompanion
  | mod (id : Nat)
  | alignCompanion
  | align (id : Nat)
  | arrangement
  | boxScope
  | colScope
  | rowScope
  | uiNodeCompanion
  | uiNodeFn (id : Nat)
  | measurePolicy (id : Nat)
  | singletonsInst
  | composableLam (key : UInt32)
  | lam (kind : Nat)
  | recomposeLam (arity : Nat)
  deriving Repr, Inhabited

private abbrev W9F2Val := Jvm.JvmVal W9F2Ext

private structure W9F2Heap where
  paramChanged : Bool := true
  inserting : Bool := false
  defaultsInvalid : Bool := false
  returnNullScope : Bool := false
  rememberEmpty : Bool := true
  touchTool : W9F2Tool := .draw
  stylusTool : W9F2Tool := .erase
  mouseTool : W9F2Tool := .pan
  startedGroups : List UInt32 := []
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  cardCalls : Nat := 0
  animContentCalls : Nat := 0
  loadedPreviewCalls : Nat := 0
  thumbCellWindowCalls : Nat := 0
  tooltipBoxCalls : Nat := 0
  plainTooltipCalls : Nat := 0
  iconButtonCalls : Nat := 0
  iconToggleCalls : List Bool := []
  iconCalls : List String := []
  textCalls : List String := []
  fn0Invokes : List Nat := []
  clipWatchSectionCalls : Nat := 0
  rememberEditStateCalls : Nat := 0
  dropdownCalls : List String := []
  setTouchCalls : List W9F2Tool := []
  setStylusCalls : List W9F2Tool := []
  setMouseCalls : List W9F2Tool := []
  recomposeCalls : List Nat := []
  deriving Repr, Inhabited

private abbrev W9F2State := Jvm.JvmState W9F2Ext W9F2Heap

private def w9f2InitState (slots : List (Nat × W9F2Val))
    (hp : W9F2Heap := {}) (jh : Jvm.JvmHeap W9F2Ext := {}) : W9F2State :=
  Jvm.initJvmState slots .null hp jh

private def w9f2BeqRefExt : W9F2Ext → W9F2Ext → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | .toolConfig a, .toolConfig b => some (a == b)
  | .toolOption a, .toolOption b => some (a == b)
  | _, _ => none

private def w9f2ClsDisabled : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingDisabled"

private def w9f2ClsSingletons : String :=
  "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt"

private def w9f2ClsTracking : String :=
  "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig$Tracking"

private def w9f2IsSubtypeOf (sub sup : String) : Bool :=
  if sub == sup || sup == "java/lang/Object" then true
  else match sub, sup with
  | c, "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig" => c == w9f2ClsTracking
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def w9f2ExtInstanceOf (cls : String) (e : W9F2Ext) : Bool :=
  match cls with
  | "androidx/compose/runtime/Applier" =>
    match e with | .applier => true | _ => false
  | "com/alexvanyo/composelife/model/DeserializationResult$Successful" =>
    match e with | .deser (.successful _) => true | _ => false
  | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" =>
    match e with | .deser .unsuccessful => true | _ => false
  | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingDisabled" => false
  | _ => true

private def w9f2ExtCheckCast (_cls : String) (e : W9F2Ext) : Option W9F2Val :=
  some (.ext e)

private def w9f2PeelToScope : List W9F2Val → Nat → Option (Nat × List W9F2Val)
  | .ext .scopeUpdateScope :: rest, n => some (n, .ext .scopeUpdateScope :: rest)
  | _ :: xs, n => w9f2PeelToScope xs (n + 1)
  | _, _ => none

private def w9f2BeqExt : W9F2Ext → W9F2Ext → Bool
  | .toolConfig a, .toolConfig b => a == b
  | .toolOption a, .toolOption b => a == b
  | _, _ => false

private def w9f2Hooks0 : Jvm.JvmHooks W9F2Ext W9F2Heap where
  beqExt := w9f2BeqExt
  beqRefExt := w9f2BeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9f2IsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9f2ExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9f2ExtCheckCast
  resolveStatic st cls field _desc :=
    match field with
    | "$stable" => some (.i32 0)
    | "INSTANCE" =>
      match cls with
      | "kotlin/Unit" => some (.ext .unitObj)
      | "androidx/compose/foundation/layout/Arrangement" => some (.ext .arrangement)
      | "androidx/compose/foundation/layout/BoxScopeInstance" => some (.ext .boxScope)
      | "androidx/compose/foundation/layout/ColumnScopeInstance" => some (.ext .colScope)
      | "androidx/compose/foundation/layout/RowScopeInstance" => some (.ext .rowScope)
      | "androidx/compose/material/icons/Icons" => some (.ext .iconsInst)
      | "androidx/compose/material/icons/Icons$Filled" => some (.ext .iconsFilled)
      | "androidx/compose/material3/TooltipDefaults" => some (.ext .tooltipDefaults)
      | "com/alexvanyo/composelife/ui/app/resources/Strings" => some (.ext .stringsInst)
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt" =>
        some (.ext .singletonsInst)
      | "com/alexvanyo/composelife/preferences/ToolConfig$Draw" => some (.ext (.toolConfig .draw))
      | "com/alexvanyo/composelife/preferences/ToolConfig$Erase" => some (.ext (.toolConfig .erase))
      | "com/alexvanyo/composelife/preferences/ToolConfig$None" => some (.ext (.toolConfig .none))
      | "com/alexvanyo/composelife/preferences/ToolConfig$Pan" => some (.ext (.toolConfig .pan))
      | "com/alexvanyo/composelife/preferences/ToolConfig$Select" => some (.ext (.toolConfig .select))
      | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Draw" => some (.ext (.toolOption .draw))
      | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Erase" => some (.ext (.toolOption .erase))
      | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$None" => some (.ext (.toolOption .none))
      | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Pan" => some (.ext (.toolOption .pan))
      | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption$Select" => some (.ext (.toolOption .select))
      | _ => some (st.jvmHeap.getStatic? cls field |>.getD .null)
    | "Companion" =>
      match cls with
      | "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
      | "androidx/compose/ui/Modifier" => some (.ext .modCompanion)
      | "androidx/compose/ui/Alignment" => some (.ext .alignCompanion)
      | "androidx/compose/ui/node/ComposeUiNode" => some (.ext .uiNodeCompanion)
      | "androidx/compose/material3/TooltipAnchorPosition" => some (.ext .tooltipAnchorComp)
      | "com/alexvanyo/composelife/ui/app/action/ToolDropdownOption" => some (.ext .toolOptionComp)
      | _ => some (st.jvmHeap.getStatic? cls field |>.getD .null)
    | _ => some (st.jvmHeap.getStatic? cls field |>.getD .null)
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match method with
    | "<init>" =>
      match cls, st.stack with
      | "java/lang/Object", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/KotlinNothingValueException", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/ui/app/resources/Strings", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingDisabled", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardCellStatePreviewKt", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | c, _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        if c == w9f2ClsTracking then .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st _cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match method with
      | "fillMaxSize$default" | "fillMaxWidth$default" =>
        match st.stack with
        | _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "height-3ABfNKs" | "padding-3ABfNKs" =>
        match st.stack with
        | _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "padding-VpY3zN4$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "padding-qDBjuR0$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "weight$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: m :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "clipToBounds" =>
        match st.stack with
        | m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "verticalScroll$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "cellStateDragAndDropSource" =>
        match st.stack with
        | _ :: _ :: _ :: m :: rest => .inl (some { st with pc := st.pc + 1, stack := m :: rest })
        | _ => .inr none
      | "maybeCachedBoxMeasurePolicy" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy 1) :: rest })
        | _ => .inr none
      | "columnMeasurePolicy" | "rowMeasurePolicy" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy 2) :: rest })
        | _ => .inr none
      | "constructor-impl" =>
        match st.stack with
        | v :: rest => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | _ => .inr none
      | "rememberComposableLambda" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: .i32 key :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
        | _ => .inr none
      | "composableLambdaInstance" =>
        match st.stack with
        | _ :: _ :: .i32 key :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
        | _ => .inr none
      | "tween$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .tweenSpec :: rest })
        | _ => .inr none
      | "snap$default" =>
        match st.stack with
        | _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .snapSpec :: rest })
        | _ => .inr none
      | "fadeIn$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .enterTrans :: rest })
        | _ => .inr none
      | "fadeOut$default" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .exitTrans :: rest })
        | _ => .inr none
      | "togetherWith" =>
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .contentTransform :: rest })
        | _ => .inr none
      | "rememberScrollState" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.scrollState 99) :: rest })
        | _ => .inr none
      | "rememberTooltipState" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest })
        | _ => .inr none
      | "Card" =>
        if st.stack.length >= 9 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 9,
                               heap := { st.heap with cardCalls := st.heap.cardCalls + 1 } })
        else .inr none
      | "AnimatedContent" =>
        if st.stack.length >= 10 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 10,
                               heap := { st.heap with animContentCalls := st.heap.animContentCalls + 1 } })
        else .inr none
      | "TooltipBox" =>
        if st.stack.length >= 12 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 12,
                               heap := { st.heap with tooltipBoxCalls := st.heap.tooltipBoxCalls + 1 } })
        else .inr none
      | "PlainTooltip-gv3ox5I" =>
        if st.stack.length >= 13 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 13,
                               heap := { st.heap with plainTooltipCalls := st.heap.plainTooltipCalls + 1 } })
        else .inr none
      | "IconButton" =>
        if st.stack.length >= 10 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 10,
                               heap := { st.heap with iconButtonCalls := st.heap.iconButtonCalls + 1 } })
        else .inr none
      | "IconToggleButton" =>
        if st.stack.length >= 11 then
          let checkedVal := match (st.stack[10]? : Option W9F2Val) with | some (.i32 v) => v != 0 | _ => false
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 11,
                               heap := { st.heap with iconToggleCalls := st.heap.iconToggleCalls ++ [checkedVal] } })
        else .inr none
      | "Icon-ww6aTOc" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: .ext (.imageVec nm) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with iconCalls := st.heap.iconCalls ++ [nm] } })
        | _ => .inr none
      | "Text-Nvy7gAk" =>
        if st.stack.length >= 22 then
          let txt := match (st.stack[21]? : Option W9F2Val) with | some (.str s) => s | _ => "?"
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 22,
                               heap := { st.heap with textCalls := st.heap.textCalls ++ [txt] } })
        else .inr none
      | "getBrush" | "getContentPaste" | "getError" | "getMouse" | "getPushPin" | "getTouchApp" | "getWarning" =>
        match st.stack with
        | .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVec method) :: rest })
        | .ext .stringsInst :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest })
        | _ => .inr none
      | "getDeserializationFailed" | "getMouseTool" | "getPaste" | "getPin" | "getStylus"
      | "getStylusTool" | "getTouch" | "getTouchTool" | "getUnpin" | "getWarnings" =>
        match st.stack with
        | _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest })
        | _ => .inr none
      | "parameterizedStringResource" =>
        match st.stack with
        | _ :: _ :: .ext (.paramStr nm) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str nm :: rest })
        | _ => .inr none
      | "GameOfLifeState" =>
        match st.stack with
        | .ext (.cellState id) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.golState id) :: rest })
        | _ => .inr none
      | "rememberTrackingCellWindowViewportState" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .trackingVpState :: rest })
        | _ => .inr none
      | "ThumbnailImmutableCellWindow" =>
        if st.stack.length >= 7 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 7,
                               heap := { st.heap with thumbCellWindowCalls := st.heap.thumbCellWindowCalls + 1 } })
        else .inr none
      | "LoadedCellStatePreview" =>
        if st.stack.length >= 10 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 10,
                               heap := { st.heap with loadedPreviewCalls := st.heap.loadedPreviewCalls + 1 } })
        else .inr none
      | "ClipboardCellStatePreview" =>
        if st.stack.length >= 10 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 10,
                               heap := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [10] } })
        else .inr none
      | "ClipboardWatchingSection" =>
        if st.stack.length >= 6 then
          .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 6,
                               heap := { st.heap with clipWatchSectionCalls := st.heap.clipWatchSectionCalls + 1 } })
        else .inr none
      | "rememberInlineEditPaneState" =>
        if st.stack.length >= 8 then
          .inl (some { st with pc := st.pc + 1, stack := .ext (.editPaneState 50) :: st.stack.drop 8,
                               heap := { st.heap with rememberEditStateCalls := st.heap.rememberEditStateCalls + 1 } })
        else .inr none
      | "InlineEditPane" =>
        match st.stack with
        | .i32 _ :: .i32 _ :: .ext .composer :: _ :: _ :: .ext (.editPaneState _) :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [7] } })
        | _ =>
          if st.stack.length >= 12 then
            .inl (some { st with pc := st.pc + 1, stack := st.stack.drop 12,
                                 heap := { st.heap with recomposeCalls := st.heap.recomposeCalls ++ [12] } })
          else .inr none
      | "toToolConfig" =>
        match st.stack with
        | .ext (.toolOption t) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig t) :: rest })
        | _ => .inr none
      | "toToolDropdownOption" =>
        match st.stack with
        | .ext (.toolConfig t) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.toolOption t) :: rest })
        | _ => .inr none
      | "getValues" | "get_values" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .toolOptionList :: rest })
        | _ => .inr none
      | "toImmutableList" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .immList :: rest })
        | _ => .inr none
      | "TextFieldDropdown" =>
        match st.stack with
        | _ :: _ :: _ :: _ :: _ :: _ :: _ :: .str lbl :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with dropdownCalls := st.heap.dropdownCalls ++ [lbl] } })
        | _ => .inr none
      | "throwNoWhenBranchMatchedException" =>
        match st.stack with
        | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        | _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest,
                             heap := { st.heap with startedGroups := st.heap.startedGroups ++ [key] } })
      | "startReplaceGroup", .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "startDefaults", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endDefaults", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getDefaultsInvalid", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.defaultsInvalid then 1 else 0) :: rest })
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "shouldExecute", .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | "endRestartGroup", .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | "rememberedValue", .ext .composer :: rest =>
        let v := if st.heap.rememberEmpty then .ext .composerEmpty else .ext (.arg 0 0)
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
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
      | "updateScope", _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes + 1 } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneState" =>
      match method, st.stack with
      | "getClipboardWatchingState", .ext (.editPaneState id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.clipWatchState id) :: rest })
      | "getTouchToolConfig", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig st.heap.touchTool) :: rest })
      | "getStylusToolConfig", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig st.heap.stylusTool) :: rest })
      | "getMouseToolConfig", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig st.heap.mouseTool) :: rest })
      | "setTouchToolConfig", .ext (.toolConfig t) :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with touchTool := t, setTouchCalls := st.heap.setTouchCalls ++ [t] } })
      | "setStylusToolConfig", .ext (.toolConfig t) :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with stylusTool := t, setStylusCalls := st.heap.setStylusCalls ++ [t] } })
      | "setMouseToolConfig", .ext (.toolConfig t) :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with mouseTool := t, setMouseCalls := st.heap.setMouseCalls ++ [t] } })
      | _, _ => .inr none
    | "java/util/Collection" =>
      match method, st.stack with
      | "isEmpty", .ext (.listObj empty) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if empty then 1 else 0) :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/functions/Function0" =>
      match method, st.stack with
      | "invoke", .ext (.fn0 id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                             heap := { st.heap with fn0Invokes := st.heap.fn0Invokes ++ [id] } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method with
    | "getEmpty" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    | "getStart" | "getTop" | "getCenter" | "getCenterVertically" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.align 1) :: rest })
      | _ => .inr none
    | "spacedBy-0680j_4" =>
      match st.stack with
      | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .arrangement :: rest })
      | _ => .inr none
    | "getDefault" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .iconsFilled :: rest })
      | _ => .inr none
    | "getAbove-lOKsHw4" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | _ => .inr none
    | "rememberTooltipPositionProvider-Hu5FAss" =>
      match st.stack with
      | _ :: _ :: _ :: _ :: _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipPosProv :: rest })
      | _ => .inr none
    | "getConstructor" | "getSetMeasurePolicy" | "getSetResolvedCompositionLocals"
    | "getSetCompositeKeyHash" | "getApplyOnDeactivatedNodeAssertion" | "getSetModifier" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn 1) :: rest })
      | _ => .inr none
    | "getCellState" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState 7) :: rest })
      | _ => .inr none
    | "getWarnings" =>
      match st.stack with
      | .ext (.deser (.successful hw)) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.listObj (!hw)) :: rest })
      | _ => .inr none
    | "getLambda$1706290560$ComposeLife_ui_app" | "getLambda$-1204794174$ComposeLife_ui_app"
    | "getLambda$496370260$ComposeLife_ui_app" | "getLambda$221498894$ComposeLife_ui_app"
    | "getLambda$-955707769$ComposeLife_ui_app" | "getLambda$251557273$ComposeLife_ui_app"
    | "getLambda$1715757267$ComposeLife_ui_app" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 1) :: rest })
      | _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .ext (.editPaneState _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 1))
      | .ext (.deser _) :: _ => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 2))
      | .ext (.fn0 1) :: .i32 _ :: _ =>
        -- `LoadedCellStatePreview$lambda$1$1$2` (2 captures: Z, fn0) vs `lambda$1$1$0` (1 capture: fn0)
        -- Distinguish by `st.stack`: in `lambda$1$1$2` (pc=733), `isPinned` (i32) is right below `onPinChanged` (.fn0 2);
        -- in `lambda$1$1$0` (pc=692), `.i32 1` (isTracked for rememberComposableLambda) is below `.fn0 1`!
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 3))
      | .ext (.fn0 2) :: .i32 _ :: .i32 1 :: .i32 _ :: _ =>
        -- `LoadedCellStatePreview$lambda$1$1$2` has 2 captures: `(Z, fn0)` on top of `(key, tracked=1)`
        Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lam 4))
      | .ext (.fn0 2) :: _ =>
        -- `LoadedCellStatePreview$lambda$1$1$2$0$0` (1 capture: fn0 2)
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 5))
      | .ext (.fn0 3) :: .ext (.fn0 2) :: .ext (.fn0 1) :: .i32 _ :: .ext (.previewCtx _) :: .ext (.deser _) :: _ =>
        -- `ClipboardCellStatePreview$lambda$0` (6 captures)
        Jvm.stepInvokeDynamicPopN st 6 (fun _ => .ext (.lam 6))
      | .ext (.fn0 3) :: .ext (.fn0 2) :: .ext (.fn0 1) :: .i32 _ :: .ext (.previewCtx _) :: _ =>
        -- `ClipboardCellStatePreview$lambda$0$1` (5 captures)
        Jvm.stepInvokeDynamicPopN st 5 (fun _ => .ext (.lam 7))
      | .ext (.fn0 3) :: _ =>
        -- `LoadedCellStatePreview$lambda$1$1$3` (1 capture: fn0 3)
        Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 8))
      | .i32 _ :: _ =>
        match w9f2PeelToScope st.stack 0 with
        | some (n, rest) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam n) :: rest })
        | none =>
          -- `LoadedCellStatePreview$lambda$1$1$1` / `$1$1$1$0` / `$1$1$2$1` (1 capture: Z) vs 0-capture singletons
          if st.pc > 10 then Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam 9))
          else Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lam 0))
      | _ => Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lam 0))
    else .inr none

/-! ### Section 1: `Strings`, `InlineEditPane_desktopKt`, `ClipboardWatchingDisabled` (8 progs) -/

theorem wave9f_strings_and_desktop_values_and_disabled :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 10 Strings_init_prog
      (w9f2InitState [(0, .ext .stringsInst)]) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 20 Strings_clinit_prog (w9f2InitState []) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/app/resources/Strings" "INSTANCE" = some (.heapRef 0)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 20 InlineEditPane_desktopKt_get_values_prog
      (w9f2InitState [(0, .ext .toolOptionComp)]) = some (.ext .toolOptionList, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 10 ClipboardWatchingState_ClipboardWatchingDisabled_init_prog
      (w9f2InitState [(0, .heapRef 0)]) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 20 ClipboardWatchingState_ClipboardWatchingDisabled_clinit_prog
      (w9f2InitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9f2ClsDisabled "INSTANCE" = some (.heapRef 0)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 10 ClipboardWatchingState_ClipboardWatchingDisabled_toString_prog
      (w9f2InitState [(0, .heapRef 0)]) = some (.str "ClipboardWatchingDisabled", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 10 ClipboardWatchingState_ClipboardWatchingDisabled_hashCode_prog
      (w9f2InitState [(0, .heapRef 0)]) = some (.i32 4212236080, endSt)) := by
  jvm_prove

private def w9f2DisabledHeap : Jvm.JvmHeap W9F2Ext :=
  let (_, h1) := ({} : Jvm.JvmHeap W9F2Ext).allocFast (.instance w9f2ClsDisabled [])
  let (_, h2) := h1.allocFast (.instance w9f2ClsDisabled [])
  h2

theorem wave9f_clipboardWatchingDisabled_equals :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30 ClipboardWatchingState_ClipboardWatchingDisabled_equals_prog
      (w9f2InitState [(0, .heapRef 0), (1, .heapRef 0)] {} w9f2DisabledHeap) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30 ClipboardWatchingState_ClipboardWatchingDisabled_equals_prog
      (w9f2InitState [(0, .heapRef 0), (1, .heapRef 1)] {} w9f2DisabledHeap) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30 ClipboardWatchingState_ClipboardWatchingDisabled_equals_prog
      (w9f2InitState [(0, .heapRef 0), (1, .ext .unitObj)] {} w9f2DisabledHeap) = some (.i32 0, endSt)) := by
  jvm_prove

/-! ### Section 2: `InlineEditPaneKt` (9 progs) -/

theorem inlineEditPane_toolConfig_bijection :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolConfig_prog
      (w9f2InitState [(0, .ext (.toolOption .draw))]) = some (.ext (.toolConfig .draw), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolConfig_prog
      (w9f2InitState [(0, .ext (.toolOption .erase))]) = some (.ext (.toolConfig .erase), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolConfig_prog
      (w9f2InitState [(0, .ext (.toolOption .none))]) = some (.ext (.toolConfig .none), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolConfig_prog
      (w9f2InitState [(0, .ext (.toolOption .pan))]) = some (.ext (.toolConfig .pan), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolConfig_prog
      (w9f2InitState [(0, .ext (.toolOption .select))]) = some (.ext (.toolConfig .select), endSt)) ∧
    (Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolConfig_prog
      (w9f2InitState [(0, .ext (.toolOption .unknown))]) = none) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolDropdownOption_prog
      (w9f2InitState [(0, .ext (.toolConfig .draw))]) = some (.ext (.toolOption .draw), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolDropdownOption_prog
      (w9f2InitState [(0, .ext (.toolConfig .erase))]) = some (.ext (.toolOption .erase), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolDropdownOption_prog
      (w9f2InitState [(0, .ext (.toolConfig .none))]) = some (.ext (.toolOption .none), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolDropdownOption_prog
      (w9f2InitState [(0, .ext (.toolConfig .pan))]) = some (.ext (.toolOption .pan), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolDropdownOption_prog
      (w9f2InitState [(0, .ext (.toolConfig .select))]) = some (.ext (.toolOption .select), endSt)) ∧
    (Jvm.runJvmRes w9f2Hooks0 60 InlineEditPaneKt_toToolDropdownOption_prog
      (w9f2InitState [(0, .ext (.toolConfig .unknown))]) = none) := by
  jvm_prove

theorem inlineEditPane_callbacks_and_recompose_lambdas :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30 InlineEditPaneKt_InlineEditPane_lambda_1_0_0_0_prog
      (w9f2InitState [(0, .ext (.editPaneState 1)), (1, .ext (.toolOption .erase))]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.setTouchCalls = [.erase]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30 InlineEditPaneKt_InlineEditPane_lambda_1_1_0_0_prog
      (w9f2InitState [(0, .ext (.editPaneState 1)), (1, .ext (.toolOption .select))]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.setStylusCalls = [.select]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30 InlineEditPaneKt_InlineEditPane_lambda_1_2_0_0_prog
      (w9f2InitState [(0, .ext (.editPaneState 1)), (1, .ext (.toolOption .pan))]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.setMouseCalls = [.pan]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 40 InlineEditPaneKt_InlineEditPane_lambda_0_prog
      (w9f2InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.previewCtx 1)),
        (3, .ext (.arg 3 1)), (4, .ext (.arg 4 1)), (5, .ext (.fn1 1)), (6, .ext (.fn1 2)),
        (7, .ext (.mod 1)), (8, .ext (.scrollState 1)), (9, .i32 0), (10, .i32 0),
        (11, .ext .composer), (12, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧ endSt.heap.recomposeCalls = [12]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 40 InlineEditPaneKt_InlineEditPane_lambda_2_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.editPaneState 1)),
        (2, .ext (.mod 1)), (3, .ext (.scrollState 1)), (4, .i32 0), (5, .i32 0),
        (6, .ext .composer), (7, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧ endSt.heap.recomposeCalls = [7]) := by
  jvm_prove

theorem inlineEditPane_overload1_active_and_skipped :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 450 InlineEditPaneKt_InlineEditPane_prog
      (w9f2InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.previewCtx 1)),
        (3, .ext (.arg 3 1)), (4, .ext (.arg 4 1)), (5, .ext (.fn1 1)), (6, .ext (.fn1 2)),
        (7, .ext (.mod 1)), (8, .ext (.scrollState 1)), (9, .ext .composer), (10, .i32 0), (11, .i32 0)
      ]) = some (.unit, endSt) ∧
      endSt.heap.rememberEditStateCalls = 1 ∧ endSt.heap.recomposeCalls = [7] ∧ endSt.heap.updatedScopes = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 450 InlineEditPaneKt_InlineEditPane_prog
      (w9f2InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.previewCtx 1)),
        (3, .ext (.arg 3 1)), (4, .ext (.arg 4 1)), (5, .ext (.fn1 1)), (6, .ext (.fn1 2)),
        (7, .null), (8, .null), (9, .ext .composer), (10, .i32 0), (11, .i32 384)
      ] { inserting := true }) = some (.unit, endSt) ∧
      endSt.heap.rememberEditStateCalls = 1 ∧ endSt.heap.recomposeCalls = [7]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 300 InlineEditPaneKt_InlineEditPane_prog
      (w9f2InitState [
        (0, .ext (.arg 0 1)), (1, .ext (.arg 1 1)), (2, .ext (.previewCtx 1)),
        (3, .ext (.arg 3 1)), (4, .ext (.arg 4 1)), (5, .ext (.fn1 1)), (6, .ext (.fn1 2)),
        (7, .ext (.mod 1)), (8, .ext (.scrollState 1)), (9, .ext .composer), (10, .i32 0), (11, .i32 0)
      ] { paramChanged := false, inserting := false }) = some (.unit, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧ endSt.heap.rememberEditStateCalls = 0) := by
  jvm_prove

theorem inlineEditPane_overload2_active_and_skipped :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 1500 InlineEditPaneKt_InlineEditPane_1_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.editPaneState 1)),
        (2, .ext (.mod 1)), (3, .ext (.scrollState 1)),
        (4, .ext .composer), (5, .i32 0), (6, .i32 0)
      ]) = some (.unit, endSt) ∧
      endSt.heap.clipWatchSectionCalls = 1 ∧
      endSt.heap.iconCalls = ["getTouchApp", "getBrush", "getMouse"] ∧
      endSt.heap.dropdownCalls = ["getTouchTool", "getStylusTool", "getMouseTool"] ∧
      endSt.heap.updatedScopes = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 300 InlineEditPaneKt_InlineEditPane_1_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.editPaneState 1)),
        (2, .ext (.mod 1)), (3, .ext (.scrollState 1)),
        (4, .ext .composer), (5, .i32 0), (6, .i32 0)
      ] { paramChanged := false, inserting := false }) = some (.unit, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧ endSt.heap.clipWatchSectionCalls = 0) := by
  jvm_prove

/-! ### Section 3: `ComposableSingletons$ClipboardCellStatePreviewKt` (16 progs) -/

theorem clipboardCellStatePreview_singletons_init_clinit_and_getters :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 10 ComposableSingletons_ClipboardCellStatePreviewKt_init_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.unit, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 20 ComposableSingletons_ClipboardCellStatePreviewKt_clinit_prog
      (w9f2InitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9f2ClsSingletons "INSTANCE" = some (.heapRef 0)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30
      ComposableSingletons_ClipboardCellStatePreviewKt_getLambda_1706290560_ComposeLife_ui_app_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.ext (.composableLam 1706290560), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30
      ComposableSingletons_ClipboardCellStatePreviewKt_getLambda__1204794174_ComposeLife_ui_app_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.ext (.composableLam 3090173122), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30
      ComposableSingletons_ClipboardCellStatePreviewKt_getLambda_496370260_ComposeLife_ui_app_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.ext (.composableLam 496370260), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30
      ComposableSingletons_ClipboardCellStatePreviewKt_getLambda_221498894_ComposeLife_ui_app_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.ext (.composableLam 221498894), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30
      ComposableSingletons_ClipboardCellStatePreviewKt_getLambda__955707769_ComposeLife_ui_app_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.ext (.composableLam 3339259527), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30
      ComposableSingletons_ClipboardCellStatePreviewKt_getLambda_251557273_ComposeLife_ui_app_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.ext (.composableLam 251557273), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 30
      ComposableSingletons_ClipboardCellStatePreviewKt_getLambda_1715757267_ComposeLife_ui_app_prog
      (w9f2InitState [(0, .ext .singletonsInst)]) = some (.ext (.composableLam 1715757267), endSt)) := by
  jvm_prove

theorem clipboardCellStatePreview_singletons_lambdas :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 80
      ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda_1706290560__lambda_0_prog
      (w9f2InitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = ["getError"]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 100
      ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__1204794174__lambda_0_prog
      (w9f2InitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = ["getPaste"]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 120
      ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda_496370260__lambda_0_prog
      (w9f2InitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 80
      ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda_221498894__lambda_0_prog
      (w9f2InitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = ["getContentPaste"]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 100
      ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda__955707769__lambda_0_prog
      (w9f2InitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = ["getWarnings"]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 120
      ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda_251557273__lambda_0_prog
      (w9f2InitState [(0, .ext .tooltipScope), (1, .ext .composer), (2, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 80
      ComposableSingletons_ClipboardCellStatePreviewKt__get_lambda_1715757267__lambda_0_prog
      (w9f2InitState [(0, .ext .composer), (1, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls = ["getWarning"]) := by
  jvm_prove

/-! ### Section 4: `ClipboardCellStatePreviewKt` (15 progs) -/

theorem clipboardCellStatePreview_main_and_outer_lambdas :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 350 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.deser (.successful false))), (2, .i32 1),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext (.mod 1)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)
      ]) = some (.unit, endSt) ∧ endSt.heap.cardCalls = 1 ∧ endSt.heap.updatedScopes = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 250 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.deser (.successful false))), (2, .i32 1),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext (.mod 1)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)
      ] { paramChanged := false, inserting := false }) = some (.unit, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧ endSt.heap.cardCalls = 0) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 50 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_0_0_prog
      (w9f2InitState [(0, .ext .animTransScope)]) = some (.ext .contentTransform, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 180 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_prog
      (w9f2InitState [
        (0, .ext (.deser (.successful false))), (1, .ext (.previewCtx 1)), (2, .i32 1),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext .colScope), (7, .ext .composer), (8, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧ endSt.heap.animContentCalls = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 40 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_1_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.deser (.successful false))), (2, .i32 1),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext (.mod 1)), (7, .i32 0), (8, .i32 0), (9, .ext .composer), (10, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧ endSt.heap.recomposeCalls = [10]) := by
  jvm_prove

theorem clipboardCellStatePreview_lambda0_1_branches :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 650 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .i32 1), (2, .ext (.fn0 1)), (3, .ext (.fn0 2)), (4, .ext (.fn0 3)),
        (5, .ext .animScope), (6, .ext (.deser (.successful false))), (7, .ext .composer), (8, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.loadedPreviewCalls = 1 ∧ endSt.heap.textCalls = []) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 650 ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .i32 0), (2, .ext (.fn0 1)), (3, .ext (.fn0 2)), (4, .ext (.fn0 3)),
        (5, .ext .animScope), (6, .ext (.deser .unsuccessful)), (7, .ext .composer), (8, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.loadedPreviewCalls = 0 ∧ endSt.heap.textCalls = ["getDeserializationFailed"] ∧
      endSt.heap.iconButtonCalls = 1) ∧
    (Jvm.runJvmRes w9f2Hooks0 650
      ClipboardCellStatePreviewKt_ClipboardCellStatePreview_lambda_0_1_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .i32 0), (2, .ext (.fn0 1)), (3, .ext (.fn0 2)), (4, .ext (.fn0 3)),
        (5, .ext .animScope), (6, .ext (.deser .unknown)), (7, .ext .composer), (8, .i32 0)
      ]) = none) := by
  jvm_prove

theorem loadedCellStatePreview_main_warnings_and_skipped :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 1100 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.deser (.successful false))), (2, .i32 1),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext (.mod 1)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)
      ]) = some (.unit, endSt) ∧
      endSt.heap.thumbCellWindowCalls = 1 ∧ endSt.heap.tooltipBoxCalls = 2 ∧ endSt.heap.updatedScopes = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 1100 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.deser (.successful true))), (2, .i32 0),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext (.mod 1)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)
      ]) = some (.unit, endSt) ∧
      endSt.heap.thumbCellWindowCalls = 1 ∧ endSt.heap.tooltipBoxCalls = 3 ∧ endSt.heap.updatedScopes = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 300 ClipboardCellStatePreviewKt_LoadedCellStatePreview_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.deser (.successful false))), (2, .i32 1),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext (.mod 1)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)
      ] { paramChanged := false, inserting := false }) = some (.unit, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧ endSt.heap.thumbCellWindowCalls = 0) := by
  jvm_prove

theorem loadedCellStatePreview_all_lambdas :
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 20 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_0_0_prog
      (w9f2InitState [(0, .ext (.deser (.successful false)))]) = some (.ext (.cellState 7), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 80 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_0_prog
      (w9f2InitState [(0, .ext (.fn0 1)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.iconButtonCalls = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 120 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_1_0_prog
      (w9f2InitState [(0, .i32 1), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.textCalls = ["getUnpin"]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 120 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_1_0_prog
      (w9f2InitState [(0, .i32 0), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.textCalls = ["getPin"]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 140 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_1_prog
      (w9f2InitState [(0, .i32 1), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.plainTooltipCalls = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 20 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_2_0_0_prog
      (w9f2InitState [(0, .ext (.fn0 2)), (1, .i32 1)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.fn0Invokes = [2]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 100 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_2_1_prog
      (w9f2InitState [(0, .i32 1), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.iconCalls = ["getPushPin"]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 150 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_2_prog
      (w9f2InitState [(0, .i32 1), (1, .ext (.fn0 2)), (2, .ext .composer), (3, .i32 0)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.iconToggleCalls = [true]) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 80 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_1_1_3_prog
      (w9f2InitState [(0, .ext (.fn0 3)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .unitObj, endSt) ∧ endSt.heap.iconButtonCalls = 1) ∧
    (∃ endSt, Jvm.runJvmRes w9f2Hooks0 40 ClipboardCellStatePreviewKt_LoadedCellStatePreview_lambda_2_prog
      (w9f2InitState [
        (0, .ext (.previewCtx 1)), (1, .ext (.deser (.successful false))), (2, .i32 1),
        (3, .ext (.fn0 1)), (4, .ext (.fn0 2)), (5, .ext (.fn0 3)),
        (6, .ext (.mod 1)), (7, .i32 0), (8, .i32 0), (9, .ext .composer), (10, .i32 0)
      ]) = some (.ext .unitObj, endSt) ∧ endSt.heap.loadedPreviewCalls = 1) := by
  jvm_prove

end UiApp.KotlinJvmVerification
