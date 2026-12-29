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
    Wave 9F — `ActionControlRowKt` & 7 FunctionReference Inner Classes (68 progs)
      1. 7 `FunctionReferenceImpl` inner classes (`$2$1$1$1` .. `$8$1$1$1`):
         `<init>`, `invoke()V`, `invoke()Ljava/lang/Object;` = 21 progs.
      2. Top-level `ActionControlRow`, color delegate `lambda$0`, Surface/Box
         content `lambda$1`, and recomposition `lambda$2` = 4 progs.
      3. `FlowRow` visibility controller `lambda$1$0$0` = 1 prog.
      4. Play/Pause dynamic control (`lambda$1$0$0$0*`) = 6 progs.
      5. 7 static `IconButton` controls (`lambda$1$0$0$1..7*`) = 14 progs.
      6. Viewport tracking / autofit control (`lambda$1$0$0$8..9*`) = 5 progs.
      7. Immersive mode control (`lambda$1$0$0$10*`) = 6 progs.
      8. Full space mode control (`lambda$1$0$0$11*`) = 6 progs.
      9. Expand/collapse control (`lambda$1$0$0$12..13*`) = 5 progs.
    ============================================================================ -/

private def w9fClsRef2 : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$2$1$1$1"
private def w9fClsRef3 : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$3$1$1$1"
private def w9fClsRef4 : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$4$1$1$1"
private def w9fClsRef5 : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$5$1$1$1"
private def w9fClsRef6 : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$6$1$1$1"
private def w9fClsRef7 : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$7$1$1$1"
private def w9fClsRef8 : String :=
  "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$8$1$1$1"

private inductive W9FSelState where
  | noSelection
  | selectingBox
  | selection
  deriving DecidableEq, Repr, Inhabited

private inductive W9FIcon where
  | pause
  | playArrow
  | autoMode
  | fullscreenExit
  | fullscreen
  | closeFullscreen
  | openInFull
  | expandMore
  | expandLess
  deriving DecidableEq, Repr, Inhabited

private inductive W9FStr where
  | pause
  | play
  | disableAutofit
  | enableAutofit
  | disableImmersiveMode
  | enableImmersiveMode
  | enterHomeSpaceMode
  | enterFullSpaceMode
  | collapse
  | expand
  deriving DecidableEq, Repr, Inhabited

private inductive W9FAction where
  | onStep
  | onClearSelection
  | onCopy
  | onCut
  | onPaste
  | onApplyPaste
  | setRunning (v : Bool)
  | setViewportTracking (v : Bool)
  | setImmersiveMode (v : Bool)
  | setFullSpaceMode (v : Bool)
  | setExpanded (v : Bool)
  deriving DecidableEq, Repr, Inhabited

private inductive W9FExt where
  | state
  | composer
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | localContentColor
  | unitObj
  | modCompanion
  | modCustom (id : Nat)
  | alignCompanion
  | alignCenter
  | measurePolicy
  | uiNodeCompanion
  | uiNodeFn
  | boxScope
  | flowRowScope
  | animVisScope
  | tooltipScope
  | tooltipDefaults
  | tooltipAnchorComp
  | tooltipPosProv
  | tooltipState
  | materialTheme
  | colorScheme
  | colorBox (c : UInt64)
  | colorState (c : UInt64)
  | iconButtonDefaults
  | iconToggleColors (checkedContentColor : UInt64)
  | iconsObj
  | iconsFilled
  | stringsObj
  | singletonInst
  | selState (s : W9FSelState)
  | iconVec (i : W9FIcon)
  | paramStr (s : W9FStr)
  | resStr (s : W9FStr)
  | rawLam
  | compLam (key : UInt32) (tracked : Bool)
  | singletonLam (key : UInt32)
  | recomposeLam (modIsNull : Bool) (changed defMask : UInt32)
  | cachedCallback (id : Nat)
  deriving DecidableEq, Repr, Inhabited

private abbrev W9FAcVal := Jvm.JvmVal W9FExt

private structure W9FSurfaceCall where
  color : UInt64
  modIsCompanion : Bool
  contentKey : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9FTooltipBoxCall where
  tooltipKey : UInt32
  contentKey : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9FIconToggleCall where
  checked : Bool
  hasCustomColors : Bool
  checkedContentColor : UInt64
  contentKey : UInt32
  usedCachedCallback : Bool
  deriving DecidableEq, Repr, Inhabited

private structure W9FIconBtnCall where
  onClickKind : Nat -- 0 = rawLam, 1 = cachedCallback, 2..8 = ref$2..ref$8
  contentKey : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9FHeap where
  -- State properties
  isElevated : Bool := false
  isRunning : Bool := false
  isExpanded : Bool := false
  isViewportTracking : Bool := false
  showImmersiveModeControl : Bool := false
  isImmersiveMode : Bool := false
  showFullSpaceModeControl : Bool := false
  isFullSpaceMode : Bool := false
  selectionState : W9FSelState := .noSelection
  -- Theme / CompositionLocal values
  surfaceHighColor : UInt64 := 1001
  surfaceLowColor : UInt64 := 1002
  localContentColor : UInt64 := 2001
  -- Composer behavior controls
  paramChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  rememberCacheHit : Bool := false
  -- Recorded side effects
  startedRestartGroups : List UInt32 := []
  startedReplaceGroups : List UInt32 := []
  skippedGroups : Nat := 0
  createdNodes : Nat := 0
  usedNodes : Nat := 0
  endedNodes : Nat := 0
  updatedRemembered : Nat := 0
  updatedScopes : List (Bool × UInt32 × UInt32) := []
  actions : List W9FAction := []
  surfaceCalls : List W9FSurfaceCall := []
  flowRowCalls : List UInt32 := []
  animVisCalls : List (Bool × UInt32) := []
  tooltipBoxCalls : List W9FTooltipBoxCall := []
  plainTooltipCalls : List UInt32 := []
  iconToggleCalls : List W9FIconToggleCall := []
  iconBtnCalls : List W9FIconBtnCall := []
  textCalls : List W9FStr := []
  iconCalls : List (W9FIcon × W9FStr) := []
  deriving DecidableEq, Repr, Inhabited

private abbrev W9FAcState := Jvm.JvmState W9FExt W9FHeap

private def w9fAcInitState (slots : List (Nat × W9FAcVal))
    (hp : W9FHeap := {}) (jh : Jvm.JvmHeap W9FExt := {}) : W9FAcState :=
  Jvm.initJvmState slots .null hp jh

private def w9fIsRefClass (cls : String) : Bool :=
  cls == w9fClsRef2 || cls == w9fClsRef3 || cls == w9fClsRef4 ||
  cls == w9fClsRef5 || cls == w9fClsRef6 || cls == w9fClsRef7 || cls == w9fClsRef8

private def w9fRefClassId (cls : String) : Nat :=
  if cls == w9fClsRef2 then 2
  else if cls == w9fClsRef3 then 3
  else if cls == w9fClsRef4 then 4
  else if cls == w9fClsRef5 then 5
  else if cls == w9fClsRef6 then 6
  else if cls == w9fClsRef7 then 7
  else if cls == w9fClsRef8 then 8
  else 0

private def w9fIsModComp : W9FAcVal → Bool
  | .ext .modCompanion => true
  | _ => false

private def w9fLamKey : W9FAcVal → Option UInt32
  | .ext (.compLam k _) => some k
  | .ext (.singletonLam k) => some k
  | _ => none

private def w9fOnClickKind (jh : Jvm.JvmHeap W9FExt) : W9FAcVal → Nat
  | .ext .rawLam => 0
  | .ext (.cachedCallback _) => 1
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) => w9fRefClassId cls
    | _ => 99
  | _ => 99

private def w9fAcHooks0 : Jvm.JvmHooks W9FExt W9FHeap where
  beqExt := fun a b => a == b
  beqRefExt := fun a b => some (a == b)
  extDisjointFromHeap := fun _ => true
  isSubtypeOf sub sup :=
    Jvm.defaultIsSubtypeOf sub sup ||
    (w9fIsRefClass sub && (sup == "kotlin/reflect/KFunction" || sup == "kotlin/jvm/functions/Function0"))
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/runtime/Applier", .ext .applier => true
    | "com/alexvanyo/composelife/ui/cells/SelectionState$SelectingBox", .ext (.selState .selectingBox) => true
    | "com/alexvanyo/composelife/ui/cells/SelectionState$Selection", .ext (.selState .selection) => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/Modifier", .ext .modCompanion => some v
    | "androidx/compose/ui/Modifier", .ext (.modCustom _) => some v
    | "androidx/compose/ui/graphics/Color", .ext (.colorBox _) => some v
    | "androidx/compose/foundation/layout/BoxScope", .ext .boxScope => some v
    | "androidx/compose/foundation/layout/RowScope", .ext .flowRowScope => some v
    | "androidx/compose/runtime/CompositionLocal", .ext .localContentColor => some v
    | "com/alexvanyo/composelife/ui/app/action/ActionControlRowState", .ext .state => some v
    | "kotlin/jvm/functions/Function0", .ext .rawLam => some v
    | "kotlin/jvm/functions/Function0", .ext (.cachedCallback _) => some v
    | "kotlin/jvm/functions/Function1", .ext .rawLam => some v
    | "kotlin/jvm/functions/Function1", .ext (.cachedCallback _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.compLam _ _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.singletonLam _) => some v
    | "kotlin/jvm/functions/Function3", .ext (.compLam _ _) => some v
    | "kotlin/jvm/functions/Function3", .ext (.singletonLam _) => some v
    | "kotlin/reflect/KFunction", .ext (.cachedCallback _) => some v
    | _, _ => none
  resolveStatic _st cls field _desc :=
    match cls with
    | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
    | "androidx/compose/ui/Modifier" => if field == "Companion" then some (.ext .modCompanion) else none
    | "androidx/compose/runtime/Composer" => if field == "Companion" then some (.ext .composerEmpty) else none
    | "androidx/compose/material3/MaterialTheme" => if field == "INSTANCE" then some (.ext .materialTheme) else none
    | "androidx/compose/material3/TooltipDefaults" => if field == "INSTANCE" then some (.ext .tooltipDefaults) else none
    | "androidx/compose/material3/TooltipAnchorPosition" =>
      if field == "Companion" then some (.ext .tooltipAnchorComp) else none
    | "androidx/compose/material3/IconButtonDefaults" =>
      if field == "INSTANCE" then some (.ext .iconButtonDefaults) else none
    | "androidx/compose/ui/Alignment" => if field == "Companion" then some (.ext .alignCompanion) else none
    | "androidx/compose/ui/node/ComposeUiNode" => if field == "Companion" then some (.ext .uiNodeCompanion) else none
    | "androidx/compose/foundation/layout/BoxScopeInstance" => if field == "INSTANCE" then some (.ext .boxScope) else none
    | "androidx/compose/material/icons/Icons" => if field == "INSTANCE" then some (.ext .iconsObj) else none
    | "androidx/compose/material/icons/Icons$Filled" => if field == "INSTANCE" then some (.ext .iconsFilled) else none
    | "com/alexvanyo/composelife/ui/app/resources/Strings" => if field == "INSTANCE" then some (.ext .stringsObj) else none
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString" =>
      if field == "$stable" then some (.i32 0) else none
    | "com/alexvanyo/composelife/ui/cells/SelectionState$NoSelection" =>
      if field == "INSTANCE" then some (.ext (.selState .noSelection)) else none
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt" =>
      if field == "INSTANCE" then some (.ext .singletonInst) else none
    | _ => none
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "kotlin/jvm/internal/FunctionReferenceImpl" =>
      match method, st.stack with
      | "<init>", _flags :: _sig :: _name :: _owner :: recv :: _arity :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "receiver" recv
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
        match method, st.stack with
        | "rememberComposableLambda", _ :: .ext .composer :: .ext .rawLam :: .i32 tr :: .i32 key :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.compLam key (tr != 0)) :: rest })
        | _, _ => .inr none
      | "androidx/compose/animation/SingleValueAnimationKt" =>
        match method, st.stack with
        | "animateColorAsState-euL9pac",
          _ :: _ :: .ext .composer :: _ :: _ :: _ :: .i64 targetColor :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.colorState targetColor) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material3/SurfaceKt" =>
        match method, st.stack with
        | "Surface-T9BRK9s",
          _ :: _ :: .ext .composer :: contentVal :: _ :: _ :: _ :: _ :: .i64 color :: _ :: modVal :: rest =>
          match w9fLamKey contentVal with
          | some k =>
            let call : W9FSurfaceCall := {
              color := color, modIsCompanion := w9fIsModComp modVal, contentKey := k
            }
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with surfaceCalls := st.heap.surfaceCalls ++ [call] } })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/BoxKt" =>
        match method, st.stack with
        | "maybeCachedBoxMeasurePolicy", _ :: .ext .alignCenter :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/FlowLayoutKt" =>
        match method, st.stack with
        | "FlowRow",
          _ :: _ :: .ext .composer :: contentVal :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
          match w9fLamKey contentVal with
          | some k =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with flowRowCalls := st.heap.flowRowCalls ++ [k] } })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/animation/AnimatedVisibilityKt" =>
        match method, st.stack with
        | "AnimatedVisibility",
          _ :: _ :: .ext .composer :: contentVal :: _ :: _ :: _ :: _ :: .i32 vis :: .ext .flowRowScope :: rest =>
          match w9fLamKey contentVal with
          | some k =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with animVisCalls := st.heap.animVisCalls ++ [(vis != 0, k)] } })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/material3/TooltipKt" =>
        match method, st.stack with
        | "rememberTooltipState", _ :: _ :: .ext .composer :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipState :: rest })
        | "TooltipBox",
          _ :: _ :: .ext .composer :: contentVal :: _ :: _ :: _ :: _ :: _ ::
          .ext .tooltipState :: tooltipVal :: .ext .tooltipPosProv :: rest =>
          match w9fLamKey tooltipVal, w9fLamKey contentVal with
          | some tk, some ck =>
            let call : W9FTooltipBoxCall := { tooltipKey := tk, contentKey := ck }
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with tooltipBoxCalls := st.heap.tooltipBoxCalls ++ [call] } })
          | _, _ => .inr none
        | "PlainTooltip-gv3ox5I",
          _ :: _ :: .ext .composer :: contentVal :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
          .ext .tooltipScope :: rest =>
          match w9fLamKey contentVal with
          | some k =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with plainTooltipCalls := st.heap.plainTooltipCalls ++ [k] } })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/material3/ContentColorKt" =>
        match method, st.stack with
        | "getLocalContentColor", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .localContentColor :: rest })
        | _, _ => .inr none
      | "androidx/compose/material3/IconButtonKt" =>
        match method, st.stack with
        | "IconToggleButton",
          _ :: _ :: .ext .composer :: contentVal :: _ :: _ :: colorsVal :: _ :: _ :: onChangeVal :: .i32 chk :: rest =>
          match w9fLamKey contentVal with
          | some k =>
            let (hasCustom, col) :=
              match colorsVal with
              | .ext (.iconToggleColors c) => (true, c)
              | _ => (false, 0)
            let call : W9FIconToggleCall := {
              checked := (chk != 0),
              hasCustomColors := hasCustom,
              checkedContentColor := col,
              contentKey := k,
              usedCachedCallback := (match onChangeVal with | .ext (.cachedCallback _) => true | _ => false)
            }
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with iconToggleCalls := st.heap.iconToggleCalls ++ [call] } })
          | none => .inr none
        | "IconButton",
          _ :: _ :: .ext .composer :: contentVal :: _ :: _ :: _ :: _ :: _ :: onClickVal :: rest =>
          match w9fLamKey contentVal with
          | some k =>
            let call : W9FIconBtnCall := {
              onClickKind := w9fOnClickKind st.jvmHeap onClickVal,
              contentKey := k
            }
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with iconBtnCalls := st.heap.iconBtnCalls ++ [call] } })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/material3/TextKt" =>
        match method, st.stack with
        | "Text-Nvy7gAk",
          _ :: _ :: _ :: .ext .composer :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
          _ :: _ :: _ :: _ :: _ :: _ :: _ :: .ext (.resStr s) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with textCalls := st.heap.textCalls ++ [s] } })
        | _, _ => .inr none
      | "androidx/compose/material3/IconKt" =>
        match method, st.stack with
        | "Icon-ww6aTOc",
          _ :: _ :: .ext .composer :: _ :: _ :: .ext (.resStr s) :: .ext (.iconVec ic) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with iconCalls := st.heap.iconCalls ++ [(ic, s)] } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" =>
        match method, st.stack with
        | "getPause", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .pause) :: rest })
        | "getPlay", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .play) :: rest })
        | "getDisableAutofit", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .disableAutofit) :: rest })
        | "getEnableAutofit", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .enableAutofit) :: rest })
        | "getDisableImmersiveMode", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .disableImmersiveMode) :: rest })
        | "getEnableImmersiveMode", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .enableImmersiveMode) :: rest })
        | "getEnterHomeSpaceMode", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .enterHomeSpaceMode) :: rest })
        | "getEnterFullSpaceMode", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .enterFullSpaceMode) :: rest })
        | "getCollapse", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .collapse) :: rest })
        | "getExpand", .ext .stringsObj :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .expand) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
        match method, st.stack with
        | "parameterizedStringResource", .i32 _ :: .ext .composer :: .ext (.paramStr s) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.resStr s) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/PauseKt" =>
        match method, st.stack with
        | "getPause", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .pause) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/PlayArrowKt" =>
        match method, st.stack with
        | "getPlayArrow", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .playArrow) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/AutoModeKt" =>
        match method, st.stack with
        | "getAutoMode", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .autoMode) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/FullscreenExitKt" =>
        match method, st.stack with
        | "getFullscreenExit", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .fullscreenExit) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/FullscreenKt" =>
        match method, st.stack with
        | "getFullscreen", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .fullscreen) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/CloseFullscreenKt" =>
        match method, st.stack with
        | "getCloseFullscreen", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .closeFullscreen) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/OpenInFullKt" =>
        match method, st.stack with
        | "getOpenInFull", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .openInFull) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/ExpandMoreKt" =>
        match method, st.stack with
        | "getExpandMore", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .expandMore) :: rest })
        | _, _ => .inr none
      | "androidx/compose/material/icons/filled/ExpandLessKt" =>
        match method, st.stack with
        | "getExpandLess", .ext .iconsFilled :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iconVec .expandLess) :: rest })
        | _, _ => .inr none
      | "java/lang/Long" =>
        match method, st.stack with
        | "hashCode", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
        | _, _ => .inr none
      | "java/lang/Integer" =>
        match method, st.stack with
        | "valueOf", .i32 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls with
    | "androidx/compose/ui/graphics/Color" =>
      match method, st.stack with
      | "unbox-impl", .ext (.colorBox c) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/MaterialTheme" =>
      match method, st.stack with
      | "getColorScheme", _ :: .ext .composer :: .ext .materialTheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .colorScheme :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/ColorScheme" =>
      match method, st.stack with
      | "getSurfaceContainerHigh-0d7_KjU", .ext .colorScheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.surfaceHighColor :: rest })
      | "getSurfaceContainerLow-0d7_KjU", .ext .colorScheme :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.surfaceLowColor :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, st.stack with
      | "getEmpty", .ext .composerEmpty :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/TooltipAnchorPosition$Companion" =>
      match method, st.stack with
      | "getAbove-lOKsHw4", .ext .tooltipAnchorComp :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/TooltipDefaults" =>
      match method, st.stack with
      | "rememberTooltipPositionProvider-Hu5FAss",
        _ :: _ :: .ext .composer :: _ :: _ :: .ext .tooltipDefaults :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .tooltipPosProv :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/IconButtonDefaults" =>
      match method, st.stack with
      | "iconToggleButtonColors-5tl4gsc",
        _ :: _ :: .ext .composer :: .i64 checkedContentColor :: _ :: _ :: _ :: _ :: _ ::
        .ext .iconButtonDefaults :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iconToggleColors checkedContentColor) :: rest })
      | _, _ => .inr none
    | "androidx/compose/material/icons/Icons" =>
      match method, st.stack with
      | "getDefault", .ext .iconsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .iconsFilled :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/Alignment$Companion" =>
      match method, st.stack with
      | "getCenter", .ext .alignCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .alignCenter :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
      match method, st.stack with
      | "getConstructor", .ext .uiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeFn :: rest })
      | "getSetMeasurePolicy", .ext .uiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeFn :: rest })
      | "getSetResolvedCompositionLocals", .ext .uiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeFn :: rest })
      | "getSetCompositeKeyHash", .ext .uiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeFn :: rest })
      | "getApplyOnDeactivatedNodeAssertion", .ext .uiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeFn :: rest })
      | "getSetModifier", .ext .uiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeFn :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ActionControlRowKt" =>
      match method, st.stack with
      | "getLambda$684113504$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 684113504) :: rest })
      | "getLambda$-87070822$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 4207896474) :: rest })
      | "getLambda$2022605759$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 2022605759) :: rest })
      | "getLambda$1251421433$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 1251421433) :: rest })
      | "getLambda$-933869282$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 3361098014) :: rest })
      | "getLambda$-1705053608$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 2589913688) :: rest })
      | "getLambda$404622973$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 404622973) :: rest })
      | "getLambda$-366561353$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 3928405943) :: rest })
      | "getLambda$1743115228$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 1743115228) :: rest })
      | "getLambda$971930902$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 971930902) :: rest })
      | "getLambda$-1213359813$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 3081607483) :: rest })
      | "getLambda$-1984544139$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 2310423157) :: rest })
      | "getLambda$125132442$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 125132442) :: rest })
      | "getLambda$-646051884$ComposeLife_ui_app", .ext .singletonInst :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.singletonLam 3648915412) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest,
                             heap := { st.heap with startedRestartGroups := st.heap.startedRestartGroups ++ [key] } })
      | "startReplaceGroup", .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with startedReplaceGroups := st.heap.startedReplaceGroups ++ [key] } })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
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
        let v := if st.heap.rememberCacheHit then .ext (.cachedCallback 7) else .ext .composerEmpty
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedRemembered := st.heap.updatedRemembered + 1 } })
      | "consume", .ext .localContentColor :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.colorBox st.heap.localContentColor) :: rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getInserting", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | "startReusableNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "createNode", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with createdNodes := st.heap.createdNodes + 1 } })
      | "useNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with usedNodes := st.heap.usedNodes + 1 } })
      | "endNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with endedNodes := st.heap.endedNodes + 1 } })
      | _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, st.stack with
      | "updateScope", .ext (.recomposeLam mNull ch dm) :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes ++ [(mNull, ch, dm)] } })
      | _, _ => .inr none
    | "androidx/compose/runtime/State" =>
      match method, st.stack with
      | "getValue", .ext (.colorState c) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.colorBox c) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ActionControlRowState" =>
      match method, st.stack with
      | "isElevated", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isElevated then 1 else 0) :: rest })
      | "isRunning", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isRunning then 1 else 0) :: rest })
      | "isExpanded", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isExpanded then 1 else 0) :: rest })
      | "isViewportTracking", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isViewportTracking then 1 else 0) :: rest })
      | "getShowImmersiveModeControl", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.showImmersiveModeControl then 1 else 0) :: rest })
      | "isImmersiveMode", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isImmersiveMode then 1 else 0) :: rest })
      | "getShowFullSpaceModeControl", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.showFullSpaceModeControl then 1 else 0) :: rest })
      | "isFullSpaceMode", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.isFullSpaceMode then 1 else 0) :: rest })
      | "getSelectionState", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.selState st.heap.selectionState) :: rest })
      | "onStep", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.onStep] } })
      | "onClearSelection", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.onClearSelection] } })
      | "onCopy", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.onCopy] } })
      | "onCut", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.onCut] } })
      | "onPaste", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.onPaste] } })
      | "onApplyPaste", .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.onApplyPaste] } })
      | "setRunning", .i32 v :: .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.setRunning (v != 0)] } })
      | "setViewportTracking", .i32 v :: .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.setViewportTracking (v != 0)] } })
      | "setImmersiveMode", .i32 v :: .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.setImmersiveMode (v != 0)] } })
      | "setFullSpaceMode", .i32 v :: .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.setFullSpaceMode (v != 0)] } })
      | "setExpanded", .i32 v :: .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with actions := st.heap.actions ++ [.setExpanded (v != 0)] } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .rawLam :: rest })
      | .i32 dm :: .i32 ch :: modVal :: .ext .state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam modVal.isNull ch dm) :: rest })
      | _ => .inr none
    else .inr none

private def w9fRunVoid (hooks : Jvm.JvmHooks W9FExt W9FHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × W9FAcVal)) (st : W9FAcState) (rest : List W9FAcVal) :
    Option W9FAcState ⊕ Option W9FAcVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9fAcInitState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Level-1 hooks: dispatch inner FunctionReference `<init>`/`invoke` and `ActionControlRow$lambda$0`
    directly to their real lifted progs. -/
private def w9fAcHooks1 : Jvm.JvmHooks W9FExt W9FHeap :=
  { w9fAcHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$2$1$1$1" =>
        match method, st.stack with
        | "<init>", recv :: obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_2_1_1_1_init_prog
            [(0, obj), (1, recv)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$3$1$1$1" =>
        match method, st.stack with
        | "<init>", recv :: obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_3_1_1_1_init_prog
            [(0, obj), (1, recv)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$4$1$1$1" =>
        match method, st.stack with
        | "<init>", recv :: obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_4_1_1_1_init_prog
            [(0, obj), (1, recv)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$5$1$1$1" =>
        match method, st.stack with
        | "<init>", recv :: obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_5_1_1_1_init_prog
            [(0, obj), (1, recv)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$6$1$1$1" =>
        match method, st.stack with
        | "<init>", recv :: obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_6_1_1_1_init_prog
            [(0, obj), (1, recv)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$7$1$1$1" =>
        match method, st.stack with
        | "<init>", recv :: obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_7_1_1_1_init_prog
            [(0, obj), (1, recv)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$8$1$1$1" =>
        match method, st.stack with
        | "<init>", recv :: obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_8_1_1_1_init_prog
            [(0, obj), (1, recv)] st rest
        | _, _ => .inr none
      | _ => w9fAcHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$2$1$1$1" =>
        match method, st.stack with
        | "invoke", obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_2_1_1_1_invoke_prog
            [(0, obj)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$3$1$1$1" =>
        match method, st.stack with
        | "invoke", obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_3_1_1_1_invoke_prog
            [(0, obj)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$4$1$1$1" =>
        match method, st.stack with
        | "invoke", obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_4_1_1_1_invoke_prog
            [(0, obj)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$5$1$1$1" =>
        match method, st.stack with
        | "invoke", obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_5_1_1_1_invoke_prog
            [(0, obj)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$6$1$1$1" =>
        match method, st.stack with
        | "invoke", obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_6_1_1_1_invoke_prog
            [(0, obj)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$7$1$1$1" =>
        match method, st.stack with
        | "invoke", obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_7_1_1_1_invoke_prog
            [(0, obj)] st rest
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt$ActionControlRow$1$1$1$8$1$1$1" =>
        match method, st.stack with
        | "invoke", obj :: rest =>
          w9fRunVoid w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_8_1_1_1_invoke_prog
            [(0, obj)] st rest
        | _, _ => .inr none
      | _ => w9fAcHooks0.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match cls with
        | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt" =>
          match method, st.stack with
          | "ActionControlRow$lambda$0", stateVal :: rest =>
            match Jvm.runJvmResFast w9fAcHooks0 25 ActionControlRowKt_ActionControlRow_lambda_0_prog
                0 ActionControlRowKt_ActionControlRow_lambda_0_prog
                (w9fAcInitState [(0, stateVal)] st.heap st.jvmHeap) with
            | some (retVal, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _, _ => .inr none
        | _ => w9fAcHooks0.stepInvokeStatic st cls method desc }

/-- Level-2 hooks: additionally dispatch `ActionControlRowKt.ActionControlRow` (for recomposition `lambda$2`). -/
private def w9fHooks2 : Jvm.JvmHooks W9FExt W9FHeap :=
  { w9fAcHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match cls with
        | "com/alexvanyo/composelife/ui/app/action/ActionControlRowKt" =>
          match method, st.stack with
          | "ActionControlRow", dm :: ch :: comp :: modVal :: stateVal :: rest =>
            w9fRunVoid w9fAcHooks1 260 ActionControlRowKt_ActionControlRow_prog
              [(0, stateVal), (1, modVal), (2, comp), (3, ch), (4, dm)] st rest
          | _, _ => w9fAcHooks1.stepInvokeStatic st cls method desc
        | _ => w9fAcHooks1.stepInvokeStatic st cls method desc }

/-! ### 1. Inner `FunctionReferenceImpl` callbacks (21 progs) -/

theorem actionControlRow_ref2_to_ref5_equiv :
    let h (cls : String) : Jvm.JvmHeap W9FExt := { objects := #[.instance cls []] }
    let hr (cls : String) : Jvm.JvmHeap W9FExt := { objects := #[.instance cls [("receiver", .ext .state)]] }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_2_1_1_1_init_prog
        (w9fAcInitState [(0, .heapRef 0), (1, .ext .state)] {} (h w9fClsRef2)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .state)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_2_1_1_1_invoke_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef2)) = some (.unit, endSt) ∧
      endSt.heap.actions = [.onStep]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 20 ActionControlRowKt_ActionControlRow_1_1_1_2_1_1_1_invoke_1_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef2)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.onStep]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_3_1_1_1_init_prog
        (w9fAcInitState [(0, .heapRef 0), (1, .ext .state)] {} (h w9fClsRef3)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .state)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_3_1_1_1_invoke_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef3)) = some (.unit, endSt) ∧
      endSt.heap.actions = [.onClearSelection]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 20 ActionControlRowKt_ActionControlRow_1_1_1_3_1_1_1_invoke_1_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef3)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.onClearSelection]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_4_1_1_1_init_prog
        (w9fAcInitState [(0, .heapRef 0), (1, .ext .state)] {} (h w9fClsRef4)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .state)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_4_1_1_1_invoke_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef4)) = some (.unit, endSt) ∧
      endSt.heap.actions = [.onCopy]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 20 ActionControlRowKt_ActionControlRow_1_1_1_4_1_1_1_invoke_1_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef4)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.onCopy]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_5_1_1_1_init_prog
        (w9fAcInitState [(0, .heapRef 0), (1, .ext .state)] {} (h w9fClsRef5)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .state)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_5_1_1_1_invoke_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef5)) = some (.unit, endSt) ∧
      endSt.heap.actions = [.onCut]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 20 ActionControlRowKt_ActionControlRow_1_1_1_5_1_1_1_invoke_1_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef5)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.onCut]) := by
  jvm_prove

theorem actionControlRow_ref6_to_ref8_equiv :
    let h (cls : String) : Jvm.JvmHeap W9FExt := { objects := #[.instance cls []] }
    let hr (cls : String) : Jvm.JvmHeap W9FExt := { objects := #[.instance cls [("receiver", .ext .state)]] }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_6_1_1_1_init_prog
        (w9fAcInitState [(0, .heapRef 0), (1, .ext .state)] {} (h w9fClsRef6)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .state)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_6_1_1_1_invoke_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef6)) = some (.unit, endSt) ∧
      endSt.heap.actions = [.onPaste]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 20 ActionControlRowKt_ActionControlRow_1_1_1_6_1_1_1_invoke_1_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef6)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.onPaste]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_7_1_1_1_init_prog
        (w9fAcInitState [(0, .heapRef 0), (1, .ext .state)] {} (h w9fClsRef7)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .state)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_7_1_1_1_invoke_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef7)) = some (.unit, endSt) ∧
      endSt.heap.actions = [.onClearSelection]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 20 ActionControlRowKt_ActionControlRow_1_1_1_7_1_1_1_invoke_1_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef7)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.onClearSelection]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_8_1_1_1_init_prog
        (w9fAcInitState [(0, .heapRef 0), (1, .ext .state)] {} (h w9fClsRef8)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .state)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_1_1_1_8_1_1_1_invoke_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef8)) = some (.unit, endSt) ∧
      endSt.heap.actions = [.onApplyPaste]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 20 ActionControlRowKt_ActionControlRow_1_1_1_8_1_1_1_invoke_1_prog
        (w9fAcInitState [(0, .heapRef 0)] {} (hr w9fClsRef8)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.onApplyPaste]) := by
  jvm_prove

/-! ### 2. Top-level `ActionControlRow`, `lambda$0`, `lambda$1`, `lambda$2` (4 progs) -/

theorem actionControlRow_colorDelegate_equiv (c : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 25 ActionControlRowKt_ActionControlRow_lambda_0_prog
        (w9fAcInitState [(0, .ext (.colorState c))]) = some (.i64 c, endSt) := by
  jvm_prove

theorem actionControlRow_entry_equiv
    (isElevated useDefaultMod paramChanged returnNullScope : Bool) :
    let hp : W9FHeap := {
      isElevated := isElevated,
      paramChanged := paramChanged,
      returnNullScope := returnNullScope
    }
    let modArg : W9FAcVal := if useDefaultMod then .null else .ext (.modCustom 1)
    let dm : UInt32 := if useDefaultMod then 2 else 0
    ∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 260 ActionControlRowKt_ActionControlRow_prog
        (w9fAcInitState [(0, .ext .state), (1, modArg), (2, .ext .composer), (3, .i32 0), (4, .i32 dm)] hp) =
      some (.unit, endSt) ∧
      endSt.heap.startedRestartGroups = [1116704660] ∧
      endSt.heap.startedReplaceGroups =
        (if paramChanged then [if isElevated then 3227017128 else 3227092489] else []) ∧
      endSt.heap.surfaceCalls =
        (if paramChanged then
          [{ color := if isElevated then 1001 else 1002,
             modIsCompanion := useDefaultMod,
             contentKey := 1441408815 }]
         else []) ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.updatedScopes =
        (if returnNullScope then [] else [(useDefaultMod && !paramChanged, 0, dm)]) := by
  cases isElevated <;> cases useDefaultMod <;> cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem actionControlRow_recompose_lambda2_equiv (isElevated : Bool) :
    let hp : W9FHeap := { isElevated := isElevated, paramChanged := false, returnNullScope := true }
    ∃ endSt,
      Jvm.runJvmRes w9fHooks2 30 ActionControlRowKt_ActionControlRow_lambda_2_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext (.modCustom 1)), (2, .i32 0), (3, .i32 0),
                       (4, .ext .composer), (5, .i32 0)] hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedRestartGroups = [1116704660] ∧
      endSt.heap.surfaceCalls =
        [{ color := if isElevated then 1001 else 1002,
           modIsCompanion := false,
           contentKey := 1441408815 }] := by
  cases isElevated <;> jvm_prove

theorem actionControlRow_surfaceContent_lambda1_equiv (active inserting : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FHeap := { inserting := inserting }
    let exec := active || inserting
    ∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 280 ActionControlRowKt_ActionControlRow_lambda_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.flowRowCalls = (if exec then [82470628] else []) ∧
      endSt.heap.createdNodes = (if exec && inserting then 1 else 0) ∧
      endSt.heap.usedNodes = (if exec && !inserting then 1 else 0) ∧
      endSt.heap.endedNodes = (if exec then 1 else 0) ∧
      endSt.heap.skippedGroups = (if exec then 0 else 1) := by
  cases active <;> cases inserting <;> jvm_prove

/-! ### 3. `FlowRow` visibility controller (`lambda$1$0$0`, 1 prog) -/

theorem actionControlRow_flowRowBody_active_equiv
    (sel : W9FSelState) (showImm showFull : Bool) :
    let showTime := sel == .noSelection
    let showSelecting := sel == .selectingBox
    let showSelection := sel == .selection
    let hp : W9FHeap := {
      selectionState := sel,
      showImmersiveModeControl := showImm,
      showFullSpaceModeControl := showFull,
      paramChanged := true
    }
    ∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 520 ActionControlRowKt_ActionControlRow_lambda_1_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .flowRowScope), (2, .ext .composer), (3, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.animVisCalls = [
        (showTime, 2179118348),
        (showTime, 399469365),
        (showSelecting, 1737961620),
        (showSelecting, 3076453875),
        (showSelecting, 119978834),
        (showTime || showSelecting, 1458471089),
        (showSelection, 2796963344),
        (showSelection, 4135455599),
        (showImm, 1178980558),
        (showFull, 2517472813)
      ] ∧
      endSt.heap.tooltipBoxCalls = [
        { tooltipKey := 2457250127, contentKey := 1131819879 },
        { tooltipKey := 1396136632, contentKey := 3262955216 }
      ] ∧
      endSt.heap.skippedGroups = 0 := by
  cases sel <;> cases showImm <;> cases showFull <;> jvm_prove

theorem actionControlRow_flowRowBody_skipped_equiv :
    let hp : W9FHeap := { paramChanged := false }
    ∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .flowRowScope), (2, .ext .composer), (3, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.animVisCalls = [] ∧
      endSt.heap.tooltipBoxCalls = [] ∧
      endSt.heap.skippedGroups = 1 := by
  jvm_prove

/-! ### 4. Play/Pause dynamic control (`lambda$1$0$0$0*`, 6 progs) -/

theorem actionControlRow_playPause_wrappers_equiv (active : Bool) :
    let chAnim : UInt32 := if active then 0 else 16
    let hp : W9FHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 chAnim)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 1348130551, contentKey := 1718041871 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [580472165] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

theorem actionControlRow_playPause_leaves_equiv (isRunning active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FHeap := { isRunning := isRunning }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls = (if active then [if isRunning then .pause else .play] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_1_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls =
        (if active then [if isRunning then (.pause, .pause) else (.playArrow, .play)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_1_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .i32 (if isRunning then 1 else 0))]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.setRunning isRunning]) := by
  cases isRunning <;> cases active <;> jvm_prove

theorem actionControlRow_playPause_button_equiv (isRunning cacheHit active : Bool) (c : UInt64) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FHeap := {
      isRunning := isRunning,
      localContentColor := c,
      paramChanged := !cacheHit,
      rememberCacheHit := cacheHit
    }
    ∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 180 ActionControlRowKt_ActionControlRow_lambda_1_0_0_0_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconToggleCalls =
        (if active then
          [{ checked := isRunning, hasCustomColors := true, checkedContentColor := c,
             contentKey := 2854231324, usedCachedCallback := cacheHit }]
         else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) := by
  cases isRunning <;> cases cacheHit <;> cases active <;> jvm_prove

/-! ### 5. 7 Static `IconButton` controls (`lambda$1$0$0$1..7*`, 14 progs) -/

theorem actionControlRow_staticAnimatedVis_1_to_4_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 16
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 ch)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 684113504, contentKey := 3981573752 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_2_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 ch)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 2022605759, contentKey := 1025098711 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_3_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 ch)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 3361098014, contentKey := 2363590966 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_4_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 ch)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 404622973, contentKey := 3702083221 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

theorem actionControlRow_staticAnimatedVis_5_to_7_equiv (active : Bool) :
    let ch : UInt32 := if active then 0 else 16
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_5_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 ch)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 1743115228, contentKey := 745608180 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_6_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 ch)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 3081607483, contentKey := 2084100435 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_7_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 ch)]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 125132442, contentKey := 3422592690 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

theorem actionControlRow_staticButtons_1_to_4_equiv (cacheHit active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FHeap := { paramChanged := !cacheHit, rememberCacheHit := cacheHit }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 130 ActionControlRowKt_ActionControlRow_lambda_1_0_0_1_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 2, contentKey := 4207896474 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 130 ActionControlRowKt_ActionControlRow_lambda_1_0_0_2_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 3, contentKey := 1251421433 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 130 ActionControlRowKt_ActionControlRow_lambda_1_0_0_3_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 4, contentKey := 2589913688 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 130 ActionControlRowKt_ActionControlRow_lambda_1_0_0_4_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 5, contentKey := 3928405943 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases cacheHit <;> cases active <;> jvm_prove

theorem actionControlRow_staticButtons_5_to_7_equiv (cacheHit active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FHeap := { paramChanged := !cacheHit, rememberCacheHit := cacheHit }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 130 ActionControlRowKt_ActionControlRow_lambda_1_0_0_5_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 6, contentKey := 971930902 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 130 ActionControlRowKt_ActionControlRow_lambda_1_0_0_6_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 7, contentKey := 2310423157 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks1 130 ActionControlRowKt_ActionControlRow_lambda_1_0_0_7_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 8, contentKey := 3648915412 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases cacheHit <;> cases active <;> jvm_prove

/-! ### 6. ViewportTracking / Autofit control (`lambda$1$0$0$8..9*`, 5 progs) -/

theorem actionControlRow_viewportTracking_equiv (isTracking cacheHit active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hpTip : W9FHeap := { paramChanged := active }
    let hpLeaf : W9FHeap := { isViewportTracking := isTracking }
    let hpBtn : W9FHeap := {
      isViewportTracking := isTracking,
      paramChanged := !cacheHit,
      rememberCacheHit := cacheHit
    }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_8_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 16)] hpTip) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [1734558909] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_8_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls =
        (if active then [if isTracking then .disableAutofit else .enableAutofit] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 140 ActionControlRowKt_ActionControlRow_lambda_1_0_0_9_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpBtn) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconToggleCalls =
        (if active then
          [{ checked := isTracking, hasCustomColors := false, checkedContentColor := 0,
             contentKey := 3229607668, usedCachedCallback := cacheHit }]
         else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_lambda_1_0_0_9_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .i32 (if isTracking then 1 else 0))]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.setViewportTracking isTracking]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_9_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls =
        (if active then [(.autoMode, if isTracking then .disableAutofit else .enableAutofit)] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases isTracking <;> cases cacheHit <;> cases active <;> jvm_prove

/-! ### 7. ImmersiveMode control (`lambda$1$0$0$10*`, 6 progs) -/

theorem actionControlRow_immersiveMode_wrappers_equiv (active : Bool) :
    let chAnim : UInt32 := if active then 0 else 16
    let hp : W9FHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_10_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 chAnim)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 1463624697, contentKey := 466117649 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_10_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [2478290663] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

theorem actionControlRow_immersiveMode_body_equiv (isImm cacheHit active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hpLeaf : W9FHeap := { isImmersiveMode := isImm }
    let hpBtn : W9FHeap := {
      isImmersiveMode := isImm,
      paramChanged := !cacheHit,
      rememberCacheHit := cacheHit
    }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_10_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls =
        (if active then [if isImm then .disableImmersiveMode else .enableImmersiveMode] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 140 ActionControlRowKt_ActionControlRow_lambda_1_0_0_10_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpBtn) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconToggleCalls =
        (if active then
          [{ checked := isImm, hasCustomColors := false, checkedContentColor := 0,
             contentKey := 1422488798, usedCachedCallback := cacheHit }]
         else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_lambda_1_0_0_10_1_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .i32 (if isImm then 1 else 0))]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.setImmersiveMode isImm]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_10_1_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls =
        (if active then
          [if isImm then (.fullscreenExit, .disableImmersiveMode) else (.fullscreen, .enableImmersiveMode)]
         else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases isImm <;> cases cacheHit <;> cases active <;> jvm_prove

/-! ### 8. FullSpaceMode control (`lambda$1$0$0$11*`, 6 progs) -/

theorem actionControlRow_fullSpaceMode_wrappers_equiv (active : Bool) :
    let chAnim : UInt32 := if active then 0 else 16
    let hp : W9FHeap := { paramChanged := active }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_11_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .animVisScope), (2, .ext .composer), (3, .i32 chAnim)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.tooltipBoxCalls =
        (if active then [{ tooltipKey := 2802116952, contentKey := 1804609904 }] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_11_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 16)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [3816782918] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases active <;> jvm_prove

theorem actionControlRow_fullSpaceMode_body_equiv (isFull cacheHit active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hpLeaf : W9FHeap := { isFullSpaceMode := isFull }
    let hpBtn : W9FHeap := {
      isFullSpaceMode := isFull,
      paramChanged := !cacheHit,
      rememberCacheHit := cacheHit
    }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_11_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls =
        (if active then [if isFull then .enterHomeSpaceMode else .enterFullSpaceMode] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 140 ActionControlRowKt_ActionControlRow_lambda_1_0_0_11_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpBtn) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconBtnCalls =
        (if active then [{ onClickKind := if cacheHit then 1 else 0, contentKey := 2030932626 }] else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 25 ActionControlRowKt_ActionControlRow_lambda_1_0_0_11_1_0_0_prog
        (w9fAcInitState [(0, .ext .state)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.setFullSpaceMode (!isFull)]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_11_1_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls =
        (if active then
          [if isFull then (.closeFullscreen, .enterHomeSpaceMode) else (.openInFull, .enterFullSpaceMode)]
         else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases isFull <;> cases cacheHit <;> cases active <;> jvm_prove

/-! ### 9. Expand/Collapse control (`lambda$1$0$0$12..13*`, 5 progs) -/

theorem actionControlRow_expandCollapse_leaves_equiv (isExp active : Bool) :
    let ch : UInt32 := if active then 0 else 2
    let hpTip : W9FHeap := { paramChanged := active }
    let hpLeaf : W9FHeap := { isExpanded := isExp }
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 120 ActionControlRowKt_ActionControlRow_lambda_1_0_0_12_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 16)] hpTip) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.plainTooltipCalls = (if active then [2674578086] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_12_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.textCalls =
        (if active then [if isExp then .collapse else .expand] else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 20 ActionControlRowKt_ActionControlRow_lambda_1_0_0_13_0_0_prog
        (w9fAcInitState [(0, .ext .state), (1, .i32 (if isExp then 1 else 0))]) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.actions = [.setExpanded isExp]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 100 ActionControlRowKt_ActionControlRow_lambda_1_0_0_13_1_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hpLeaf) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconCalls =
        (if active then
          [if isExp then (.expandMore, .collapse) else (.expandLess, .expand)]
         else []) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1)) := by
  cases isExp <;> cases active <;> jvm_prove

theorem actionControlRow_expandCollapse_button_equiv (isExp cacheHit active : Bool) (c : UInt64) :
    let ch : UInt32 := if active then 0 else 2
    let hp : W9FHeap := {
      isExpanded := isExp,
      localContentColor := c,
      paramChanged := !cacheHit,
      rememberCacheHit := cacheHit
    }
    ∃ endSt,
      Jvm.runJvmRes w9fAcHooks0 180 ActionControlRowKt_ActionControlRow_lambda_1_0_0_13_prog
        (w9fAcInitState [(0, .ext .state), (1, .ext .composer), (2, .i32 ch)] hp) =
      some (.ext .unitObj, endSt) ∧
      endSt.heap.iconToggleCalls =
        (if active then
          [{ checked := isExp, hasCustomColors := true, checkedContentColor := c,
             contentKey := 602391325, usedCachedCallback := cacheHit }]
         else []) ∧
      endSt.heap.updatedRemembered = (if active && !cacheHit then 1 else 0) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) := by
  cases isExp <;> cases cacheHit <;> cases active <;> jvm_prove

end UiApp.KotlinJvmVerification
