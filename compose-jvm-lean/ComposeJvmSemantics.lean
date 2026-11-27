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

namespace ComposeJvm

/-- Declarative representation of a Jetpack Compose `Modifier` element. -/
inductive ModAttr where
  | fillMaxWidth (fraction : Option UInt32)
  | fillMaxSize (fraction : Option UInt32)
  | widthDp (dpBits : UInt32)
  | sizeDp (dpBits : UInt32)
  | paddingHorizontalDp (dpBits : UInt32)
  | weight (wBits : UInt32)
  | align (alignment : String)
  | clickable (enabled : Bool) (role : Option String) (onClick : String)
  | combinedClickable (role : Option String) (onClick : String) (onLongClick : Option String)
  | toggleable (checked : Bool) (enabled : Bool) (role : Option String) (onValueChange : String)
  | triStateToggleable (state : String) (enabled : Bool) (role : Option String) (onClick : String)
  | semantics (mergeDescendants : Bool)
  | semanticsLambda (mergeDescendants : Bool) (target : String)
  | clearAndSetSemantics (target : String)
  | custom (name : String) (args : List String)
  deriving DecidableEq, Repr, Inhabited

/-- Abstract UI tree emitted by executing compiled `@Composable` JVM bytecode. -/
inductive UiNode where
  | layout (kind : String) (mods : List ModAttr) (children : List UiNode)
  | text (content : String) (mods : List ModAttr)
  | icon (vector : String) (contentDescription : Option String) (mods : List ModAttr)
  | iconButton (onClick : String) (mods : List ModAttr) (children : List UiNode)
  | iconToggleButton (checked : Bool) (onCheckedChange : String) (mods : List ModAttr) (children : List UiNode)
  | checkbox (checked : Bool) (onCheckedChange : Option String) (mods : List ModAttr)
  | switch (checked : Bool) (enabled : Bool) (onCheckedChange : Option String) (mods : List ModAttr)
  | tooltipBox (tooltip : List UiNode) (mods : List ModAttr) (children : List UiNode)
  | plainTooltip (mods : List ModAttr) (children : List UiNode)
  | navigationBar (containerColor : UInt64) (mods : List ModAttr) (children : List UiNode)
  | navigationBarItem (selected : Bool) (onClick : String) (icon : List UiNode) (label : List UiNode) (mods : List ModAttr)
  | canvas (onDraw : String) (mods : List ModAttr)
  | spacer (mods : List ModAttr)
  | divider (mods : List ModAttr)
  | animatedVisibility (visible : Bool) (mods : List ModAttr) (children : List UiNode)
  | animatedContent (target : String) (mods : List ModAttr) (children : List UiNode)
  | custom (name : String) (props : List (String × String)) (mods : List ModAttr) (children : List UiNode)
  deriving BEq, Repr, Inhabited

-- Pre-order DFS flattening of a single `UiNode` and a forest of `UiNode`s.
mutual
def UiNode.allNodesOne : UiNode → List UiNode
  | n@(.layout _ _ cs) => n :: UiNode.allNodesList cs
  | n@(.iconButton _ _ cs) => n :: UiNode.allNodesList cs
  | n@(.iconToggleButton _ _ _ cs) => n :: UiNode.allNodesList cs
  | n@(.tooltipBox tip _ cs) => n :: UiNode.allNodesList tip ++ UiNode.allNodesList cs
  | n@(.plainTooltip _ cs) => n :: UiNode.allNodesList cs
  | n@(.navigationBar _ _ cs) => n :: UiNode.allNodesList cs
  | n@(.navigationBarItem _ _ ic lb _) => n :: UiNode.allNodesList ic ++ UiNode.allNodesList lb
  | n@(.animatedVisibility _ _ cs) => n :: UiNode.allNodesList cs
  | n@(.animatedContent _ _ cs) => n :: UiNode.allNodesList cs
  | n@(.custom _ _ _ cs) => n :: UiNode.allNodesList cs
  | n => [n]

def UiNode.allNodesList : List UiNode → List UiNode
  | [] => []
  | n :: ns => UiNode.allNodesOne n ++ UiNode.allNodesList ns
end

/-- Flatten a forest of `UiNode`s into a single list. -/
def UiNode.allNodes (tree : List UiNode) : List UiNode :=
  UiNode.allNodesList tree

/-- Whether any node in `tree` satisfies predicate `p`. -/
def UiNode.existsNode (p : UiNode → Bool) (tree : List UiNode) : Bool :=
  (UiNode.allNodes tree).any p

/-- Whether all nodes in `tree` satisfy predicate `p`. -/
def UiNode.allNodesSatisfy (p : UiNode → Bool) (tree : List UiNode) : Bool :=
  (UiNode.allNodes tree).all p

/-- Count nodes in `tree` satisfying predicate `p`. -/
def UiNode.countNodes (p : UiNode → Bool) (tree : List UiNode) : Nat :=
  ((UiNode.allNodes tree).filter p).length

/-- Whether `tree` contains an `Icon` with the given vector name and `contentDescription`. -/
def UiNode.hasIconWithDesc (vector desc : String) (tree : List UiNode) : Bool :=
  UiNode.existsNode
    (fun
      | .icon v (some d) _ => v == vector && d == desc
      | _ => false)
    tree

/-- Whether `tree` contains a `Text` node with the given string. -/
def UiNode.hasText (s : String) (tree : List UiNode) : Bool :=
  UiNode.existsNode
    (fun
      | .text t _ => t == s
      | _ => false)
    tree

/-- Whether a subtree contains at least one accessible label (`Icon` with non-empty desc or `Text`). -/
def UiNode.hasAccessibleLabel (tree : List UiNode) : Bool :=
  UiNode.existsNode
    (fun
      | .icon _ (some d) _ => !d.isEmpty
      | .text s _ => !s.isEmpty
      | _ => false)
    tree

/-- Accessibility invariant: every emitted interactive control has a non-empty accessible label. -/
def UiNode.allInteractiveNodesAccessible (tree : List UiNode) : Bool :=
  UiNode.allNodesSatisfy
    (fun
      | .iconButton _ _ cs => UiNode.hasAccessibleLabel cs
      | .iconToggleButton _ _ _ cs => UiNode.hasAccessibleLabel cs
      | .navigationBarItem _ _ ic lb _ => UiNode.hasAccessibleLabel (lb ++ ic)
      | _ => true)
    tree

/-- Active container frame pushed on `Composer.createNode` and popped on `Composer.endNode`. -/
structure UiFrame where
  kind : String := "Layout"
  mods : List ModAttr := []
  children : List UiNode := []
  deriving BEq, Repr, Inhabited

/-- Extension values shared by all `@Composable` JVM bytecode verifications. -/
inductive ComposeExt (UserExt : Type) where
  | composer
  | scopeUpdateScope
  | modifier (mods : List ModAttr)
  | alignment (name : String)
  | arrangement (name : String)
  | measurePolicy (kind : String)
  | iconVector (name : String)
  | toggleableState (name : String)
  | role (name : String)
  | lambda (target : String) (captureId : Nat)
  | composableLambda (key : UInt32) (target : String) (captureId : Nat)
  | composeUiNodeCompanion
  | composeUiNodeSetter (name : String)
  | composeUiNodeConstructor
  | composerEmpty
  | applier
  | compositionLocalMap
  | tooltipState
  | tooltipPosProvider
  | tooltipScope
  | rowScope
  | boxScope
  | columnScope
  | colorScheme
  | colorCompanion
  | stateVal (color : UInt64)
  | windowInsets (name : String)
  | coroutineScope
  | emptyCoroutineContext
  | drawScope
  | interactionSource
  | animationSpec
  | unitObj
  | user (u : UserExt)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic `Composer` heap tracking emitted UI trees, slots, and captured lambdas. -/
structure ComposeHeap (UserExt UserHeap : Type) where
  frameStack : List UiFrame := []
  rootNodes : List UiNode := []
  slots : List (Nat × Jvm.JvmVal (ComposeExt UserExt)) := []
  nextSlot : Nat := 0
  lambdas : List (Nat × String × List (Jvm.JvmVal (ComposeExt UserExt))) := []
  nextLambdaId : Nat := 0
  forceCompose : Bool := true
  skipped : Bool := false
  updateScopeLambda : Option String := none
  user : UserHeap

instance [Inhabited UserHeap] : Inhabited (ComposeHeap UserExt UserHeap) where
  default := { user := default }

/-- Append a `UiNode` to the top frame on `frameStack`, or to `rootNodes` if the stack is empty. -/
def emitNode {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap) (node : UiNode) :
    ComposeHeap UserExt UserHeap :=
  match hp.frameStack with
  | f :: rest => { hp with frameStack := { f with children := f.children ++ [node] } :: rest }
  | [] => { hp with rootNodes := hp.rootNodes ++ [node] }

/-- Push a fresh `UiFrame` onto `frameStack`. -/
def pushFrame {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap)
    (kind : String := "Layout") (mods : List ModAttr := []) : ComposeHeap UserExt UserHeap :=
  { hp with frameStack := { kind := kind, mods := mods, children := [] } :: hp.frameStack }

/-- Pop the top `UiFrame` and emit it as `UiNode.layout` into the parent frame (or `rootNodes`). -/
def popFrameEmitLayout {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap) :
    ComposeHeap UserExt UserHeap :=
  match hp.frameStack with
  | f :: rest =>
    let node := UiNode.layout f.kind f.mods f.children
    emitNode { hp with frameStack := rest } node
  | [] => hp

/-- Update the top `UiFrame` via `f`. -/
def mapTopFrame {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap)
    (fn : UiFrame → UiFrame) : ComposeHeap UserExt UserHeap :=
  match hp.frameStack with
  | f :: rest => { hp with frameStack := fn f :: rest }
  | [] => hp

/-- Allocate a captured lambda entry in `ComposeHeap.lambdas`. -/
def allocLambda {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap)
    (target : String) (captures : List (Jvm.JvmVal (ComposeExt UserExt))) :
    Nat × ComposeHeap UserExt UserHeap :=
  let id := hp.nextLambdaId
  (id, { hp with lambdas := (id, target, captures) :: hp.lambdas, nextLambdaId := id + 1 })

/-- Look up a captured lambda's target name and captured arguments by ID. -/
def getLambda? {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap) (id : Nat) :
    Option (String × List (Jvm.JvmVal (ComposeExt UserExt))) :=
  (hp.lambdas.find? (fun p => p.1 == id)).map Prod.snd

/-- Extract modifier attributes from a `JvmVal`. -/
def extractMods {UserExt : Type} : Jvm.JvmVal (ComposeExt UserExt) → List ModAttr
  | .ext (.modifier ms) => ms
  | _ => []

/-- Extract a string label from a `JvmVal` (for `Text` / `contentDescription` / `onClick`). -/
def extractStr? {UserExt : Type} : Jvm.JvmVal (ComposeExt UserExt) → Option String
  | .str s => some s
  | .allocRef cls => some cls
  | .ext (.lambda t _) => some t
  | .ext (.composableLambda _ t _) => some t
  | _ => none

/-- Extract a `Bool` from an `.i32` or `.bool` JVM value. -/
def extractBool {UserExt : Type} : Jvm.JvmVal (ComposeExt UserExt) → Bool
  | .i32 v => v != 0
  | .bool b => b
  | _ => false

/-- Extract the method name from a `LambdaMetafactory` bootstrap arg like
    `"REF_invokeStatic pkg/Cls.methodName:(...)..."` using kernel-reducible `List Char` ops. -/
def extractLambdaTarget (bsmArg : String) : String :=
  let afterSpace := (bsmArg.toList.dropWhile (· != ' ')).drop 1
  let beforeColon := afterSpace.takeWhile (· != ':')
  let afterDot := (beforeColon.dropWhile (· != '.')).drop 1
  if afterDot.isEmpty then String.ofList beforeColon else String.ofList afterDot

/-- Count parameter slots in a JVM method descriptor `"(...)R"`. -/
def countDescArgs (desc : String) : Nat :=
  let rec go : List Char → Bool → Nat → Nat
    | [], _, acc => acc
    | ')' :: _, _, acc => acc
    | ';' :: rest, true, acc => go rest false (acc + 1)
    | _ :: rest, true, acc => go rest true acc
    | 'L' :: rest, false, acc => go rest true acc
    | '[' :: rest, false, acc => go rest false acc
    | _ :: rest, false, acc => go rest false (acc + 1)
  match desc.toList with
  | '(' :: rest => go rest false 0
  | _ => 0

/-- Pop `n` arguments from the JVM operand stack, returning them in left-to-right call order. -/
def popArgs {Ext : Type} (n : Nat) (stk : List (Jvm.JvmVal Ext)) :
    Option (List (Jvm.JvmVal Ext) × List (Jvm.JvmVal Ext)) :=
  let rec go (k : Nat) (s : List (Jvm.JvmVal Ext)) (acc : List (Jvm.JvmVal Ext)) :
      Option (List (Jvm.JvmVal Ext) × List (Jvm.JvmVal Ext)) :=
    match k, s with
    | 0, rest => some (acc, rest)
    | k + 1, v :: rest => go k rest (v :: acc)
    | _ + 1, [] => none
  go n stk []

/-- Convenience initializer for `@Composable` bytecode execution states. -/
def initComposeState {UserExt UserHeap : Type} [Inhabited UserHeap]
    (slots : List (Nat × Jvm.JvmVal (ComposeExt UserExt)))
    (hp : ComposeHeap UserExt UserHeap := { user := default })
    (jh : Jvm.JvmHeap (ComposeExt UserExt) := {}) :
    Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Fast O(1) arity lookup for standard Compose `invokeinterface` methods (avoids scanning long JVM descriptors
    in kernel `whnf`). Returns the total number of popped stack slots including the receiver. -/
def composeInterfaceArity? (cls method : String) : Option Nat :=
  match cls, method with
  | "androidx/compose/runtime/Composer", "startRestartGroup" => some 2
  | "androidx/compose/runtime/Composer", "endRestartGroup" => some 1
  | "androidx/compose/runtime/Composer", "startReplaceGroup" => some 2
  | "androidx/compose/runtime/Composer", "endReplaceGroup" => some 1
  | "androidx/compose/runtime/Composer", "startDefaults" => some 1
  | "androidx/compose/runtime/Composer", "endDefaults" => some 1
  | "androidx/compose/runtime/Composer", "getDefaultsInvalid" => some 1
  | "androidx/compose/runtime/Composer", "startReusableNode" => some 1
  | "androidx/compose/runtime/Composer", "changed" => some 2
  | "androidx/compose/runtime/Composer", "changedInstance" => some 2
  | "androidx/compose/runtime/Composer", "shouldExecute" => some 3
  | "androidx/compose/runtime/Composer", "skipToGroupEnd" => some 1
  | "androidx/compose/runtime/Composer", "getInserting" => some 1
  | "androidx/compose/runtime/Composer", "createNode" => some 2
  | "androidx/compose/runtime/Composer", "useNode" => some 1
  | "androidx/compose/runtime/Composer", "endNode" => some 1
  | "androidx/compose/runtime/Composer", "getApplier" => some 1
  | "androidx/compose/runtime/Composer", "getCurrentCompositionLocalMap" => some 1
  | "androidx/compose/runtime/Composer", "rememberedValue" => some 1
  | "androidx/compose/runtime/Composer", "updateRememberedValue" => some 2
  | "androidx/compose/runtime/ScopeUpdateScope", "updateScope" => some 2
  | "androidx/compose/runtime/State", "getValue" => some 1
  | "androidx/compose/foundation/layout/BoxScope", "align" => some 3
  | "androidx/compose/ui/Modifier", "then" => some 2
  | "androidx/compose/ui/graphics/drawscope/DrawScope", "getSize-NH-jbRc" => some 1
  | "androidx/compose/ui/graphics/drawscope/DrawScope", "toPx-0680j_4" => some 2
  | "kotlin/jvm/functions/Function1", "invoke" => some 2
  | "kotlin/jvm/functions/Function2", "invoke" => some 3
  | "kotlin/jvm/functions/Function3", "invoke" => some 4
  | _, _ => none

/-- Fast O(1) arity lookup for standard Compose `invokevirtual` methods (including receiver). -/
def composeVirtualArity? (cls method : String) : Option Nat :=
  match cls, method with
  | "androidx/compose/ui/Alignment$Companion", "getTopStart" => some 1
  | "androidx/compose/ui/Alignment$Companion", "getCenter" => some 1
  | "androidx/compose/ui/Alignment$Companion", "getCenterEnd" => some 1
  | "androidx/compose/ui/Alignment$Companion", "getCenterVertically" => some 1
  | "androidx/compose/foundation/layout/Arrangement", "getStart" => some 1
  | "androidx/compose/foundation/layout/Arrangement", "spacedBy-0680j_4" => some 2
  | "androidx/compose/runtime/Composer$Companion", "getEmpty" => some 1
  | "androidx/compose/ui/node/ComposeUiNode$Companion", "getConstructor" => some 1
  | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetMeasurePolicy" => some 1
  | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetModifier" => some 1
  | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetResolvedCompositionLocals" => some 1
  | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetCompositeKeyHash" => some 1
  | "androidx/compose/ui/node/ComposeUiNode$Companion", "getApplyOnDeactivatedNodeAssertion" => some 1
  | "androidx/compose/ui/semantics/Role$Companion", "getCheckbox-o7Vup1c" => some 1
  | "androidx/compose/ui/semantics/Role$Companion", "getSwitch-o7Vup1c" => some 1
  | "androidx/compose/ui/graphics/Color$Companion", "getUnspecified-0d7_KjU" => some 1
  | "androidx/compose/ui/graphics/Color", "unbox-impl" => some 1
  | "androidx/compose/material3/MaterialTheme", "getColorScheme" => some 3
  | "androidx/compose/material3/ColorScheme", "getOutline-0d7_KjU" => some 1
  | "androidx/compose/material3/ColorScheme", "getSecondary-0d7_KjU" => some 1
  | "androidx/compose/material3/ColorScheme", "getSurfaceContainerHigh-0d7_KjU" => some 1
  | "androidx/compose/material3/ColorScheme", "getSurfaceContainerLow-0d7_KjU" => some 1
  | "androidx/compose/material3/TooltipAnchorPosition$Companion", "getAbove-lOKsHw4" => some 1
  | "androidx/compose/material3/TooltipDefaults", "rememberTooltipPositionProvider-Hu5FAss" => some 6
  | _, _ => none

/-- Fast O(1) arity lookup for standard Compose `invokestatic` methods. -/
def composeStaticArity? (cls method : String) : Option Nat :=
  match cls, method with
  | "androidx/compose/runtime/ComposerKt", "isTraceInProgress" => some 0
  | "androidx/compose/runtime/ComposerKt", "traceEventStart" => some 4
  | "androidx/compose/runtime/ComposerKt", "traceEventEnd" => some 0
  | "androidx/compose/runtime/ComposerKt", "sourceInformation" => some 2
  | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart" => some 3
  | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd" => some 1
  | "androidx/compose/runtime/ComposablesKt", "getCurrentCompositeKeyHashCode" => some 2
  | "androidx/compose/runtime/ComposablesKt", "invalidApplier" => some 0
  | "androidx/compose/runtime/EffectsKt", "createCompositionCoroutineScope" => some 2
  | "androidx/compose/runtime/RecomposeScopeImplKt", "updateChangedFlags" => some 1
  | "androidx/compose/runtime/Updater", "constructor-impl" => some 1
  | "androidx/compose/runtime/Updater", "reconcile-impl" => some 2
  | "androidx/compose/runtime/Updater", "set-impl" => some 3
  | "androidx/compose/runtime/internal/ComposableLambdaKt", "rememberComposableLambda" => some 5
  | "androidx/compose/ui/ComposedModifierKt", "materializeModifier" => some 2
  | "androidx/compose/ui/unit/Dp", "constructor-impl" => some 1
  | "androidx/compose/ui/geometry/Offset", "constructor-impl" => some 1
  | "androidx/compose/ui/geometry/CornerRadius", "constructor-impl" => some 1
  | "androidx/compose/ui/geometry/Size", "times-7Ah8Wj8" => some 2
  | "androidx/compose/ui/graphics/Color", "copy-wmQWz5c$default" => some 7
  | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRoundRect-u-Aw5IA$default" => some 11
  | "androidx/compose/ui/graphics/drawscope/DrawScope", "drawRect-n-J9OG0$default" => some 10
  | "androidx/compose/animation/core/AnimationSpecKt", "spring$default" => some 5
  | "androidx/compose/animation/SingleValueAnimationKt", "animateColorAsState-euL9pac" => some 7
  | "androidx/compose/foundation/CanvasKt", "Canvas" => some 4
  | "androidx/compose/foundation/ClickableKt", "combinedClickable-hoGz1lA$default" => some 12
  | "androidx/compose/foundation/interaction/InteractionSourceKt", "MutableInteractionSource" => some 0
  | "androidx/compose/foundation/layout/RowKt", "rowMeasurePolicy" => some 4
  | "androidx/compose/foundation/layout/RowScope", "weight$default" => some 6
  | "androidx/compose/foundation/layout/BoxKt", "maybeCachedBoxMeasurePolicy" => some 2
  | "androidx/compose/foundation/layout/SizeKt", "fillMaxWidth$default" => some 4
  | "androidx/compose/foundation/layout/SizeKt", "fillMaxSize$default" => some 4
  | "androidx/compose/foundation/layout/SizeKt", "width-3ABfNKs" => some 2
  | "androidx/compose/foundation/layout/SizeKt", "size-3ABfNKs" => some 2
  | "androidx/compose/foundation/layout/PaddingKt", "padding-VpY3zN4$default" => some 5
  | "androidx/compose/ui/state/ToggleableStateKt", "ToggleableState" => some 1
  | "androidx/compose/ui/semantics/Role", "box-impl" => some 1
  | "androidx/compose/foundation/selection/ToggleableKt", "toggleable-O2vRcR0" => some 7
  | "androidx/compose/foundation/selection/ToggleableKt", "triStateToggleable-oSLSa3U$default" => some 8
  | "androidx/compose/ui/semantics/SemanticsModifierKt", "semantics" => some 3
  | "androidx/compose/ui/semantics/SemanticsModifierKt", "semantics$default" => some 5
  | "androidx/compose/ui/semantics/SemanticsModifierKt", "clearAndSetSemantics" => some 2
  | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setContentDescription" => some 2
  | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setToggleableState" => some 2
  | "androidx/compose/foundation/layout/SpacerKt", "Spacer" => some 3
  | "androidx/compose/material3/DividerKt", "HorizontalDivider-9IZ8Weo" => some 6
  | "androidx/compose/material3/TextKt", "Text-Nvy7gAk" => some 22
  | "androidx/compose/material3/IconKt", "Icon-ww6aTOc" => some 7
  | "androidx/compose/material3/IconButtonKt", "IconButton" => some 10
  | "androidx/compose/material3/IconButtonKt", "IconToggleButton" => some 11
  | "androidx/compose/material3/CheckboxKt", "Checkbox" => some 9
  | "androidx/compose/material3/SwitchKt", "Switch" => some 10
  | "androidx/compose/material3/TooltipKt", "rememberTooltipState" => some 6
  | "androidx/compose/material3/TooltipKt", "PlainTooltip-gv3ox5I" => some 13
  | "androidx/compose/material3/TooltipKt", "TooltipBox" => some 12
  | "androidx/compose/material3/NavigationBarKt", "NavigationBar-HsRjFd4" => some 9
  | "androidx/compose/material3/NavigationBarKt", "NavigationBarItem" => some 13
  | "androidx/compose/material/icons/filled/BookmarkKt", "getBookmark" => some 1
  | "androidx/compose/material/icons/outlined/BookmarkBorderKt", "getBookmarkBorder" => some 1
  | "androidx/compose/material/icons/filled/OpenInFullKt", "getOpenInFull" => some 1
  | "androidx/compose/material/icons/filled/SpeedKt", "getSpeed" => some 1
  | "androidx/compose/material/icons/outlined/SpeedKt", "getSpeed" => some 1
  | "androidx/compose/material/icons/filled/EditKt", "getEdit" => some 1
  | "androidx/compose/material/icons/outlined/EditKt", "getEdit" => some 1
  | "androidx/compose/material/icons/filled/SettingsKt", "getSettings" => some 1
  | "androidx/compose/material/icons/outlined/SettingsKt", "getSettings" => some 1
  | "kotlinx/collections/immutable/ExtensionsKt", "toImmutableList" => some 1
  | "kotlinx/coroutines/BuildersKt", "launch$default" => some 6
  | "java/lang/Long", "hashCode" => some 1
  | _, _ => none

/-- Build `Jvm.JvmHooks` with full Compose runtime + Material3/Foundation UI tree semantics,
    plus pluggable module-specific callbacks for user classes, lambdas, and custom composables. -/
def mkComposeHooks {UserExt UserHeap : Type} [DecidableEq UserExt]
    (isSubtypeOf : String → String → Bool := fun a b => a == b || b == "java/lang/Object")
    (userInstanceOf : UserExt → String → Bool := fun _ _ => false)
    (userArity : String → String → Option Nat := fun _ _ => none)
    (userGetStatic : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) →
      String → String → String → Option (Jvm.JvmVal (ComposeExt UserExt)) := fun _ _ _ _ => none)
    (userInvokeStatic : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) →
      String → String → String → List (Jvm.JvmVal (ComposeExt UserExt)) →
      Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
        ComposeHeap UserExt UserHeap) := fun _ _ _ _ _ => none)
    (userInvokeVirtual : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) →
      String → String → String → List (Jvm.JvmVal (ComposeExt UserExt)) →
      Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
        ComposeHeap UserExt UserHeap) := fun _ _ _ _ _ => none)
    (userInvokeInterface : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) →
      String → String → String → List (Jvm.JvmVal (ComposeExt UserExt)) →
      Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
        ComposeHeap UserExt UserHeap) := fun _ _ _ _ _ => none)
    (userInvokeSpecial : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) →
      String → String → String → List (Jvm.JvmVal (ComposeExt UserExt)) →
      Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
        ComposeHeap UserExt UserHeap) := fun _ _ _ _ _ => none)
    (invokeComposableLambda :
      String → List (Jvm.JvmVal (ComposeExt UserExt)) → List (Jvm.JvmVal (ComposeExt UserExt)) →
      Jvm.JvmHeap (ComposeExt UserExt) → ComposeHeap UserExt UserHeap →
      Option (Jvm.JvmHeap (ComposeExt UserExt) × ComposeHeap UserExt UserHeap) :=
      fun _ _ _ jh hp => some (jh, hp)) :
    Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) :=
  let evalComposeLambda (lamVal : Jvm.JvmVal (ComposeExt UserExt))
      (extraArgs : List (Jvm.JvmVal (ComposeExt UserExt)))
      (jh : Jvm.JvmHeap (ComposeExt UserExt)) (hp : ComposeHeap UserExt UserHeap) :
      Option (Jvm.JvmHeap (ComposeExt UserExt) × ComposeHeap UserExt UserHeap) :=
    match lamVal with
    | .ext (.composableLambda _ target capId) | .ext (.lambda target capId) =>
      let caps := match getLambda? hp capId with | some (_, cs) => cs | none => []
      invokeComposableLambda target caps extraArgs jh hp
    | _ => some (jh, hp)
  { isSubtypeOf := isSubtypeOf
    checkInstanceOf := fun cls v =>
      match v with
      | .ext (.user u) => userInstanceOf u cls
      | .ext _ => false
      | _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
    checkCast := fun cls v =>
      match v with
      | .null => some .null
      | .ext _ => some v
      | .heapRef _ => some v
      | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
    beqExt := fun a b => a == b
    beqRefExt := fun a b => some (a == b)
    resolveStatic := fun st cls field desc =>
      match cls, field with
      | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
      | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext .emptyCoroutineContext)
      | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier []))
      | "androidx/compose/ui/Alignment", "Companion" => some (.ext (.alignment "Companion"))
      | "androidx/compose/foundation/layout/Arrangement", "INSTANCE" => some (.ext (.arrangement "INSTANCE"))
      | "androidx/compose/foundation/layout/WindowInsets", "Companion" => some (.ext (.windowInsets "Companion"))
      | "androidx/compose/foundation/layout/RowScopeInstance", "INSTANCE" => some (.ext .rowScope)
      | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" => some (.ext .boxScope)
      | "androidx/compose/foundation/layout/ColumnScopeInstance", "INSTANCE" => some (.ext .columnScope)
      | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext .composeUiNodeCompanion)
      | "androidx/compose/ui/graphics/Color", "Companion" => some (.ext .colorCompanion)
      | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerEmpty)
      | "androidx/compose/material3/MaterialTheme", "INSTANCE" => some (.ext .colorScheme)
      | "androidx/compose/material3/TooltipDefaults", "INSTANCE" => some (.ext .tooltipPosProvider)
      | "androidx/compose/material3/TooltipAnchorPosition", "Companion" => some (.ext (.alignment "TooltipAnchor"))
      | "androidx/compose/material/icons/Icons", "INSTANCE" => some (.ext (.iconVector "Icons"))
      | "androidx/compose/material/icons/Icons$Filled", "INSTANCE" => some (.ext (.iconVector "Icons.Filled"))
      | "androidx/compose/material/icons/Icons$Outlined", "INSTANCE" => some (.ext (.iconVector "Icons.Outlined"))
      | "androidx/compose/ui/semantics/Role", "Companion" => some (.ext (.role "Companion"))
      | _, _ =>
        match userGetStatic st cls field desc with
        | some v => some v
        | none => st.jvmHeap.getStatic? cls field
    stepInvokeDynamic := fun st bsmKind bsmArg desc =>
      match bsmKind with
      | "LambdaMetafactory" =>
        let nCaps := (userArity bsmKind bsmArg).getD (countDescArgs desc)
        match popArgs nCaps st.stack with
        | none => .inr none
        | some (caps, rest) =>
          let (id, hp') := allocLambda st.heap bsmArg caps
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg id) :: rest, heap := hp' })
      | _ => .inr none
    stepInvokeInterface := fun st cls method desc =>
      let nArgs :=
        match composeInterfaceArity? cls method with
        | some n => n
        | none =>
          match userArity cls method with
          | some n => n + 1
          | none => countDescArgs desc + 1
      match popArgs nArgs st.stack with
      | none => .inr none
      | some (args, rest) =>
        let res? : Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
            ComposeHeap UserExt UserHeap) :=
          match cls, method, args with
          | "androidx/compose/runtime/Composer", "startRestartGroup", _ =>
            some (some (.ext .composer), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "endRestartGroup", _ =>
            some (some (.ext .scopeUpdateScope), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "startReplaceGroup", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "endReplaceGroup", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "startDefaults", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "endDefaults", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "getDefaultsInvalid", _ =>
            some (some (.i32 0), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "startReusableNode", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "changed", _ =>
            some (some (.i32 (if st.heap.forceCompose then 1 else 0)), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "changedInstance", _ =>
            some (some (.i32 (if st.heap.forceCompose then 1 else 0)), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "shouldExecute", _ =>
            some (some (.i32 (if st.heap.forceCompose then 1 else 0)), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "skipToGroupEnd", _ =>
            some (none, st.jvmHeap, { st.heap with skipped := true })
          | "androidx/compose/runtime/Composer", "getInserting", _ =>
            some (some (.i32 1), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "createNode", _ =>
            some (none, st.jvmHeap, pushFrame st.heap)
          | "androidx/compose/runtime/Composer", "useNode", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "endNode", _ =>
            some (none, st.jvmHeap, popFrameEmitLayout st.heap)
          | "androidx/compose/runtime/Composer", "getApplier", _ =>
            some (some (.ext .applier), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "getCurrentCompositionLocalMap", _ =>
            some (some (.ext .compositionLocalMap), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "rememberedValue", _ =>
            some (some (.ext .composerEmpty), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer", "updateRememberedValue", [_, v] =>
            let id := st.heap.nextSlot
            some (none, st.jvmHeap, { st.heap with slots := (id, v) :: st.heap.slots, nextSlot := id + 1 })
          | "androidx/compose/runtime/ScopeUpdateScope", "updateScope", [_, lam] =>
            some (none, st.jvmHeap, { st.heap with updateScopeLambda := extractStr? lam })
          | "androidx/compose/runtime/State", "getValue", [.ext (.stateVal c)] =>
            some (some (.i64 c), st.jvmHeap, st.heap)
          | "androidx/compose/ui/graphics/drawscope/DrawScope", "toPx-0680j_4", [_, dpVal] =>
            some (some dpVal, st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/BoxScope", "align", [_, modVal, .ext (.alignment al)] =>
            some (some (.ext (.modifier (extractMods modVal ++ [.align al]))), st.jvmHeap, st.heap)
          | "androidx/compose/ui/Modifier", "then", [m1, m2] =>
            some (some (.ext (.modifier (extractMods m1 ++ extractMods m2))), st.jvmHeap, st.heap)
          | "kotlin/jvm/functions/Function2", "invoke", [fnVal@(.ext (.lambda _ _)), a1, a2]
          | "kotlin/jvm/functions/Function2", "invoke", [fnVal@(.ext (.composableLambda _ _ _)), a1, a2] =>
            match evalComposeLambda fnVal [a1, a2] st.jvmHeap st.heap with
            | some (jh', hp') => some (some (.ext .unitObj), jh', hp')
            | none => none
          | "kotlin/jvm/functions/Function3", "invoke", [fnVal@(.ext (.lambda _ _)), a1, a2, a3]
          | "kotlin/jvm/functions/Function3", "invoke", [fnVal@(.ext (.composableLambda _ _ _)), a1, a2, a3] =>
            match evalComposeLambda fnVal [a1, a2, a3] st.jvmHeap st.heap with
            | some (jh', hp') => some (some (.ext .unitObj), jh', hp')
            | none => none
          | _, _, _ => userInvokeInterface st cls method desc args
        match res? with
        | some (ret?, jh', hp') =>
          .inl (some { st with
            pc := st.pc + 1
            stack := match ret? with | some v => v :: rest | none => rest
            jvmHeap := jh'
            heap := hp' })
        | none => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      let nArgs :=
        match composeVirtualArity? cls method with
        | some n => n
        | none =>
          match userArity cls method with
          | some n => n + 1
          | none => countDescArgs desc + 1
      match popArgs nArgs st.stack with
      | none => .inr none
      | some (args, rest) =>
        let res? : Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
            ComposeHeap UserExt UserHeap) :=
          match cls, method, args with
          | "androidx/compose/ui/Alignment$Companion", "getTopStart", _ =>
            some (some (.ext (.alignment "TopStart")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/Alignment$Companion", "getCenter", _ =>
            some (some (.ext (.alignment "Center")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/Alignment$Companion", "getCenterEnd", _ =>
            some (some (.ext (.alignment "CenterEnd")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/Alignment$Companion", "getCenterVertically", _ =>
            some (some (.ext (.alignment "CenterVertically")), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/Arrangement", "getStart", _ =>
            some (some (.ext (.arrangement "Start")), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/Arrangement", "spacedBy-0680j_4", _ =>
            some (some (.ext (.arrangement "spacedBy")), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Composer$Companion", "getEmpty", _ =>
            some (some (.ext .composerEmpty), st.jvmHeap, st.heap)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getConstructor", _ =>
            some (some (.ext .composeUiNodeConstructor), st.jvmHeap, st.heap)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetMeasurePolicy", _ =>
            some (some (.ext (.composeUiNodeSetter "measurePolicy")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetModifier", _ =>
            some (some (.ext (.composeUiNodeSetter "modifier")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetResolvedCompositionLocals", _ =>
            some (some (.ext (.composeUiNodeSetter "locals")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetCompositeKeyHash", _ =>
            some (some (.ext (.composeUiNodeSetter "keyHash")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getApplyOnDeactivatedNodeAssertion", _ =>
            some (some (.ext (.composeUiNodeSetter "deactivated")), st.jvmHeap, st.heap)
          | "androidx/compose/ui/semantics/Role$Companion", "getCheckbox-o7Vup1c", _ =>
            some (some (.i32 1), st.jvmHeap, st.heap)
          | "androidx/compose/ui/semantics/Role$Companion", "getSwitch-o7Vup1c", _ =>
            some (some (.i32 2), st.jvmHeap, st.heap)
          | "androidx/compose/ui/graphics/Color$Companion", "getUnspecified-0d7_KjU", _ =>
            some (some (.i64 16), st.jvmHeap, st.heap)
          | "androidx/compose/ui/graphics/Color", "unbox-impl", [.i64 c] =>
            some (some (.i64 c), st.jvmHeap, st.heap)
          | "androidx/compose/material3/MaterialTheme", "getColorScheme", _ =>
            some (some (.ext .colorScheme), st.jvmHeap, st.heap)
          | "androidx/compose/material3/ColorScheme", "getOutline-0d7_KjU", _ =>
            some (some (.i64 0), st.jvmHeap, st.heap)
          | "androidx/compose/material3/ColorScheme", "getSecondary-0d7_KjU", _ =>
            some (some (.i64 0xFF625B71), st.jvmHeap, st.heap)
          | "androidx/compose/material3/ColorScheme", "getSurfaceContainerHigh-0d7_KjU", _ =>
            some (some (.i64 0xFF202020), st.jvmHeap, st.heap)
          | "androidx/compose/material3/ColorScheme", "getSurfaceContainerLow-0d7_KjU", _ =>
            some (some (.i64 0xFF101010), st.jvmHeap, st.heap)
          | "androidx/compose/material3/TooltipAnchorPosition$Companion", "getAbove-lOKsHw4", _ =>
            some (some (.i32 0), st.jvmHeap, st.heap)
          | "androidx/compose/material3/TooltipDefaults", "rememberTooltipPositionProvider-Hu5FAss", _ =>
            some (some (.ext .tooltipPosProvider), st.jvmHeap, st.heap)
          | _, _, _ => userInvokeVirtual st cls method desc args
        match res? with
        | some (ret?, jh', hp') =>
          .inl (some { st with
            pc := st.pc + 1
            stack := match ret? with | some v => v :: rest | none => rest
            jvmHeap := jh'
            heap := hp' })
        | none => .inr none
    stepInvokeSpecial := fun st cls method desc =>
      let nArgs :=
        match userArity cls method with
        | some n => n + 1
        | none => countDescArgs desc + 1
      match popArgs nArgs st.stack with
      | none => .inr none
      | some (args, rest) =>
        match userInvokeSpecial st cls method desc args with
        | some (ret?, jh', hp') =>
          let stk' :=
            match ret?, rest with
            | some v, .allocRef _ :: rest' => v :: rest'
            | some v, _ => v :: rest
            | none, _ => rest
          .inl (some { st with
            pc := st.pc + 1
            stack := stk'
            jvmHeap := jh'
            heap := hp' })
        | none => .inr none
    stepInvokeStatic := fun st cls method desc =>
      let nArgs :=
        match composeStaticArity? cls method with
        | some n => n
        | none =>
          match userArity cls method with
          | some n => n
          | none => countDescArgs desc
      match popArgs nArgs st.stack with
      | none => .inr none
      | some (args, rest) =>
        let res? : Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
            ComposeHeap UserExt UserHeap) :=
          match cls, method, args with
          | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", _ =>
            some (some (.i32 0), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/ComposerKt", "traceEventStart", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/ComposerKt", "traceEventEnd", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/ComposerKt", "sourceInformation", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/ComposablesKt", "getCurrentCompositeKeyHashCode", _ =>
            some (some (.i64 0), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/ComposablesKt", "invalidApplier", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/EffectsKt", "createCompositionCoroutineScope", _ =>
            some (some (.ext .coroutineScope), st.jvmHeap, st.heap)
          | "androidx/compose/runtime/RecomposeScopeImplKt", "updateChangedFlags", [flags] =>
            some (some flags, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Updater", "constructor-impl", [c] =>
            some (some c, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Updater", "reconcile-impl", _ =>
            some (none, st.jvmHeap, st.heap)
          | "androidx/compose/runtime/Updater", "set-impl", [_, val, .ext (.composeUiNodeSetter setter)] =>
            let hp' :=
              match setter, val with
              | "measurePolicy", .ext (.measurePolicy kind) =>
                mapTopFrame st.heap (fun f => { f with kind := kind })
              | "modifier", .ext (.modifier ms) =>
                mapTopFrame st.heap (fun f => { f with mods := ms })
              | _, _ => st.heap
            some (none, st.jvmHeap, hp')
          | "androidx/compose/runtime/internal/ComposableLambdaKt", "rememberComposableLambda",
              [.i32 key, _, .ext (.lambda target capId), _, _] =>
            some (some (.ext (.composableLambda key target capId)), st.jvmHeap, st.heap)
          | "androidx/compose/ui/ComposedModifierKt", "materializeModifier", [_, modVal] =>
            some (some modVal, st.jvmHeap, st.heap)
          | "androidx/compose/ui/unit/Dp", "constructor-impl", [v] =>
            some (some v, st.jvmHeap, st.heap)
          | "androidx/compose/ui/geometry/Offset", "constructor-impl", [v] =>
            some (some v, st.jvmHeap, st.heap)
          | "androidx/compose/ui/geometry/CornerRadius", "constructor-impl", [v] =>
            some (some v, st.jvmHeap, st.heap)
          | "androidx/compose/ui/geometry/Size", "times-7Ah8Wj8", [sz, _] =>
            some (some sz, st.jvmHeap, st.heap)
          | "androidx/compose/ui/graphics/Color", "copy-wmQWz5c$default", _ =>
            some (some (.i64 0), st.jvmHeap, st.heap)
          | "androidx/compose/animation/core/AnimationSpecKt", "spring$default", _ =>
            some (some (.ext .animationSpec), st.jvmHeap, st.heap)
          | "androidx/compose/animation/SingleValueAnimationKt", "animateColorAsState-euL9pac",
              .i64 targetColor :: _ =>
            some (some (.ext (.stateVal targetColor)), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/CanvasKt", "Canvas", [modVal, onDrawVal, _, _] =>
            let drawNm := (extractStr? onDrawVal).getD "<onDraw>"
            some (none, st.jvmHeap, emitNode st.heap (.canvas drawNm (extractMods modVal)))
          | "androidx/compose/foundation/ClickableKt", "combinedClickable-hoGz1lA$default",
              [modVal, _, _, roleVal, _, onLongClickVal, _, _, _, onClickVal, _, _] =>
            let roleNm := match roleVal with | .ext (.role r) => some r | _ => none
            let clickNm := (extractStr? onClickVal).getD "<onClick>"
            let longClickOpt := match onLongClickVal with | .null => none | v => extractStr? v
            let attr := ModAttr.combinedClickable roleNm clickNm longClickOpt
            some (some (.ext (.modifier (extractMods modVal ++ [attr]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/interaction/InteractionSourceKt", "MutableInteractionSource", _ =>
            some (some (.ext .interactionSource), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/RowKt", "rowMeasurePolicy", _ =>
            some (some (.ext (.measurePolicy "Row")), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/RowScope", "weight$default", [_, modVal, .f32 w, _, _, _] =>
            some (some (.ext (.modifier (extractMods modVal ++ [.weight w.toBits]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/BoxKt", "maybeCachedBoxMeasurePolicy", _ =>
            some (some (.ext (.measurePolicy "Box")), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/SizeKt", "fillMaxWidth$default", [modVal, _, _, _] =>
            some (some (.ext (.modifier (extractMods modVal ++ [.fillMaxWidth none]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/SizeKt", "fillMaxSize$default", [modVal, _, _, _] =>
            some (some (.ext (.modifier (extractMods modVal ++ [.fillMaxSize none]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/SizeKt", "width-3ABfNKs", [modVal, .f32 dp] =>
            some (some (.ext (.modifier (extractMods modVal ++ [.widthDp dp.toBits]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/SizeKt", "size-3ABfNKs", [modVal, .f32 dp] =>
            some (some (.ext (.modifier (extractMods modVal ++ [.sizeDp dp.toBits]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/PaddingKt", "padding-VpY3zN4$default", [modVal, .f32 h, _, _, _] =>
            some (some (.ext (.modifier (extractMods modVal ++ [.paddingHorizontalDp h.toBits]))), st.jvmHeap, st.heap)
          | "androidx/compose/ui/state/ToggleableStateKt", "ToggleableState", [b] =>
            let nm := if extractBool b then "On" else "Off"
            some (some (.ext (.toggleableState nm)), st.jvmHeap, st.heap)
          | "androidx/compose/ui/semantics/Role", "box-impl", [.i32 code] =>
            let nm := if code == 1 then "Checkbox" else if code == 2 then "Switch" else "Role"
            some (some (.ext (.role nm)), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/selection/ToggleableKt", "toggleable-O2vRcR0",
              [modVal, valBool, _, _, enBool, roleVal, onValChange] =>
            let roleNm := match roleVal with | .ext (.role r) => some r | _ => none
            let cbNm := (extractStr? onValChange).getD "<onValueChange>"
            let attr := ModAttr.toggleable (extractBool valBool) (extractBool enBool) roleNm cbNm
            some (some (.ext (.modifier (extractMods modVal ++ [attr]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/selection/ToggleableKt", "triStateToggleable-oSLSa3U$default",
              [modVal, .ext (.toggleableState stNm), enVal, roleVal, _, onClickVal, _, _] =>
            let roleNm := match roleVal with | .ext (.role r) => some r | _ => none
            let clickNm := (extractStr? onClickVal).getD "<lambda>"
            let attr := ModAttr.triStateToggleable stNm (extractBool enVal) roleNm clickNm
            some (some (.ext (.modifier (extractMods modVal ++ [attr]))), st.jvmHeap, st.heap)
          | "androidx/compose/ui/semantics/SemanticsModifierKt", "semantics", [modVal, mergeVal, _] =>
            let attr := ModAttr.semantics (extractBool mergeVal)
            some (some (.ext (.modifier (extractMods modVal ++ [attr]))), st.jvmHeap, st.heap)
          | "androidx/compose/ui/semantics/SemanticsModifierKt", "semantics$default", [modVal, mergeVal, lamVal, _, _] =>
            let attr := ModAttr.semanticsLambda (extractBool mergeVal) ((extractStr? lamVal).getD "<semantics>")
            some (some (.ext (.modifier (extractMods modVal ++ [attr]))), st.jvmHeap, st.heap)
          | "androidx/compose/ui/semantics/SemanticsModifierKt", "clearAndSetSemantics", [modVal, lamVal] =>
            let attr := ModAttr.clearAndSetSemantics ((extractStr? lamVal).getD "<semantics>")
            some (some (.ext (.modifier (extractMods modVal ++ [attr]))), st.jvmHeap, st.heap)
          | "androidx/compose/foundation/layout/SpacerKt", "Spacer", [modVal, _, _] =>
            some (none, st.jvmHeap, emitNode st.heap (.spacer (extractMods modVal)))
          | "androidx/compose/material3/DividerKt", "HorizontalDivider-9IZ8Weo", modVal :: _ =>
            some (none, st.jvmHeap, emitNode st.heap (.divider (extractMods modVal)))
          | "androidx/compose/material3/TextKt", "Text-Nvy7gAk", textVal :: modVal :: _ =>
            let s := (extractStr? textVal).getD ""
            some (none, st.jvmHeap, emitNode st.heap (.text s (extractMods modVal)))
          | "androidx/compose/material3/IconKt", "Icon-ww6aTOc",
              .ext (.iconVector vec) :: descVal :: modVal :: _ =>
            some (none, st.jvmHeap, emitNode st.heap (.icon vec (extractStr? descVal) (extractMods modVal)))
          | "androidx/compose/material3/IconButtonKt", "IconButton",
              [onClickVal, modVal, _, _, _, _, contentVal, _, _, _] =>
            let hp0 := pushFrame st.heap "IconButton" (extractMods modVal)
            match evalComposeLambda contentVal [.ext .composer, .i32 0] st.jvmHeap hp0 with
            | some (jh1, hp1) =>
              match hp1.frameStack with
              | f :: frest =>
                let clickNm := (extractStr? onClickVal).getD "<onClick>"
                let node := UiNode.iconButton clickNm f.mods f.children
                some (none, jh1, emitNode { hp1 with frameStack := frest } node)
              | [] => none
            | none => none
          | "androidx/compose/material3/IconButtonKt", "IconToggleButton",
              [checkedVal, onChangeVal, modVal, _, _, _, _, contentVal, _, _, _] =>
            let hp0 := pushFrame st.heap "IconToggleButton" (extractMods modVal)
            match evalComposeLambda contentVal [.ext .composer, .i32 0] st.jvmHeap hp0 with
            | some (jh1, hp1) =>
              match hp1.frameStack with
              | f :: frest =>
                let cbNm := (extractStr? onChangeVal).getD "<onCheckedChange>"
                let node := UiNode.iconToggleButton (extractBool checkedVal) cbNm f.mods f.children
                some (none, jh1, emitNode { hp1 with frameStack := frest } node)
              | [] => none
            | none => none
          | "androidx/compose/material3/CheckboxKt", "Checkbox",
              checkedVal :: onChangeVal :: modVal :: _ =>
            let cbOpt := match onChangeVal with | .null => none | v => extractStr? v
            some (none, st.jvmHeap, emitNode st.heap (.checkbox (extractBool checkedVal) cbOpt (extractMods modVal)))
          | "androidx/compose/material3/SwitchKt", "Switch",
              [checkedVal, onChangeVal, modVal, _, enVal, _, _, _, _, _] =>
            let cbOpt := match onChangeVal with | .null => none | v => extractStr? v
            some (none, st.jvmHeap,
              emitNode st.heap (.switch (extractBool checkedVal) (extractBool enVal) cbOpt (extractMods modVal)))
          | "androidx/compose/material3/TooltipKt", "rememberTooltipState", _ =>
            some (some (.ext .tooltipState), st.jvmHeap, st.heap)
          | "androidx/compose/material3/TooltipKt", "PlainTooltip-gv3ox5I",
              [_, modVal, _, _, _, _, _, _, _, contentVal, _, _, _] =>
            let hp0 := pushFrame st.heap "PlainTooltip" (extractMods modVal)
            match evalComposeLambda contentVal [.ext .composer, .i32 0] st.jvmHeap hp0 with
            | some (jh1, hp1) =>
              match hp1.frameStack with
              | f :: frest =>
                some (none, jh1, emitNode { hp1 with frameStack := frest } (.plainTooltip f.mods f.children))
              | [] => none
            | none => none
          | "androidx/compose/material3/TooltipKt", "TooltipBox",
              [_, tipVal, _, modVal, _, _, _, _, contentVal, _, _, _] =>
            let hpTip0 := pushFrame st.heap "Tooltip" []
            match evalComposeLambda tipVal [.ext .tooltipScope, .ext .composer, .i32 0] st.jvmHeap hpTip0 with
            | some (jh1, hpTip1) =>
              match hpTip1.frameStack with
              | fTip :: frest1 =>
                let hpBody0 := pushFrame { hpTip1 with frameStack := frest1 } "TooltipBox" (extractMods modVal)
                match evalComposeLambda contentVal [.ext .composer, .i32 0] jh1 hpBody0 with
                | some (jh2, hpBody1) =>
                  match hpBody1.frameStack with
                  | fBody :: frest2 =>
                    let node := UiNode.tooltipBox fTip.children fBody.mods fBody.children
                    some (none, jh2, emitNode { hpBody1 with frameStack := frest2 } node)
                  | [] => none
                | none => none
              | [] => none
            | none => none
          | "androidx/compose/material3/NavigationBarKt", "NavigationBar-HsRjFd4",
              [modVal, .i64 containerColor, _, _, _, contentVal, _, _, _] =>
            let hp0 := pushFrame st.heap "NavigationBar" (extractMods modVal)
            match evalComposeLambda contentVal [.ext .rowScope, .ext .composer, .i32 0] st.jvmHeap hp0 with
            | some (jh1, hp1) =>
              match hp1.frameStack with
              | f :: frest =>
                let node := UiNode.navigationBar containerColor f.mods f.children
                some (none, jh1, emitNode { hp1 with frameStack := frest } node)
              | [] => none
            | none => none
          | "androidx/compose/material3/NavigationBarKt", "NavigationBarItem",
              [_, selVal, onClickVal, iconVal, modVal, _, labelVal, _, _, _, _, _, _] =>
            let hpIc0 := pushFrame st.heap "NavIcon" []
            match evalComposeLambda iconVal [.ext .composer, .i32 0] st.jvmHeap hpIc0 with
            | some (jh1, hpIc1) =>
              match hpIc1.frameStack with
              | fIc :: frest1 =>
                let hpLb0 := pushFrame { hpIc1 with frameStack := frest1 } "NavLabel" (extractMods modVal)
                match evalComposeLambda labelVal [.ext .composer, .i32 0] jh1 hpLb0 with
                | some (jh2, hpLb1) =>
                  match hpLb1.frameStack with
                  | fLb :: frest2 =>
                    let clickNm := (extractStr? onClickVal).getD "<onClick>"
                    let node := UiNode.navigationBarItem (extractBool selVal) clickNm fIc.children fLb.children fLb.mods
                    some (none, jh2, emitNode { hpLb1 with frameStack := frest2 } node)
                  | [] => none
                | none => none
              | [] => none
            | none => none
          | "androidx/compose/material/icons/filled/BookmarkKt", "getBookmark", _ =>
            some (some (.ext (.iconVector "Icons.Filled.Bookmark")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/outlined/BookmarkBorderKt", "getBookmarkBorder", _ =>
            some (some (.ext (.iconVector "Icons.Outlined.BookmarkBorder")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/filled/OpenInFullKt", "getOpenInFull", _ =>
            some (some (.ext (.iconVector "Icons.Filled.OpenInFull")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/filled/SpeedKt", "getSpeed", _ =>
            some (some (.ext (.iconVector "Icons.Filled.Speed")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/outlined/SpeedKt", "getSpeed", _ =>
            some (some (.ext (.iconVector "Icons.Outlined.Speed")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/filled/EditKt", "getEdit", _ =>
            some (some (.ext (.iconVector "Icons.Filled.Edit")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/outlined/EditKt", "getEdit", _ =>
            some (some (.ext (.iconVector "Icons.Outlined.Edit")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/filled/SettingsKt", "getSettings", _ =>
            some (some (.ext (.iconVector "Icons.Filled.Settings")), st.jvmHeap, st.heap)
          | "androidx/compose/material/icons/outlined/SettingsKt", "getSettings", _ =>
            some (some (.ext (.iconVector "Icons.Outlined.Settings")), st.jvmHeap, st.heap)
          | "kotlinx/collections/immutable/ExtensionsKt", "toImmutableList", [xs] =>
            some (some xs, st.jvmHeap, st.heap)
          | "java/lang/Long", "hashCode", [.i64 v] =>
            some (some (.i32 (v ^^^ (v >>> 32)).toUInt32), st.jvmHeap, st.heap)
          | _, _, _ => userInvokeStatic st cls method desc args
        match res? with
        | some (ret?, jh', hp') =>
          .inl (some { st with
            pc := st.pc + 1
            stack := match ret? with | some v => v :: rest | none => rest
            jvmHeap := jh'
            heap := hp' })
        | none => .inr none }

/-- Run a `@Composable` JVM program once via `Jvm.runJvmResFast` (O(1) sequential stepping) and
    project its `(ret, rootNodes, skipped, hasUpdateScope)` summary. -/
def runComposeUi {UserExt UserHeap : Type}
    (hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap))
    (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)) :
    Option (Jvm.JvmVal (ComposeExt UserExt) × List UiNode × Bool × Bool) :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog st with
  | some (ret, endSt) => some (ret, endSt.heap.rootNodes, endSt.heap.skipped, endSt.heap.updateScopeLambda.isSome)
  | none => none

/-- Bridge from a single-evaluation `runComposeUi` equality to the full `∃ endSt, Jvm.runJvmRes ...` form. -/
theorem runComposeUi_some_iff {UserExt UserHeap : Type}
    {hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {ret : Jvm.JvmVal (ComposeExt UserExt)} {nodes : List UiNode} {sk hasUpd : Bool}
    (hpc : st.pc = 0)
    (h : runComposeUi hooks fuel prog st = some (ret, nodes, sk, hasUpd)) :
    ∃ endSt,
      Jvm.runJvmRes hooks fuel prog st = some (ret, endSt) ∧
      endSt.heap.rootNodes = nodes ∧
      endSt.heap.skipped = sk ∧
      endSt.heap.updateScopeLambda.isSome = hasUpd := by
  unfold runComposeUi at h
  cases hr : Jvm.runJvmResFast hooks fuel prog 0 prog st with
  | none => simp [hr] at h
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h1, h2, h3⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast hooks fuel prog 0 prog st (r, endSt) hpc rfl hr, h1, h2, h3⟩

/-- One-line bridge proving `∃ endSt, runJvmRes ... = some (ret, endSt) ∧ endSt.heap.rootNodes = nodes`. -/
theorem runComposeUi_ui {UserExt UserHeap : Type}
    {hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {ret : Jvm.JvmVal (ComposeExt UserExt)} {nodes : List UiNode} {sk hasUpd : Bool}
    (hpc : st.pc = 0)
    (h : runComposeUi hooks fuel prog st = some (ret, nodes, sk, hasUpd)) :
    ∃ endSt, Jvm.runJvmRes hooks fuel prog st = some (ret, endSt) ∧ endSt.heap.rootNodes = nodes := by
  have ⟨endSt, hr, hn, _, _⟩ := runComposeUi_some_iff hpc h
  exact ⟨endSt, hr, hn⟩

/-- One-line bridge proving `rootNodes = nodes ∧ updateScopeLambda.isSome = true`. -/
theorem runComposeUi_ui_and_updateScope {UserExt UserHeap : Type}
    {hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {ret : Jvm.JvmVal (ComposeExt UserExt)} {nodes : List UiNode} {sk : Bool}
    (hpc : st.pc = 0)
    (h : runComposeUi hooks fuel prog st = some (ret, nodes, sk, true)) :
    ∃ endSt,
      Jvm.runJvmRes hooks fuel prog st = some (ret, endSt) ∧
      endSt.heap.rootNodes = nodes ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  have ⟨endSt, hr, hn, _, hu⟩ := runComposeUi_some_iff hpc h
  exact ⟨endSt, hr, hn, hu⟩

/-- One-line bridge proving skipping soundness (`skipped = true ∧ rootNodes = []`). -/
theorem runComposeUi_skipping {UserExt UserHeap : Type}
    {hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {ret : Jvm.JvmVal (ComposeExt UserExt)} {hasUpd : Bool}
    (hpc : st.pc = 0)
    (h : runComposeUi hooks fuel prog st = some (ret, [], true, hasUpd)) :
    ∃ endSt,
      Jvm.runJvmRes hooks fuel prog st = some (ret, endSt) ∧
      endSt.heap.skipped = true ∧
      endSt.heap.rootNodes = [] := by
  have ⟨endSt, hr, hn, hs, _⟩ := runComposeUi_some_iff hpc h
  exact ⟨endSt, hr, hs, hn⟩

end ComposeJvm
