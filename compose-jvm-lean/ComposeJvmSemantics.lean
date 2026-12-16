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
import ComposerRuntime

namespace ComposeJvm

/-- Declarative representation of a Jetpack Compose `Modifier` element. -/
inductive ModAttr where
  | fillMaxWidth (fraction : Option UInt32)
  | fillMaxSize (fraction : Option UInt32)
  | widthDp (dpBits : UInt32)
  | sizeDp (dpBits : UInt32)
  | paddingHorizontalDp (dpBits : UInt32) (verticalDpBits : UInt32 := 0)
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

/-- Active container frame pushed on `Composer.createNode` / `useNode` and popped on `Composer.endNode`. -/
structure UiFrame where
  kind : String := "Layout"
  mods : List ModAttr := []
  children : List UiNode := []
  reused : Bool := false
  deriving BEq, Repr, Inhabited

/-- Extension values shared by all `@Composable` JVM bytecode verifications. -/
inductive ComposeExt (UserExt : Type) where
  | composer
  | scopeUpdateScope (groupPath : Compose.GroupPath)
  | stateRef (stateId : Nat)
  | modifier (mods : List ModAttr)
  | alignment (name : String)
  | arrangement (name : String)
  | arrangementSpacedBy (dpBits : UInt32)
  | measurePolicy (kind : String)
  | iconVector (name : String)
  | toggleableState (name : String)
  | role (name : String)
  | lambda (target : String) (captureId : Nat) (arity : Nat := 0)
  | composableLambda (key : UInt32) (target : String) (captureId : Nat) (arity : Nat := 2)
  | composeUiNodeCompanion
  | composeUiNodeSetter (name : String)
  | composeUiNodeConstructor
  | composerCompanion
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
  | boxedColor (color : UInt64)
  | windowInsets (name : String)
  | coroutineScope
  | emptyCoroutineContext
  | drawScope
  | interactionSource (id : Nat := 0)
  | animationSpec (dampingBits : UInt32 := 1065353216) (stiffnessBits : UInt32 := 1153138688)
      (visThresholdNull : Bool := true)
  | unitObj
  | user (u : UserExt)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic `Composer` heap backed by the shared slot-table & snapshot-state `Compose.ComposerModel`,
    tracking emitted UI trees, restart groups, remembered slots, `MutableState` cells, semantics,
    recompositions, and captured lambdas. -/
structure ComposeHeap (UserExt UserHeap : Type) where
  composer : Compose.ComposerModel (Jvm.JvmVal (ComposeExt UserExt)) := {}
  frameStack : List UiFrame := []
  rootNodes : List UiNode := []
  lambdas : List (Nat × String × List (Jvm.JvmVal (ComposeExt UserExt))) := []
  nextLambdaId : Nat := 0
  nextInteractionSourceId : Nat := 1
  skipped : Bool := false
  updateScopeLambda : Option String := none
  recomposeCalls : Nat := 0
  recomposeArgs : List (List (Jvm.JvmVal (ComposeExt UserExt))) := []
  contentDesc : Option String := none
  toggleState : Option String := none
  user : UserHeap

instance [Inhabited UserHeap] : Inhabited (ComposeHeap UserExt UserHeap) where
  default := { user := default }

/-- Prepare `ComposeHeap` for a recomposition pass while preserving slot-table groups,
    snapshot `MutableState` cells, captured lambdas, and module `user` state. -/
def beginRecomposeHeap {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap) :
    ComposeHeap UserExt UserHeap :=
  { hp with
    composer := Compose.beginRecompose hp.composer
    frameStack := []
    rootNodes := []
    skipped := false }

/-- Record a recomposition self-call on `ComposeHeap`, optionally capturing the forwarded argument list. -/
def recordRecompose {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap)
    (args : List (Jvm.JvmVal (ComposeExt UserExt)) := []) :
    ComposeHeap UserExt UserHeap :=
  { hp with
    recomposeCalls := hp.recomposeCalls + 1
    recomposeArgs := hp.recomposeArgs ++ [args] }

/-- Append a `UiNode` to the top frame on `frameStack`, or to `rootNodes` if the stack is empty. -/
def emitNode {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap) (node : UiNode) :
    ComposeHeap UserExt UserHeap :=
  match hp.frameStack with
  | f :: rest => { hp with frameStack := { f with children := f.children ++ [node] } :: rest }
  | [] => { hp with rootNodes := hp.rootNodes ++ [node] }

/-- Push a fresh `UiFrame` onto `frameStack`. -/
def pushFrame {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap)
    (kind : String := "Layout") (mods : List ModAttr := []) (reused : Bool := false) :
    ComposeHeap UserExt UserHeap :=
  { hp with frameStack := { kind := kind, mods := mods, children := [], reused := reused } :: hp.frameStack }

/-- Pop the top `UiFrame` and emit it as `UiNode.layout` into the parent frame (or `rootNodes`).
    Fails closed (`none`) if `frameStack` is empty. -/
def popFrameEmitLayout {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap) :
    Option (ComposeHeap UserExt UserHeap) :=
  match hp.frameStack with
  | f :: rest =>
    let node := UiNode.layout f.kind f.mods f.children
    some (emitNode { hp with frameStack := rest } node)
  | [] => none

/-- Update the top `UiFrame` via `f`. Fails closed (`none`) if `frameStack` is empty. -/
def mapTopFrame {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap)
    (fn : UiFrame → UiFrame) : Option (ComposeHeap UserExt UserHeap) :=
  match hp.frameStack with
  | f :: rest => some { hp with frameStack := fn f :: rest }
  | [] => none

/-- Allocate a captured lambda entry in `ComposeHeap.lambdas` with a fresh ID. -/
def allocLambda {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap)
    (target : String) (captures : List (Jvm.JvmVal (ComposeExt UserExt))) :
    Nat × ComposeHeap UserExt UserHeap :=
  let id := hp.nextLambdaId
  (id, { hp with lambdas := (id, target, captures) :: hp.lambdas, nextLambdaId := id + 1 })

/-- Look up a captured lambda's target name and captured arguments by ID. -/
def getLambda? {UserExt UserHeap : Type} (hp : ComposeHeap UserExt UserHeap) (id : Nat) :
    Option (String × List (Jvm.JvmVal (ComposeExt UserExt))) :=
  (hp.lambdas.find? (fun p => p.1 == id)).map Prod.snd

def beqJvmValList {UserExt : Type} [DecidableEq UserExt] :
    List (Jvm.JvmVal (ComposeExt UserExt)) → List (Jvm.JvmVal (ComposeExt UserExt)) → Bool
  | [], [] => true
  | a :: as, b :: bs => Jvm.JvmVal.beqVal (fun x y => x == y) a b && beqJvmValList as bs
  | _, _ => false

/-- Whether `hp.lambdas` contains a captured closure for `target` with exact captured arguments `caps`. -/
def hasCapturedLambda {UserExt UserHeap : Type} [DecidableEq UserExt]
    (hp : ComposeHeap UserExt UserHeap) (target : String) (caps : List (Jvm.JvmVal (ComposeExt UserExt))) : Bool :=
  hp.lambdas.any fun (_, t, cs) => t == target && beqJvmValList cs caps

/-- Fail-closed modifier extraction: accepts only `.ext (.modifier ms)` (rejecting `.null`). -/
def extractMods? {UserExt : Type} : Jvm.JvmVal (ComposeExt UserExt) → Option (List ModAttr)
  | .ext (.modifier ms) => some ms
  | _ => none

/-- Modifier extraction for `@Composable` parameters with a `$default` mask bit (`Modifier` default = `[]`). -/
def extractDefaultedMods? {UserExt : Type} (dfltMask bit : UInt32)
    (v : Jvm.JvmVal (ComposeExt UserExt)) : Option (List ModAttr) :=
  if (dfltMask &&& bit) != 0 then some [] else extractMods? v

/-- Extract modifier attributes from a `JvmVal` (for module hooks that already matched a modifier). -/
def extractMods {UserExt : Type} : Jvm.JvmVal (ComposeExt UserExt) → List ModAttr
  | .ext (.modifier ms) => ms
  | _ => []

/-- Extract a string label from a `JvmVal` (for `Text` / `contentDescription` / `onClick`). -/
def extractStr? {UserExt : Type} : Jvm.JvmVal (ComposeExt UserExt) → Option String
  | .str s => some s
  | .allocRef cls => some cls
  | .ext (.lambda t _ _) => some t
  | .ext (.composableLambda _ t _ _) => some t
  | _ => none

/-- Extract a string label from a `JvmVal`, resolving `.heapRef` instances to their class name. -/
def extractStrOnHeap? {UserExt : Type} (jh : Jvm.JvmHeap (ComposeExt UserExt)) :
    Jvm.JvmVal (ComposeExt UserExt) → Option String
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) => some cls
    | _ => none
  | v => extractStr? v

/-- Fail-closed boolean extraction from `.i32` or `.bool`. -/
def extractBool? {UserExt : Type} : Jvm.JvmVal (ComposeExt UserExt) → Option Bool
  | .i32 v => some (v != 0)
  | .bool b => some b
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

/-- Convert JVM call arguments into `(slotIdx, val)` pairs, advancing by 2 for wide (`i64`/`f64`) values. -/
def argsToLocalSlots {Ext : Type} (args : List (Jvm.JvmVal Ext)) : List (Nat × Jvm.JvmVal Ext) :=
  let rec go (idx : Nat) : List (Jvm.JvmVal Ext) → List (Nat × Jvm.JvmVal Ext)
    | [] => []
    | v :: rest =>
      let width := match v with | .i64 _ | .f64 _ => 2 | _ => 1
      (idx, v) :: go (idx + width) rest
  go 0 args

/-- Execute an already-lifted non-void static JVM method directly using `hooks`. -/
def evalLiftedStatic {UserExt UserHeap : Type}
    (hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap))
    (fuel : Nat) (prog : List Jvm.JvmInstr)
    (args : List (Jvm.JvmVal (ComposeExt UserExt)))
    (jh : Jvm.JvmHeap (ComposeExt UserExt)) (hp : ComposeHeap UserExt UserHeap) :
    Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
      ComposeHeap UserExt UserHeap) :=
  let st0 := Jvm.initJvmState (argsToLocalSlots args) (.i32 0) hp jh
  match Jvm.runJvmResFast hooks fuel prog 0 prog st0 with
  | some (ret, endSt) => some (some ret, endSt.jvmHeap, endSt.heap)
  | none => none

/-- Execute an already-lifted void (`V`) static JVM method directly using `hooks`. -/
def evalLiftedVoidStatic {UserExt UserHeap : Type}
    (hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap))
    (fuel : Nat) (prog : List Jvm.JvmInstr)
    (args : List (Jvm.JvmVal (ComposeExt UserExt)))
    (jh : Jvm.JvmHeap (ComposeExt UserExt)) (hp : ComposeHeap UserExt UserHeap) :
    Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
      ComposeHeap UserExt UserHeap) :=
  let st0 := Jvm.initJvmState (argsToLocalSlots args) (.i32 0) hp jh
  match Jvm.runJvmResFast hooks fuel prog 0 prog st0 with
  | some (_, endSt) => some (none, endSt.jvmHeap, endSt.heap)
  | none => none

private def stripPrefixChars : List Char → List Char → Option (List Char)
  | [], ys => some ys
  | x :: xs, y :: ys => if x == y then stripPrefixChars xs ys else none
  | _ :: _, [] => none

/-- Generic Material icon resolver for `androidx/compose/material/icons/<style>/*Kt.get<Name>`.
    Uses pure `List Char` prefix matching so it reduces cleanly in Lean's kernel (`rfl`). -/
def materialIconName? (cls method : String) : Option String :=
  match stripPrefixChars "androidx/compose/material/icons/".toList cls.toList,
        stripPrefixChars "get".toList method.toList with
  | some rest, some iconChars =>
    let icon := String.ofList iconChars
    match stripPrefixChars "filled/".toList rest with
    | some _ => some ("Icons.Filled." ++ icon)
    | none =>
      match stripPrefixChars "outlined/".toList rest with
      | some _ => some ("Icons.Outlined." ++ icon)
      | none =>
        match stripPrefixChars "rounded/".toList rest with
        | some _ => some ("Icons.Rounded." ++ icon)
        | none =>
          match stripPrefixChars "sharp/".toList rest with
          | some _ => some ("Icons.Sharp." ++ icon)
          | none =>
            match stripPrefixChars "twotone/".toList rest with
            | some _ => some ("Icons.TwoTone." ++ icon)
            | none =>
              match stripPrefixChars "automirrored/filled/".toList rest with
              | some _ => some ("Icons.AutoMirrored.Filled." ++ icon)
              | none =>
                match stripPrefixChars "automirrored/outlined/".toList rest with
                | some _ => some ("Icons.AutoMirrored.Outlined." ++ icon)
                | none => none
  | _, _ => none

/-- Expected JVM `kotlin/jvm/functions/FunctionN` arity from an interface name, if standard. -/
private def functionInterfaceArity? : String → Option Nat
  | "kotlin/jvm/functions/Function0" => some 0
  | "kotlin/jvm/functions/Function1" => some 1
  | "kotlin/jvm/functions/Function2" => some 2
  | "kotlin/jvm/functions/Function3" => some 3
  | "kotlin/jvm/functions/Function4" => some 4
  | "kotlin/jvm/functions/Function5" => some 5
  | "kotlin/jvm/functions/Function6" => some 6
  | _ => none

/-- Extract the SAM `kotlin/jvm/functions/FunctionN` arity from an `invokedynamic` descriptor in O(N) kernel time
    directly over UTF-8 bytes (`String.toByteArray.data.toList`) without UTF-8 decoding overhead. -/
private def extractLambdaArity? (desc : String) : Option Nat :=
  let rec afterRparen : List UInt8 → List UInt8
    | [] => []
    | b :: rest => if b == 41 then rest else afterRparen rest
  -- ASCII bytes for "Lkotlin/jvm/functions/Function<d>;"
  match afterRparen desc.toByteArray.data.toList with
  | [76, 107, 111, 116, 108, 105, 110, 47, 106, 118, 109, 47,
     102, 117, 110, 99, 116, 105, 111, 110, 115, 47,
     70, 117, 110, 99, 116, 105, 111, 110, d, 59] =>
    if d == 48 then some 0
    else if d == 49 then some 1
    else if d == 50 then some 2
    else if d == 51 then some 3
    else if d == 52 then some 4
    else if d == 53 then some 5
    else if d == 54 then some 6
    else none
  | _ => none

/-- Check whether an `Arrangement` tag supports horizontal / vertical / both orientation interfaces. -/
private def arrangementCastCompatible (name cls : String) : Bool :=
  match cls with
  | "androidx/compose/foundation/layout/Arrangement$Horizontal" =>
    name == "Start" || name == "End" || name == "Center" || name == "spacedBy" ||
    name == "SpaceBetween" || name == "SpaceAround" || name == "SpaceEvenly"
  | "androidx/compose/foundation/layout/Arrangement$Vertical" =>
    name == "Top" || name == "Bottom" || name == "Center" || name == "spacedBy" ||
    name == "SpaceBetween" || name == "SpaceAround" || name == "SpaceEvenly"
  | "androidx/compose/foundation/layout/Arrangement$HorizontalOrVertical" =>
    name == "Center" || name == "spacedBy" ||
    name == "SpaceBetween" || name == "SpaceAround" || name == "SpaceEvenly"
  | _ => false

/-- Typed `checkcast` for standard `ComposeExt` values; user extensions delegate to `userCheckCast`. -/
def checkCastComposeExt {UserExt : Type}
    (userCheckCast : String → UserExt → Option (Jvm.JvmVal (ComposeExt UserExt)))
    (cls : String) (e : ComposeExt UserExt) : Option (Jvm.JvmVal (ComposeExt UserExt)) :=
  if cls == "java/lang/Object" then some (.ext e)
  else
    match e, cls with
    | .composer, "androidx/compose/runtime/Composer" => some (.ext e)
    | .composerCompanion, "androidx/compose/runtime/Composer$Companion" => some (.ext e)
    | .applier, "androidx/compose/runtime/Applier" => some (.ext e)
    | .scopeUpdateScope _, "androidx/compose/runtime/ScopeUpdateScope" => some (.ext e)
    | .modifier _, "androidx/compose/ui/Modifier" => some (.ext e)
    | .arrangement name, cls =>
      if arrangementCastCompatible name cls then some (.ext e) else none
    | .arrangementSpacedBy _, cls =>
      if arrangementCastCompatible "spacedBy" cls then some (.ext e) else none
    | .boxScope, "androidx/compose/foundation/layout/BoxScope" => some (.ext e)
    | .rowScope, "androidx/compose/foundation/layout/RowScope" => some (.ext e)
    | .columnScope, "androidx/compose/foundation/layout/ColumnScope" => some (.ext e)
    | .windowInsets "Companion", "androidx/compose/foundation/layout/WindowInsets$Companion" => some (.ext e)
    | .windowInsets tag, "androidx/compose/foundation/layout/WindowInsets" =>
      if tag != "Companion" then some (.ext e) else none
    | .animationSpec _ _ _, "androidx/compose/animation/core/AnimationSpec"
    | .animationSpec _ _ _, "androidx/compose/animation/core/FiniteAnimationSpec" => some (.ext e)
    | .interactionSource _, "androidx/compose/foundation/interaction/MutableInteractionSource" => some (.ext e)
    | .stateRef _, "androidx/compose/runtime/State"
    | .stateRef _, "androidx/compose/runtime/MutableState"
    | .stateVal _, "androidx/compose/runtime/State" => some (.ext e)
    | .boxedColor _, "androidx/compose/ui/graphics/Color" => some (.ext e)
    | .emptyCoroutineContext, "kotlin/coroutines/CoroutineContext" => some (.ext e)
    | .coroutineScope, "kotlinx/coroutines/CoroutineScope" => some (.ext e)
    | .toggleableState _, "androidx/compose/ui/state/ToggleableState"
    | .toggleableState _, "java/lang/Enum" => some (.ext e)
    | .lambda _ _ arity, cls =>
      if functionInterfaceArity? cls == some arity then some (.ext e) else none
    | .composableLambda _ _ _ arity, cls =>
      if cls == "androidx/compose/runtime/internal/ComposableLambda" ||
         (arity ≥ 2 && functionInterfaceArity? cls == some arity) then some (.ext e)
      else none
    | .user u, cls => userCheckCast cls u
    | _, _ => none

private def beqFloatCompose (a b : Float32) : Bool :=
  a == b

private def beqDoubleCompose (a b : Float) : Bool :=
  a == b

private def isNotNaNBits32 (bits : UInt32) : Bool :=
  (bits &&& 0x7FFFFFFF) ≤ 0x7F800000

private def beqFloatBoxedCompose (a b : Float32) : Bool :=
  decide (a = b)

private def beqDoubleBoxedCompose (a b : Float) : Bool :=
  decide (a = b)

/-- Whether `Object.equals` on a `ComposeExt` value is faithfully modeled by derived `DecidableEq`.
    Returns `false` for payloadless/opaque reference-equality Compose runtime objects
    (`.tooltipState`, `.colorScheme`, `.coroutineScope`, `.drawScope`,
    `.measurePolicy`, `.stateVal`, `.scopeUpdateScope`, etc.) and delegates `.user u` to `userEqualsModeled`. -/
def composeExtEqualsModeled {UserExt : Type}
    (userEqualsModeled : UserExt → Bool := fun _ => false) :
    ComposeExt UserExt → Bool
  | .modifier [] => true
  | .modifier (_ :: _) => false
  | .alignment _ => true
  | .arrangement _ => true
  | .arrangementSpacedBy dpBits => isNotNaNBits32 dpBits
  | .iconVector _ => true
  | .toggleableState _ => true
  | .role _ => true
  | .windowInsets tag => tag == "Companion"
  | .boxedColor _ => true
  | .animationSpec d s true =>
    isNotNaNBits32 d && isNotNaNBits32 s && d != 0x80000000 && s != 0x80000000
  | .animationSpec _ _ false => false
  | .composerEmpty => true
  | .rowScope => true
  | .boxScope => true
  | .columnScope => true
  | .emptyCoroutineContext => true
  | .unitObj => true
  | .stateRef _ => true
  | .interactionSource _ => true
  | .lambda _ _ _ => false
  | .composableLambda _ _ _ _ => false
  | .user u => userEqualsModeled u
  | _ => false

def beqComposeStructVal {UserExt : Type} [DecidableEq UserExt] :
    Jvm.JvmVal (ComposeExt UserExt) → Jvm.JvmVal (ComposeExt UserExt) → Bool
  | .f32 a, .f32 b => beqFloatBoxedCompose a b
  | .f64 a, .f64 b => beqDoubleBoxedCompose a b
  | .pair a1 a2, .pair b1 b2 => beqComposeStructVal a1 b1 && beqComposeStructVal a2 b2
  | a, b => Jvm.JvmVal.beqVal (fun x y => x == y) a b

/-- Fail-closed structural equality for `Composer.changed`, `MutableState.setValue`, and `startMovableGroup`:
    returns `none` whenever either operand has unmodeled `Object.equals` or when comparing two distinct
    allocations of the same lambda target/arity (where JVM `LambdaMetafactory` caching could affect identity). -/
def beqComposeStruct? {UserExt : Type} [DecidableEq UserExt]
    (userEqualsModeled : UserExt → Bool := fun _ => false)
    (jh : Jvm.JvmHeap (ComposeExt UserExt)) :
    Jvm.JvmVal (ComposeExt UserExt) → Jvm.JvmVal (ComposeExt UserExt) → Option Bool
  | .pair a1 a2, .pair b1 b2 =>
    match beqComposeStruct? userEqualsModeled jh a1 b1,
          beqComposeStruct? userEqualsModeled jh a2 b2 with
    | some r1, some r2 => some (r1 && r2)
    | _, _ => none
  | .ext (.lambda t1 id1 a1), .ext (.lambda t2 id2 a2) =>
    if id1 == id2 && t1 == t2 && a1 == a2 then some true
    else if t1 != t2 || a1 != a2 then some false
    else none
  | .ext (.composableLambda k1 t1 id1 a1), .ext (.composableLambda k2 t2 id2 a2) =>
    if id1 == id2 && k1 == k2 && t1 == t2 && a1 == a2 then some true
    else if k1 != k2 || t1 != t2 || a1 != a2 then some false
    else none
  | a, b =>
    if a.equalsModeled jh (composeExtEqualsModeled userEqualsModeled) &&
        b.equalsModeled jh (composeExtEqualsModeled userEqualsModeled) then
      some (beqComposeStructVal a b)
    else none

def beqComposeStruct {UserExt : Type} [DecidableEq UserExt]
    (jh : Jvm.JvmHeap (ComposeExt UserExt))
    (a b : Jvm.JvmVal (ComposeExt UserExt))
    (userEqualsModeled : UserExt → Bool := fun _ => false) : Bool :=
  (beqComposeStruct? userEqualsModeled jh a b).getD false

/-- Reference-identity comparison on `ComposeExt`: returns `some` only for true JVM singletons,
    same-ID closures/states, and distinct constructors; fails closed (`none`) on freshly
    allocated structural/abstract values (non-empty `Modifier` chains, `spacedBy`, `measurePolicy`,
    `animationSpec`, distinct allocations of the same lambda target, etc.). -/
def composeExtRefEq? {UserExt : Type} [DecidableEq UserExt]
    (userRefEq? : UserExt → UserExt → Option Bool := fun _ _ => none) :
    ComposeExt UserExt → ComposeExt UserExt → Option Bool
  | .composer, .composer => some true
  | .composerCompanion, .composerCompanion => some true
  | .composerEmpty, .composerEmpty => some true
  | .applier, .applier => some true
  | .compositionLocalMap, .compositionLocalMap => none
  | .composeUiNodeCompanion, .composeUiNodeCompanion => some true
  | .composeUiNodeConstructor, .composeUiNodeConstructor => some true
  | .colorCompanion, .colorCompanion => some true
  | .rowScope, .rowScope => some true
  | .boxScope, .boxScope => some true
  | .columnScope, .columnScope => some true
  | .emptyCoroutineContext, .emptyCoroutineContext => some true
  | .unitObj, .unitObj => some true
  | .alignment a, .alignment b => some (a == b)
  | .arrangement a, .arrangement b => some (a == b)
  | .arrangementSpacedBy _, .arrangementSpacedBy _ => none
  | .measurePolicy _, .measurePolicy _ => none
  | .iconVector a, .iconVector b => some (a == b)
  | .toggleableState a, .toggleableState b => some (a == b)
  | .role "Companion", .role "Companion" => some true
  | .role "Companion", .role _ | .role _, .role "Companion" => some false
  | .role _, .role _ => none
  | .composeUiNodeSetter a, .composeUiNodeSetter b => some (a == b)
  | .windowInsets "Companion", .windowInsets "Companion" => some true
  | .windowInsets "Companion", .windowInsets _ | .windowInsets _, .windowInsets "Companion" => some false
  | .windowInsets _, .windowInsets _ => none
  | .stateRef a, .stateRef b => some (a == b)
  | .lambda t1 id1 a1, .lambda t2 id2 a2 =>
    if id1 == id2 && t1 == t2 && a1 == a2 then some true
    else if t1 != t2 || a1 != a2 then some false
    else none
  | .composableLambda k1 t1 id1 a1, .composableLambda k2 t2 id2 a2 =>
    if id1 == id2 && k1 == k2 && t1 == t2 && a1 == a2 then some true
    else if k1 != k2 || t1 != t2 || a1 != a2 then some false
    else none
  | .modifier [], .modifier [] => some true
  | .modifier [], .modifier (_ :: _) | .modifier (_ :: _), .modifier [] => some false
  | .modifier (_ :: _), .modifier (_ :: _) => none
  | .scopeUpdateScope _, .scopeUpdateScope _ => none
  | .tooltipState, .tooltipState => none
  | .tooltipPosProvider, .tooltipPosProvider => none
  | .tooltipScope, .tooltipScope => none
  | .colorScheme, .colorScheme => none
  | .stateVal _, .stateVal _ => none
  | .boxedColor _, .boxedColor _ => none
  | .coroutineScope, .coroutineScope => none
  | .drawScope, .drawScope => none
  | .interactionSource a, .interactionSource b => some (a == b)
  | .animationSpec _ _ _, .animationSpec _ _ _ => none
  | .user u1, .user u2 => userRefEq? u1 u2
  | .user _, .composerEmpty | .composerEmpty, .user _ => some false
  | .user _, _ | _, .user _ => none
  | _, _ => some false

/-- Fail-closed reference-identity comparison for `Composer.changedInstance` (`!==` on JVM references):
    returns `none` whenever reference identity cannot be soundly decided (instead of falsely claiming
    `changed = true` on an identical non-singleton reference). -/
def beqComposeRef? {UserExt : Type} [DecidableEq UserExt]
    (userRefEq? : UserExt → UserExt → Option Bool := fun _ _ => none) :
    Jvm.JvmVal (ComposeExt UserExt) → Jvm.JvmVal (ComposeExt UserExt) → Option Bool
  | a, b =>
    Jvm.JvmVal.refEq? (composeExtRefEq? userRefEq?) a b (fun | .composerEmpty => true | _ => false)

/-- Reference-identity comparison helper returning `Bool`. -/
def beqComposeRef {UserExt : Type} [DecidableEq UserExt]
    (userRefEq? : UserExt → UserExt → Option Bool := fun _ _ => none)
    (a b : Jvm.JvmVal (ComposeExt UserExt)) : Bool :=
  (beqComposeRef? userRefEq? a b).getD false

/-- Build `Jvm.JvmHooks` with full Compose runtime + Material3/Foundation UI tree semantics,
    plus pluggable module-specific callbacks for user classes, lambdas, and custom composables. -/
def mkComposeHooks {UserExt UserHeap : Type} [DecidableEq UserExt]
    (isSubtypeOf : String → String → Bool := Jvm.defaultIsSubtypeOf)
    (userInstanceOf : UserExt → String → Bool := fun _ _ => false)
    (userCheckCast : String → UserExt → Option (Jvm.JvmVal (ComposeExt UserExt)) := fun _ _ => none)
    (descArity : String → String → String → Option Nat := fun _ _ _ => none)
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
      fun _ _ _ _ _ => none)
    (userRefEq? : UserExt → UserExt → Option Bool := fun _ _ => none)
    (userEqualsModeled : UserExt → Bool := fun _ => false) :
    Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap) :=
  let evalComposeLambda (lamVal : Jvm.JvmVal (ComposeExt UserExt))
      (extraArgs : List (Jvm.JvmVal (ComposeExt UserExt)))
      (jh : Jvm.JvmHeap (ComposeExt UserExt)) (hp : ComposeHeap UserExt UserHeap) :
      Option (Jvm.JvmHeap (ComposeExt UserExt) × ComposeHeap UserExt UserHeap) :=
    match lamVal with
    | .ext (.composableLambda _ target capId arity) | .ext (.lambda target capId arity) =>
      if arity != extraArgs.length then none
      else
        match getLambda? hp capId with
        | some (storedTarget, cs) =>
          if storedTarget == target then invokeComposableLambda target cs extraArgs jh hp else none
        | none => none
    | _ => none
  { isSubtypeOf := isSubtypeOf
    checkInstanceOf := fun cls v =>
      match v with
      | .ext (.user u) => userInstanceOf u cls
      | .ext e => (checkCastComposeExt (fun _ _ => none) cls e).isSome
      | _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
    checkCast := fun cls v =>
      match v with
      | .null => some .null
      | .ext e => checkCastComposeExt userCheckCast cls e
      | .allocRef a => if isSubtypeOf a cls then some (.allocRef a) else none
      | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
    beqExt := fun a b =>
      composeExtEqualsModeled userEqualsModeled a &&
      composeExtEqualsModeled userEqualsModeled b &&
      a == b
    beqRefExt := composeExtRefEq? userRefEq?
    extDisjointFromHeap := fun | .composerEmpty => true | _ => false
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
      | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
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
      match st with
      | ⟨pc, stk, locs, jh, hp⟩ =>
        match bsmKind with
        | "LambdaMetafactory" =>
          let pair? : Option (Nat × Nat) :=
            match descArity "<invokedynamic-packed>" bsmKind desc with
            | some packed => some (packed / 16, packed % 16)
            | none =>
              (extractLambdaArity? desc).map fun arity =>
                ((descArity "<invokedynamic>" bsmKind desc).getD (countDescArgs desc), arity)
          match pair? with
          | none => .inr none
          | some (nCaps, arity) =>
            match popArgs nCaps stk with
            | none => .inr none
            | some (caps, rest) =>
              match allocLambda hp bsmArg caps with
              | (id, hp') =>
                .inl (some ⟨pc + 1, .ext (.lambda bsmArg id arity) :: rest, locs, jh, hp'⟩)
        | _ => .inr none
    stepInvokeInterface := fun st cls method desc =>
      match st with
      | ⟨pc, stk, locs, jh, hp⟩ =>
      let nArgs := (descArity cls method desc).getD (countDescArgs desc) + 1
      match popArgs nArgs stk with
      | none => .inr none
      | some (args, rest) =>
        let res? : Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
            ComposeHeap UserExt UserHeap) :=
          match cls, method, args with
          | "androidx/compose/runtime/Composer", "startRestartGroup", [.ext .composer, .i32 key] =>
            let comp' := Compose.startRestartGroup hp.composer key.toInt32
            some (some (.ext .composer), jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "endRestartGroup", [.ext .composer] =>
            (Compose.endRestartGroup? hp.composer).map fun (p, comp') =>
              (some (.ext (.scopeUpdateScope p)), jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "startReplaceGroup", [.ext .composer, .i32 key] =>
            let comp' := Compose.startReplaceGroup
              (fun a b => beqComposeStruct jh a b userEqualsModeled) hp.composer key.toInt32
            some (none, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "endReplaceGroup", [.ext .composer] =>
            (Compose.endReplaceGroup hp.composer).map fun comp' =>
              (none, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "startMovableGroup", [.ext .composer, .i32 key, dataKey] =>
            if (beqComposeStruct? userEqualsModeled jh dataKey dataKey).isSome then
              (Compose.startMovableGroupWith?
                (beqComposeStruct? userEqualsModeled jh) hp.composer key.toInt32 dataKey).map fun comp' =>
                (none, jh, { hp with composer := comp' })
            else none
          | "androidx/compose/runtime/Composer", "endMovableGroup", [.ext .composer] =>
            (Compose.endMovableGroup hp.composer).map fun comp' =>
              (none, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "startDefaults", [.ext .composer] =>
            (Compose.startDefaults? hp.composer).map fun comp' =>
              (none, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "endDefaults", [.ext .composer] =>
            (Compose.endDefaults? hp.composer).map fun comp' =>
              (none, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "getDefaultsInvalid", [.ext .composer] =>
            let b := Compose.getDefaultsInvalid hp.composer
            some (some (.i32 (if b then 1 else 0)), jh, hp)
          | "androidx/compose/runtime/Composer", "startReusableNode", [.ext .composer] =>
            some (none, jh, hp)
          | "androidx/compose/runtime/Composer", "changed", [.ext .composer, v] =>
            let cmp : Jvm.JvmVal (ComposeExt UserExt) → Jvm.JvmVal (ComposeExt UserExt) → Option Bool :=
              if desc == "(F)Z" then fun a b =>
                match a, b with
                | .f32 x, .f32 y => some (beqFloatCompose x y)
                | _, _ => some false
              else if desc == "(D)Z" then fun a b =>
                match a, b with
                | .f64 x, .f64 y => some (beqDoubleCompose x y)
                | _, _ => some false
              else beqComposeStruct? userEqualsModeled jh
            (Compose.checkChangedSlotWith? cmp hp.composer v).map
              fun (changed, comp') =>
                (some (.i32 (if changed then 1 else 0)), jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "changedInstance", [.ext .composer, v] =>
            (Compose.checkChangedSlotWith? (beqComposeRef? userRefEq?) hp.composer v).map
              fun (changed, comp') =>
                (some (.i32 (if changed then 1 else 0)), jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "shouldExecute", [.ext .composer, .i32 paramChanged, .i32 flags] =>
            (Compose.shouldExecute? hp.composer (paramChanged != 0) flags.toInt32).map fun res =>
              (some (.i32 (if res then 1 else 0)), jh, hp)
          | "androidx/compose/runtime/Composer", "skipToGroupEnd", [.ext .composer] =>
            let skippedBody := !Compose.inDefaultsPhase hp.composer
            (Compose.skipToGroupEnd? hp.composer).map fun comp' =>
              (none, jh, { hp with composer := comp', skipped := hp.skipped || skippedBody })
          | "androidx/compose/runtime/Composer", "getInserting", [.ext .composer] =>
            some (some (.i32 (if hp.composer.inserting then 1 else 0)), jh, hp)
          | "androidx/compose/runtime/Composer", "createNode", [.ext .composer, _] =>
            if hp.composer.inserting then
              some (none, jh, pushFrame hp (reused := false))
            else none
          | "androidx/compose/runtime/Composer", "useNode", [.ext .composer] =>
            if !hp.composer.inserting then
              some (none, jh, pushFrame hp (reused := true))
            else none
          | "androidx/compose/runtime/Composer", "endNode", [.ext .composer] =>
            (popFrameEmitLayout hp).map fun hp' => (none, jh, hp')
          | "androidx/compose/runtime/Composer", "getApplier", [.ext .composer] =>
            some (some (.ext .applier), jh, hp)
          | "androidx/compose/runtime/Composer", "getCurrentCompositionLocalMap", [.ext .composer] =>
            some (some (.ext .compositionLocalMap), jh, hp)
          | "androidx/compose/runtime/Composer", "rememberedValue", [.ext .composer] =>
            (Compose.readRememberSlot? hp.composer).map fun (v?, comp') =>
              let outVal := v?.getD (.ext .composerEmpty)
              (some outVal, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/Composer", "updateRememberedValue", [.ext .composer, v] =>
            (Compose.writeRememberSlot? hp.composer v).map fun comp' =>
              (none, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/ScopeUpdateScope", "updateScope", [.ext (.scopeUpdateScope gp), lam] =>
            let comp' := Compose.setGroupRestartClosure hp.composer gp lam
            some (none, jh, { hp with composer := comp', updateScopeLambda := extractStr? lam })
          | "androidx/compose/runtime/State", "getValue", [.ext (.stateVal c)] =>
            some (some (.ext (.boxedColor c)), jh, hp)
          | "androidx/compose/runtime/State", "getValue", [.ext (.stateRef sid)]
          | "androidx/compose/runtime/MutableState", "getValue", [.ext (.stateRef sid)] =>
            (Compose.readMutableState hp.composer sid).map fun (v, comp') =>
              (some v, jh, { hp with composer := comp' })
          | "androidx/compose/runtime/MutableState", "setValue", [.ext (.stateRef sid), newVal] =>
            match Compose.readMutableState hp.composer sid with
            | some (oldVal, _) =>
              match beqComposeStruct? userEqualsModeled jh oldVal newVal with
              | some eq =>
                (Compose.writeMutableState (fun _ _ => eq) hp.composer sid newVal).map fun comp' =>
                  (none, jh, { hp with composer := comp' })
              | none => none
            | none => none
          | "androidx/compose/ui/graphics/drawscope/DrawScope", "toPx-0680j_4", [.ext .drawScope, dpVal] =>
            some (some dpVal, jh, hp)
          | "androidx/compose/foundation/layout/BoxScope", "align", [.ext .boxScope, modVal, .ext (.alignment al)] =>
            (extractMods? modVal).map fun ms => (some (.ext (.modifier (ms ++ [.align al]))), jh, hp)
          | "androidx/compose/ui/Modifier", "then", [m1, m2] =>
            match extractMods? m1, extractMods? m2 with
            | some ms1, some ms2 => some (some (.ext (.modifier (ms1 ++ ms2))), jh, hp)
            | _, _ => none
          | "kotlin/jvm/functions/Function2", "invoke", [fnVal@(.ext (.lambda _ _ 2)), a1, a2]
          | "kotlin/jvm/functions/Function2", "invoke", [fnVal@(.ext (.composableLambda _ _ _ 2)), a1, a2] =>
            match evalComposeLambda fnVal [a1, a2] jh hp with
            | some (jh', hp') => some (some (.ext .unitObj), jh', hp')
            | none => none
          | "kotlin/jvm/functions/Function3", "invoke", [fnVal@(.ext (.lambda _ _ 3)), a1, a2, a3]
          | "kotlin/jvm/functions/Function3", "invoke", [fnVal@(.ext (.composableLambda _ _ _ 3)), a1, a2, a3] =>
            match evalComposeLambda fnVal [a1, a2, a3] jh hp with
            | some (jh', hp') => some (some (.ext .unitObj), jh', hp')
            | none => none
          | _, _, _ => userInvokeInterface ⟨pc, stk, locs, jh, hp⟩ cls method desc args
        match res? with
        | some (ret?, jh', hp') =>
          .inl (some ⟨pc + 1, match ret? with | some v => v :: rest | none => rest, locs, jh', hp'⟩)
        | none => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match st with
      | ⟨pc, stk, locs, jh, hp⟩ =>
      let nArgs := (descArity cls method desc).getD (countDescArgs desc) + 1
      match popArgs nArgs stk with
      | none => .inr none
      | some (args, rest) =>
        let res? : Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
            ComposeHeap UserExt UserHeap) :=
          match cls, method, args with
          | "androidx/compose/ui/Alignment$Companion", "getTopStart", [.ext (.alignment "Companion")] =>
            some (some (.ext (.alignment "TopStart")), jh, hp)
          | "androidx/compose/ui/Alignment$Companion", "getCenter", [.ext (.alignment "Companion")] =>
            some (some (.ext (.alignment "Center")), jh, hp)
          | "androidx/compose/ui/Alignment$Companion", "getCenterEnd", [.ext (.alignment "Companion")] =>
            some (some (.ext (.alignment "CenterEnd")), jh, hp)
          | "androidx/compose/ui/Alignment$Companion", "getCenterVertically", [.ext (.alignment "Companion")] =>
            some (some (.ext (.alignment "CenterVertically")), jh, hp)
          | "androidx/compose/foundation/layout/Arrangement", "getStart", [.ext (.arrangement "INSTANCE")] =>
            some (some (.ext (.arrangement "Start")), jh, hp)
          | "androidx/compose/foundation/layout/Arrangement", "spacedBy-0680j_4",
              [.ext (.arrangement "INSTANCE"), .f32 dp] =>
            some (some (.ext (.arrangementSpacedBy dp.toBits)), jh, hp)
          | "androidx/compose/runtime/Composer$Companion", "getEmpty", [.ext .composerCompanion] =>
            some (some (.ext .composerEmpty), jh, hp)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getConstructor", [.ext .composeUiNodeCompanion] =>
            some (some (.ext .composeUiNodeConstructor), jh, hp)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetMeasurePolicy", [.ext .composeUiNodeCompanion] =>
            some (some (.ext (.composeUiNodeSetter "measurePolicy")), jh, hp)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetModifier", [.ext .composeUiNodeCompanion] =>
            some (some (.ext (.composeUiNodeSetter "modifier")), jh, hp)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetResolvedCompositionLocals",
              [.ext .composeUiNodeCompanion] =>
            some (some (.ext (.composeUiNodeSetter "locals")), jh, hp)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetCompositeKeyHash",
              [.ext .composeUiNodeCompanion] =>
            some (some (.ext (.composeUiNodeSetter "keyHash")), jh, hp)
          | "androidx/compose/ui/node/ComposeUiNode$Companion", "getApplyOnDeactivatedNodeAssertion",
              [.ext .composeUiNodeCompanion] =>
            some (some (.ext (.composeUiNodeSetter "deactivated")), jh, hp)
          | "androidx/compose/ui/semantics/Role$Companion", "getCheckbox-o7Vup1c", [.ext (.role "Companion")] =>
            some (some (.i32 1), jh, hp)
          | "androidx/compose/ui/semantics/Role$Companion", "getSwitch-o7Vup1c", [.ext (.role "Companion")] =>
            some (some (.i32 2), jh, hp)
          | "androidx/compose/ui/graphics/Color$Companion", "getUnspecified-0d7_KjU", [.ext .colorCompanion] =>
            some (some (.i64 16), jh, hp)
          | "androidx/compose/ui/graphics/Color", "unbox-impl", [.ext (.boxedColor c)]
          | "androidx/compose/ui/graphics/Color", "unbox-impl", [.i64 c] =>
            some (some (.i64 c), jh, hp)
          | "androidx/compose/material3/MaterialTheme", "getColorScheme", [.ext .colorScheme, .ext .composer, _] =>
            some (some (.ext .colorScheme), jh, hp)
          | "androidx/compose/material3/ColorScheme", "getOutline-0d7_KjU", [.ext .colorScheme] =>
            some (some (.i64 0), jh, hp)
          | "androidx/compose/material3/ColorScheme", "getSecondary-0d7_KjU", [.ext .colorScheme] =>
            some (some (.i64 0xFF625B7100000000), jh, hp)
          | "androidx/compose/material3/ColorScheme", "getSurfaceContainerHigh-0d7_KjU", [.ext .colorScheme] =>
            some (some (.i64 0xFF20202000000000), jh, hp)
          | "androidx/compose/material3/ColorScheme", "getSurfaceContainerLow-0d7_KjU", [.ext .colorScheme] =>
            some (some (.i64 0xFF10101000000000), jh, hp)
          | "androidx/compose/material3/TooltipAnchorPosition$Companion", "getAbove-lOKsHw4",
              [.ext (.alignment "TooltipAnchor")] =>
            some (some (.i32 0), jh, hp)
          | "androidx/compose/material3/TooltipDefaults", "rememberTooltipPositionProvider-Hu5FAss",
              .ext .tooltipPosProvider :: _ =>
            some (some (.ext .tooltipPosProvider), jh, hp)
          | "androidx/compose/material/icons/Icons", "getDefault", [.ext (.iconVector "Icons")] =>
            some (some (.ext (.iconVector "Icons.Filled")), jh, hp)
          | _, _, _ => userInvokeVirtual ⟨pc, stk, locs, jh, hp⟩ cls method desc args
        match res? with
        | some (ret?, jh', hp') =>
          .inl (some ⟨pc + 1, match ret? with | some v => v :: rest | none => rest, locs, jh', hp'⟩)
        | none => .inr none
    stepInvokeSpecial := fun st cls method desc =>
      match st with
      | ⟨pc, stk, locs, jh, hp⟩ =>
      let nArgs := (descArity cls method desc).getD (countDescArgs desc) + 1
      match popArgs nArgs stk with
      | none => .inr none
      | some (args, rest) =>
        match userInvokeSpecial ⟨pc, stk, locs, jh, hp⟩ cls method desc args with
        | some (ret?, jh', hp') =>
          let stk'? : Option (List (Jvm.JvmVal (ComposeExt UserExt))) :=
            match ret?, rest with
            | some v, .allocRef allocCls :: rest' =>
              if method == "<init>" then
                if allocCls == cls then some (v :: rest') else none
              else some (v :: .allocRef allocCls :: rest')
            | some v, _ =>
              if method == "<init>" then none else some (v :: rest)
            | none, _ => some rest
          match stk'? with
          | some stk' => .inl (some ⟨pc + 1, stk', locs, jh', hp'⟩)
          | none => .inr none
        | none =>
          if cls == "java/lang/Object" && method == "<init>" && desc == "()V" then
            match args with
            | [recv] =>
              if recv.isRef && !recv.isNull then .inl (some ⟨pc + 1, rest, locs, jh, hp⟩)
              else .inr none
            | _ => .inr none
          else .inr none
    stepInvokeStatic := fun st cls method desc =>
      match st with
      | ⟨pc, stk, locs, jh, hp⟩ =>
      let nArgs := (descArity cls method desc).getD (countDescArgs desc)
      match popArgs nArgs stk with
      | none => .inr none
      | some (args, rest) =>
        let res? : Option (Option (Jvm.JvmVal (ComposeExt UserExt)) × Jvm.JvmHeap (ComposeExt UserExt) ×
            ComposeHeap UserExt UserHeap) :=
          match cls, method, args with
          | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", [] =>
            some (some (.i32 (if hp.composer.traceEnabled then 1 else 0)), jh, hp)
          | "androidx/compose/runtime/ComposerKt", "traceEventStart", _ =>
            some (none, jh, hp)
          | "androidx/compose/runtime/ComposerKt", "traceEventEnd", _ =>
            some (none, jh, hp)
          | "androidx/compose/runtime/ComposerKt", "sourceInformation", _ =>
            some (none, jh, hp)
          | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart", _ =>
            some (none, jh, hp)
          | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd", _ =>
            some (none, jh, hp)
          | "androidx/compose/runtime/ComposablesKt", "getCurrentCompositeKeyHashCode", _ =>
            some (some (.i64 0), jh, hp)
          | "androidx/compose/runtime/ComposablesKt", "invalidApplier", _ =>
            none
          | "androidx/compose/runtime/EffectsKt", "createCompositionCoroutineScope", _ =>
            some (some (.ext .coroutineScope), jh, hp)
          | "androidx/compose/runtime/RecomposeScopeImplKt", "updateChangedFlags", [.i32 flags] =>
            some (some (.i32 (Compose.updateChangedFlags flags)), jh, hp)
          | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
              [initial, _, .i32 mask, handler] =>
            if handler.isNull && (mask &&& 2) != 0 then
              match Compose.allocMutableState hp.composer initial with
              | (sid, comp') => some (some (.ext (.stateRef sid)), jh, { hp with composer := comp' })
            else none
          | "androidx/compose/runtime/Updater", "constructor-impl", [c] =>
            some (some c, jh, hp)
          | "androidx/compose/runtime/Updater", "reconcile-impl", _ =>
            some (none, jh, hp)
          | "androidx/compose/runtime/Updater", "set-impl", [_, val, .ext (.composeUiNodeSetter setter)] =>
            let hp'? :=
              match setter, val with
              | "measurePolicy", .ext (.measurePolicy kind) =>
                mapTopFrame hp (fun f => { f with kind := kind })
              | "modifier", .ext (.modifier ms) =>
                mapTopFrame hp (fun f => { f with mods := ms })
              | "locals", _ | "keyHash", _ | "deactivated", _ =>
                mapTopFrame hp id
              | _, _ => none
            hp'?.map fun hp' => (none, jh, hp')
          | "androidx/compose/runtime/internal/ComposableLambdaKt", "rememberComposableLambda",
              [.i32 key, trackedVal, .ext (.lambda target capId arity), .ext .composer, .i32 _] =>
            if arity ≥ 2 && (extractBool? trackedVal).isSome then
              let val : Jvm.JvmVal (ComposeExt UserExt) := .ext (.composableLambda key target capId arity)
              match Compose.readRememberSlot? hp.composer with
              | some (existing?, c1) =>
                match existing? with
                | none | some (.ext (.composableLambda _ _ _ _)) =>
                  match Compose.writeRememberSlot? c1 val with
                  | some c2 => some (some val, jh, { hp with composer := c2 })
                  | none => none
                | some _ => none
              | none => none
            else none
          | "androidx/compose/runtime/internal/ComposableLambdaKt", "composableLambdaInstance",
              [.i32 key, _, .ext (.lambda target capId arity)] =>
            if arity ≥ 2 then some (some (.ext (.composableLambda key target capId arity)), jh, hp)
            else none
          | "androidx/compose/ui/ComposedModifierKt", "materializeModifier", [_, modVal] =>
            some (some modVal, jh, hp)
          | "androidx/compose/ui/unit/Dp", "constructor-impl", [v] =>
            some (some v, jh, hp)
          | "androidx/compose/ui/geometry/Offset", "constructor-impl", [v] =>
            some (some v, jh, hp)
          | "androidx/compose/ui/geometry/CornerRadius", "constructor-impl", [v] =>
            some (some v, jh, hp)
          | "androidx/compose/ui/geometry/Size", "times-7Ah8Wj8", [.i64 sz, .f32 factor] =>
            let w := Float32.ofBits (sz >>> 32).toUInt32
            let h := Float32.ofBits sz.toUInt32
            let sz' : UInt64 := ((w * factor).toBits.toUInt64 <<< 32) ||| (h * factor).toBits.toUInt64
            some (some (.i64 sz'), jh, hp)
          | "androidx/compose/ui/graphics/Color", "copy-wmQWz5c$default",
              [.i64 color, .f32 alpha, .f32 red, .f32 green, .f32 blue, .i32 mask, handler] =>
            if !handler.isNull then none
            else if (mask &&& 15) == 15 then
              some (some (.i64 color), jh, hp)
            else if (color &&& 0x3F) == 0 then
              let f2b (f : Float32) : Option UInt64 :=
                if f.isNaN || f < 0.0 || f > 1.0 then none
                else some (UInt64.ofNat ((f * 255.0 + 0.5).toUInt32.toNat &&& 0xFF))
              let a? := if (mask &&& 1) != 0 then some ((color >>> 56) &&& 0xFF) else f2b alpha
              let r? := if (mask &&& 2) != 0 then some ((color >>> 48) &&& 0xFF) else f2b red
              let g? := if (mask &&& 4) != 0 then some ((color >>> 40) &&& 0xFF) else f2b green
              let b? := if (mask &&& 8) != 0 then some ((color >>> 32) &&& 0xFF) else f2b blue
              match a?, r?, g?, b? with
              | some a, some r, some g, some b =>
                let c' : UInt64 := (a <<< 56) ||| (r <<< 48) ||| (g <<< 40) ||| (b <<< 32)
                some (some (.i64 c'), jh, hp)
              | _, _, _, _ => none
            else none
          | "androidx/compose/animation/core/AnimationSpecKt", "spring$default",
              [.f32 damp, .f32 stiff, vis, .i32 mask, handler] =>
            if !handler.isNull then none
            else
              let dBits := if (mask &&& 1) != 0 then 1065353216 else damp.toBits
              let sBits := if (mask &&& 2) != 0 then 1153138688 else stiff.toBits
              let visNull := (mask &&& 4) != 0 || vis.isNull
              some (some (.ext (.animationSpec dBits sBits visNull)), jh, hp)
          | "androidx/compose/animation/SingleValueAnimationKt", "animateColorAsState-euL9pac",
              [.i64 targetColor, _, _, _, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 1) != 0 then none
            else some (some (.ext (.stateVal targetColor)), jh, hp)
          | "androidx/compose/foundation/CanvasKt", "Canvas", [modVal, onDrawVal, .ext .composer, .i32 _] =>
            match extractMods? modVal, extractStr? onDrawVal with
            | some ms, some drawNm => some (none, jh, emitNode hp (.canvas drawNm ms))
            | _, _ => none
          | "androidx/compose/foundation/ClickableKt", "combinedClickable-hoGz1lA$default",
              [modVal, _, _, roleVal, _, onLongClickVal, _, _, _, onClickVal, .i32 mask, handler] =>
            if !handler.isNull || (mask &&& 256) != 0 then none
            else
              let roleOpt? : Option (Option String) :=
                if (mask &&& 4) != 0 then some none
                else match roleVal with
                  | .null => some none
                  | .ext (.role r) => some (some r)
                  | _ => none
              let longClickOpt? : Option (Option String) :=
                if (mask &&& 16) != 0 then some none
                else match onLongClickVal with
                  | .null => some none
                  | v => (extractStr? v).map some
              match extractMods? modVal, extractStr? onClickVal, roleOpt?, longClickOpt? with
              | some ms, some clickNm, some roleNm, some longClickOpt =>
                let attr := ModAttr.combinedClickable roleNm clickNm longClickOpt
                some (some (.ext (.modifier (ms ++ [attr]))), jh, hp)
              | _, _, _, _ => none
          | "androidx/compose/foundation/interaction/InteractionSourceKt", "MutableInteractionSource", _ =>
            let id := hp.nextInteractionSourceId
            some (some (.ext (.interactionSource id)), jh, { hp with nextInteractionSourceId := id + 1 })
          | "androidx/compose/foundation/layout/RowKt", "rowMeasurePolicy", _ =>
            some (some (.ext (.measurePolicy "Row")), jh, hp)
          | "androidx/compose/foundation/layout/RowScope", "weight$default",
              [.ext .rowScope, modVal, .f32 w, _, .i32 mask, handler] =>
            if !handler.isNull || (mask &&& 1) != 0 || !(0 < w.toBits && w.toBits < 0x7f800000) then none
            else
              (extractMods? modVal).map fun ms => (some (.ext (.modifier (ms ++ [.weight w.toBits]))), jh, hp)
          | "androidx/compose/foundation/layout/BoxKt", "maybeCachedBoxMeasurePolicy", _ =>
            some (some (.ext (.measurePolicy "Box")), jh, hp)
          | "androidx/compose/foundation/layout/SizeKt", "fillMaxWidth$default",
              [modVal, .f32 frac, .i32 mask, handler] =>
            if !handler.isNull then none
            else
              (extractMods? modVal).map fun ms =>
                let fOpt := if (mask &&& 1) == 0 then some frac.toBits else none
                (some (.ext (.modifier (ms ++ [.fillMaxWidth fOpt]))), jh, hp)
          | "androidx/compose/foundation/layout/SizeKt", "fillMaxSize$default",
              [modVal, .f32 frac, .i32 mask, handler] =>
            if !handler.isNull then none
            else
              (extractMods? modVal).map fun ms =>
                let fOpt := if (mask &&& 1) == 0 then some frac.toBits else none
                (some (.ext (.modifier (ms ++ [.fillMaxSize fOpt]))), jh, hp)
          | "androidx/compose/foundation/layout/SizeKt", "width-3ABfNKs", [modVal, .f32 dp] =>
            (extractMods? modVal).map fun ms => (some (.ext (.modifier (ms ++ [.widthDp dp.toBits]))), jh, hp)
          | "androidx/compose/foundation/layout/SizeKt", "size-3ABfNKs", [modVal, .f32 dp] =>
            (extractMods? modVal).map fun ms => (some (.ext (.modifier (ms ++ [.sizeDp dp.toBits]))), jh, hp)
          | "androidx/compose/foundation/layout/PaddingKt", "padding-VpY3zN4$default",
              [modVal, .f32 h, .f32 v, .i32 mask, handler] =>
            if !handler.isNull then none
            else
              (extractMods? modVal).map fun ms =>
                let hBits := if (mask &&& 1) == 0 then h.toBits else (Jvm.i32ToFloat32 0).toBits
                let vBits := if (mask &&& 2) == 0 then v.toBits else (Jvm.i32ToFloat32 0).toBits
                (some (.ext (.modifier (ms ++ [.paddingHorizontalDp hBits vBits]))), jh, hp)
          | "androidx/compose/ui/state/ToggleableStateKt", "ToggleableState", [b] =>
            (extractBool? b).map fun bv =>
              let nm := if bv then "On" else "Off"
              (some (.ext (.toggleableState nm)), jh, hp)
          | "androidx/compose/ui/semantics/Role", "box-impl", [.i32 code] =>
            let nm := if code == 1 then "Checkbox" else if code == 2 then "Switch" else "Role#" ++ toString code
            some (some (.ext (.role nm)), jh, hp)
          | "androidx/compose/foundation/selection/ToggleableKt", "toggleable-O2vRcR0",
              [modVal, valBool, _, _, enBool, roleVal, onValChange] =>
            let roleOpt? : Option (Option String) :=
              match roleVal with
              | .null => some none
              | .ext (.role r) => some (some r)
              | _ => none
            match extractMods? modVal, extractBool? valBool, extractBool? enBool, extractStr? onValChange, roleOpt? with
            | some ms, some vb, some eb, some cbNm, some roleNm =>
              let attr := ModAttr.toggleable vb eb roleNm cbNm
              some (some (.ext (.modifier (ms ++ [attr]))), jh, hp)
            | _, _, _, _, _ => none
          | "androidx/compose/foundation/selection/ToggleableKt", "triStateToggleable-oSLSa3U$default",
              [modVal, .ext (.toggleableState stNm), enVal, roleVal, _, onClickVal, .i32 mask, handler] =>
            if !handler.isNull || (mask &&& 17) != 0 then none
            else
              let roleOpt? : Option (Option String) :=
                if (mask &&& 4) != 0 then some none
                else match roleVal with
                  | .null => some none
                  | .ext (.role r) => some (some r)
                  | _ => none
              match extractMods? modVal, extractBool? enVal, extractStr? onClickVal, roleOpt? with
              | some ms, some eb, some clickNm, some roleNm =>
                let enabled := if (mask &&& 2) == 0 then eb else true
                let attr := ModAttr.triStateToggleable stNm enabled roleNm clickNm
                some (some (.ext (.modifier (ms ++ [attr]))), jh, hp)
              | _, _, _, _ => none
          | "androidx/compose/ui/semantics/SemanticsModifierKt", "semantics", [modVal, mergeVal, _] =>
            match extractMods? modVal, extractBool? mergeVal with
            | some ms, some mb =>
              some (some (.ext (.modifier (ms ++ [.semantics mb]))), jh, hp)
            | _, _ => none
          | "androidx/compose/ui/semantics/SemanticsModifierKt", "semantics$default",
              [modVal, mergeVal, lamVal, .i32 mask, handler] =>
            if !handler.isNull then none
            else
              match extractMods? modVal, extractBool? mergeVal, extractStr? lamVal with
              | some ms, some mb, some lamNm =>
                let merge := if (mask &&& 1) == 0 then mb else false
                some (some (.ext (.modifier (ms ++ [.semanticsLambda merge lamNm]))), jh, hp)
              | _, _, _ => none
          | "androidx/compose/ui/semantics/SemanticsModifierKt", "clearAndSetSemantics", [modVal, lamVal] =>
            match extractMods? modVal, extractStr? lamVal with
            | some ms, some lamNm =>
              some (some (.ext (.modifier (ms ++ [.clearAndSetSemantics lamNm]))), jh, hp)
            | _, _ => none
          | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setContentDescription", [_, .str desc] =>
            some (none, jh, { hp with contentDesc := some desc })
          | "androidx/compose/ui/semantics/SemanticsPropertiesKt", "setToggleableState",
              [_, .ext (.toggleableState s)] =>
            some (none, jh, { hp with toggleState := some s })
          | "androidx/compose/foundation/layout/SpacerKt", "Spacer", [modVal, .ext .composer, .i32 _] =>
            (extractMods? modVal).map fun ms => (none, jh, emitNode hp (.spacer ms))
          | "androidx/compose/material3/DividerKt", "HorizontalDivider-9IZ8Weo",
              [modVal, _, _, .ext .composer, .i32 _, .i32 dfltMask] =>
            (extractDefaultedMods? dfltMask 1 modVal).map fun ms => (none, jh, emitNode hp (.divider ms))
          | "androidx/compose/material3/TextKt", "Text-Nvy7gAk",
              [textVal, modVal, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                .ext .composer, .i32 _, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 1) != 0 then none
            else
              match extractStr? textVal, extractDefaultedMods? dfltMask 2 modVal with
              | some s, some ms => some (none, jh, emitNode hp (.text s ms))
              | _, _ => none
          | "androidx/compose/material3/IconKt", "Icon-ww6aTOc",
              [.ext (.iconVector vec), descVal, modVal, _, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 3) != 0 then none
            else
              let descOpt? : Option (Option String) :=
                match descVal with
                | .null => some none
                | .str s => some (some s)
                | _ => none
              match descOpt?, extractDefaultedMods? dfltMask 4 modVal with
              | some descOpt, some ms => some (none, jh, emitNode hp (.icon vec descOpt ms))
              | _, _ => none
          | "androidx/compose/material3/IconButtonKt", "IconButton",
              [onClickVal, modVal, _, _, _, _, contentVal, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 65) != 0 then none
            else
              match extractDefaultedMods? dfltMask 2 modVal, extractStr? onClickVal with
              | some ms, some clickNm =>
                let hp0 := pushFrame hp "IconButton" ms
                match evalComposeLambda contentVal [.ext .composer, .i32 0] jh hp0 with
                | some (jh1, hp1) =>
                  match hp1.frameStack with
                  | f :: frest =>
                    let node := UiNode.iconButton clickNm f.mods f.children
                    some (none, jh1, emitNode { hp1 with frameStack := frest } node)
                  | [] => none
                | none => none
              | _, _ => none
          | "androidx/compose/material3/IconButtonKt", "IconToggleButton",
              [checkedVal, onChangeVal, modVal, _, _, _, _, contentVal, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 131) != 0 then none
            else
              match extractBool? checkedVal, extractDefaultedMods? dfltMask 4 modVal, extractStr? onChangeVal with
              | some cb, some ms, some cbNm =>
                let hp0 := pushFrame hp "IconToggleButton" ms
                match evalComposeLambda contentVal [.ext .composer, .i32 0] jh hp0 with
                | some (jh1, hp1) =>
                  match hp1.frameStack with
                  | f :: frest =>
                    let node := UiNode.iconToggleButton cb cbNm f.mods f.children
                    some (none, jh1, emitNode { hp1 with frameStack := frest } node)
                  | [] => none
                | none => none
              | _, _, _ => none
          | "androidx/compose/material3/CheckboxKt", "Checkbox",
              [checkedVal, onChangeVal, modVal, _, _, _, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 3) != 0 then none
            else
              let cbOpt? : Option (Option String) :=
                match onChangeVal with
                | .null => some none
                | v => (extractStr? v).map some
              match extractBool? checkedVal, extractDefaultedMods? dfltMask 4 modVal, cbOpt? with
              | some cb, some ms, some cbOpt =>
                some (none, jh, emitNode hp (.checkbox cb cbOpt ms))
              | _, _, _ => none
          | "androidx/compose/material3/SwitchKt", "Switch",
              [checkedVal, onChangeVal, modVal, thumbVal, enVal, _, _, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 3) != 0 || ((dfltMask &&& 8) == 0 && !thumbVal.isNull) then none
            else
              let cbOpt? : Option (Option String) :=
                match onChangeVal with
                | .null => some none
                | v => (extractStr? v).map some
              let mods? : Option (List ModAttr) := extractDefaultedMods? dfltMask 4 modVal
              let enabled? : Option Bool :=
                if (dfltMask &&& 16) != 0 then some true else extractBool? enVal
              match extractBool? checkedVal, enabled?, mods?, cbOpt? with
              | some cb, some eb, some ms, some cbOpt =>
                some (none, jh, emitNode hp (.switch cb eb cbOpt ms))
              | _, _, _, _ => none
          | "androidx/compose/material3/TooltipKt", "rememberTooltipState", _ =>
            some (some (.ext .tooltipState), jh, hp)
          | "androidx/compose/material3/TooltipKt", "PlainTooltip-gv3ox5I",
              [.ext .tooltipScope, modVal, _, _, _, _, _, _, _, contentVal, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 256) != 0 then none
            else
              match extractDefaultedMods? dfltMask 1 modVal with
              | some ms =>
                let hp0 := pushFrame hp "PlainTooltip" ms
                match evalComposeLambda contentVal [.ext .composer, .i32 0] jh hp0 with
                | some (jh1, hp1) =>
                  match hp1.frameStack with
                  | f :: frest =>
                    some (none, jh1, emitNode { hp1 with frameStack := frest } (.plainTooltip f.mods f.children))
                  | [] => none
                | none => none
              | none => none
          | "androidx/compose/material3/TooltipKt", "TooltipBox",
              [.ext .tooltipPosProvider, tipVal, .ext .tooltipState, modVal, _, _, _, _, contentVal,
                .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 263) != 0 then none
            else
              match extractDefaultedMods? dfltMask 8 modVal with
              | some ms =>
                let hpTip0 := pushFrame hp "Tooltip" []
                match evalComposeLambda tipVal [.ext .tooltipScope, .ext .composer, .i32 0] jh hpTip0 with
                | some (jh1, hpTip1) =>
                  match hpTip1.frameStack with
                  | fTip :: frest1 =>
                    let hpBody0 := pushFrame { hpTip1 with frameStack := frest1 } "TooltipBox" ms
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
              | none => none
          | "androidx/compose/material3/NavigationBarKt", "NavigationBar-HsRjFd4",
              [modVal, .i64 containerColor, _, _, _, contentVal, .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 2) != 0 || (dfltMask &&& 32) != 0 then none
            else
              match extractDefaultedMods? dfltMask 1 modVal with
              | some ms =>
                let hp0 := pushFrame hp "NavigationBar" ms
                match evalComposeLambda contentVal [.ext .rowScope, .ext .composer, .i32 0] jh hp0 with
                | some (jh1, hp1) =>
                  match hp1.frameStack with
                  | f :: frest =>
                    let node := UiNode.navigationBar containerColor f.mods f.children
                    some (none, jh1, emitNode { hp1 with frameStack := frest } node)
                  | [] => none
                | none => none
              | none => none
          | "androidx/compose/material3/NavigationBarKt", "NavigationBarItem",
              [.ext .rowScope, selVal, onClickVal, iconVal, modVal, _, labelVal, _, _, _,
                .ext .composer, .i32 _, .i32 dfltMask] =>
            if (dfltMask &&& 7) != 0 then none
            else
              match extractBool? selVal, extractDefaultedMods? dfltMask 8 modVal, extractStrOnHeap? jh onClickVal with
              | some sb, some ms, some clickNm =>
                let hpIc0 := pushFrame hp "NavIcon" []
                match evalComposeLambda iconVal [.ext .composer, .i32 0] jh hpIc0 with
                | some (jh1, hpIc1) =>
                  match hpIc1.frameStack with
                  | fIc :: frest1 =>
                    let hpPostIc := { hpIc1 with frameStack := frest1 }
                    if (dfltMask &&& 32) != 0 || labelVal.isNull then
                      let node := UiNode.navigationBarItem sb clickNm fIc.children [] ms
                      some (none, jh1, emitNode hpPostIc node)
                    else
                      let hpLb0 := pushFrame hpPostIc "NavLabel" ms
                      match evalComposeLambda labelVal [.ext .composer, .i32 0] jh1 hpLb0 with
                      | some (jh2, hpLb1) =>
                        match hpLb1.frameStack with
                        | fLb :: frest2 =>
                          let node := UiNode.navigationBarItem sb clickNm fIc.children fLb.children fLb.mods
                          some (none, jh2, emitNode { hpLb1 with frameStack := frest2 } node)
                        | [] => none
                      | none => none
                  | [] => none
                | none => none
              | _, _, _ => none
          | _, _, _ =>
            match userInvokeStatic ⟨pc, stk, locs, jh, hp⟩ cls method desc args with
            | some r => some r
            | none =>
              match materialIconName? cls method with
              | some iconNm => some (some (.ext (.iconVector iconNm)), jh, hp)
              | none => none
        match res? with
        | some (ret?, jh', hp') =>
          .inl (some ⟨pc + 1, match ret? with | some v => v :: rest | none => rest, locs, jh', hp'⟩)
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

/-- Replay the root restart closure registered via `ScopeUpdateScope.updateScope` on `endSt.heap.composer`
    using the real lifted restart-lambda bytecode resolved by `resolveRestartProg`. -/
def recomposeComposeUi {UserExt UserHeap : Type} [Inhabited UserHeap]
    (hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap))
    (resolveRestartProg : String → Option (List Jvm.JvmInstr))
    (fuel : Nat)
    (st : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)) :
    Option (Jvm.JvmVal (ComposeExt UserExt) × Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)) :=
  let hpRecomp := beginRecomposeHeap st.heap
  match Compose.rootRestartClosure? hpRecomp.composer with
  | some (.ext (.lambda target capId 2)) =>
    match getLambda? hpRecomp capId, resolveRestartProg target with
    | some (storedTarget, caps), some prog =>
      if storedTarget == target then
        let st0 := initComposeState (argsToLocalSlots (caps ++ [.ext .composer, .i32 0])) hpRecomp st.jvmHeap
        Jvm.runJvmResFast hooks fuel prog 0 prog st0
      else none
    | _, _ => none
  | _ => none

/-- Bridge proving that a successful `recomposeComposeUi` step corresponds to a genuine `Jvm.runJvmRes`
    execution of the registered `ScopeUpdateScope` restart lambda program. -/
theorem recomposeComposeUi_sound {UserExt UserHeap : Type} [Inhabited UserHeap]
    {hooks : Jvm.JvmHooks (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {resolveRestartProg : String → Option (List Jvm.JvmInstr)}
    {fuel : Nat}
    {st endSt : Jvm.JvmState (ComposeExt UserExt) (ComposeHeap UserExt UserHeap)}
    {ret : Jvm.JvmVal (ComposeExt UserExt)}
    (h : recomposeComposeUi hooks resolveRestartProg fuel st = some (ret, endSt)) :
    ∃ target capId caps prog,
      Compose.rootRestartClosure? (beginRecomposeHeap st.heap).composer = some (.ext (.lambda target capId 2)) ∧
      getLambda? (beginRecomposeHeap st.heap) capId = some (target, caps) ∧
      resolveRestartProg target = some prog ∧
      Jvm.runJvmRes hooks fuel prog
        (initComposeState (argsToLocalSlots (caps ++ [.ext .composer, .i32 0]))
          (beginRecomposeHeap st.heap) st.jvmHeap) = some (ret, endSt) := by
  unfold recomposeComposeUi at h
  dsimp only at h
  split at h
  · rename_i target capId hroot
    split at h
    · rename_i storedTarget caps prog hlam hprog
      split at h
      · rename_i ht
        have htEq : storedTarget = target := eq_of_beq ht
        rw [htEq] at hlam
        refine ⟨target, capId, caps, prog, hroot, hlam, hprog, ?_⟩
        exact Jvm.runJvmRes_of_runJvmResFast hooks fuel prog 0 prog _ (ret, endSt) rfl rfl h
      · cases h
    · cases h
  · cases h

end ComposeJvm
