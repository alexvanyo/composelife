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
    Wave 9F — `ClipboardWatchingSectionKt` (48 progs) +
    `ComposableSingletons$ClipboardWatchingSectionKt` (12 progs) = 60 progs
      A. `ComposableSingletons$ClipboardWatchingSectionKt` (12 progs)
      B. 8 Inner Method-Reference Classes (24 progs)
      C. `ClipboardWatchingSection` + 4 lambdas (5 progs)
      D. `ClipboardWatchingEnabled` + recomposition lambda (2 progs)
      E. `ClipboardWatchingOnboarding` + 2 lambdas (3 progs)
      F. `PinnedClipboardPreviews` + 6 lambdas (7 progs)
      G. `ClipboardPreviewHistory` + 6 lambdas (7 progs)
    ============================================================================ -/

/-- Pure representation of a Compose `Modifier` chain in `ClipboardWatchingSection`. -/
inductive W9FMod where
  | nullMod
  | companion
  | custom (id : Nat)
  | fillMaxWidth (inner : W9FMod)
  | padAll (inner : W9FMod) (dp : Float32)
  | padHoriz (inner : W9FMod) (dp : Float32)
  | height (inner : W9FMod) (dp : Float32)
  | weight (inner : W9FMod) (w : Float32)
  | sharedElem (inner : W9FMod) (uuidId : Nat)
  | seq (lhs rhs : W9FMod)
  deriving Inhabited

/-- Pure representation of a `ClipboardWatchingState` variant. -/
inductive W9FWatchingState where
  | disabled
  | enabled (id : Nat)
  | onboarding (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Pure representation of a `PinnedClipboardPreviewState`. -/
structure W9FPinnedItem where
  id : Nat
  deserId : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pure representation of a `ClipboardPreviewState`. -/
structure W9FHistoryItem where
  id : Nat
  deserId : Nat
  isPinned : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Pure representation of a `ClipboardWatchingState.ClipboardWatchingEnabled` snapshot. -/
structure W9FEnabledData where
  id : Nat
  isLoading : Bool
  useSharedElement : Bool
  history : List W9FHistoryItem
  pinned : List W9FPinnedItem
  deriving DecidableEq, Repr, Inhabited

/-- Pure representation of an `AnimatedContent` transition transform (`fadeIn(tween) togetherWith fadeOut(tween)`). -/
structure W9FContentTransform where
  inDur : UInt32
  inDelay : UInt32
  outDur : UInt32
  outDelay : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Recorded UI / callback event emitted during execution. -/
inductive W9FEvent where
  | text (label : String) (mod : W9FMod) (align : UInt32) (isTitleMedium : Bool)
  | linearProgress (mod : W9FMod)
  | horizontalDivider (mod : W9FMod)
  | spacer (mod : W9FMod)
  | animatedVisibility (inColumn : Bool) (visible : Bool) (lambdaTag : String)
  | animatedContent (tag : String) (mod : W9FMod) (transTag keyTag bodyTag : String)
  | sharedTransitionLayout (mod : W9FMod) (bodyTag : String)
  | flowRow (mod : W9FMod) (spacing : Float32) (bodyTag : String)
  | outlinedButton (onClickCls : String) (labelLambdaTag : String)
  | button (onClickCls : String) (labelLambdaTag : String)
  | callEnabled (ctxId stateId : Nat) (mod : W9FMod)
  | callOnboarding (stateId : Nat) (mod : W9FMod)
  | callHistory (ctxId : Nat) (count : Nat) (useShared : Bool) (mod : W9FMod)
  | callPinned (ctxId : Nat) (count : Nat) (useShared : Bool) (mod : W9FMod)
  | callSection (ctxId : Nat) (state : W9FWatchingState) (mod : W9FMod)
  | callCellPreview (ctxId deserId : Nat) (isPinned : Bool)
      (onPasteCls onPinCls onViewCls : String) (mod : W9FMod)
  | cbHistoryPaste (itemId : Nat)
  | cbHistoryPinChanged (itemId : Nat)
  | cbHistoryViewInfo (itemId : Nat)
  | cbOnboardingDisallow (stateId : Nat)
  | cbOnboardingAllow (stateId : Nat)
  | cbPinnedPaste (itemId : Nat)
  | cbPinnedUnpin (itemId : Nat)
  | cbPinnedViewInfo (itemId : Nat)
  deriving Inhabited

private inductive W9FCwsExt where
  | previewCtx (id : Nat)
  | stateDisabled
  | stateEnabled (data : W9FEnabledData)
  | stateOnboarding (id : Nat)
  | pinnedItem (item : W9FPinnedItem)
  | historyItem (item : W9FHistoryItem)
  | uuid (id : Nat)
  | deserResult (id : Nat)
  | mod (m : W9FMod)
  | paramStr (name : String)
  | textStyle (isTitleMedium : Bool)
  | textAlignBox (code : UInt32)
  | tweenSpec (dur delay : UInt32)
  | enterTrans (dur delay : UInt32)
  | exitTrans (dur delay : UInt32)
  | contentTransform (ct : W9FContentTransform)
  | sharedContentState (uuidId : Nat)
  | sharedTransScope
  | animContentScope
  | animVisScope
  | flowRowScope
  | columnScope
  | boxScope
  | rowScope
  | arrangement (spacing : Float32)
  | alignment
  | measurePolicy
  | materialTheme
  | typography
  | stringsInst
  | singletonsInst
  | composer
  | composerCompanion
  | composerEmpty
  | applier
  | compLocalMap
  | uiNodeCompanion
  | uiNodeFn
  | scopeUpdateScope
  | lam (tag : String)
  | composableLam (key : UInt32) (tag : String)
  | recomposeLam (kind : Nat) (changed defMask : UInt32)
  | valList (xs : List (Jvm.JvmVal W9FCwsExt))
  | arrayList (id : Nat)
  | iterator (id : Nat)
  | unitObj
  | nothingEx
  deriving Inhabited

private abbrev W9FCwVal := Jvm.JvmVal W9FCwsExt

private structure W9FCwsHeap where
  paramChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  rememberCacheHit : Bool := false
  startedGroups : List UInt32 := []
  replaceGroups : List UInt32 := []
  movableKeys : List Nat := []
  skippedGroups : Nat := 0
  nodesCreated : Nat := 0
  nodesUsed : Nat := 0
  events : List W9FEvent := []
  updatedScopes : List (Nat × UInt32 × UInt32) := []
  arrayLists : List (List W9FCwVal) := []
  iterators : List (List W9FCwVal) := []
  deriving Inhabited

private abbrev W9FCwState := Jvm.JvmState W9FCwsExt W9FCwsHeap

private def w9fCwInitState (slots : List (Nat × W9FCwVal))
    (hp : W9FCwsHeap := {}) (jh : Jvm.JvmHeap W9FCwsExt := {}) : W9FCwState :=
  Jvm.initJvmState slots .null hp jh

private def w9fToMod : W9FCwVal → W9FMod
  | .null => .nullMod
  | .ext (.mod m) => m
  | _ => .nullMod

private def w9fToTag : W9FCwVal → String
  | .ext (.lam t) => t
  | .ext (.composableLam _ t) => t
  | _ => ""

private def w9fToWatchingState : W9FCwVal → W9FWatchingState
  | .ext .stateDisabled => .disabled
  | .ext (.stateEnabled d) => .enabled d.id
  | .ext (.stateOnboarding id) => .onboarding id
  | _ => .disabled

private def w9fListElems (hp : W9FCwsHeap) : W9FCwVal → Option (List W9FCwVal)
  | .ext (.valList xs) => some xs
  | .ext (.arrayList id) => hp.arrayLists[id]?
  | _ => none

private def w9fSetAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: w9fSetAt xs n v

/-- Pure 2-element padded chunking matching `list.chunked(2) { List(2) { it.getOrNull(i) } }`. -/
private def w9fChunk2Padded : List W9FCwVal → List W9FCwVal
  | [] => []
  | [a] => [.ext (.valList [a, .null])]
  | a :: b :: rest => .ext (.valList [a, b]) :: w9fChunk2Padded rest

private def w9fObjClassName (jh : Jvm.JvmHeap W9FCwsExt) : W9FCwVal → String
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance cls _) => cls
    | _ => ""
  | .ext (.lam t) => t
  | _ => ""

private def w9fCwBeqRefExt : W9FCwsExt → W9FCwsExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .stateDisabled, .stateDisabled => some true
  | .stateDisabled, _ => some false
  | _, .stateDisabled => some false
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9fClsSingletons : String :=
  "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt"

private def w9fClsSectionKt : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt"

private def w9fClsHistPaste : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardPreviewHistory$1$3$2$1$1$1$1$1"
private def w9fClsHistPin : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardPreviewHistory$1$3$2$1$1$1$2$1"
private def w9fClsHistView : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardPreviewHistory$1$3$2$1$1$1$3$1"
private def w9fClsOnbDisallow : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardWatchingOnboarding$1$1$1$1"
private def w9fClsOnbAllow : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$ClipboardWatchingOnboarding$1$1$2$1"
private def w9fClsPinPaste : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$PinnedClipboardPreviews$1$3$1$1$1$1$1$1"
private def w9fClsPinUnpin : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$PinnedClipboardPreviews$1$3$1$1$1$1$2$1"
private def w9fClsPinView : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt$PinnedClipboardPreviews$1$3$1$1$1$1$3$1"

private def w9fCwIsSubtypeOf (sub sup : String) : Bool :=
  if sub == sup || sup == "java/lang/Object" then true
  else if sup == "kotlin/reflect/KFunction" || sup == "kotlin/jvm/functions/Function0" then
    sub == w9fClsHistPaste || sub == w9fClsHistPin || sub == w9fClsHistView ||
    sub == w9fClsOnbDisallow || sub == w9fClsOnbAllow ||
    sub == w9fClsPinPaste || sub == w9fClsPinUnpin || sub == w9fClsPinView
  else Jvm.defaultIsSubtypeOf sub sup

private def w9fCwCheckCast (cls : String) (v : W9FCwVal) : Option W9FCwVal :=
  match v with
  | .null => some .null
  | .heapRef _ =>
    match cls with
    | "kotlin/reflect/KFunction"
    | "kotlin/jvm/functions/Function0" => some v
    | _ => none
  | .ext e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .mod _ => some v
    | "androidx/compose/foundation/layout/ColumnScope", .columnScope => some v
    | "androidx/compose/foundation/layout/BoxScope", .boxScope => some v
    | "androidx/compose/foundation/layout/RowScope", .rowScope => some v
    | "androidx/compose/animation/AnimatedVisibilityScope", .animContentScope => some v
    | "androidx/compose/animation/AnimatedVisibilityScope", .animVisScope => some v
    | "androidx/compose/animation/core/FiniteAnimationSpec", .tweenSpec _ _ => some v
    | "com/alexvanyo/composelife/model/DeserializationResult", .deserResult _ => some v
    | "com/alexvanyo/composelife/ui/app/action/ClipboardPreviewState", .historyItem _ => some v
    | "com/alexvanyo/composelife/ui/app/action/PinnedClipboardPreviewState", .pinnedItem _ => some v
    | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled",
      .stateEnabled _ => some v
    | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$Onboarding",
      .stateOnboarding _ => some v
    | "java/lang/Iterable", .valList _ => some v
    | "java/lang/Iterable", .arrayList _ => some v
    | "java/util/Collection", .valList _ => some v
    | "java/util/Collection", .arrayList _ => some v
    | "java/util/List", .valList _ => some v
    | "java/util/List", .arrayList _ => some v
    | "kotlin/jvm/functions/Function0", .lam _ => some v
    | "kotlin/jvm/functions/Function1", .lam _ => some v
    | "kotlin/jvm/functions/Function3", .lam _ => some v
    | "kotlin/jvm/functions/Function3", .composableLam _ _ => some v
    | "kotlin/jvm/functions/Function4", .lam _ => some v
    | "kotlin/jvm/functions/Function4", .composableLam _ _ => some v
    | "kotlin/reflect/KFunction", .lam _ => some v
    | _, _ => none
  | _ => none

private def w9fCwCheckInstanceOf (cls : String) (v : W9FCwVal) : Bool :=
  match cls, v with
  | "androidx/compose/runtime/Applier", .ext .applier => true
  | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled",
    .ext (.stateEnabled _) => true
  | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$Onboarding",
    .ext (.stateOnboarding _) => true
  | _, _ => false

private def w9fCwStepInvokeDynamic (st : W9FCwState) (bsmKind bsmArg desc : String) :
    Option W9FCwState ⊕ Option W9FCwVal :=
  if bsmKind != "LambdaMetafactory" then .inr none
  else
    match desc with
    | "()Lkotlin/jvm/functions/Function1;" =>
      let tag :=
        if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.ClipboardWatchingSection$lambda$0$0:(Landroidx/compose/animation/AnimatedContentTransitionScope;)Landroidx/compose/animation/ContentTransform;" then "secTransSpec"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.ClipboardWatchingSection$lambda$1$0:(Lcom/alexvanyo/composelife/ui/app/action/ClipboardWatchingState;)Ljava/lang/Object;" then "secContentKey"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.PinnedClipboardPreviews$lambda$0$0$0:(Landroidx/compose/animation/AnimatedContentTransitionScope;)Landroidx/compose/animation/ContentTransform;" then "pinnedTransSpec"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.PinnedClipboardPreviews$lambda$0$1$0:(Ljava/util/List;)Ljava/lang/Object;" then "pinnedContentKey"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.PinnedClipboardPreviews$lambda$0$2$0$0:(Ljava/util/List;)Ljava/util/List;" then "pinnedChunkPad"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.ClipboardPreviewHistory$lambda$0$0$0:(Landroidx/compose/animation/AnimatedContentTransitionScope;)Landroidx/compose/animation/ContentTransform;" then "historyTransSpec"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.ClipboardPreviewHistory$lambda$0$1$0:(Ljava/util/List;)Ljava/lang/Object;" then "historyContentKey"
        else "historyChunkPad"
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lam tag))
    | "()Lkotlin/jvm/functions/Function3;" =>
      let tag :=
        if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt._get_lambda_988800791_$lambda$0:(Landroidx/compose/animation/AnimatedVisibilityScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "singleton_loading"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt._get_lambda_220485213_$lambda$0:(Landroidx/compose/animation/AnimatedVisibilityScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "singleton_pinnedHeader"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt._get_lambda_1118512646_$lambda$0:(Landroidx/compose/animation/AnimatedVisibilityScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "singleton_pinnedDivider"
        else if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt._get_lambda__642077790_$lambda$0:(Landroidx/compose/foundation/layout/RowScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "singleton_disallow"
        else "singleton_allow"
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lam tag))
    | "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;)Lkotlin/jvm/functions/Function4;" =>
      Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam "secBody"))
    | "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$Onboarding;)Lkotlin/jvm/functions/Function3;" =>
      Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam "onboardingFlowRowBody"))
    | "(Ljava/util/List;Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;Z)Lkotlin/jvm/functions/Function3;" =>
      Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lam "pinnedSharedBody"))
    | "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;ZLandroidx/compose/animation/SharedTransitionScope;)Lkotlin/jvm/functions/Function4;" =>
      Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lam "pinnedAnimBody"))
    | "(Ljava/util/List;ZLcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;)Lkotlin/jvm/functions/Function3;" =>
      Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lam "historySharedBody"))
    | "(ZLandroidx/compose/animation/SharedTransitionScope;Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;)Lkotlin/jvm/functions/Function4;" =>
      Jvm.stepInvokeDynamicPopN st 3 (fun _ => .ext (.lam "historyAnimBody"))
    | "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$Onboarding;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | .i32 dm :: .i32 ch :: _mod :: _state :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 3 ch dm) :: rest })
      | _ => .inr none
    | "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;Lcom/alexvanyo/composelife/ui/app/action/ClipboardWatchingState;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | .i32 dm :: .i32 ch :: _mod :: _state :: _ctx :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 1 ch dm) :: rest })
      | _ => .inr none
    | "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;Lcom/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" =>
      match st.stack with
      | .i32 dm :: .i32 ch :: _mod :: _state :: _ctx :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 2 ch dm) :: rest })
      | _ => .inr none
    | "(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;Ljava/util/List;ZLandroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" =>
      let kind :=
        if bsmArg == "REF_invokeStatic com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt.PinnedClipboardPreviews$lambda$1:(Lcom/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview;Ljava/util/List;ZLandroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
        then 4 else 5
      match st.stack with
      | .i32 dm :: .i32 ch :: _mod :: _useSh :: _list :: _ctx :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam kind ch dm) :: rest })
      | _ => .inr none
    | _ => .inr none

private def w9fCwHooks0 : Jvm.JvmHooks W9FCwsExt W9FCwsHeap where
  beqRefExt := w9fCwBeqRefExt
  extDisjointFromHeap := fun _ => true
  checkCast := w9fCwCheckCast
  checkInstanceOf := w9fCwCheckInstanceOf
  isSubtypeOf := w9fCwIsSubtypeOf
  stepNewClass st cls :=
    match cls with
    | "java/util/ArrayList" =>
      let id := st.heap.arrayLists.length
      .inl (some { st with pc := st.pc + 1, stack := .ext (.arrayList id) :: st.stack,
                           heap := { st.heap with arrayLists := st.heap.arrayLists ++ [[]] } })
    | "kotlin/KotlinNothingValueException" =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .nothingEx :: st.stack })
    | _ =>
      let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.mod .companion))
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "androidx/compose/foundation/layout/Arrangement", "INSTANCE" => some (.ext (.arrangement (Float32.ofBits 0)))
    | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" => some (.ext .boxScope)
    | "androidx/compose/foundation/layout/ColumnScopeInstance", "INSTANCE" => some (.ext .columnScope)
    | "androidx/compose/foundation/layout/RowScopeInstance", "INSTANCE" => some (.ext .rowScope)
    | "androidx/compose/material3/MaterialTheme", "INSTANCE" => some (.ext .materialTheme)
    | "androidx/compose/ui/Alignment", "Companion" => some (.ext .alignment)
    | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext .uiNodeCompanion)
    | "androidx/compose/ui/text/style/TextAlign", "Companion" => some (.ext (.textAlignBox 0))
    | "com/alexvanyo/composelife/model/DeserializationResult$Successful", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingDisabled", "INSTANCE" =>
      some (.ext .stateDisabled)
    | "com/alexvanyo/composelife/ui/app/resources/Strings", "INSTANCE" => some (.ext .stringsInst)
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt", "INSTANCE" =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some (.ext .singletonsInst)
    | _, _ =>
      match st.jvmHeap.getStatic? cls field with
      | some v => some v
      | none => some .null
  stepInvokeSpecial st cls method _desc :=
    match cls, method, st.stack with
    | "java/lang/Object", "<init>", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/util/ArrayList", "<init>", _ :: .ext (.arrayList _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/KotlinNothingValueException", "<init>", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
      _flags :: _sig :: _name :: _owner :: recv :: _arity :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "receiver" recv
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt", "<init>",
      .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, "<init>", recv :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "receiver" recv
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      if method == "checkNotNullParameter" then
        match st.stack with
        | _ :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      else
        match cls with
        | "kotlin/jvm/internal/Intrinsics" =>
          match method, st.stack with
          | "areEqual", b :: a :: rest =>
            let eq := match Jvm.JvmVal.refEq? w9fCwBeqRefExt a b (fun _ => true) with
              | some true => 1
              | _ => 0
            .inl (some { st with pc := st.pc + 1, stack := .i32 eq :: rest })
          | _, _ => .inr none
        | "java/lang/Long" =>
          match method, st.stack with
          | "hashCode", .i64 _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
          | _, _ => .inr none
        | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
          match method, st.stack with
          | "composableLambdaInstance", lam :: _tracked :: .i32 key :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key (w9fToTag lam)) :: rest })
          | "rememberComposableLambda", _ch :: _comp :: lam :: _tracked :: .i32 key :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key (w9fToTag lam)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/ui/text/style/TextAlign" =>
          match method, st.stack with
          | "box-impl", .i32 code :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.textAlignBox code) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" =>
          match method, st.stack with
          | "getAllow", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Allow") :: rest })
          | "getClipboard", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Clipboard") :: rest })
          | "getClipboardWatchingOnboarding", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "ClipboardWatchingOnboarding") :: rest })
          | "getDisallow", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Disallow") :: rest })
          | "getPinned", _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Pinned") :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
          match method, st.stack with
          | "parameterizedStringResource", _ch :: _comp :: .ext (.paramStr s) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/SizeKt" =>
          match method, st.stack with
          | "fillMaxWidth$default", _obj :: _mask :: _frac :: m :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mod (.fillMaxWidth (w9fToMod m))) :: rest })
          | "height-3ABfNKs", .f32 dp :: m :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mod (.height (w9fToMod m) dp)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/PaddingKt" =>
          match method, st.stack with
          | "padding-3ABfNKs", .f32 dp :: m :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mod (.padAll (w9fToMod m) dp)) :: rest })
          | "padding-VpY3zN4$default", _obj :: _mask :: _vert :: .f32 horiz :: m :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mod (.padHoriz (w9fToMod m) horiz)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/RowScope" =>
          match method, st.stack with
          | "weight$default", _obj :: _mask :: _fill :: .f32 w :: m :: _rs :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mod (.weight (w9fToMod m) w)) :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/SpacerKt" =>
          match method, st.stack with
          | "Spacer", _ch :: _comp :: m :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [.spacer (w9fToMod m)] } })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/BoxKt" =>
          match method, st.stack with
          | "maybeCachedBoxMeasurePolicy", _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/ColumnKt" =>
          match method, st.stack with
          | "columnMeasurePolicy", _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/RowKt" =>
          match method, st.stack with
          | "rowMeasurePolicy", _ :: _ :: _ :: _ :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
          | _, _ => .inr none
        | "androidx/compose/foundation/layout/FlowLayoutKt" =>
          match method, st.stack with
          | "FlowRow", _dm :: _ch :: _comp :: content :: _ml :: _mi :: _ia :: _va :: .ext (.arrangement sp) :: m :: rest =>
            let ev := W9FEvent.flowRow (w9fToMod m) sp (w9fToTag content)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/material3/TextKt" =>
          match method, st.stack with
          | "Text-Nvy7gAk",
            _dm :: _ch1 :: _ch0 :: _comp :: style :: _ol :: _minL :: _maxL :: _sw :: _ov :: _lh ::
            ta :: _td :: _ls :: _ff :: _fw :: _fs :: _fSz :: _as :: _col :: m :: .str txt :: rest =>
            let alignCode := match ta with | .ext (.textAlignBox c) => c | _ => 0
            let isTM := match style with | .ext (.textStyle b) => b | _ => false
            let ev := W9FEvent.text txt (w9fToMod m) alignCode isTM
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/material3/ProgressIndicatorKt" =>
          match method, st.stack with
          | "LinearProgressIndicator-rIrjwxo", _dm :: _ch :: _comp :: _g :: _c :: _tc :: _col :: m :: rest =>
            let ev := W9FEvent.linearProgress (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/material3/DividerKt" =>
          match method, st.stack with
          | "HorizontalDivider-9IZ8Weo", _dm :: _ch :: _comp :: _col :: _th :: m :: rest =>
            let ev := W9FEvent.horizontalDivider (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/material3/ButtonKt" =>
          match method, st.stack with
          | "OutlinedButton",
            _dm :: _ch :: _comp :: content :: _in :: _pd :: _bd :: _el :: _co :: _sh :: _en :: _m :: onClick :: rest =>
            let ev := W9FEvent.outlinedButton (w9fObjClassName st.jvmHeap onClick) (w9fToTag content)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | "Button",
            _dm :: _ch :: _comp :: content :: _in :: _pd :: _bd :: _el :: _co :: _sh :: _en :: _m :: onClick :: rest =>
            let ev := W9FEvent.button (w9fObjClassName st.jvmHeap onClick) (w9fToTag content)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/animation/core/AnimationSpecKt" =>
          match method, st.stack with
          | "tween$default", _obj :: _mask :: _easing :: .i32 delay :: .i32 dur :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.tweenSpec dur delay) :: rest })
          | _, _ => .inr none
        | "androidx/compose/animation/EnterExitTransitionKt" =>
          match method, st.stack with
          | "fadeIn$default", _obj :: _mask :: _alpha :: spec :: rest =>
            let (d, dl) := match spec with | .ext (.tweenSpec dur delay) => (dur, delay) | _ => (0, 0)
            .inl (some { st with pc := st.pc + 1, stack := .ext (.enterTrans d dl) :: rest })
          | "fadeOut$default", _obj :: _mask :: _alpha :: spec :: rest =>
            let (d, dl) := match spec with | .ext (.tweenSpec dur delay) => (dur, delay) | _ => (0, 0)
            .inl (some { st with pc := st.pc + 1, stack := .ext (.exitTrans d dl) :: rest })
          | _, _ => .inr none
        | "androidx/compose/animation/AnimatedContentKt" =>
          match method, st.stack with
          | "togetherWith", .ext (.exitTrans od odl) :: .ext (.enterTrans id_ idl) :: rest =>
            let ct : W9FContentTransform := { inDur := id_, inDelay := idl, outDur := od, outDelay := odl }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.contentTransform ct) :: rest })
          | "AnimatedContent",
            _dm :: _ch :: _comp :: content :: contentKey :: _lbl :: _al :: transSpec :: m :: target :: rest =>
            let tTag := match target with
              | .ext .stateDisabled => "Disabled"
              | .ext (.stateEnabled _) => "Enabled"
              | .ext (.stateOnboarding _) => "Onboarding"
              | .ext (.valList _) => "List"
              | _ => "Other"
            let ev := W9FEvent.animatedContent tTag (w9fToMod m) (w9fToTag transSpec)
              (w9fToTag contentKey) (w9fToTag content)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/animation/AnimatedVisibilityKt" =>
          match method, st.stack with
          | "AnimatedVisibility",
            _dm :: _ch :: _comp :: content :: _lbl :: _ex :: _en :: _m :: .i32 vis :: .ext .columnScope :: rest =>
            let ev := W9FEvent.animatedVisibility true (vis != 0) (w9fToTag content)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | "AnimatedVisibility",
            _dm :: _ch :: _comp :: content :: _lbl :: _ex :: _en :: _m :: .i32 vis :: rest =>
            let ev := W9FEvent.animatedVisibility false (vis != 0) (w9fToTag content)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/animation/SharedTransitionScopeKt" =>
          match method, st.stack with
          | "SharedTransitionLayout", _dm :: _ch :: _comp :: content :: m :: rest =>
            let ev := W9FEvent.sharedTransitionLayout (w9fToMod m) (w9fToTag content)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "androidx/compose/animation/SharedTransitionScope" =>
          match method, st.stack with
          | "sharedElement$default",
            _obj :: _mask :: _cl :: _z :: _ro :: _ph :: _bt :: _as :: .ext (.sharedContentState uid) :: m :: _sts :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.mod (.sharedElem (w9fToMod m) uid)) :: rest })
          | _, _ => .inr none
        | "kotlin/collections/CollectionsKt" =>
          match method, st.stack with
          | "collectionSizeOrDefault", .i32 defVal :: listVal :: rest =>
            let sz := match w9fListElems st.heap listVal with
              | some xs => UInt32.ofNat xs.length
              | none => defVal
            .inl (some { st with pc := st.pc + 1, stack := .i32 sz :: rest })
          | "getOrNull", .i32 idx :: listVal :: rest =>
            let elem := match w9fListElems st.heap listVal with
              | some xs => (xs[idx.toNat]?).getD .null
              | none => .null
            .inl (some { st with pc := st.pc + 1, stack := elem :: rest })
          | "firstOrNull", listVal :: rest =>
            let elem := match w9fListElems st.heap listVal with
              | some (x :: _) => x
              | _ => .null
            .inl (some { st with pc := st.pc + 1, stack := elem :: rest })
          | "listOf", elem :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valList [elem]) :: rest })
          | "drop", .i32 n :: listVal :: rest =>
            let dropped := match w9fListElems st.heap listVal with
              | some xs => xs.drop n.toNat
              | none => []
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valList dropped) :: rest })
          | "chunked", _lam :: .i32 _sz :: listVal :: rest =>
            let chunks := match w9fListElems st.heap listVal with
              | some xs => w9fChunk2Padded xs
              | none => []
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valList chunks) :: rest })
          | "plus", listB :: listA :: rest =>
            let xsA := (w9fListElems st.heap listA).getD []
            let xsB := (w9fListElems st.heap listB).getD []
            .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (xsA ++ xsB)) :: rest })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingSectionKt" =>
          match method, st.stack with
          | "ClipboardWatchingSection", _dm :: _ch :: _comp :: m :: sVal :: .ext (.previewCtx cid) :: rest =>
            let ev := W9FEvent.callSection cid (w9fToWatchingState sVal) (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | "ClipboardWatchingEnabled", _dm :: _ch :: _comp :: m :: .ext (.stateEnabled d) :: .ext (.previewCtx cid) :: rest =>
            let ev := W9FEvent.callEnabled cid d.id (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | "ClipboardWatchingOnboarding", _dm :: _ch :: _comp :: m :: .ext (.stateOnboarding sid) :: rest =>
            let ev := W9FEvent.callOnboarding sid (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | "ClipboardPreviewHistory", _dm :: _ch :: _comp :: m :: .i32 useSh :: lVal :: .ext (.previewCtx cid) :: rest =>
            let cnt := ((w9fListElems st.heap lVal).getD []).length
            let ev := W9FEvent.callHistory cid cnt (useSh != 0) (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | "PinnedClipboardPreviews", _dm :: _ch :: _comp :: m :: .i32 useSh :: lVal :: .ext (.previewCtx cid) :: rest =>
            let cnt := ((w9fListElems st.heap lVal).getD []).length
            let ev := W9FEvent.callPinned cid cnt (useSh != 0) (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/app/action/__GENERATED__CALLABLES__Kt" =>
          match method, st.stack with
          | "ClipboardCellStatePreview",
            _ch :: _comp :: m :: onView :: onPin :: onPaste :: .i32 isPin :: .ext (.deserResult did) ::
            .ext (.previewCtx cid) :: rest =>
            let ev := W9FEvent.callCellPreview cid did (isPin != 0)
              (w9fObjClassName st.jvmHeap onPaste) (w9fObjClassName st.jvmHeap onPin)
              (w9fObjClassName st.jvmHeap onView) (w9fToMod m)
            .inl (some { st with pc := st.pc + 1, stack := rest,
                                 heap := { st.heap with events := st.heap.events ++ [ev] } })
          | _, _ => .inr none
        | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, st.stack with
      | "getEmpty", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
      match st.stack with
      | _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeFn :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/Arrangement" =>
      match method, st.stack with
      | "getTop", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement (Float32.ofBits 0)) :: rest })
      | "getStart", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement (Float32.ofBits 0)) :: rest })
      | "spacedBy-D5KLDUw", _align :: .f32 sp :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement sp) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/Alignment$Companion" =>
      match st.stack with
      | _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .alignment :: rest })
      | _ => .inr none
    | "androidx/compose/material3/MaterialTheme" =>
      match method, st.stack with
      | "getTypography", _ch :: _comp :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .typography :: rest })
      | _, _ => .inr none
    | "androidx/compose/material3/Typography" =>
      match method, st.stack with
      | "getTitleMedium", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.textStyle true) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/text/style/TextAlign$Companion" =>
      match method, st.stack with
      | "getCenter-e0LSkKk", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 3 :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ComposableSingletons$ClipboardWatchingSectionKt" =>
      match method, st.stack with
      | "getLambda$988800791$ComposeLife_ui_app", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 988800791 "singleton_loading") :: rest })
      | "getLambda$220485213$ComposeLife_ui_app", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 220485213 "singleton_pinnedHeader") :: rest })
      | "getLambda$1118512646$ComposeLife_ui_app", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 1118512646 "singleton_pinnedDivider") :: rest })
      | "getLambda$-642077790$ComposeLife_ui_app", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 3652889506 "singleton_disallow") :: rest })
      | "getLambda$1125591456$ComposeLife_ui_app", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 1125591456 "singleton_allow") :: rest })
      | _, _ => .inr none
    | "java/util/ArrayList" =>
      match method, st.stack with
      | "add", elem :: .ext (.arrayList id) :: rest =>
        let xs := (st.heap.arrayLists[id]?).getD []
        let lists' := w9fSetAt st.heap.arrayLists id (xs ++ [elem])
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest,
                             heap := { st.heap with arrayLists := lists' } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest,
                             heap := { st.heap with startedGroups := st.heap.startedGroups ++ [key] } })
      | "startReplaceGroup", .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with replaceGroups := st.heap.replaceGroups ++ [key] } })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "startMovableGroup", keyVal :: .i32 _grp :: .ext .composer :: rest =>
        let k := match keyVal with
          | .ext (.uuid u) => u
          | .ext (.arrayList id) => ((st.heap.arrayLists[id]?).getD []).length + 1000
          | _ => 0
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with movableKeys := st.heap.movableKeys ++ [k] } })
      | "endMovableGroup", .ext .composer :: rest =>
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
        let ret := if st.heap.rememberCacheHit then .ext (.lam "cached") else .ext .composerEmpty
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "startReusableNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getInserting", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | "createNode", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with nodesCreated := st.heap.nodesCreated + 1 } })
      | "useNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with nodesUsed := st.heap.nodesUsed + 1 } })
      | "endNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, st.stack with
      | "updateScope", .ext (.recomposeLam kind ch dm) :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes ++ [(kind, ch, dm)] } })
      | _, _ => .inr none
    | "androidx/compose/ui/Modifier" =>
      match method, st.stack with
      | "then", rhs :: lhs :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.mod (.seq (w9fToMod lhs) (w9fToMod rhs))) :: rest })
      | _, _ => .inr none
    | "androidx/compose/animation/SharedTransitionScope" =>
      match method, st.stack with
      | "rememberSharedContentState", _ch :: _comp :: .ext (.uuid uid) :: _sts :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sharedContentState uid) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled" =>
      match method, st.stack with
      | "isLoading", .ext (.stateEnabled d) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if d.isLoading then 1 else 0) :: rest })
      | "getUseSharedElementForCellStatePreviews", .ext (.stateEnabled d) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if d.useSharedElement then 1 else 0) :: rest })
      | "getClipboardPreviewStates", .ext (.stateEnabled d) :: rest =>
        let xs := d.history.map (fun it => .ext (.historyItem it))
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList xs) :: rest })
      | "getPinnedClipboardPreviewStates", .ext (.stateEnabled d) :: rest =>
        let xs := d.pinned.map (fun it => .ext (.pinnedItem it))
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList xs) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$Onboarding" =>
      match method, st.stack with
      | "onDisallowClipboardWatching", .ext (.stateOnboarding sid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbOnboardingDisallow sid] } })
      | "onAllowClipboardWatching", .ext (.stateOnboarding sid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbOnboardingAllow sid] } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/PinnedClipboardPreviewState" =>
      match method, st.stack with
      | "getId", .ext (.pinnedItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid it.id) :: rest })
      | "getDeserializationResult", .ext (.pinnedItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deserResult it.deserId) :: rest })
      | "onPaste", .ext (.pinnedItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbPinnedPaste it.id] } })
      | "onUnpin", .ext (.pinnedItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbPinnedUnpin it.id] } })
      | "onViewDeserializationInfo", .ext (.pinnedItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbPinnedViewInfo it.id] } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/action/ClipboardPreviewState" =>
      match method, st.stack with
      | "getId", .ext (.historyItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid it.id) :: rest })
      | "getDeserializationResult", .ext (.historyItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.deserResult it.deserId) :: rest })
      | "isPinned", .ext (.historyItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if it.isPinned then 1 else 0) :: rest })
      | "onPaste", .ext (.historyItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbHistoryPaste it.id] } })
      | "onPinChanged", .ext (.historyItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbHistoryPinChanged it.id] } })
      | "onViewDeserializationInfo", .ext (.historyItem it) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with events := st.heap.events ++ [.cbHistoryViewInfo it.id] } })
      | _, _ => .inr none
    | "java/lang/Iterable" =>
      match method, st.stack with
      | "iterator", listVal :: rest =>
        let xs := (w9fListElems st.heap listVal).getD []
        let itId := st.heap.iterators.length
        .inl (some { st with pc := st.pc + 1, stack := .ext (.iterator itId) :: rest,
                             heap := { st.heap with iterators := st.heap.iterators ++ [xs] } })
      | _, _ => .inr none
    | "java/util/Iterator" =>
      match method, st.stack with
      | "hasNext", .ext (.iterator itId) :: rest =>
        let has := !((st.heap.iterators[itId]?).getD []).isEmpty
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if has then 1 else 0) :: rest })
      | "next", .ext (.iterator itId) :: rest =>
        match (st.heap.iterators[itId]?).getD [] with
        | x :: tl =>
          let its' := w9fSetAt st.heap.iterators itId tl
          .inl (some { st with pc := st.pc + 1, stack := x :: rest,
                               heap := { st.heap with iterators := its' } })
        | [] => .inr none
      | _, _ => .inr none
    | "java/util/Collection" =>
      match method, st.stack with
      | "isEmpty", listVal :: rest =>
        let empty := ((w9fListElems st.heap listVal).getD []).isEmpty
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if empty then 1 else 0) :: rest })
      | "add", elem :: .ext (.arrayList id) :: rest =>
        let xs := (st.heap.arrayLists[id]?).getD []
        let lists' := w9fSetAt st.heap.arrayLists id (xs ++ [elem])
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest,
                             heap := { st.heap with arrayLists := lists' } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic := w9fCwStepInvokeDynamic

private def w9fRunUnit (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × W9FCwVal)) (st : W9FCwState) (rest : List W9FCwVal) :
    Option W9FCwState ⊕ Option W9FCwVal :=
  match Jvm.runJvmResFast w9fCwHooks0 fuel prog 0 prog (w9fCwInitState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Level-1 hooks: dispatch bridge `invoke()Object` → real `invoke()V` progs, `<clinit>` → real `<init>` prog,
    and recomposition lambdas → real top-level composable progs. -/
private def w9fCwHooks1 : Jvm.JvmHooks W9FCwsExt W9FCwsHeap :=
  { w9fCwHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if cls == w9fClsSingletons && method == "<init>" then
        match st.stack with
        | recv :: rest =>
          w9fRunUnit 20 ComposableSingletons_ClipboardWatchingSectionKt_init_prog [(0, recv)] st rest
        | _ => .inr none
      else
        w9fCwHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      if method == "invoke" then
        match st.stack with
        | recv :: rest =>
          if cls == w9fClsHistPaste then
            w9fRunUnit 20 ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_1_1_invoke_prog
              [(0, recv)] st rest
          else if cls == w9fClsHistPin then
            w9fRunUnit 20 ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_2_1_invoke_prog
              [(0, recv)] st rest
          else if cls == w9fClsHistView then
            w9fRunUnit 20 ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_3_1_invoke_prog
              [(0, recv)] st rest
          else if cls == w9fClsOnbDisallow then
            w9fRunUnit 20 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_1_1_invoke_prog
              [(0, recv)] st rest
          else if cls == w9fClsOnbAllow then
            w9fRunUnit 20 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_2_1_invoke_prog
              [(0, recv)] st rest
          else if cls == w9fClsPinPaste then
            w9fRunUnit 20 ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_1_1_invoke_prog
              [(0, recv)] st rest
          else if cls == w9fClsPinUnpin then
            w9fRunUnit 20 ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_2_1_invoke_prog
              [(0, recv)] st rest
          else if cls == w9fClsPinView then
            w9fRunUnit 20 ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_3_1_invoke_prog
              [(0, recv)] st rest
          else
            w9fCwHooks0.stepInvokeVirtual st cls method desc
        | _ => .inr none
      else
        w9fCwHooks0.stepInvokeVirtual st cls method desc }

private def w9fHeap1 (cls : String) (recv : W9FCwVal := .null) : Jvm.JvmHeap W9FCwsExt :=
  { objects := #[.instance cls (if recv.isNull then [] else [("receiver", recv)])] }

/-! ============================================================================
    Group A — `ComposableSingletons$ClipboardWatchingSectionKt` (12 progs)
    ============================================================================ -/

theorem w9f_composableSingletons_clinit_and_init_equiv :
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 10 ComposableSingletons_ClipboardWatchingSectionKt_init_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsSingletons)) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 30 ComposableSingletons_ClipboardWatchingSectionKt_clinit_prog
        (w9fCwInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9fClsSingletons "INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

theorem w9f_composableSingletons_getters_cold_and_warm_equiv :
    let cached : W9FCwVal := .ext (.composableLam 42 "pre_cached")
    let jhWarm (f : String) : Jvm.JvmHeap W9FCwsExt :=
      Jvm.JvmHeap.setStatic {} w9fClsSingletons f cached
    -- 1. getLambda$988800791 (LinearProgressIndicator)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_988800791_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)]) =
        some (.ext (.composableLam 988800791 "singleton_loading"), endSt) ∧
      endSt.jvmHeap.getStatic? w9fClsSingletons "lambda$988800791" =
        some (.ext (.composableLam 988800791 "singleton_loading"))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_988800791_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)] {} (jhWarm "lambda$988800791")) =
        some (cached, endSt)) ∧
    -- 2. getLambda$220485213 (Pinned Text)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_220485213_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)]) =
        some (.ext (.composableLam 220485213 "singleton_pinnedHeader"), endSt) ∧
      endSt.jvmHeap.getStatic? w9fClsSingletons "lambda$220485213" =
        some (.ext (.composableLam 220485213 "singleton_pinnedHeader"))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_220485213_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)] {} (jhWarm "lambda$220485213")) =
        some (cached, endSt)) ∧
    -- 3. getLambda$1118512646 (HorizontalDivider)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_1118512646_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)]) =
        some (.ext (.composableLam 1118512646 "singleton_pinnedDivider"), endSt) ∧
      endSt.jvmHeap.getStatic? w9fClsSingletons "lambda$1118512646" =
        some (.ext (.composableLam 1118512646 "singleton_pinnedDivider"))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_1118512646_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)] {} (jhWarm "lambda$1118512646")) =
        some (cached, endSt)) ∧
    -- 4. getLambda$-642077790 (Disallow Text)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda__642077790_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)]) =
        some (.ext (.composableLam 3652889506 "singleton_disallow"), endSt) ∧
      endSt.jvmHeap.getStatic? w9fClsSingletons "lambda$-642077790" =
        some (.ext (.composableLam 3652889506 "singleton_disallow"))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda__642077790_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)] {} (jhWarm "lambda$-642077790")) =
        some (cached, endSt)) ∧
    -- 5. getLambda$1125591456 (Allow Text)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_1125591456_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)]) =
        some (.ext (.composableLam 1125591456 "singleton_allow"), endSt) ∧
      endSt.jvmHeap.getStatic? w9fClsSingletons "lambda$1125591456" =
        some (.ext (.composableLam 1125591456 "singleton_allow"))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 25
        ComposableSingletons_ClipboardWatchingSectionKt_getLambda_1125591456_ComposeLife_ui_app_prog
        (w9fCwInitState [(0, .ext .singletonsInst)] {} (jhWarm "lambda$1125591456")) =
        some (cached, endSt)) := by
  jvm_prove

theorem w9f_composableSingletons_lambdas_equiv (active : Bool) :
    let changed : UInt32 := if active then 0 else 16
    let animSlots : List (Nat × W9FCwVal) := [(0, .ext .animVisScope), (1, .ext .composer), (2, .i32 changed)]
    let rowSlots : List (Nat × W9FCwVal) := [(0, .ext .rowScope), (1, .ext .composer), (2, .i32 changed)]
    let dp16 : Float32 := Jvm.i32ToFloat32 16
    let mod16 : W9FMod := .padAll (.fillMaxWidth .companion) dp16
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 80
        ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_988800791__lambda_0_prog
        (w9fCwInitState animSlots) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.events = (if active then [.linearProgress (.fillMaxWidth .companion)] else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 110
        ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_220485213__lambda_0_prog
        (w9fCwInitState animSlots) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.events = (if active then [.text "Pinned" mod16 0 true] else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 80
        ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1118512646__lambda_0_prog
        (w9fCwInitState animSlots) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.events = (if active then [.horizontalDivider mod16] else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 90
        ComposableSingletons_ClipboardWatchingSectionKt__get_lambda__642077790__lambda_0_prog
        (w9fCwInitState rowSlots) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.events = (if active then [.text "Disallow" .nullMod 0 false] else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 90
        ComposableSingletons_ClipboardWatchingSectionKt__get_lambda_1125591456__lambda_0_prog
        (w9fCwInitState rowSlots) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.events = (if active then [.text "Allow" .nullMod 0 false] else [])) := by
  cases active <;> jvm_prove

/-! ============================================================================
    Group B — 8 Inner Method-Reference Classes (24 progs)
    ============================================================================ -/

theorem w9f_history_callback_classes_equiv (itemId deserId : Nat) (isPinned : Bool) :
    let item : W9FHistoryItem := { id := itemId, deserId := deserId, isPinned := isPinned }
    let recv : W9FCwVal := .ext (.historyItem item)
    -- 1. ClipboardPreviewHistory$...$1$1 (onPaste)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_1_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsHistPaste)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_1_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsHistPaste recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbHistoryPaste itemId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_1_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsHistPaste recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbHistoryPaste itemId]) ∧
    -- 2. ClipboardPreviewHistory$...$2$1 (onPinChanged)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_2_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsHistPin)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_2_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsHistPin recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbHistoryPinChanged itemId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_2_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsHistPin recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbHistoryPinChanged itemId]) ∧
    -- 3. ClipboardPreviewHistory$...$3$1 (onViewDeserializationInfo)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_3_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsHistView)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_3_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsHistView recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbHistoryViewInfo itemId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_ClipboardPreviewHistory_1_3_2_1_1_1_3_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsHistView recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbHistoryViewInfo itemId]) := by
  jvm_prove

theorem w9f_onboarding_callback_classes_equiv (stateId : Nat) :
    let recv : W9FCwVal := .ext (.stateOnboarding stateId)
    -- 4. ClipboardWatchingOnboarding$1$1$1$1 (onDisallowClipboardWatching)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_1_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsOnbDisallow)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_1_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsOnbDisallow recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbOnboardingDisallow stateId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_1_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsOnbDisallow recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbOnboardingDisallow stateId]) ∧
    -- 5. ClipboardWatchingOnboarding$1$1$2$1 (onAllowClipboardWatching)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_2_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsOnbAllow)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_2_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsOnbAllow recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbOnboardingAllow stateId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_1_1_2_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsOnbAllow recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbOnboardingAllow stateId]) := by
  jvm_prove

theorem w9f_pinned_callback_classes_equiv (itemId deserId : Nat) :
    let item : W9FPinnedItem := { id := itemId, deserId := deserId }
    let recv : W9FCwVal := .ext (.pinnedItem item)
    -- 6. PinnedClipboardPreviews$...$1$1 (onPaste)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_1_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsPinPaste)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_1_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsPinPaste recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbPinnedPaste itemId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_1_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsPinPaste recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbPinnedPaste itemId]) ∧
    -- 7. PinnedClipboardPreviews$...$2$1 (onUnpin)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_2_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsPinUnpin)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_2_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsPinUnpin recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbPinnedUnpin itemId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_2_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsPinUnpin recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbPinnedUnpin itemId]) ∧
    -- 8. PinnedClipboardPreviews$...$3$1 (onViewDeserializationInfo)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_3_1_init_prog
        (w9fCwInitState [(0, .heapRef 0), (1, recv)] {} (w9fHeap1 w9fClsPinView)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some recv) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_3_1_invoke_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsPinView recv)) = some (.unit, endSt) ∧
      endSt.heap.events = [.cbPinnedViewInfo itemId]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks1 20
        ClipboardWatchingSectionKt_PinnedClipboardPreviews_1_3_1_1_1_1_3_1_invoke_1_prog
        (w9fCwInitState [(0, .heapRef 0)] {} (w9fHeap1 w9fClsPinView recv)) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.cbPinnedViewInfo itemId]) := by
  jvm_prove

/-! ============================================================================
    Group C — `ClipboardWatchingSection` + 4 lambdas (5 progs)
    ============================================================================ -/

theorem w9f_clipboardWatchingSection_equiv
    (cid : Nat) (paramChanged useDefaultMod rememberCacheHit returnNullScope : Bool) :
    let hp0 : W9FCwsHeap := {
      paramChanged := paramChanged
      returnNullScope := returnNullScope
      rememberCacheHit := rememberCacheHit
    }
    let defMask : UInt32 := if useDefaultMod then 2 else 0
    let initMod : W9FCwVal := if useDefaultMod then .null else .ext (.mod (.custom 7))
    let expectedMod : W9FMod := if useDefaultMod then .companion else .custom 7
    let slots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .ext .stateDisabled), (2, initMod),
       (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]
    ∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 300 ClipboardWatchingSectionKt_ClipboardWatchingSection_prog
        (w9fCwInitState slots hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1239834559] ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.events =
        (if paramChanged then
          [.animatedContent "Disabled" expectedMod
            (if rememberCacheHit then "cached" else "secTransSpec")
            (if rememberCacheHit then "cached" else "secContentKey")
            "secBody"]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, 0, defMask)]) := by
  cases paramChanged <;> cases useDefaultMod <;> cases rememberCacheHit <;> cases returnNullScope <;> jvm_prove

theorem w9f_clipboardWatchingSection_lambdas_equiv
    (cid stateId : Nat) (active : Bool) :
    let enData : W9FEnabledData := {
      id := stateId, isLoading := false, useSharedElement := false, history := [], pinned := []
    }
    let ch : UInt32 := if active then 0 else 144
    -- lambda_0_0: transitionSpec = fadeIn(tween(220, 90)) togetherWith fadeOut(tween(90, 0))
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 40 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_0_0_prog
        (w9fCwInitState [(0, .ext .animContentScope)]) =
        some (.ext (.contentTransform { inDur := 220, inDelay := 90, outDur := 90, outDelay := 0 }), endSt)) ∧
    -- lambda_1_0: contentKey maps Disabled => 0, Enabled => 1, Onboarding => 2
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 40 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_1_0_prog
        (w9fCwInitState [(0, .ext .stateDisabled)]) = some (.boxedInt 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 40 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_1_0_prog
        (w9fCwInitState [(0, .ext (.stateEnabled enData))]) = some (.boxedInt 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 40 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_1_0_prog
        (w9fCwInitState [(0, .ext (.stateOnboarding stateId))]) = some (.boxedInt 2, endSt)) ∧
    -- lambda_2: AnimatedContent body dispatches Disabled / Enabled / Onboarding (and skips when inactive)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 180 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_2_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .ext .animContentScope),
                       (2, .ext .stateDisabled), (3, .ext .composer), (4, .i32 ch)]
                      { paramChanged := active }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.replaceGroups = (if active then [408203746] else []) ∧
      endSt.heap.events = []) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 180 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_2_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .ext .animContentScope),
                       (2, .ext (.stateEnabled enData)), (3, .ext .composer), (4, .i32 ch)]
                      { paramChanged := active }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.replaceGroups = (if active then [4064454975] else []) ∧
      endSt.heap.events = (if active then [.callEnabled cid stateId .nullMod] else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 180 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_2_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .ext .animContentScope),
                       (2, .ext (.stateOnboarding stateId)), (3, .ext .composer), (4, .i32 ch)]
                      { paramChanged := active }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.replaceGroups = (if active then [4064577084] else []) ∧
      endSt.heap.events = (if active then [.callOnboarding stateId .nullMod] else [])) ∧
    -- lambda_3: recomposition lambda invokes ClipboardWatchingSection
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 30 ClipboardWatchingSectionKt_ClipboardWatchingSection_lambda_3_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .ext (.stateOnboarding stateId)),
                       (2, .ext (.mod (.custom 3))), (3, .i32 0), (4, .i32 0),
                       (5, .ext .composer), (6, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.callSection cid (.onboarding stateId) (.custom 3)]) := by
  cases active <;> jvm_prove

/-! ============================================================================
    Group D — `ClipboardWatchingEnabled` + recomposition lambda (2 progs)
    ============================================================================ -/

theorem w9f_clipboardWatchingEnabled_active_loading_pinned_equiv
    (cid stateId : Nat) (isLoading hasPinned : Bool) :
    let pinnedList : List W9FPinnedItem := if hasPinned then [{ id := 10, deserId := 100 }] else []
    let histList : List W9FHistoryItem := [{ id := 20, deserId := 200, isPinned := false }]
    let enData : W9FEnabledData := {
      id := stateId
      isLoading := isLoading
      useSharedElement := false
      history := histList
      pinned := pinnedList
    }
    let hp0 : W9FCwsHeap := { paramChanged := true, inserting := false, returnNullScope := false }
    let dp16 : Float32 := Jvm.i32ToFloat32 16
    let mod16 : W9FMod := .padAll (.fillMaxWidth .companion) dp16
    let slots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .ext (.stateEnabled enData)), (2, .null),
       (3, .ext .composer), (4, .i32 0), (5, .i32 2)]
    ∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 700 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
        (w9fCwInitState slots hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2731469547] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.nodesCreated = 0 ∧
      endSt.heap.nodesUsed = 2 ∧
      endSt.heap.events = [
        .text "Clipboard" mod16 0 true,
        .animatedVisibility false isLoading "singleton_loading",
        .callHistory cid 1 false .nullMod,
        .horizontalDivider mod16,
        .animatedVisibility true hasPinned "singleton_pinnedHeader",
        .callPinned cid (if hasPinned then 1 else 0) false .nullMod,
        .animatedVisibility true hasPinned "singleton_pinnedDivider"
      ] ∧
      endSt.heap.updatedScopes = [(2, 0, 2)] := by
  cases isLoading <;> cases hasPinned <;> jvm_prove

theorem w9f_clipboardWatchingEnabled_active_shared_inserting_equiv
    (cid stateId : Nat) (useSharedElement inserting : Bool) :
    let pinnedList : List W9FPinnedItem := [{ id := 10, deserId := 100 }]
    let histList : List W9FHistoryItem := [{ id := 20, deserId := 200, isPinned := true }]
    let enData : W9FEnabledData := {
      id := stateId
      isLoading := true
      useSharedElement := useSharedElement
      history := histList
      pinned := pinnedList
    }
    let hp0 : W9FCwsHeap := { paramChanged := true, inserting := inserting, returnNullScope := false }
    let dp16 : Float32 := Jvm.i32ToFloat32 16
    let mod16 : W9FMod := .padAll (.fillMaxWidth .companion) dp16
    let slots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .ext (.stateEnabled enData)), (2, .null),
       (3, .ext .composer), (4, .i32 0), (5, .i32 2)]
    ∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 700 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
        (w9fCwInitState slots hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2731469547] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.nodesCreated = (if inserting then 2 else 0) ∧
      endSt.heap.nodesUsed = (if inserting then 0 else 2) ∧
      endSt.heap.events = [
        .text "Clipboard" mod16 0 true,
        .animatedVisibility false true "singleton_loading",
        .callHistory cid 1 useSharedElement .nullMod,
        .horizontalDivider mod16,
        .animatedVisibility true true "singleton_pinnedHeader",
        .callPinned cid 1 useSharedElement .nullMod,
        .animatedVisibility true true "singleton_pinnedDivider"
      ] ∧
      endSt.heap.updatedScopes = [(2, 0, 2)] := by
  cases useSharedElement <;> cases inserting <;> jvm_prove

theorem w9f_clipboardWatchingEnabled_skip_and_recompose_equiv (cid stateId : Nat) :
    let enData : W9FEnabledData := {
      id := stateId, isLoading := false, useSharedElement := false, history := [], pinned := []
    }
    let skipSlots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .ext (.stateEnabled enData)), (2, .ext (.mod (.custom 4))),
       (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
    let lamSlots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .ext (.stateEnabled enData)), (2, .ext (.mod (.custom 4))),
       (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 200 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_prog
        (w9fCwInitState skipSlots { paramChanged := false, returnNullScope := true }) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2731469547] ∧
      endSt.heap.skippedGroups = 1 ∧
      endSt.heap.events = [] ∧
      endSt.heap.updatedScopes = []) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 30 ClipboardWatchingSectionKt_ClipboardWatchingEnabled_lambda_1_prog
        (w9fCwInitState lamSlots) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.callEnabled cid stateId (.custom 4)]) := by
  jvm_prove

/-! ============================================================================
    Group E — `ClipboardWatchingOnboarding` + 2 lambdas (3 progs)
    ============================================================================ -/

theorem w9f_clipboardWatchingOnboarding_equiv
    (stateId : Nat) (paramChanged useDefaultMod inserting returnNullScope : Bool) :
    let hp0 : W9FCwsHeap := {
      paramChanged := paramChanged
      inserting := inserting
      returnNullScope := returnNullScope
    }
    let defMask : UInt32 := if useDefaultMod then 2 else 0
    let initMod : W9FCwVal := if useDefaultMod then .null else .ext (.mod (.custom 9))
    let dp16 : Float32 := Jvm.i32ToFloat32 16
    let dp8 : Float32 := Jvm.i32ToFloat32 8
    let dp24 : Float32 := Jvm.i32ToFloat32 24
    let slots : List (Nat × W9FCwVal) :=
      [(0, .ext (.stateOnboarding stateId)), (1, initMod), (2, .ext .composer), (3, .i32 0), (4, .i32 defMask)]
    let exec := paramChanged || inserting
    ∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 450 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_prog
        (w9fCwInitState slots hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1100922709] ∧
      endSt.heap.skippedGroups = (if exec then 0 else 1) ∧
      endSt.heap.nodesCreated = (if exec && inserting then 1 else 0) ∧
      endSt.heap.nodesUsed = (if exec && !inserting then 1 else 0) ∧
      endSt.heap.events =
        (if exec then [
          .text "ClipboardWatchingOnboarding" (.padHoriz .companion dp16) 3 false,
          .spacer (.height .companion dp8),
          .flowRow (.fillMaxWidth .companion) dp24 "onboardingFlowRowBody"
        ] else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, 0, defMask)]) := by
  cases paramChanged <;> cases useDefaultMod <;> cases inserting <;> cases returnNullScope <;> jvm_prove

theorem w9f_clipboardWatchingOnboarding_lambdas_equiv (stateId : Nat) (active : Bool) :
    let ch : UInt32 := if active then 0 else 16
    let flowSlots : List (Nat × W9FCwVal) :=
      [(0, .ext (.stateOnboarding stateId)), (1, .ext .flowRowScope), (2, .ext .composer), (3, .i32 ch)]
    let recomposeSlots : List (Nat × W9FCwVal) :=
      [(0, .ext (.stateOnboarding stateId)), (1, .ext (.mod (.custom 5))),
       (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 220 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_lambda_0_0_prog
        (w9fCwInitState flowSlots { paramChanged := true }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.events =
        (if active then [
          .outlinedButton w9fClsOnbDisallow "singleton_disallow",
          .button w9fClsOnbAllow "singleton_allow"
        ] else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 30 ClipboardWatchingSectionKt_ClipboardWatchingOnboarding_lambda_1_prog
        (w9fCwInitState recomposeSlots) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.callOnboarding stateId (.custom 5)]) := by
  cases active <;> jvm_prove

/-! ============================================================================
    Group F — `PinnedClipboardPreviews` + 6 lambdas (7 progs)
    ============================================================================ -/

theorem w9f_pinnedClipboardPreviews_entry_and_outer_equiv
    (cid : Nat) (paramChanged useDefaultMod returnNullScope : Bool) :
    let hp0 : W9FCwsHeap := { paramChanged := paramChanged, returnNullScope := returnNullScope }
    let defMask : UInt32 := if useDefaultMod then 4 else 0
    let initMod : W9FCwVal := if useDefaultMod then .null else .ext (.mod (.custom 11))
    let expectedMod : W9FMod := if useDefaultMod then .companion else .custom 11
    let slots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .ext (.valList [])), (2, .i32 1), (3, initMod),
       (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]
    let exec := paramChanged
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 220 ClipboardWatchingSectionKt_PinnedClipboardPreviews_prog
        (w9fCwInitState slots hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3364041278] ∧
      endSt.heap.skippedGroups = (if exec then 0 else 1) ∧
      endSt.heap.events = (if exec then [.sharedTransitionLayout expectedMod "pinnedSharedBody"] else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(4, 0, defMask)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 220 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_prog
        (w9fCwInitState [(0, .ext (.valList [])), (1, .ext (.previewCtx cid)), (2, .i32 1),
                       (3, .ext .sharedTransScope), (4, .ext .composer),
                       (5, .i32 (if paramChanged then 0 else 18))]
                      { paramChanged := paramChanged }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.events =
        (if paramChanged then
          [.animatedContent "List" .nullMod "pinnedTransSpec" "pinnedContentKey" "pinnedAnimBody"]
         else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 30 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_1_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .ext (.valList [])), (2, .i32 1),
                       (3, .ext (.mod (.custom 11))), (4, .i32 0), (5, .i32 0),
                       (6, .ext .composer), (7, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.callPinned cid 0 true (.custom 11)]) := by
  cases paramChanged <;> cases useDefaultMod <;> cases returnNullScope <;> jvm_prove

theorem w9f_pinnedClipboardPreviews_helper_lambdas_equiv (id1 id2 d1 d2 : Nat) :
    let p1 : W9FCwVal := .ext (.pinnedItem { id := id1, deserId := d1 })
    let p2 : W9FCwVal := .ext (.pinnedItem { id := id2, deserId := d2 })
    -- lambda_0_0_0: transitionSpec
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 40 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_0_0_prog
        (w9fCwInitState [(0, .ext .animContentScope)]) =
        some (.ext (.contentTransform { inDur := 220, inDelay := 90, outDur := 90, outDelay := 0 }), endSt)) ∧
    -- lambda_0_1_0: contentKey maps [p1, p2] => [uuid(id1), uuid(id2)]
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 140 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_1_0_prog
        (w9fCwInitState [(0, .ext (.valList [p1, p2]))]) = some (.ext (.arrayList 0), endSt) ∧
      endSt.heap.arrayLists[0]? = some [.ext (.uuid id1), .ext (.uuid id2)]) ∧
    -- lambda_0_2_0_0: chunk padding [p1] => [p1, null] and [p1, p2] => [p1, p2]
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 100 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_2_0_0_prog
        (w9fCwInitState [(0, .ext (.valList [p1]))]) = some (.ext (.arrayList 0), endSt) ∧
      endSt.heap.arrayLists[0]? = some [p1, .null]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 100 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_2_0_0_prog
        (w9fCwInitState [(0, .ext (.valList [p1, p2]))]) = some (.ext (.arrayList 0), endSt) ∧
      endSt.heap.arrayLists[0]? = some [p1, p2]) := by
  jvm_prove

theorem w9f_pinnedClipboardPreviews_body_skip_and_empty_equiv (cid : Nat) :
    -- Skipped path (shouldExecute = false)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 120 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_2_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .i32 0), (2, .ext .sharedTransScope),
                       (3, .ext .animContentScope), (4, .ext (.valList [])),
                       (5, .ext .composer), (6, .i32 146)]
                      { paramChanged := false }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧
      endSt.heap.events = []) ∧
    -- Active path with empty list: Column node only, 0 rows / previews / spacers
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 450 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_2_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .i32 0), (2, .ext .sharedTransScope),
                       (3, .ext .animContentScope), (4, .ext (.valList [])),
                       (5, .ext .composer), (6, .i32 0)]
                      { paramChanged := true }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.nodesUsed = 1 ∧
      endSt.heap.events = []) := by
  jvm_prove

theorem w9f_pinnedClipboardPreviews_body_singleton_equiv
    (cid itemId deserId : Nat) (useSharedElement : Bool) :
    let p1 : W9FCwVal := .ext (.pinnedItem { id := itemId, deserId := deserId })
    let w1f : Float32 := Float32.ofBits 1065353216
    let dp8 : Float32 := Jvm.i32ToFloat32 8
    let baseMod : W9FMod := .padAll (.weight .companion w1f) dp8
    let rhsMod : W9FMod := if useSharedElement then .sharedElem .companion itemId else .companion
    let expectedMod : W9FMod := .seq baseMod rhsMod
    let slots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .i32 (if useSharedElement then 1 else 0)),
       (2, .ext .sharedTransScope), (3, .ext .animContentScope), (4, .ext (.valList [p1])),
       (5, .ext .composer), (6, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 1100 ClipboardWatchingSectionKt_PinnedClipboardPreviews_lambda_0_2_prog
        (w9fCwInitState slots { paramChanged := true }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.nodesUsed = 2 ∧
      endSt.heap.movableKeys = [itemId] ∧
      endSt.heap.events = [
        .callCellPreview cid deserId true w9fClsPinPaste w9fClsPinUnpin w9fClsPinView expectedMod,
        .spacer (.weight .companion w1f)
      ] := by
  cases useSharedElement <;> jvm_prove

/-! ============================================================================
    Group G — `ClipboardPreviewHistory` + 6 lambdas (7 progs)
    ============================================================================ -/

theorem w9f_clipboardPreviewHistory_entry_and_outer_equiv
    (cid : Nat) (paramChanged useDefaultMod returnNullScope : Bool) :
    let hp0 : W9FCwsHeap := { paramChanged := paramChanged, returnNullScope := returnNullScope }
    let defMask : UInt32 := if useDefaultMod then 4 else 0
    let initMod : W9FCwVal := if useDefaultMod then .null else .ext (.mod (.custom 12))
    let expectedMod : W9FMod := if useDefaultMod then .companion else .custom 12
    let slots : List (Nat × W9FCwVal) :=
      [(0, .ext (.previewCtx cid)), (1, .ext (.valList [])), (2, .i32 0), (3, initMod),
       (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]
    let exec := paramChanged
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 220 ClipboardWatchingSectionKt_ClipboardPreviewHistory_prog
        (w9fCwInitState slots hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1597252215] ∧
      endSt.heap.skippedGroups = (if exec then 0 else 1) ∧
      endSt.heap.events = (if exec then [.sharedTransitionLayout expectedMod "historySharedBody"] else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(5, 0, defMask)])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 220 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_prog
        (w9fCwInitState [(0, .ext (.valList [])), (1, .i32 0), (2, .ext (.previewCtx cid)),
                       (3, .ext .sharedTransScope), (4, .ext .composer),
                       (5, .i32 (if paramChanged then 0 else 18))]
                      { paramChanged := paramChanged }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.events =
        (if paramChanged then
          [.animatedContent "List" .nullMod "historyTransSpec" "historyContentKey" "historyAnimBody"]
         else [])) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 30 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_1_prog
        (w9fCwInitState [(0, .ext (.previewCtx cid)), (1, .ext (.valList [])), (2, .i32 0),
                       (3, .ext (.mod (.custom 12))), (4, .i32 0), (5, .i32 0),
                       (6, .ext .composer), (7, .i32 0)]) = some (.ext .unitObj, endSt) ∧
      endSt.heap.events = [.callHistory cid 0 false (.custom 12)]) := by
  cases paramChanged <;> cases useDefaultMod <;> cases returnNullScope <;> jvm_prove

theorem w9f_clipboardPreviewHistory_helper_lambdas_equiv (id1 id2 d1 d2 : Nat) (pin1 pin2 : Bool) :
    let h1 : W9FCwVal := .ext (.historyItem { id := id1, deserId := d1, isPinned := pin1 })
    let h2 : W9FCwVal := .ext (.historyItem { id := id2, deserId := d2, isPinned := pin2 })
    -- lambda_0_0_0: transitionSpec
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 40 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_0_0_prog
        (w9fCwInitState [(0, .ext .animContentScope)]) =
        some (.ext (.contentTransform { inDur := 220, inDelay := 90, outDur := 90, outDelay := 0 }), endSt)) ∧
    -- lambda_0_1_0: contentKey maps [h1, h2] => [uuid(id1), uuid(id2)]
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 140 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_1_0_prog
        (w9fCwInitState [(0, .ext (.valList [h1, h2]))]) = some (.ext (.arrayList 0), endSt) ∧
      endSt.heap.arrayLists[0]? = some [.ext (.uuid id1), .ext (.uuid id2)]) ∧
    -- lambda_0_2_0_0: chunk padding [h1] => [h1, null] and [h1, h2] => [h1, h2]
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 100 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_2_0_0_prog
        (w9fCwInitState [(0, .ext (.valList [h1]))]) = some (.ext (.arrayList 0), endSt) ∧
      endSt.heap.arrayLists[0]? = some [h1, .null]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 100 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_2_0_0_prog
        (w9fCwInitState [(0, .ext (.valList [h1, h2]))]) = some (.ext (.arrayList 0), endSt) ∧
      endSt.heap.arrayLists[0]? = some [h1, h2]) := by
  jvm_prove

theorem w9f_clipboardPreviewHistory_body_skip_and_empty_equiv (cid : Nat) :
    let w1f : Float32 := Float32.ofBits 1065353216
    let dp8 : Float32 := Jvm.i32ToFloat32 8
    let dp160 : Float32 := Jvm.i32ToFloat32 160
    let spacerMod : W9FMod := .height (.padAll (.weight .companion w1f) dp8) dp160
    -- Skipped path
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 120 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_2_prog
        (w9fCwInitState [(0, .i32 0), (1, .ext .sharedTransScope), (2, .ext (.previewCtx cid)),
                       (3, .ext .animContentScope), (4, .ext (.valList [])),
                       (5, .ext .composer), (6, .i32 146)]
                      { paramChanged := false }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 1 ∧
      endSt.heap.events = []) ∧
    -- Active path with empty list: chunks = [[null]] => 1 Row with 1 placeholder Spacer(160.dp)
    (∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 950 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_2_prog
        (w9fCwInitState [(0, .i32 0), (1, .ext .sharedTransScope), (2, .ext (.previewCtx cid)),
                       (3, .ext .animContentScope), (4, .ext (.valList [])),
                       (5, .ext .composer), (6, .i32 0)]
                      { paramChanged := true }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.nodesUsed = 2 ∧
      endSt.heap.movableKeys = [1000] ∧
      endSt.heap.events = [.spacer spacerMod]) := by
  jvm_prove

theorem w9f_clipboardPreviewHistory_body_two_items_no_shared_equiv
    (cid id1 id2 d1 d2 : Nat) :
    let h1 : W9FCwVal := .ext (.historyItem { id := id1, deserId := d1, isPinned := true })
    let h2 : W9FCwVal := .ext (.historyItem { id := id2, deserId := d2, isPinned := false })
    let w1f : Float32 := Float32.ofBits 1065353216
    let dp8 : Float32 := Jvm.i32ToFloat32 8
    let dp160 : Float32 := Jvm.i32ToFloat32 160
    let baseMod : W9FMod := .padAll (.weight .companion w1f) dp8
    let itemMod : W9FMod := .seq baseMod .companion
    let spacerMod : W9FMod := .height (.padAll (.weight .companion w1f) dp8) dp160
    let slots : List (Nat × W9FCwVal) :=
      [(0, .i32 0), (1, .ext .sharedTransScope),
       (2, .ext (.previewCtx cid)), (3, .ext .animContentScope), (4, .ext (.valList [h1, h2])),
       (5, .ext .composer), (6, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 1800 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_2_prog
        (w9fCwInitState slots { paramChanged := true }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.nodesUsed = 3 ∧
      endSt.heap.movableKeys = [1002, id1, id2] ∧
      endSt.heap.events = [
        .callCellPreview cid d1 true w9fClsHistPaste w9fClsHistPin w9fClsHistView itemMod,
        .callCellPreview cid d2 false w9fClsHistPaste w9fClsHistPin w9fClsHistView itemMod,
        .spacer spacerMod
      ] := by
  jvm_prove

theorem w9f_clipboardPreviewHistory_body_two_items_shared_equiv
    (cid id1 id2 d1 d2 : Nat) :
    let h1 : W9FCwVal := .ext (.historyItem { id := id1, deserId := d1, isPinned := false })
    let h2 : W9FCwVal := .ext (.historyItem { id := id2, deserId := d2, isPinned := true })
    let w1f : Float32 := Float32.ofBits 1065353216
    let dp8 : Float32 := Jvm.i32ToFloat32 8
    let dp160 : Float32 := Jvm.i32ToFloat32 160
    let baseMod : W9FMod := .padAll (.weight .companion w1f) dp8
    let mod1 : W9FMod := .seq baseMod (.sharedElem .companion id1)
    let mod2 : W9FMod := .seq baseMod (.sharedElem .companion id2)
    let spacerMod : W9FMod := .height (.padAll (.weight .companion w1f) dp8) dp160
    let slots : List (Nat × W9FCwVal) :=
      [(0, .i32 1), (1, .ext .sharedTransScope),
       (2, .ext (.previewCtx cid)), (3, .ext .animContentScope), (4, .ext (.valList [h1, h2])),
       (5, .ext .composer), (6, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9fCwHooks0 1800 ClipboardWatchingSectionKt_ClipboardPreviewHistory_lambda_0_2_prog
        (w9fCwInitState slots { paramChanged := true }) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.nodesUsed = 3 ∧
      endSt.heap.movableKeys = [1002, id1, id2] ∧
      endSt.heap.events = [
        .callCellPreview cid d1 false w9fClsHistPaste w9fClsHistPin w9fClsHistView mod1,
        .callCellPreview cid d2 true w9fClsHistPaste w9fClsHistPin w9fClsHistView mod2,
        .spacer spacerMod
      ] := by
  jvm_prove

end UiApp.KotlinJvmVerification
