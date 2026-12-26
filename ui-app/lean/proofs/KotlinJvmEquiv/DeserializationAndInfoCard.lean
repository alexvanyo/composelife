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
import Jvm.Tactics
import ComposeJvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification

open UiApp.KotlinJvmBytecode
open ComposeJvm

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-!
# JVM Bytecode Verification for `DeserializationInfoPane` & `CellUniverseInfoCard`

Directly verifies all 54 lifted JVM bytecode methods across the 8-class closure:
1. `DeserializationInfoPaneKt` and `DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$1..4` (31 methods)
2. `CellUniverseInfoCardKt`, `CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1`, and `CellUniverseInfoItemStateKt` (23 methods)
-/

/-! ### Self-Contained Compact Domain Types, Heap, and Hooks (`DeserInfo*` / `deserInfo*`) -/

private inductive DeserInfoResult where
  | successful (warnings : List String)
  | unsuccessful (warnings : List String) (errors : List String)
  deriving DecidableEq, Repr, Inhabited

/-- Compact 8-constructor domain extension (keeps derived `DecidableEq` tiny in the kernel).
    Tag conventions:
    - `tag`: 0=stringsObj, 1=scrollBehavior, 2=nestedScrollConn, 3=topAppBarDefaults,
             4=windowInsetsSidesCompanion, 5=shapes, 6=typography, 7=lazyListScope,
             8=lazyItemScope, 9=iconsAutoMirrored, 10=iconsAutoMirroredFilled,
             11=iconButtonDefaults, 12=localContentColor, 13=evolutionStatusPaused,
             14=infoItemStateCompanion
    - `tagged`: 0=paramStr, 1=paddingValues, 2=shape, 3=textStyle, 4=keyFn, 5=kSerializer
    - `refId`: 0=infoCardState, 1=infoCardContentRef, 2=infoItemContentRef, 3=infoItemStateRef,
               4=valList, 5=valIter, 6=mutableInsets
    - `flag`: 0=targetState
    - `num64`: 0=evolutionStatusRunning, 1=iconToggleButtonColors, 2=scrollState
    - `deser`: 0=navEntry, 1=navData, 2=deserResult -/
private inductive DeserInfoExt where
  | tag (k : Nat)
  | tagged (k : Nat) (s : String)
  | refId (k : Nat) (id : Nat)
  | flag (k : Nat) (b : Bool)
  | num64 (k : Nat) (v : UInt64)
  | viewport (x y s : UInt32)
  | deser (k : Nat) (isDlg : Bool) (res : DeserInfoResult)
  | msgList (msgs : List String)
  deriving DecidableEq, Repr, Inhabited

private abbrev DeserInfoComposeExt := ComposeExt DeserInfoExt
private abbrev DeserInfoVal := Jvm.JvmVal DeserInfoComposeExt

private structure DeserInfoCardContentData where
  cardState : DeserInfoVal := .null
  itemsList : DeserInfoVal := .null
  showColumn : Bool := true
  expanded : Bool := false
  editing : Bool := false
  deriving Inhabited

private structure DeserInfoUserHeap where
  lists : List (Nat × List DeserInfoVal) := []
  nextListId : Nat := 10
  iters : List (Nat × List DeserInfoVal) := []
  nextIterId : Nat := 10
  itemStates : List (Nat × Bool) := []
  nextItemStateId : Nat := 10
  itemContents : List (Nat × DeserInfoVal × DeserInfoVal) := []
  nextItemContentId : Nat := 10
  cardContents : List (Nat × DeserInfoCardContentData) := []
  nextCardContentId : Nat := 10
  nextMutableInsetsId : Nat := 10
  lastConsumedInsets : Option String := none
  lastSetIsExpanded : Option Bool := none
  lastInfoCard1Args : Option (DeserInfoVal × DeserInfoVal) := none
  lastInfoCard2Content : Option DeserInfoVal := none
  lazyItemsCounts : List Nat := []
  deriving Inhabited

private abbrev DeserInfoHeap := ComposeHeap DeserInfoExt DeserInfoUserHeap
private abbrev DeserInfoState := Jvm.JvmState DeserInfoComposeExt DeserInfoHeap

private def deserInfoInitState (slots : List (Nat × DeserInfoVal))
    (hp : DeserInfoHeap := { user := {} })
    (jh : Jvm.JvmHeap DeserInfoComposeExt := {}) : DeserInfoState :=
  initComposeState slots hp jh

private def deserInfoLambdaInitHeap (user : DeserInfoUserHeap := {}) : DeserInfoHeap :=
  { composer := Compose.startRestartGroup {} 0, user := user }

private def deserInfoObjHeap (obj : Jvm.HeapObj DeserInfoComposeExt) : Jvm.JvmHeap DeserInfoComposeExt :=
  (({} : Jvm.JvmHeap DeserInfoComposeExt).allocFast obj).2

private def deserInfoGetList (hp : DeserInfoUserHeap) (id : Nat) : Option (List DeserInfoVal) :=
  (hp.lists.find? (fun p => p.1 == id)).map Prod.snd

private def deserInfoSetList (hp : DeserInfoUserHeap) (id : Nat) (xs : List DeserInfoVal) : DeserInfoUserHeap :=
  { hp with lists := (id, xs) :: hp.lists.filter (fun p => p.1 != id) }

private def deserInfoGetIter (hp : DeserInfoUserHeap) (id : Nat) : Option (List DeserInfoVal) :=
  (hp.iters.find? (fun p => p.1 == id)).map Prod.snd

private def deserInfoSetIter (hp : DeserInfoUserHeap) (id : Nat) (xs : List DeserInfoVal) : DeserInfoUserHeap :=
  { hp with iters := (id, xs) :: hp.iters.filter (fun p => p.1 != id) }

private def deserInfoGetCardContent (hp : DeserInfoUserHeap) (id : Nat) : Option DeserInfoCardContentData :=
  (hp.cardContents.find? (fun p => p.1 == id)).map Prod.snd

private def deserInfoGetItemState (hp : DeserInfoUserHeap) (id : Nat) : Option Bool :=
  (hp.itemStates.find? (fun p => p.1 == id)).map Prod.snd

private def deserInfoSetItemState (hp : DeserInfoUserHeap) (id : Nat) (b : Bool) : DeserInfoUserHeap :=
  { hp with itemStates := (id, b) :: hp.itemStates.filter (fun p => p.1 != id) }

private def deserInfoSetItemContent (hp : DeserInfoUserHeap) (id : Nat) (stVal fnVal : DeserInfoVal) :
    DeserInfoUserHeap :=
  { hp with itemContents := (id, stVal, fnVal) :: hp.itemContents.filter (fun p => p.1 != id) }

private def deserInfoSetCardContent (hp : DeserInfoUserHeap) (id : Nat) (d : DeserInfoCardContentData) :
    DeserInfoUserHeap :=
  { hp with cardContents := (id, d) :: hp.cardContents.filter (fun p => p.1 != id) }

private abbrev deserInfoClsItems1 : String :=
  "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$1"
private abbrev deserInfoClsItems2 : String :=
  "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$2"
private abbrev deserInfoClsItems3 : String :=
  "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$3"
private abbrev deserInfoClsItems4 : String :=
  "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$4"
private abbrev deserInfoClsSetExpandedRef : String :=
  "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1"

private def deserInfoIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultIsSubtypeOf sub sup ||
  match sup with
  | "kotlin/jvm/functions/Function1" =>
    sub == deserInfoClsItems1 || sub == deserInfoClsItems2 ||
    sub == deserInfoClsItems3 || sub == deserInfoClsSetExpandedRef
  | "kotlin/jvm/functions/Function4" => sub == deserInfoClsItems4
  | "kotlin/reflect/KFunction" => sub == deserInfoClsSetExpandedRef
  | "java/lang/RuntimeException" | "java/lang/Exception" | "java/lang/Throwable" =>
    sub == "kotlin/NoWhenBranchMatchedException"
  | _ => false

private def deserInfoUserInstanceOf (u : DeserInfoExt) (cls : String) : Bool :=
  match u with
  | .deser 2 _ (.successful _) =>
    cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful" ||
    cls == "com/alexvanyo/composelife/model/DeserializationResult"
  | .deser 2 _ (.unsuccessful _ _) =>
    cls == "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" ||
    cls == "com/alexvanyo/composelife/model/DeserializationResult"
  | .num64 0 _ =>
    cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running" ||
    cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | .tag 13 =>
    cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused" ||
    cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus"
  | _ => false

private def deserInfoUserCheckCast (cls : String) (u : DeserInfoExt) : Option DeserInfoVal :=
  let ok : Bool :=
    match u with
    | .deser 0 _ _ => cls == "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo"
    | .deser 1 _ _ => cls == "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo"
    | .deser 2 _ (.successful _) =>
      cls == "com/alexvanyo/composelife/model/DeserializationResult$Successful" ||
      cls == "com/alexvanyo/composelife/model/DeserializationResult"
    | .deser 2 _ (.unsuccessful _ _) =>
      cls == "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" ||
      cls == "com/alexvanyo/composelife/model/DeserializationResult"
    | .msgList _ =>
      cls == "java/util/List" || cls == "java/util/Collection" || cls == "java/lang/Iterable"
    | .refId 4 _ =>
      cls == "java/util/List" || cls == "java/util/Collection" || cls == "java/lang/Iterable" ||
      cls == "kotlinx/collections/immutable/ImmutableList" ||
      cls == "kotlinx/collections/immutable/PersistentList"
    | .tagged 0 _ => cls == "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"
    | .refId 6 _ =>
      cls == "androidx/compose/foundation/layout/MutableWindowInsets" ||
      cls == "androidx/compose/foundation/layout/WindowInsets"
    | .tagged 2 _ => cls == "androidx/compose/ui/graphics/Shape"
    | .tag 7 => cls == "androidx/compose/foundation/lazy/LazyListScope"
    | .tag 8 => cls == "androidx/compose/foundation/lazy/LazyItemScope"
    | .tagged 4 _ => cls == "kotlin/jvm/functions/Function1"
    | .tag 12 =>
      cls == "androidx/compose/runtime/CompositionLocal" ||
      cls == "androidx/compose/runtime/ProvidableCompositionLocal"
    | .tag 13 =>
      cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus" ||
      cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused"
    | .num64 0 _ =>
      cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus" ||
      cls == "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running"
    | .refId 0 _ => cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState"
    | .refId 1 _ => cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent"
    | .refId 2 _ => cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent"
    | .refId 3 _ => cls == "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState"
    | .flag 0 _ => cls == "com/alexvanyo/composelife/ui/util/TargetState"
    | .tag 1 => cls == "androidx/compose/material3/TopAppBarScrollBehavior"
    | .viewport _ _ _ => cls == "com/alexvanyo/composelife/ui/cells/CellWindowViewportState"
    | _ => false
  if ok then some (.ext (.user u)) else none

private def deserInfoNewClassFields (cls : String) : List (String × DeserInfoVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$2" =>
    [("$key", .null), ("$items", .null)]
  | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$3" =>
    [("$contentType", .null), ("$items", .null)]
  | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$4" =>
    [("$items", .null)]
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1" =>
    [("receiver", .null)]
  | _ => []

private def deserInfoDescArity_len_3 (cls method _ : String) : Option Nat :=
  match method with
  | "add" =>
    match cls with
    | "java/util/Collection" => some 1
    | _ => none
  | "get" =>
    match cls with
    | "java/util/List" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_4 (cls method _ : String) : Option Nat :=
  match method with
  | "next" =>
    match cls with
    | "java/util/Iterator" => some 0
    | _ => none
  | "plus" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/PaddingValuesExtensionsKt" => some 2
    | _ => none
  | "size" =>
    match cls with
    | "java/util/List" => some 0
    | _ => none
  | "then" =>
    match cls with
    | "androidx/compose/ui/Modifier" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_5 (cls method _ : String) : Option Nat :=
  match method with
  | "items" =>
    match cls with
    | "androidx/compose/foundation/lazy/LazyListScope" => some 4
    | _ => none
  | _ => none

private def deserInfoDescArity_len_6 (cls method _ : String) : Option Nat :=
  match method with
  | "<init>" =>
    match cls with
    | "androidx/compose/foundation/layout/MutableWindowInsets" => some 3
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$1" => some 0
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$3" => some 2
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$4" => some 1
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" => some 2
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1" => some 1
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent" => some 2
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState" => some 1
    | "java/lang/Object" => some 0
    | "java/util/ArrayList" => some 1
    | "kotlin/NoWhenBranchMatchedException" => some 0
    | "kotlin/jvm/internal/FunctionReferenceImpl" => some 6
    | _ => none
  | "getNav" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo" => some 0
    | _ => none
  | "getTop" =>
    match cls with
    | "androidx/compose/foundation/layout/Arrangement" => some 0
    | "androidx/compose/ui/Alignment$Companion" => some 0
    | _ => none
  | "invoke" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$1" => some 1
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$2" => some 1
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$3" => some 1
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$4" => some 4
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1" => some 1
    | "kotlin/jvm/functions/Function1" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_7 (cls method _ : String) : Option Nat :=
  match method with
  | "changed" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "consume" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "endNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "exclude" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsKt" => some 2
    | _ => none
  | "getBack" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "hasNext" =>
    match cls with
    | "java/util/Iterator" => some 0
    | _ => none
  | "isEmpty" =>
    match cls with
    | "java/util/Collection" => some 0
    | _ => none
  | "padding" =>
    match cls with
    | "androidx/compose/foundation/layout/PaddingKt" => some 2
    | _ => none
  | "useNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "valueOf" =>
    match cls with
    | "java/lang/Integer" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_8 (cls method _ : String) : Option Nat :=
  match method with
  | "InfoItem" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt" => some 7
    | _ => none
  | "areEqual" =>
    match cls with
    | "kotlin/jvm/internal/Intrinsics" => some 2
    | _ => none
  | "getClose" =>
    match cls with
    | "androidx/compose/material/icons/filled/CloseKt" => some 1
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "getEmpty" =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" => some 0
    | _ => none
  | "getLarge" =>
    match cls with
    | "androidx/compose/material3/Shapes" => some 0
    | _ => none
  | "getScale" =>
    match cls with
    | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt" => some 1
    | _ => none
  | "getStart" =>
    match cls with
    | "androidx/compose/ui/Alignment$Companion" => some 0
    | _ => none
  | "getValue" =>
    match cls with
    | "androidx/compose/runtime/State" => some 0
    | _ => none
  | "hashCode" =>
    match cls with
    | "java/lang/Long" => some 1
    | _ => none
  | "intValue" =>
    match cls with
    | "java/lang/Number" => some 0
    | _ => none
  | "isDialog" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo" => some 0
    | _ => none
  | "iterator" =>
    match cls with
    | "java/lang/Iterable" => some 0
    | _ => none
  | "set-impl" =>
    match cls with
    | "androidx/compose/runtime/Updater" => some 3
    | _ => none
  | _ => none

private def deserInfoDescArity_len_9 (cls method _ : String) : Option Nat :=
  match method with
  | "getCenter" =>
    match cls with
    | "androidx/compose/foundation/layout/Arrangement" => some 0
    | _ => none
  | "getErrors" =>
    match cls with
    | "com/alexvanyo/composelife/model/DeserializationResult$Unsuccessful" => some 0
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "getExpand" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "getOffset" =>
    match cls with
    | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt" => some 1
    | _ => none
  | "getShapes" =>
    match cls with
    | "androidx/compose/material3/MaterialTheme" => some 2
    | _ => none
  | "getTopEnd" =>
    match cls with
    | "androidx/compose/ui/Alignment$Companion" => some 0
    | _ => none
  | "setInsets" =>
    match cls with
    | "androidx/compose/foundation/layout/MutableWindowInsets" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_10 (cls method _ : String) : Option Nat :=
  match method with
  | "IconButton" =>
    match cls with
    | "androidx/compose/material3/IconButtonKt" => some 10
    | _ => none
  | "LazyColumn" =>
    match cls with
    | "androidx/compose/foundation/lazy/LazyDslKt" => some 15
    | _ => none
  | "TooltipBox" =>
    match cls with
    | "androidx/compose/material3/TooltipKt" => some 12
    | _ => none
  | "createNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "getApplier" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "getCurrent" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/TargetState" => some 0
    | _ => none
  | "getDefault" =>
    match cls with
    | "androidx/compose/material/icons/Icons" => some 0
    | "androidx/compose/material/icons/Icons$AutoMirrored" => some 0
    | _ => none
  | "serializer" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState$Companion" => some 0
    | _ => none
  | "unbox-impl" =>
    match cls with
    | "androidx/compose/ui/graphics/Color" => some 0
    | _ => none
  | _ => none

private def deserInfoDescArity_len_11 (cls method _ : String) : Option Nat :=
  match method with
  | "getCollapse" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "getWarnings" =>
    match cls with
    | "com/alexvanyo/composelife/model/DeserializationResult" => some 0
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "updateScope" =>
    match cls with
    | "androidx/compose/runtime/ScopeUpdateScope" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_12 (cls method _ : String) : Option Nat :=
  match method with
  | "ElevatedCard" =>
    match cls with
    | "androidx/compose/material3/CardKt" => some 8
    | _ => none
  | "Icon-ww6aTOc" =>
    match cls with
    | "androidx/compose/material3/IconKt" => some 7
    | _ => none
  | "Text-Nvy7gAk" =>
    match cls with
    | "androidx/compose/material3/TextKt" => some 22
    | _ => none
  | "booleanValue" =>
    match cls with
    | "java/lang/Boolean" => some 0
    | _ => none
  | "getArrowBack" =>
    match cls with
    | "androidx/compose/material/icons/automirrored/filled/ArrowBackKt" => some 1
    | _ => none
  | "getInserting" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "isSuccessful" =>
    match cls with
    | "com/alexvanyo/composelife/model/DeserializationResultKt" => some 1
    | _ => none
  | "item$default" =>
    match cls with
    | "androidx/compose/foundation/lazy/LazyListScope" => some 6
    | _ => none
  | "only-bOOhFvg" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsKt" => some 2
    | _ => none
  | "plus-gK_yJZ4" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsSides" => some 2
    | _ => none
  | _ => none

private def deserInfoDescArity_len_13 (cls method _ : String) : Option Nat :=
  match method with
  | "getExpandLess" =>
    match cls with
    | "androidx/compose/material/icons/filled/ExpandLessKt" => some 1
    | _ => none
  | "getExpandMore" =>
    match cls with
    | "androidx/compose/material/icons/filled/ExpandMoreKt" => some 1
    | _ => none
  | "getTypography" =>
    match cls with
    | "androidx/compose/material3/MaterialTheme" => some 2
    | _ => none
  | "setIsExpanded" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" => some 1
    | _ => none
  | "shouldExecute" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 2
    | _ => none
  | "traceEventEnd" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 0
    | _ => none
  | _ => none

private def deserInfoDescArity_len_14 (cls method _ : String) : Option Nat :=
  match method with
  | "getConstructor" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "getSafeDrawing" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsets_notMobileKt" => some 3
    | _ => none
  | "getSetModifier" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "intBitsToFloat" =>
    match cls with
    | "java/lang/Float" => some 1
    | _ => none
  | "invalidApplier" =>
    match cls with
    | "androidx/compose/runtime/ComposablesKt" => some 0
    | _ => none
  | "reconcile-impl" =>
    match cls with
    | "androidx/compose/runtime/Updater" => some 2
    | _ => none
  | "skipToGroupEnd" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "spring$default" =>
    match cls with
    | "androidx/compose/animation/core/AnimationSpecKt" => some 5
    | _ => none
  | "weight$default" =>
    match cls with
    | "androidx/compose/foundation/layout/RowScope" => some 6
    | _ => none
  | _ => none

private def deserInfoDescArity_len_15 (cls method _ : String) : Option Nat :=
  match method with
  | "AnimatedContent" =>
    match cls with
    | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" => some 13
    | _ => none
  | "Surface-T9BRK9s" =>
    match cls with
    | "androidx/compose/material3/SurfaceKt" => some 11
    | _ => none
  | "asPaddingValues" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsKt" => some 3
    | _ => none
  | "changedInstance" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "endReplaceGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "endRestartGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "padding-3ABfNKs" =>
    match cls with
    | "androidx/compose/foundation/layout/PaddingKt" => some 2
    | _ => none
  | "rememberedValue" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "traceEventStart" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 4
    | _ => none
  | _ => none

private def deserInfoDescArity_len_16 (cls method _ : String) : Option Nat :=
  match method with
  | "IconToggleButton" =>
    match cls with
    | "androidx/compose/material3/IconButtonKt" => some 11
    | _ => none
  | "ScaleInfoMessage" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 2
    | _ => none
  | "constructor-impl" =>
    match cls with
    | "androidx/compose/runtime/Updater" => some 1
    | "androidx/compose/ui/unit/Dp" => some 1
    | _ => none
  | "getAbove-lOKsHw4" =>
    match cls with
    | "androidx/compose/material3/TooltipAnchorPosition$Companion" => some 0
    | _ => none
  | "getPausedMessage" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "persistentListOf" =>
    match cls with
    | "kotlinx/collections/immutable/ExtensionsKt" => some 1
    | _ => none
  | "rowMeasurePolicy" =>
    match cls with
    | "androidx/compose/foundation/layout/RowKt" => some 4
    | _ => none
  | "spacedBy-0680j_4" =>
    match cls with
    | "androidx/compose/foundation/layout/Arrangement" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_17 (cls method desc : String) : Option Nat :=
  match method with
  | "LambdaMetafactory" =>
    match cls with
    | "<invokedynamic-packed>" =>
      match desc with
      | "(Landroidx/compose/foundation/layout/MutableWindowInsets;)Lkotlin/jvm/functions/Function1;" => some 17
      | "(Landroidx/compose/foundation/lazy/LazyItemScope;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;I)Lkotlin/jvm/functions/Function2;" => some 50
      | "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function3;" => some 19
      | "(Landroidx/compose/ui/graphics/vector/ImageVector;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Lkotlin/jvm/functions/Function2;" => some 34
      | "(Lcom/alexvanyo/composelife/model/DeserializationResult;)Lkotlin/jvm/functions/Function1;" => some 17
      | "(Lcom/alexvanyo/composelife/model/DeserializationResult;Lcom/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo;Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 50
      | "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Lkotlin/jvm/functions/Function2;" => some 18
      | "(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Lkotlin/jvm/functions/Function3;" => some 19
      | "(Lcom/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | "(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;)Lkotlin/jvm/functions/Function3;" => some 19
      | "(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 66
      | "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;)Lkotlin/jvm/functions/Function3;" => some 19
      | "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 98
      | "(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/graphics/vector/ImageVector;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Lkotlin/jvm/functions/Function2;" => some 50
      | "(Lkotlinx/collections/immutable/ImmutableList;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | "(Z)Lkotlin/jvm/functions/Function0;" => some 16
      | "(Z)Lkotlin/jvm/functions/Function2;" => some 18
      | "(Z)Lkotlin/jvm/functions/Function3;" => some 19
      | "(ZLkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function2;" => some 34
      | "(ZLkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function2;" => some 34
      | "(ZLkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 82
      | "(ZZLandroidx/compose/material3/TopAppBarScrollBehavior;Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" => some 114
      | _ => none
    | _ => none
  | "OffsetInfoMessage" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 3
    | _ => none
  | "TopAppBar-gNPyAyM" =>
    match cls with
    | "androidx/compose/material3/AppBarKt" => some 12
    | _ => none
  | "getBottom-JoeWqyM" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsSides$Companion" => some 0
    | _ => none
  | "getHeadlineMedium" =>
    match cls with
    | "androidx/compose/material3/Typography" => some 0
    | _ => none
  | "getRectangleShape" =>
    match cls with
    | "androidx/compose/ui/graphics/RectangleShapeKt" => some 0
    | _ => none
  | "isTraceInProgress" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 0
    | _ => none
  | "sourceInformation" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 2
    | _ => none
  | "startReplaceGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "startRestartGroup" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | "startReusableNode" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | _ => none

private def deserInfoDescArity_len_18 (cls method _ : String) : Option Nat :=
  match method with
  | "updateChangedFlags" =>
    match cls with
    | "androidx/compose/runtime/RecomposeScopeImplKt" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_19 (cls method _ : String) : Option Nat :=
  match method with
  | "columnMeasurePolicy" =>
    match cls with
    | "androidx/compose/foundation/layout/ColumnKt" => some 4
    | _ => none
  | "consumeWindowInsets" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsPaddingKt" => some 2
    | _ => none
  | "fillMaxSize$default" =>
    match cls with
    | "androidx/compose/foundation/layout/SizeKt" => some 4
    | _ => none
  | "getSetMeasurePolicy" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "materializeModifier" =>
    match cls with
    | "androidx/compose/ui/ComposedModifierKt" => some 2
    | _ => none
  | "rememberScrollState" =>
    match cls with
    | "androidx/compose/foundation/ScrollKt" => some 4
    | _ => none
  | _ => none

private def deserInfoDescArity_len_20 (cls method desc : String) : Option Nat :=
  match method with
  | "CellUniverseInfoCard" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt" =>
      match desc with
      | "(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => some 5
      | "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => some 7
      | "(Lkotlinx/collections/immutable/ImmutableList;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" => some 6
      | _ => none
    | _ => none
  | "PlainTooltip-gv3ox5I" =>
    match cls with
    | "androidx/compose/material3/TooltipKt" => some 13
    | _ => none
  | "getLocalContentColor" =>
    match cls with
    | "androidx/compose/material3/ContentColorKt" => some 0
    | _ => none
  | "nestedScroll$default" =>
    match cls with
    | "androidx/compose/ui/input/nestedscroll/NestedScrollModifierKt" => some 5
    | _ => none
  | "pinnedScrollBehavior" =>
    match cls with
    | "androidx/compose/material3/TopAppBarDefaults" => some 5
    | _ => none
  | "rememberSerializable" =>
    match cls with
    | "androidx/compose/runtime/saveable/RememberSerializableKt" => some 7
    | _ => none
  | "rememberTooltipState" =>
    match cls with
    | "androidx/compose/material3/TooltipKt" => some 6
    | _ => none
  | "rememberUpdatedState" =>
    match cls with
    | "androidx/compose/runtime/SnapshotStateKt" => some 3
    | _ => none
  | _ => none

private def deserInfoDescArity_len_21 (cls method _ : String) : Option Nat :=
  match method with
  | "checkNotNullParameter" =>
    match cls with
    | "kotlin/jvm/internal/Intrinsics" => some 2
    | _ => none
  | "getEditingTargetState" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" => some 0
    | _ => none
  | "getHorizontal-JoeWqyM" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsSides$Companion" => some 0
    | _ => none
  | "updateRememberedValue" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_22 (cls method _ : String) : Option Nat :=
  match method with
  | "DeserializationMessage" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt" => some 4
    | _ => none
  | "deserializationSection" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt" => some 3
    | _ => none
  | "getExpandedTargetState" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" => some 0
    | _ => none
  | "getSetCompositeKeyHash" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | "verticalScroll$default" =>
    match cls with
    | "androidx/compose/foundation/ScrollKt" => some 7
    | _ => none
  | _ => none

private def deserInfoDescArity_len_23 (cls method _ : String) : Option Nat :=
  match method with
  | "DeserializationInfoPane" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt" => some 6
    | _ => none
  | "collectionSizeOrDefault" =>
    match cls with
    | "kotlin/collections/CollectionsKt" => some 2
    | _ => none
  | "padding-VpY3zN4$default" =>
    match cls with
    | "androidx/compose/foundation/layout/PaddingKt" => some 5
    | _ => none
  | _ => none

private def deserInfoDescArity_len_24 (cls method _ : String) : Option Nat :=
  match method with
  | "composableLambdaInstance" =>
    match cls with
    | "androidx/compose/runtime/internal/ComposableLambdaKt" => some 3
    | _ => none
  | "getDeserializationFailed" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "getDeserializationResult" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo" => some 0
    | _ => none
  | "getShowColumnTargetState" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" => some 0
    | _ => none
  | "heightIn-VpY3zN4$default" =>
    match cls with
    | "androidx/compose/foundation/layout/SizeKt" => some 5
    | _ => none
  | "rememberComposableLambda" =>
    match cls with
    | "androidx/compose/runtime/internal/ComposableLambdaKt" => some 5
    | _ => none
  | _ => none

private def deserInfoDescArity_len_25 (cls method _ : String) : Option Nat :=
  match method with
  | "getNestedScrollConnection" =>
    match cls with
    | "androidx/compose/material3/TopAppBarScrollBehavior" => some 0
    | _ => none
  | _ => none

private def deserInfoDescArity_len_26 (cls method _ : String) : Option Nat :=
  match method with
  | "sourceInformationMarkerEnd" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 1
    | _ => none
  | _ => none

private def deserInfoDescArity_len_27 (cls method _ : String) : Option Nat :=
  match method with
  | "getDeserializationSucceeded" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 1
    | _ => none
  | "parameterizedStringResource" =>
    match cls with
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" => some 3
    | _ => none
  | _ => none

private def deserInfoDescArity_len_28 (cls method _ : String) : Option Nat :=
  match method with
  | "CellUniverseInfoExpandButton" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt" => some 6
    | _ => none
  | "DeserializationInfoTopAppBar" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt" => some 8
    | _ => none
  | "sourceInformationMarkerStart" =>
    match cls with
    | "androidx/compose/runtime/ComposerKt" => some 3
    | _ => none
  | _ => none

private def deserInfoDescArity_len_29 (cls method _ : String) : Option Nat :=
  match method with
  | "CellUniverseInfoCard$lambda$0" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt" => some 1
    | _ => none
  | "PaddingValues-YgX7TsA$default" =>
    match cls with
    | "androidx/compose/foundation/layout/PaddingKt" => some 4
    | _ => none
  | "PaddingValues-a9UjIt4$default" =>
    match cls with
    | "androidx/compose/foundation/layout/PaddingKt" => some 6
    | _ => none
  | "access$DeserializationMessage" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt" => some 4
    | _ => none
  | "getCurrentCompositionLocalMap" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some 0
    | _ => none
  | "onConsumedWindowInsetsChanged" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsPaddingKt" => some 2
    | _ => none
  | _ => none

private def deserInfoDescArity_len_30 (cls method _ : String) : Option Nat :=
  match method with
  | "getAverageGenerationsPerSecond" =>
    match cls with
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Running" => some 0
    | _ => none
  | "getCurrentCompositeKeyHashCode" =>
    match cls with
    | "androidx/compose/runtime/ComposablesKt" => some 2
    | _ => none
  | "iconToggleButtonColors-5tl4gsc" =>
    match cls with
    | "androidx/compose/material3/IconButtonDefaults" => some 9
    | _ => none
  | _ => none

private def deserInfoDescArity_len_31 (cls method _ : String) : Option Nat :=
  match method with
  | "GenerationsPerSecondLongMessage" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 2
    | _ => none
  | "getCellUniverseInfoItemContents" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" => some 0
    | _ => none
  | "getSetResolvedCompositionLocals" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | _ => none

private def deserInfoDescArity_len_32 (cls method _ : String) : Option Nat :=
  match method with
  | "GenerationsPerSecondShortMessage" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" => some 2
    | _ => none
  | _ => none

private def deserInfoDescArity_len_33 (cls method _ : String) : Option Nat :=
  match method with
  | "rememberCellUniverseInfoItemState" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemStateKt" => some 4
    | _ => none
  | _ => none

private def deserInfoDescArity_len_34 (cls method _ : String) : Option Nat :=
  match method with
  | "getApplyOnDeactivatedNodeAssertion" =>
    match cls with
    | "androidx/compose/ui/node/ComposeUiNode$Companion" => some 0
    | _ => none
  | _ => none

private def deserInfoDescArity_len_39 (cls method _ : String) : Option Nat :=
  match method with
  | "rememberTooltipPositionProvider-Hu5FAss" =>
    match cls with
    | "androidx/compose/material3/TooltipDefaults" => some 5
    | _ => none
  | _ => none

private def deserInfoDescArity (cls method desc : String) : Option Nat :=
  match method.utf8ByteSize with
  | 3 => deserInfoDescArity_len_3 cls method ""
  | 4 => deserInfoDescArity_len_4 cls method ""
  | 5 => deserInfoDescArity_len_5 cls method ""
  | 6 => deserInfoDescArity_len_6 cls method ""
  | 7 => deserInfoDescArity_len_7 cls method ""
  | 8 => deserInfoDescArity_len_8 cls method ""
  | 9 => deserInfoDescArity_len_9 cls method ""
  | 10 => deserInfoDescArity_len_10 cls method ""
  | 11 => deserInfoDescArity_len_11 cls method ""
  | 12 => deserInfoDescArity_len_12 cls method ""
  | 13 => deserInfoDescArity_len_13 cls method ""
  | 14 => deserInfoDescArity_len_14 cls method ""
  | 15 => deserInfoDescArity_len_15 cls method ""
  | 16 => deserInfoDescArity_len_16 cls method ""
  | 17 => deserInfoDescArity_len_17 cls method desc
  | 18 => deserInfoDescArity_len_18 cls method ""
  | 19 => deserInfoDescArity_len_19 cls method ""
  | 20 => deserInfoDescArity_len_20 cls method desc
  | 21 => deserInfoDescArity_len_21 cls method ""
  | 22 => deserInfoDescArity_len_22 cls method ""
  | 23 => deserInfoDescArity_len_23 cls method ""
  | 24 => deserInfoDescArity_len_24 cls method ""
  | 25 => deserInfoDescArity_len_25 cls method ""
  | 26 => deserInfoDescArity_len_26 cls method ""
  | 27 => deserInfoDescArity_len_27 cls method ""
  | 28 => deserInfoDescArity_len_28 cls method ""
  | 29 => deserInfoDescArity_len_29 cls method ""
  | 30 => deserInfoDescArity_len_30 cls method ""
  | 31 => deserInfoDescArity_len_31 cls method ""
  | 32 => deserInfoDescArity_len_32 cls method ""
  | 33 => deserInfoDescArity_len_33 cls method ""
  | 34 => deserInfoDescArity_len_34 cls method ""
  | 39 => deserInfoDescArity_len_39 cls method ""
  | _ => none

private def deserInfoShortLambdaName (target : String) : String :=
  match target.utf8ByteSize with
  | 166 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "DeserializationInfoTopAppBar$lambda$0" else target
  | 170 =>
    match target with
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$0$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => "CellUniverseInfoExpandButton$lambda$0$0"
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$1$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => "CellUniverseInfoExpandButton$lambda$1$0"
    | _ => target
  | 198 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1:(ZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "DeserializationInfoTopAppBar$lambda$1" else target
  | 200 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$1:(ZLkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "CellUniverseInfoExpandButton$lambda$1" else target
  | 209 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$0:(ZLandroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "CellUniverseInfoExpandButton$lambda$0" else target
  | 229 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoCard$lambda$8$0:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "CellUniverseInfoCard$lambda$8$0" else target
  | 233 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoPane$lambda$0$0$2$0:(Lcom/alexvanyo/composelife/model/DeserializationResult;Landroidx/compose/foundation/lazy/LazyListScope;)Lkotlin/Unit;" then "DeserializationInfoPane$lambda$0$0$2$0" else target
  | 236 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$0$0:(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "DeserializationInfoTopAppBar$lambda$1$0$0" else target
  | 274 =>
    match target with
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.deserializationSection$lambda$0:(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/foundation/lazy/LazyItemScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => "deserializationSection$lambda$0"
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoCard$lambda$8:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;Landroidx/compose/foundation/layout/ColumnScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => "CellUniverseInfoCard$lambda$8"
    | _ => target
  | 275 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$0:(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "DeserializationInfoTopAppBar$lambda$1$0" else target
  | 285 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$1$0:(Landroidx/compose/ui/graphics/vector/ImageVector;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "DeserializationInfoTopAppBar$lambda$1$1$0" else target
  | 315 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$1:(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/graphics/vector/ImageVector;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "DeserializationInfoTopAppBar$lambda$1$1" else target
  | 325 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoPane$lambda$0:(Lcom/alexvanyo/composelife/model/DeserializationResult;Lcom/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then "DeserializationInfoPane$lambda$0" else target
  | _ => target

private def deserInfoResolveLambdaProg (target : String) : Option (List Jvm.JvmInstr × Nat) :=
  match target.utf8ByteSize with
  | 166 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_0_prog, 100) else none
  | 170 =>
    match target with
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$0$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => some (CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_0_prog, 100)
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$1$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => some (CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_1_0_prog, 100)
    | _ => none
  | 196 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemStateKt.rememberCellUniverseInfoItemState$lambda$0$0:(Z)Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState;" then some (CellUniverseInfoItemStateKt_rememberCellUniverseInfoItemState_lambda_0_0_prog, 25) else none
  | 198 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1:(ZLkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_prog, 140) else none
  | 200 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$1:(ZLkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_1_prog, 120) else none
  | 209 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoExpandButton$lambda$0:(ZLandroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_prog, 120) else none
  | 229 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoCard$lambda$8$0:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_8_0_prog, 750) else none
  | 233 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoPane$lambda$0$0$2$0:(Lcom/alexvanyo/composelife/model/DeserializationResult;Landroidx/compose/foundation/lazy/LazyListScope;)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_0_2_0_prog, 120) else none
  | 236 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$0$0:(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_0_prog, 100) else none
  | 274 =>
    match target with
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.deserializationSection$lambda$0:(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/foundation/lazy/LazyItemScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => some (DeserializationInfoPaneKt_deserializationSection_lambda_0_prog, 100)
    | "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt.CellUniverseInfoCard$lambda$8:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;Landroidx/compose/foundation/layout/ColumnScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" => some (CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_8_prog, 120)
    | _ => none
  | 275 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$0:(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/material3/TooltipScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_prog, 120) else none
  | 285 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$1$0:(Landroidx/compose/ui/graphics/vector/ImageVector;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_1_0_prog, 100) else none
  | 315 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoTopAppBar$lambda$1$1:(Lkotlin/jvm/functions/Function0;Landroidx/compose/ui/graphics/vector/ImageVector;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_1_prog, 100) else none
  | 325 => if target == "REF_invokeStatic com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt.DeserializationInfoPane$lambda$0:(Lcom/alexvanyo/composelife/model/DeserializationResult;Lcom/alexvanyo/composelife/ui/app/ComposeLifeUiNavigation$DeserializationInfo;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;" then some (DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog, 600) else none
  | _ => none

private def deserInfoStepNewClass (st : DeserInfoState) (cls : String) :
    Option DeserInfoState ⊕ Option DeserInfoVal :=
  match cls with
  | "java/util/ArrayList" =>
    let id := st.heap.user.nextListId
    let u' := { deserInfoSetList st.heap.user id [] with nextListId := id + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.refId 4 id)) :: st.stack,
                         heap := { st.heap with user := u' } })
  | "androidx/compose/foundation/layout/MutableWindowInsets" =>
    let id := st.heap.user.nextMutableInsetsId
    let u' := { st.heap.user with nextMutableInsetsId := id + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.refId 6 id)) :: st.stack,
                         heap := { st.heap with user := u' } })
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState" =>
    let id := st.heap.user.nextItemStateId
    let u' := { deserInfoSetItemState st.heap.user id false with nextItemStateId := id + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.refId 3 id)) :: st.stack,
                         heap := { st.heap with user := u' } })
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent" =>
    let id := st.heap.user.nextItemContentId
    let u' := { deserInfoSetItemContent st.heap.user id .null .null with nextItemContentId := id + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.refId 2 id)) :: st.stack,
                         heap := { st.heap with user := u' } })
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent" =>
    let id := st.heap.user.nextCardContentId
    let u' := { deserInfoSetCardContent st.heap.user id {} with nextCardContentId := id + 1 }
    .inl (some { st with pc := st.pc + 1, stack := .ext (.user (.refId 1 id)) :: st.stack,
                         heap := { st.heap with user := u' } })
  | _ =>
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (deserInfoNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })

private def deserInfoInvokeChild?
    (childHooks? : Option (Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap))
    (lamVal : DeserInfoVal) (extraArgs : List DeserInfoVal)
    (jh : Jvm.JvmHeap DeserInfoComposeExt) (hp : DeserInfoHeap) :
    Option (Jvm.JvmHeap DeserInfoComposeExt × DeserInfoHeap) :=
  match childHooks? with
  | none => none
  | some ch =>
    match lamVal with
    | .ext (.composableLambda _ target capId arity) | .ext (.lambda target capId arity) =>
      if arity != extraArgs.length then none
      else
        match getLambda? hp capId, deserInfoResolveLambdaProg target with
        | some (storedTarget, caps), some (prog, fuel) =>
          if storedTarget == target then
            match evalLiftedStatic ch fuel prog (caps ++ extraArgs) jh hp with
            | some (_, jh', hp') => some (jh', hp')
            | none => none
          else none
        | _, _ => none
    | _ => none

private def deserInfoGetStatic (st : DeserInfoState) (cls field _desc : String) : Option DeserInfoVal :=
  match field with
  | "$stable" => some (.i32 0)
  | "INSTANCE" =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/resources/Strings" => some (.ext (.user (.tag 0)))
    | "androidx/compose/material3/TopAppBarDefaults" => some (.ext (.user (.tag 3)))
    | "androidx/compose/material/icons/Icons$AutoMirrored" => some (.ext (.user (.tag 9)))
    | "androidx/compose/material3/IconButtonDefaults" => some (.ext (.user (.tag 11)))
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeState$EvolutionStatus$Paused" =>
      some (.ext (.user (.tag 13)))
    | _ => st.jvmHeap.getStatic? cls field
  | "Companion" =>
    match cls with
    | "androidx/compose/foundation/layout/WindowInsetsSides" => some (.ext (.user (.tag 4)))
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState" => some (.ext (.user (.tag 14)))
    | _ => st.jvmHeap.getStatic? cls field
  | _ => st.jvmHeap.getStatic? cls field

private def deserInfoInvokeSpecial
    (childHooks? : Option (Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap))
    (st : DeserInfoState) (cls method _desc : String) (args : List DeserInfoVal) :
    Option (Option DeserInfoVal × Jvm.JvmHeap DeserInfoComposeExt × DeserInfoHeap) :=
  let jh := st.jvmHeap
  let hp := st.heap
  if method != "<init>" then none
  else
    match cls, args with
    | "java/util/ArrayList", [.ext (.user (.refId 4 _)), _] => some (none, jh, hp)
    | "androidx/compose/foundation/layout/MutableWindowInsets", [.ext (.user (.refId 6 _)), _, _, _] =>
      some (none, jh, hp)
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState", [.ext (.user (.refId 3 id)), z] =>
      (extractBool? z).map fun b => (none, jh, { hp with user := deserInfoSetItemState hp.user id b })
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent",
        [.ext (.user (.refId 2 id)), stVal, fnVal] =>
      some (none, jh, { hp with user := deserInfoSetItemContent hp.user id stVal fnVal })
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent",
        [.ext (.user (.refId 1 id)), cardSt, itemsVal] =>
      let d : DeserInfoCardContentData := { cardState := cardSt, itemsList := itemsVal }
      some (none, jh, { hp with user := deserInfoSetCardContent hp.user id d })
    | "kotlin/jvm/internal/FunctionReferenceImpl", [.heapRef addr, _, recv, _, _, _, _] =>
      some (none, jh.writeField addr "receiver" recv, hp)
    | "kotlin/NoWhenBranchMatchedException", [.heapRef _] => some (none, jh, hp)
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$1",
        [.heapRef addr] =>
      match childHooks? with
      | none => some (none, jh, hp)
      | some ch =>
        evalLiftedVoidStatic ch 20
          DeserializationInfoPaneKt_deserializationSection__inlined_items_default_1_init_prog
          [.heapRef addr] jh hp
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$3",
        [.heapRef addr, ctFn, itemsVal] =>
      match childHooks? with
      | none => some (none, (jh.writeField addr "$contentType" ctFn).writeField addr "$items" itemsVal, hp)
      | some ch =>
        evalLiftedVoidStatic ch 25
          DeserializationInfoPaneKt_deserializationSection__inlined_items_default_3_init_prog
          [.heapRef addr, ctFn, itemsVal] jh hp
    | "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$4",
        [.heapRef addr, itemsVal] =>
      match childHooks? with
      | none => some (none, jh.writeField addr "$items" itemsVal, hp)
      | some ch =>
        evalLiftedVoidStatic ch 25
          DeserializationInfoPaneKt_deserializationSection__inlined_items_default_4_init_prog
          [.heapRef addr, itemsVal] jh hp
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1",
        [.heapRef addr, recv] =>
      match childHooks? with
      | none => some (none, jh.writeField addr "receiver" recv, hp)
      | some ch =>
        evalLiftedVoidStatic ch 25
          CellUniverseInfoCardKt_CellUniverseInfoCard_6_1_1_2_1_init_prog
          [.heapRef addr, recv] jh hp
    | _, _ => none

private def deserInfoInvokeVirtual
    (childHooks? : Option (Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap))
    (st : DeserInfoState) (cls method _desc : String) (args : List DeserInfoVal) :
    Option (Option DeserInfoVal × Jvm.JvmHeap DeserInfoComposeExt × DeserInfoHeap) :=
  let jh := st.jvmHeap
  let hp := st.heap
  match method.utf8ByteSize with
  | 6 =>
    match method, args with
    | "getTop", [.ext (.alignment "Companion")] => some (some (.ext (.alignment "Top")), jh, hp)
    | "getTop", [.ext (.arrangement "INSTANCE")] => some (some (.ext (.arrangement "Top")), jh, hp)
    | "getNav", [.ext (.user (.deser 0 _ res))] => some (some (.ext (.user (.deser 1 false res))), jh, hp)
    | "invoke", _ =>
      match childHooks?, cls, args with
      | some ch,
        "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$1",
        [.heapRef addr, arg] =>
        evalLiftedStatic ch 20
          DeserializationInfoPaneKt_deserializationSection__inlined_items_default_1_invoke_prog
          [.heapRef addr, arg] jh hp
      | some ch,
        "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$2",
        [.heapRef addr, idx] =>
        evalLiftedStatic ch 30
          DeserializationInfoPaneKt_deserializationSection__inlined_items_default_2_invoke_prog
          [.heapRef addr, idx] jh hp
      | some ch,
        "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$3",
        [.heapRef addr, idx] =>
        evalLiftedStatic ch 30
          DeserializationInfoPaneKt_deserializationSection__inlined_items_default_3_invoke_prog
          [.heapRef addr, idx] jh hp
      | some ch,
        "com/alexvanyo/composelife/ui/app/DeserializationInfoPaneKt$deserializationSection$$inlined$items$default$4",
        [.heapRef addr, scope, idx, comp, chg] =>
        evalLiftedVoidStatic ch 200
          DeserializationInfoPaneKt_deserializationSection__inlined_items_default_4_invoke_prog
          [.heapRef addr, scope, idx, comp, chg] jh hp
      | some ch,
        "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardKt$CellUniverseInfoCard$6$1$1$2$1",
        [.heapRef addr, z] =>
        evalLiftedVoidStatic ch 25
          CellUniverseInfoCardKt_CellUniverseInfoCard_6_1_1_2_1_invoke_prog
          [.heapRef addr, z] jh hp
      | _, _, _ => none
    | _, _ => none
  | 8 =>
    match method, args with
    | "getStart", [.ext (.alignment "Companion")] => some (some (.ext (.alignment "Start")), jh, hp)
    | "getLarge", [.ext (.user (.tag 5))] => some (some (.ext (.user (.tagged 2 "Large"))), jh, hp)
    | "isDialog", [.ext (.user (.deser 0 isDlg _))] => some (some (.i32 (if isDlg then 1 else 0)), jh, hp)
    | _, _ => none
  | 9 =>
    match method, args with
    | "getTopEnd", [.ext (.alignment "Companion")] => some (some (.ext (.alignment "TopEnd")), jh, hp)
    | "getCenter", [.ext (.arrangement "INSTANCE")] => some (some (.ext (.arrangement "Center")), jh, hp)
    | "setInsets", [.ext (.user (.refId 6 _)), .ext (.windowInsets tag)] =>
      some (none, jh, { hp with user := { hp.user with lastConsumedInsets := some tag } })
    | "getShapes", [.ext .colorScheme, .ext .composer, _] => some (some (.ext (.user (.tag 5))), jh, hp)
    | "getErrors", [.ext (.user (.deser 2 _ (.unsuccessful _ errs)))] =>
      some (some (.ext (.user (.msgList errs))), jh, hp)
    | _, _ => none
  | 10 =>
    match method, args with
    | "getDefault", [.ext (.user (.tag 9))] => some (some (.ext (.user (.tag 10))), jh, hp)
    | "serializer", [.ext (.user (.tag 14))] =>
      some (some (.ext (.user (.tagged 5 "CellUniverseInfoItemState"))), jh, hp)
    | _, _ => none
  | 13 =>
    match method, args with
    | "getTypography", [.ext .colorScheme, .ext .composer, _] => some (some (.ext (.user (.tag 6))), jh, hp)
    | "setIsExpanded", [.ext (.user (.refId 1 id)), z] =>
      (extractBool? z).map fun b =>
        let u1 := { hp.user with lastSetIsExpanded := some b }
        let u2 := match deserInfoGetCardContent u1 id with
          | some d => deserInfoSetCardContent u1 id { d with expanded := b }
          | none => u1
        (none, jh, { hp with user := u2 })
    | _, _ => none
  | 17 =>
    match method, args with
    | "getBottom-JoeWqyM", [.ext (.user (.tag 4))] => some (some (.i32 32), jh, hp)
    | "getHeadlineMedium", [.ext (.user (.tag 6))] => some (some (.ext (.user (.tagged 3 "headlineMedium"))), jh, hp)
    | _, _ => none
  | 20 =>
    match method, args with
    | "pinnedScrollBehavior", [.ext (.user (.tag 3)), _, _, .ext .composer, _, _] =>
      some (some (.ext (.user (.tag 1))), jh, hp)
    | _, _ => none
  | 21 =>
    match method, args with
    | "getHorizontal-JoeWqyM", [.ext (.user (.tag 4))] => some (some (.i32 15), jh, hp)
    | "getEditingTargetState", [.ext (.user (.refId 1 id))] =>
      (deserInfoGetCardContent hp.user id).map fun d => (some (.ext (.user (.flag 0 d.editing))), jh, hp)
    | _, _ => none
  | 22 =>
    match method, args with
    | "getExpandedTargetState", [.ext (.user (.refId 1 id))] =>
      (deserInfoGetCardContent hp.user id).map fun d => (some (.ext (.user (.flag 0 d.expanded))), jh, hp)
    | _, _ => none
  | 24 =>
    match method, args with
    | "getDeserializationResult", [.ext (.user (.deser 1 _ res))] =>
      some (some (.ext (.user (.deser 2 false res))), jh, hp)
    | "getShowColumnTargetState", [.ext (.user (.refId 1 id))] =>
      (deserInfoGetCardContent hp.user id).map fun d => (some (.ext (.user (.flag 0 d.showColumn))), jh, hp)
    | _, _ => none
  | 30 =>
    match method, args with
    | "iconToggleButtonColors-5tl4gsc",
        [.ext (.user (.tag 11)), _, _, _, _, _, .i64 checkedCol, .ext .composer, _, _] =>
      some (some (.ext (.user (.num64 1 checkedCol))), jh, hp)
    | "getAverageGenerationsPerSecond", [.ext (.user (.num64 0 bits))] =>
      some (some (.f64 (Float.ofBits bits)), jh, hp)
    | _, _ => none
  | 31 =>
    match method, args with
    | "getCellUniverseInfoItemContents", [.ext (.user (.refId 1 id))] =>
      (deserInfoGetCardContent hp.user id).map fun d => (some d.itemsList, jh, hp)
    | _, _ => none
  | _ => none

private def deserInfoInvokeInterface
    (childHooks? : Option (Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap))
    (st : DeserInfoState) (_cls method _desc : String) (args : List DeserInfoVal) :
    Option (Option DeserInfoVal × Jvm.JvmHeap DeserInfoComposeExt × DeserInfoHeap) :=
  let jh := st.jvmHeap
  let hp := st.heap
  match method.utf8ByteSize with
  | 3 =>
    match method, args with
    | "get", [.ext (.user (.msgList msgs)), .i32 idx] =>
      (msgs[idx.toNat]?).map fun s => (some (.ext (.user (.tagged 0 s))), jh, hp)
    | "get", [.ext (.user (.refId 4 id)), .i32 idx] =>
      match deserInfoGetList hp.user id with
      | some xs => (xs[idx.toNat]?).map fun v => (some v, jh, hp)
      | none => none
    | "add", [.ext (.user (.refId 4 id)), elem] =>
      (deserInfoGetList hp.user id).map fun xs =>
        (some (.i32 1), jh, { hp with user := deserInfoSetList hp.user id (xs ++ [elem]) })
    | _, _ => none
  | 4 =>
    match method, args with
    | "size", [.ext (.user (.msgList msgs))] =>
      some (some (.i32 (UInt32.ofNat msgs.length)), jh, hp)
    | "size", [.ext (.user (.refId 4 id))] =>
      (deserInfoGetList hp.user id).map fun xs => (some (.i32 (UInt32.ofNat xs.length)), jh, hp)
    | "next", [.ext (.user (.refId 5 itId))] =>
      match deserInfoGetIter hp.user itId with
      | some (x :: xs) => some (some x, jh, { hp with user := deserInfoSetIter hp.user itId xs })
      | _ => none
    | _, _ => none
  | 5 =>
    match method, args with
    | "items", [.ext (.user (.tag 7)), .i32 cnt, _, _, _] =>
      let hp1 := emitNode hp (.custom "LazyItems" [("count", toString cnt.toNat)] [] [])
      let hp2 := { hp1 with user := { hp1.user with lazyItemsCounts := hp1.user.lazyItemsCounts ++ [cnt.toNat] } }
      some (none, jh, hp2)
    | _, _ => none
  | 6 =>
    match method, args with
    | "invoke", [.ext (.user (.tagged 4 tag)), .ext (.user (.tagged 0 s))] =>
      some (some (.str (tag ++ ":" ++ s)), jh, hp)
    | "invoke", [.heapRef addr, arg] =>
      match jh.get? addr, childHooks? with
      | some (.instance c _), some ch =>
        if c == deserInfoClsItems1 then
          evalLiftedStatic ch 20
            DeserializationInfoPaneKt_deserializationSection__inlined_items_default_1_invoke_1_prog
            [.heapRef addr, arg] jh hp
        else none
      | _, _ => none
    | _, _ => none
  | 7 =>
    match method, args with
    | "consume", [.ext .composer, .ext (.user (.tag 12))] =>
      some (some (.ext (.boxedColor 0xFF11223300000000)), jh, hp)
    | "isEmpty", [.ext (.user (.msgList msgs))] =>
      some (some (.i32 (if msgs.isEmpty then 1 else 0)), jh, hp)
    | "isEmpty", [.ext (.user (.refId 4 id))] =>
      (deserInfoGetList hp.user id).map fun xs => (some (.i32 (if xs.isEmpty then 1 else 0)), jh, hp)
    | "hasNext", [.ext (.user (.refId 5 itId))] =>
      (deserInfoGetIter hp.user itId).map fun xs => (some (.i32 (if xs.isEmpty then 0 else 1)), jh, hp)
    | _, _ => none
  | 8 =>
    match method, args with
    | "iterator", [.ext (.user (.refId 4 id))] =>
      (deserInfoGetList hp.user id).map fun xs =>
        let itId := hp.user.nextIterId
        let u' := { deserInfoSetIter hp.user itId xs with nextIterId := itId + 1 }
        (some (.ext (.user (.refId 5 itId))), jh, { hp with user := u' })
    | _, _ => none
  | 10 =>
    match method, args with
    | "getCurrent", [.ext (.user (.flag 0 cur))] =>
      some (some (.boxedBool cur), jh, hp)
    | _, _ => none
  | 11 =>
    match method, args with
    | "getWarnings", [.ext (.user (.deser 2 _ (.successful ws)))] =>
      some (some (.ext (.user (.msgList ws))), jh, hp)
    | "getWarnings", [.ext (.user (.deser 2 _ (.unsuccessful ws _)))] =>
      some (some (.ext (.user (.msgList ws))), jh, hp)
    | _, _ => none
  | 25 =>
    match method, args with
    | "getNestedScrollConnection", [.ext (.user (.tag 1))] =>
      some (some (.ext (.user (.tag 2))), jh, hp)
    | _, _ => none
  | _ => none

private def deserInfoInvokeStatic
    (childHooks? : Option (Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap))
    (isRecomposeStub : Bool)
    (st : DeserInfoState) (_cls method desc : String) (args : List DeserInfoVal) :
    Option (Option DeserInfoVal × Jvm.JvmHeap DeserInfoComposeExt × DeserInfoHeap) :=
  let jh := st.jvmHeap
  let hp := st.heap
  match method.utf8ByteSize with
  | 4 =>
    match method, args with
    | "plus", [.ext (.user (.tagged 1 a)), .ext (.user (.tagged 1 b))] =>
      some (some (.ext (.user (.tagged 1 (a ++ "+" ++ b)))), jh, hp)
    | _, _ => none
  | 7 =>
    match method, args with
    | "padding", [modVal, .ext (.user (.tagged 1 tag))] =>
      (extractMods? modVal).map fun ms =>
        (some (.ext (.modifier (ms ++ [.custom "paddingValues" [tag]]))), jh, hp)
    | "exclude", [.ext (.windowInsets a), .ext (.user (.refId 6 _))] =>
      some (some (.ext (.windowInsets (a ++ "-consumed"))), jh, hp)
    | "getBack", [.ext (.user (.tag 0))] => some (some (.ext (.user (.tagged 0 "Back"))), jh, hp)
    | _, _ => none
  | 8 =>
    match method, args with
    | "getClose", [.ext (.user (.tag 0))] => some (some (.ext (.user (.tagged 0 "Close"))), jh, hp)
    | "getScale", [.ext (.user (.viewport _ _ sBits))] =>
      some (some (.f32 (Float32.ofBits sBits)), jh, hp)
    | "InfoItem",
        [.ext .columnScope, .ext (.user (.refId 2 itemId)),
         .ext (.user (.flag 0 ed)), modVal, .ext .composer, _, .i32 dfltMask] =>
      (extractDefaultedMods? dfltMask 4 modVal).map fun ms =>
        (none, jh, emitNode hp (.custom "InfoItem" [("itemId", toString itemId), ("editing", toString ed)] ms []))
    | _, _ => none
  | 9 =>
    match method, args with
    | "getExpand", [.ext (.user (.tag 0))] => some (some (.ext (.user (.tagged 0 "Expand"))), jh, hp)
    | "getErrors", [.ext (.user (.tag 0))] => some (some (.ext (.user (.tagged 0 "Errors"))), jh, hp)
    | "getOffset", [.ext (.user (.viewport xBits yBits _))] =>
      some (some (.i64 ((xBits.toUInt64 <<< 32) ||| yBits.toUInt64)), jh, hp)
    | _, _ => none
  | 10 =>
    match method, args with
    | "LazyColumn",
        [modVal, _, .ext (.user (.tagged 1 pvTag)), _, _, _, _, _, _, _, contentVal,
         .ext .composer, _, _, .i32 dfltMask] =>
      match extractDefaultedMods? dfltMask 1 modVal with
      | some ms =>
        match childHooks? with
        | none =>
          match contentVal with
          | .ext (.lambda target _ 1) =>
            some (none, jh, emitNode hp (.custom "LazyColumn"
              [("contentPadding", pvTag), ("content", deserInfoShortLambdaName target)] ms []))
          | _ => none
        | some _ =>
          let hp0 := pushFrame hp "LazyColumn" ms
          match deserInfoInvokeChild? childHooks? contentVal [.ext (.user (.tag 7))] jh hp0 with
          | some (jh1, hp1) =>
            match hp1.frameStack with
            | f :: frest =>
              some (none, jh1, emitNode { hp1 with frameStack := frest }
                (.custom "LazyColumn" [("contentPadding", pvTag)] f.mods f.children))
            | [] => none
          | none => none
      | none => none
    | _, _ => none
  | 11 =>
    match method, args with
    | "getCollapse", [.ext (.user (.tag 0))] => some (some (.ext (.user (.tagged 0 "Collapse"))), jh, hp)
    | "getWarnings", [.ext (.user (.tag 0))] => some (some (.ext (.user (.tagged 0 "Warnings"))), jh, hp)
    | _, _ => none
  | 12 =>
    match method, args with
    | "only-bOOhFvg", [.ext (.windowInsets a), .i32 sides] =>
      some (some (.ext (.windowInsets (a ++ ":only(" ++ toString sides.toNat ++ ")"))), jh, hp)
    | "plus-gK_yJZ4", [.i32 a, .i32 b] =>
      some (some (.i32 (a ||| b)), jh, hp)
    | "item$default", [.ext (.user (.tag 7)), _, _, contentVal, _, _] =>
      let hp0 := pushFrame hp "LazyItem" []
      match deserInfoInvokeChild? childHooks? contentVal [.ext (.user (.tag 8)), .ext .composer, .i32 0] jh hp0 with
      | some (jh1, hp1) =>
        match hp1.frameStack with
        | f :: frest =>
          some (none, jh1, emitNode { hp1 with frameStack := frest } (.custom "LazyItem" [] f.mods f.children))
        | [] => none
      | none => none
    | "ElevatedCard", [modVal, _, _, _, contentVal, .ext .composer, _, .i32 dfltMask] =>
      match extractDefaultedMods? dfltMask 1 modVal with
      | some ms =>
        match childHooks? with
        | none =>
          match contentVal with
          | .ext (.composableLambda _ target _ 3) =>
            some (none, jh, emitNode hp (.custom "ElevatedCard"
              [("content", deserInfoShortLambdaName target)] ms []))
          | _ => none
        | some _ =>
          let hp0 := pushFrame hp "ElevatedCard" ms
          match deserInfoInvokeChild? childHooks? contentVal [.ext .columnScope, .ext .composer, .i32 0] jh hp0 with
          | some (jh1, hp1) =>
            match hp1.frameStack with
            | f :: frest =>
              some (none, jh1, emitNode { hp1 with frameStack := frest } (.custom "ElevatedCard" [] f.mods f.children))
            | [] => none
          | none => none
      | none => none
    | "isSuccessful", [.ext (.user (.deser 2 _ res))] =>
      let ok := match res with | .successful _ => true | .unsuccessful _ _ => false
      some (some (.i32 (if ok then 1 else 0)), jh, hp)
    | _, _ => none
  | 14 =>
    match method, args with
    | "getSafeDrawing", [.ext (.windowInsets "Companion"), .ext .composer, _] =>
      some (some (.ext (.windowInsets "safeDrawing")), jh, hp)
    | _, _ => none
  | 15 =>
    match method, args with
    | "padding-3ABfNKs", [modVal, .f32 dp] =>
      (extractMods? modVal).map fun ms =>
        (some (.ext (.modifier (ms ++ [.custom "paddingDp" [toString dp.toBits]]))), jh, hp)
    | "asPaddingValues", [.ext (.windowInsets a), .ext .composer, _] =>
      some (some (.ext (.user (.tagged 1 a))), jh, hp)
    | "Surface-T9BRK9s", [modVal, shapeVal, _, _, _, _, _, contentVal, .ext .composer, _, .i32 dfltMask] =>
      let shapeNm := match shapeVal with | .ext (.user (.tagged 2 nm)) => nm | _ => "Default"
      match extractDefaultedMods? dfltMask 1 modVal with
      | some ms =>
        match childHooks? with
        | none =>
          match contentVal with
          | .ext (.composableLambda _ target _ 2) =>
            some (none, jh, emitNode hp (.custom "Surface"
              [("shape", shapeNm), ("content", deserInfoShortLambdaName target)] ms []))
          | _ => none
        | some _ =>
          let hp0 := pushFrame hp "Surface" ms
          match deserInfoInvokeChild? childHooks? contentVal [.ext .composer, .i32 0] jh hp0 with
          | some (jh1, hp1) =>
            match hp1.frameStack with
            | f :: frest =>
              some (none, jh1, emitNode { hp1 with frameStack := frest }
                (.custom "Surface" [("shape", shapeNm)] f.mods f.children))
            | [] => none
          | none => none
      | none => none
    | "AnimatedContent",
        [.ext (.user (.flag 0 cur)), modVal, _, _, _, _, _, _, _, contentVal,
         .ext .composer, _, .i32 dfltMask] =>
      match extractDefaultedMods? dfltMask 2 modVal with
      | some ms =>
        match childHooks? with
        | none =>
          match contentVal with
          | .ext (.composableLambda _ target _ 3) =>
            some (none, jh, emitNode hp (.animatedContent (if cur then "true" else "false") ms
              [.custom "AnimatedContentBody" [("content", deserInfoShortLambdaName target)] [] []]))
          | _ => none
        | some _ =>
          let hp0 := pushFrame hp "AnimatedContent" ms
          match deserInfoInvokeChild? childHooks? contentVal [.i32 (if cur then 1 else 0), .ext .composer, .i32 0] jh hp0 with
          | some (jh1, hp1) =>
            match hp1.frameStack with
            | f :: frest =>
              some (none, jh1, emitNode { hp1 with frameStack := frest }
                (.animatedContent (if cur then "true" else "false") f.mods f.children))
            | [] => none
          | none => none
      | none => none
    | _, _ => none
  | 16 =>
    match method, args with
    | "getPausedMessage", [.ext (.user (.tag 0))] => some (some (.ext (.user (.tagged 0 "PausedMessage"))), jh, hp)
    | "ScaleInfoMessage", [.ext (.user (.tag 0)), .f32 s] =>
      some (some (.ext (.user (.tagged 0 ("Scale:" ++ toString s.toBits)))), jh, hp)
    | "persistentListOf", [.heapRef arrAddr] =>
      match jh.get? arrAddr with
      | some (.objArray _ elems) =>
        let id := hp.user.nextListId
        let u' := { deserInfoSetList hp.user id elems.toList with nextListId := id + 1 }
        some (some (.ext (.user (.refId 4 id))), jh, { hp with user := u' })
      | _ => none
    | _, _ => none
  | 17 =>
    match method, args with
    | "getRectangleShape", [] => some (some (.ext (.user (.tagged 2 "Rectangle"))), jh, hp)
    | "TopAppBar-gNPyAyM",
        [titleVal, modVal, navIconVal, _, _, _, _, _, _, .ext .composer, _, .i32 dfltMask] =>
      match extractDefaultedMods? dfltMask 2 modVal with
      | some ms =>
        match childHooks? with
        | none =>
          match titleVal, navIconVal with
          | .ext (.composableLambda _ tTarget _ 2), .ext (.composableLambda _ nTarget _ 2) =>
            some (none, jh, emitNode hp (.custom "TopAppBar"
              [("title", deserInfoShortLambdaName tTarget),
               ("navigationIcon", deserInfoShortLambdaName nTarget)] ms []))
          | _, _ => none
        | some _ =>
          let hpT0 := pushFrame hp "Title" []
          match deserInfoInvokeChild? childHooks? titleVal [.ext .composer, .i32 0] jh hpT0 with
          | some (jh1, hpT1) =>
            match hpT1.frameStack with
            | fT :: rest1 =>
              let hpN0 := pushFrame { hpT1 with frameStack := rest1 } "NavIcon" ms
              match deserInfoInvokeChild? childHooks? navIconVal [.ext .composer, .i32 0] jh1 hpN0 with
              | some (jh2, hpN1) =>
                match hpN1.frameStack with
                | fN :: rest2 =>
                  some (none, jh2, emitNode { hpN1 with frameStack := rest2 }
                    (.custom "TopAppBar" [] fN.mods (fT.children ++ fN.children)))
                | [] => none
              | none => none
            | [] => none
          | none => none
      | none => none
    | "OffsetInfoMessage", [.ext (.user (.tag 0)), .f32 x, .f32 y] =>
      some (some (.ext (.user (.tagged 0 ("Offset:" ++ toString x.toBits ++ "," ++ toString y.toBits)))), jh, hp)
    | _, _ => none
  | 19 =>
    match method, args with
    | "consumeWindowInsets", [modVal, .ext (.user (.tagged 1 tag))] =>
      (extractMods? modVal).map fun ms =>
        (some (.ext (.modifier (ms ++ [.custom "consumeWindowInsets" [tag]]))), jh, hp)
    | "rememberScrollState", [.i32 initVal, .ext .composer, _, _] =>
      some (some (.ext (.user (.num64 2 initVal.toUInt64))), jh, hp)
    | "columnMeasurePolicy", _ =>
      some (some (.ext (.measurePolicy "Column")), jh, hp)
    | _, _ => none
  | 20 =>
    match method, args with
    | "nestedScroll$default", [modVal, .ext (.user (.tag 2)), _, _, _] =>
      (extractMods? modVal).map fun ms =>
        (some (.ext (.modifier (ms ++ [.custom "nestedScroll" []]))), jh, hp)
    | "getLocalContentColor", [] => some (some (.ext (.user (.tag 12))), jh, hp)
    | "rememberUpdatedState", [val0, .ext .composer, _] =>
      let (sid, comp') := Compose.allocMutableState hp.composer val0
      some (some (.ext (.stateRef sid)), jh, { hp with composer := comp' })
    | "rememberSerializable",
        [_, .ext (.user (.tagged 5 _)), _, .ext (.lambda target capId 0), .ext .composer, _, _] =>
      match childHooks? with
      | none => none
      | some ch =>
        match getLambda? hp capId, deserInfoResolveLambdaProg target with
        | some (storedTarget, caps), some (prog, fuel) =>
          if storedTarget == target then evalLiftedStatic ch fuel prog caps jh hp else none
        | _, _ => none
    | "CellUniverseInfoCard", _ =>
      if isRecomposeStub then some (none, jh, recordRecompose hp args)
      else
        if desc == "(Lkotlinx/collections/immutable/ImmutableList;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardState;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
          match args with
          | [itemsList, cardSt, modVal, .ext .composer, _, .i32 dfltMask] =>
            (extractDefaultedMods? dfltMask 4 modVal).map fun ms =>
              let hp1 := emitNode hp (.custom "CellUniverseInfoCard_overload2" [] ms [])
              (none, jh, { hp1 with user := { hp1.user with lastInfoCard1Args := some (itemsList, cardSt) } })
          | _ => none
        else if desc == "(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoCardContent;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" then
          match args with
          | [cardContent, modVal, .ext .composer, _, .i32 dfltMask] =>
            (extractDefaultedMods? dfltMask 2 modVal).map fun ms =>
              let hp1 := emitNode hp (.custom "CellUniverseInfoCard_overload3" [] ms [])
              (none, jh, { hp1 with user := { hp1.user with lastInfoCard2Content := some cardContent } })
          | _ => none
        else
          some (none, jh, recordRecompose hp args)
    | _, _ => none
  | 22 =>
    match method, args with
    | "verticalScroll$default", [modVal, .ext (.user (.num64 2 _)), _, _, _, _, _] =>
      (extractMods? modVal).map fun ms =>
        (some (.ext (.modifier (ms ++ [.custom "verticalScroll" []]))), jh, hp)
    | "deserializationSection", [scope, title, msgs] =>
      match childHooks? with
      | none => none
      | some ch =>
        evalLiftedVoidStatic ch 100 DeserializationInfoPaneKt_deserializationSection_prog [scope, title, msgs] jh hp
    | "DeserializationMessage", [scope, msg, comp, chg] =>
      match childHooks? with
      | none => some (none, jh, recordRecompose hp args)
      | some ch =>
        evalLiftedVoidStatic ch 130 DeserializationInfoPaneKt_DeserializationMessage_prog
          [scope, msg, comp, chg] jh hp
    | _, _ => none
  | 23 =>
    match method, args with
    | "collectionSizeOrDefault", [.ext (.user (.refId 4 id)), .i32 _] =>
      (deserInfoGetList hp.user id).map fun xs => (some (.i32 (UInt32.ofNat xs.length)), jh, hp)
    | "DeserializationInfoPane", _ => some (none, jh, recordRecompose hp args)
    | _, _ => none
  | 24 =>
    match method, args with
    | "composableLambdaInstance", [.i32 key, _, .heapRef addr] =>
      some (some (.ext (.composableLambda key "items$default$4" addr 4)), jh, hp)
    | "heightIn-VpY3zN4$default", [modVal, .f32 minDp, _, .i32 mask, _] =>
      let minStr := if (mask &&& 1) != 0 then "unspec" else toString minDp.toBits
      (extractMods? modVal).map fun ms =>
        (some (.ext (.modifier (ms ++ [.custom "heightIn" [minStr]]))), jh, hp)
    | "getDeserializationFailed", [.ext (.user (.tag 0))] =>
      some (some (.ext (.user (.tagged 0 "DeserializationFailed"))), jh, hp)
    | _, _ => none
  | 27 =>
    match method, args with
    | "getDeserializationSucceeded", [.ext (.user (.tag 0))] =>
      some (some (.ext (.user (.tagged 0 "DeserializationSucceeded"))), jh, hp)
    | "parameterizedStringResource", [.ext (.user (.tagged 0 s)), .ext .composer, _] =>
      some (some (.str s), jh, hp)
    | _, _ => none
  | 28 =>
    match method, args with
    | "DeserializationInfoTopAppBar",
        [isSuccVal, isDlgVal, _, onBackVal, modVal, .ext .composer, _, .i32 dfltMask] =>
      if isRecomposeStub then some (none, jh, recordRecompose hp args)
      else
        match extractBool? isSuccVal, extractBool? isDlgVal, extractStr? onBackVal,
              extractDefaultedMods? dfltMask 16 modVal with
        | some sb, some db, some onBack, some ms =>
          some (none, jh, emitNode hp (.custom "DeserializationInfoTopAppBar"
            [("isSuccessful", toString sb), ("isDialog", toString db), ("onBack", onBack)] ms []))
        | _, _, _, _ => none
    | "CellUniverseInfoExpandButton", [isExpVal, cbVal, modVal, .ext .composer, _, .i32 dfltMask] =>
      if isRecomposeStub then some (none, jh, recordRecompose hp args)
      else
        match extractBool? isExpVal, extractDefaultedMods? dfltMask 4 modVal with
        | some eb, some ms =>
          let cbTag := match cbVal with
            | .heapRef addr =>
              match jh.get? addr with
              | some (.instance c _) => c
              | _ => "heapRef"
            | v => (extractStr? v).getD "unknown"
          some (none, jh, emitNode hp (.custom "CellUniverseInfoExpandButton"
            [("isExpanded", toString eb), ("callback", cbTag)] ms []))
        | _, _ => none
    | _, _ => none
  | 29 =>
    match method, args with
    | "PaddingValues-YgX7TsA$default", [.f32 h, .f32 v, .i32 mask, _] =>
      let hStr := if (mask &&& 1) != 0 then "0" else toString h.toBits
      let vStr := if (mask &&& 2) != 0 then "0" else toString v.toBits
      some (some (.ext (.user (.tagged 1 ("hv:" ++ hStr ++ "," ++ vStr)))), jh, hp)
    | "PaddingValues-a9UjIt4$default", [.f32 s, .f32 t, .f32 e, .f32 b, .i32 mask, _] =>
      let sStr := if (mask &&& 1) != 0 then "0" else toString s.toBits
      let tStr := if (mask &&& 2) != 0 then "0" else toString t.toBits
      let eStr := if (mask &&& 4) != 0 then "0" else toString e.toBits
      let bStr := if (mask &&& 8) != 0 then "0" else toString b.toBits
      some (some (.ext (.user (.tagged 1 ("steb:" ++ sStr ++ "," ++ tStr ++ "," ++ eStr ++ "," ++ bStr)))), jh, hp)
    | "onConsumedWindowInsetsChanged", [modVal, lamVal] =>
      match extractMods? modVal, extractStr? lamVal with
      | some ms, some lamNm =>
        some (some (.ext (.modifier (ms ++ [.custom "onConsumedWindowInsetsChanged" [lamNm]]))), jh, hp)
      | _, _ => none
    | "access$DeserializationMessage", [scope, msg, comp, chg] =>
      match childHooks? with
      | none => none
      | some ch =>
        evalLiftedVoidStatic ch 130 DeserializationInfoPaneKt_access_DeserializationMessage_prog
          [scope, msg, comp, chg] jh hp
    | "CellUniverseInfoCard$lambda$0", [stVal] =>
      match childHooks? with
      | none => none
      | some ch =>
        evalLiftedStatic ch 25 CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_0_prog [stVal] jh hp
    | _, _ => none
  | 31 =>
    match method, args with
    | "GenerationsPerSecondLongMessage", [.ext (.user (.tag 0)), .f64 d] =>
      some (some (.ext (.user (.tagged 0 ("GpsLong:" ++ toString d.toBits)))), jh, hp)
    | _, _ => none
  | 32 =>
    match method, args with
    | "GenerationsPerSecondShortMessage", [.ext (.user (.tag 0)), .f64 d] =>
      some (some (.ext (.user (.tagged 0 ("GpsShort:" ++ toString d.toBits)))), jh, hp)
    | _, _ => none
  | 33 =>
    match method, args with
    | "rememberCellUniverseInfoItemState", [isChk, comp, chg, dflt] =>
      match childHooks? with
      | none => none
      | some ch =>
        evalLiftedStatic ch 150 CellUniverseInfoItemStateKt_rememberCellUniverseInfoItemState_prog
          [isChk, comp, chg, dflt] jh hp
    | _, _ => none
  | _ => none

private def deserInfoInvokeComposableLambda
    (childHooks? : Option (Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap))
    (target : String) (_caps _extraArgs : List DeserInfoVal)
    (jh : Jvm.JvmHeap DeserInfoComposeExt) (hp : DeserInfoHeap) :
    Option (Jvm.JvmHeap DeserInfoComposeExt × DeserInfoHeap) :=
  match childHooks? with
  | none =>
    some (jh, emitNode hp (.custom "ComposableChild" [("target", deserInfoShortLambdaName target)] [] []))
  | some ch =>
    match deserInfoResolveLambdaProg target with
    | some (prog, fuel) =>
      match evalLiftedStatic ch fuel prog (_caps ++ _extraArgs) jh hp with
      | some (_, jh', hp') => some (jh', hp')
      | none => none
    | none => none

private def deserInfoHooksWith
    (childHooks? : Option (Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap))
    (isRecomposeStub : Bool := false) :
    Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap :=
  let baseHooks := mkComposeHooks
    (isSubtypeOf := deserInfoIsSubtype)
    (userInstanceOf := deserInfoUserInstanceOf)
    (userCheckCast := deserInfoUserCheckCast)
    (descArity := deserInfoDescArity)
    (userEqualsModeled := fun _ => true)
    (userRefEq? := fun a b => some (a == b))
    (userGetStatic := deserInfoGetStatic)
    (userInvokeSpecial := deserInfoInvokeSpecial childHooks?)
    (userInvokeVirtual := deserInfoInvokeVirtual childHooks?)
    (userInvokeInterface := deserInfoInvokeInterface childHooks?)
    (userInvokeStatic := deserInfoInvokeStatic childHooks? isRecomposeStub)
    (invokeComposableLambda := deserInfoInvokeComposableLambda childHooks?)
  { baseHooks with stepNewClass := deserInfoStepNewClass }

private def deserInfoHooksRecomp : Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap :=
  deserInfoHooksWith none (isRecomposeStub := true)

private def deserInfoHooks0 : Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap :=
  deserInfoHooksWith none

private def deserInfoHooks1 : Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap :=
  deserInfoHooksWith (some deserInfoHooks0)

private def deserInfoHooks2 : Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap :=
  deserInfoHooksWith (some deserInfoHooks1)

private def deserInfoHooks3 : Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap :=
  deserInfoHooksWith (some deserInfoHooks2)

private def deserInfoHooks4 : Jvm.JvmHooks DeserInfoComposeExt DeserInfoHeap :=
  deserInfoHooksWith (some deserInfoHooks3)

/-! ### Helper Predicates & Constants -/

private def deserInfoItems1JvmHeap : Jvm.JvmHeap DeserInfoComposeExt :=
  let (addr, h1) := ({} : Jvm.JvmHeap DeserInfoComposeExt).allocFast (.instance deserInfoClsItems1 [])
  h1.setStatic deserInfoClsItems1 "INSTANCE" (.heapRef addr)

private def deserInfoOnBackLam : DeserInfoVal :=
  .ext (.lambda "onBack" 0 0)

private def deserInfoSetExpandedLam : DeserInfoVal :=
  .ext (.lambda "setIsExpanded" 0 1)

private def deserInfoHasTopAppBarNode (isSucc isDlg : String) (tree : List UiNode) : Bool :=
  UiNode.existsNode
    (fun
      | .custom "DeserializationInfoTopAppBar" props _ _ =>
        props == [("isSuccessful", isSucc), ("isDialog", isDlg), ("onBack", "onBack")]
      | _ => false)
    tree

private def deserInfoHasExpandBtnNode (isExp : String) (tree : List UiNode) : Bool :=
  UiNode.existsNode
    (fun
      | .custom "CellUniverseInfoExpandButton" props _ _ =>
        props == [("isExpanded", isExp), ("callback", deserInfoClsSetExpandedRef)]
      | _ => false)
    tree

private def deserInfoCountInfoItems (tree : List UiNode) : Nat :=
  UiNode.countNodes
    (fun
      | .custom "InfoItem" _ _ _ => true
      | _ => false)
    tree

private def deserInfoHasAnimatedContent (target : String) (tree : List UiNode) : Bool :=
  UiNode.existsNode
    (fun
      | .animatedContent t [.custom "paddingDp" [_]] _ => t == target
      | _ => false)
    tree

/-! ### Part 1: `DeserializationInfoPaneKt` and `$deserializationSection$$inlined$items$default$1..4` (31 methods) -/

theorem deserializationSection_itemsDefault1_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_1_init_prog
        (deserInfoInitState [(0, .heapRef 0)] { user := {} }
          (deserInfoObjHeap (.instance deserInfoClsItems1 []))) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationSection_itemsDefault1_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 30
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_1_clinit_prog
        (deserInfoInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? deserInfoClsItems1 "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem deserializationSection_itemsDefault1_invoke_null_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_1_invoke_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .ext (.user (.tagged 0 "err1")))]
          { user := {} } deserInfoItems1JvmHeap) =
        some (.null, endSt) := by
  jvm_prove

theorem deserializationSection_itemsDefault1_invoke_bridge_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 30
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_1_invoke_1_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .ext (.user (.tagged 0 "err1")))]
          { user := {} } deserInfoItems1JvmHeap) =
        some (.null, endSt) := by
  jvm_prove

theorem deserializationSection_itemsDefault2_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_2_init_prog
        (deserInfoInitState
          [(0, .heapRef 0), (1, .ext (.user (.tagged 4 "k"))), (2, .ext (.user (.msgList ["m0", "m1"])))]
          { user := {} } (deserInfoObjHeap (.instance deserInfoClsItems2 (deserInfoNewClassFields deserInfoClsItems2)))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$key" = some (.ext (.user (.tagged 4 "k"))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$items" = some (.ext (.user (.msgList ["m0", "m1"]))) := by
  jvm_prove

theorem deserializationSection_itemsDefault2_invoke_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_2_invoke_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .i32 0)] { user := {} }
          (deserInfoObjHeap (.instance deserInfoClsItems2
            [("$key", .ext (.user (.tagged 4 "k"))), ("$items", .ext (.user (.msgList ["m0", "m1"])))]))) =
        some (.str "k:m0", endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_2_invoke_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .i32 1)] { user := {} }
          (deserInfoObjHeap (.instance deserInfoClsItems2
            [("$key", .ext (.user (.tagged 4 "k"))), ("$items", .ext (.user (.msgList ["m0", "m1"])))]))) =
        some (.str "k:m1", endSt)) := by
  jvm_prove

theorem deserializationSection_itemsDefault2_invoke_bridge_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 40
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_2_invoke_1_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .boxedInt 1)] { user := {} }
          (deserInfoObjHeap (.instance deserInfoClsItems2
            [("$key", .ext (.user (.tagged 4 "k"))), ("$items", .ext (.user (.msgList ["m0", "m1"])))]))) =
        some (.str "k:m1", endSt) := by
  jvm_prove

theorem deserializationSection_itemsDefault3_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_3_init_prog
        (deserInfoInitState
          [(0, .heapRef 0), (1, .ext (.user (.tagged 4 "ct"))), (2, .ext (.user (.msgList ["m0", "m1"])))]
          { user := {} } (deserInfoObjHeap (.instance deserInfoClsItems3 (deserInfoNewClassFields deserInfoClsItems3)))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$contentType" = some (.ext (.user (.tagged 4 "ct"))) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$items" = some (.ext (.user (.msgList ["m0", "m1"]))) := by
  jvm_prove

theorem deserializationSection_itemsDefault3_invoke_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_3_invoke_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .i32 0)] { user := {} }
          (deserInfoObjHeap (.instance deserInfoClsItems3
            [("$contentType", .ext (.user (.tagged 4 "ct"))), ("$items", .ext (.user (.msgList ["m0", "m1"])))]))) =
        some (.str "ct:m0", endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_3_invoke_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .i32 1)] { user := {} }
          (deserInfoObjHeap (.instance deserInfoClsItems3
            [("$contentType", .ext (.user (.tagged 4 "ct"))), ("$items", .ext (.user (.msgList ["m0", "m1"])))]))) =
        some (.str "ct:m1", endSt)) := by
  jvm_prove

theorem deserializationSection_itemsDefault3_invoke_bridge_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks3 50
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_3_invoke_1_prog
        (deserInfoInitState [(0, .heapRef 1), (1, .boxedInt 0)] { user := {} }
          (deserInfoItems1JvmHeap.allocFast
            (.instance deserInfoClsItems3
              [("$contentType", .heapRef 0), ("$items", .ext (.user (.msgList ["m0", "m1"])))] )).2) =
        some (.null, endSt) := by
  jvm_prove

theorem deserializationSection_itemsDefault4_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_4_init_prog
        (deserInfoInitState
          [(0, .heapRef 0), (1, .ext (.user (.msgList ["e0", "e1"])))]
          { user := {} } (deserInfoObjHeap (.instance deserInfoClsItems4 (deserInfoNewClassFields deserInfoClsItems4)))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$items" = some (.ext (.user (.msgList ["e0", "e1"]))) := by
  jvm_prove

theorem deserializationSection_itemsDefault4_invoke_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks3 150
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_4_invoke_prog
        (deserInfoInitState
          [(0, .heapRef 0), (1, .ext (.user (.tag 8))), (2, .i32 1),
           (3, .ext .composer), (4, .i32 0)]
          (deserInfoLambdaInitHeap {})
          (deserInfoObjHeap (.instance deserInfoClsItems4 [("$items", .ext (.user (.msgList ["e0", "e1"])))]))) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.text "e1" []] := by
  jvm_prove

theorem deserializationSection_itemsDefault4_invoke_bridge_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks4 180
        DeserializationInfoPaneKt_deserializationSection__inlined_items_default_4_invoke_1_prog
        (deserInfoInitState
          [(0, .heapRef 0), (1, .ext (.user (.tag 8))), (2, .boxedInt 0),
           (3, .ext .composer), (4, .boxedInt 0)]
          (deserInfoLambdaInitHeap {})
          (deserInfoObjHeap (.instance deserInfoClsItems4 [("$items", .ext (.user (.msgList ["e0", "e1"])))]))) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "e0" []] := by
  jvm_prove

theorem deserializationMessage_emits_text_and_updateScope_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 140
        DeserializationInfoPaneKt_DeserializationMessage_prog
        (deserInfoInitState
          [(0, .ext (.user (.tag 8))), (1, .ext (.user (.tagged 0 "bad line"))),
           (2, .ext .composer), (3, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.text "bad line" []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  jvm_prove

theorem deserializationMessage_lambda0_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooksRecomp 30
        DeserializationInfoPaneKt_DeserializationMessage_lambda_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.tag 8))), (1, .ext (.user (.tagged 0 "bad line"))),
           (2, .i32 0), (3, .ext .composer), (4, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

theorem deserializationMessage_access_bridge_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 150
        DeserializationInfoPaneKt_access_DeserializationMessage_prog
        (deserInfoInitState
          [(0, .ext (.user (.tag 8))), (1, .ext (.user (.tagged 0 "warn1"))),
           (2, .ext .composer), (3, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.text "warn1" []] := by
  jvm_prove

theorem deserializationSection_lambda0_header_text_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        DeserializationInfoPaneKt_deserializationSection_lambda_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.tagged 0 "Errors"))), (1, .ext (.user (.tag 8))),
           (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Errors" []] := by
  jvm_prove

theorem deserializationSection_emits_header_and_items_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 120
        DeserializationInfoPaneKt_deserializationSection_prog
        (deserInfoInitState
          [(0, .ext (.user (.tag 7))), (1, .ext (.user (.tagged 0 "Errors"))),
           (2, .ext (.user (.msgList ["e1", "e2"])))]
          (deserInfoLambdaInitHeap {}) deserInfoItems1JvmHeap) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LazyItem" [] [] [.text "Errors" []],
         .custom "LazyItems" [("count", "2")] [] []] ∧
      endSt.heap.user.lazyItemsCounts = [2] := by
  jvm_prove

theorem deserializationInfoPane_lambda0010_sets_insets_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_0_1_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 6 10))), (1, .ext (.windowInsets "ime"))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.lastConsumedInsets = some "ime" := by
  jvm_prove

theorem deserializationInfoPane_lambda0020_sections_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks2 120
        DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_0_2_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.deser 2 false (.successful [])))), (1, .ext (.user (.tag 7)))]
          (deserInfoLambdaInitHeap {}) deserInfoItems1JvmHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = []) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks2 150
        DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_0_2_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.deser 2 false (.successful ["w1"])))), (1, .ext (.user (.tag 7)))]
          (deserInfoLambdaInitHeap {}) deserInfoItems1JvmHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LazyItem" [] [] [.text "Warnings" []],
         .custom "LazyItems" [("count", "1")] [] []]) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks2 200
        DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_0_2_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.deser 2 false (.unsuccessful ["w1"] ["e1", "e2"])))),
           (1, .ext (.user (.tag 7)))]
          (deserInfoLambdaInitHeap {}) deserInfoItems1JvmHeap) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "LazyItem" [] [] [.text "Errors" []],
         .custom "LazyItems" [("count", "2")] [] [],
         .custom "LazyItem" [] [] [.text "Warnings" []],
         .custom "LazyItems" [("count", "1")] [] []]) := by
  jvm_prove

theorem deserializationInfoTopAppBar_lambda0_title_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_0_prog
        (deserInfoInitState [(0, .i32 1), (1, .ext .composer), (2, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "DeserializationSucceeded" []]) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_0_prog
        (deserInfoInitState [(0, .i32 0), (1, .ext .composer), (2, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "DeserializationFailed" []]) := by
  jvm_prove

theorem deserializationInfoTopAppBar_lambda100_text_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.tagged 0 "Close"))), (1, .ext .composer), (2, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Close" []] := by
  jvm_prove

theorem deserializationInfoTopAppBar_lambda10_plainTooltip_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 120
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.tagged 0 "Back"))), (1, .ext .tooltipScope),
           (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.plainTooltip [] [.custom "ComposableChild" [("target", "DeserializationInfoTopAppBar$lambda$1$0$0")] [] []]] := by
  jvm_prove

theorem deserializationInfoTopAppBar_lambda110_icon_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_1_0_prog
        (deserInfoInitState
          [(0, .ext (.iconVector "Icons.Filled.Close")), (1, .ext (.user (.tagged 0 "Close"))),
           (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon "Icons.Filled.Close" (some "Close") []] := by
  jvm_prove

theorem deserializationInfoTopAppBar_lambda11_iconButton_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 120
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_1_prog
        (deserInfoInitState
          [(0, deserInfoOnBackLam), (1, .ext (.iconVector "Icons.AutoMirrored.Filled.ArrowBack")),
           (2, .ext (.user (.tagged 0 "Back"))), (3, .ext .composer), (4, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconButton "onBack" []
          [.custom "ComposableChild" [("target", "DeserializationInfoTopAppBar$lambda$1$1$0")] [] []]] := by
  jvm_prove

theorem deserializationInfoTopAppBar_lambda1_navIcon_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 150
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_prog
        (deserInfoInitState
          [(0, .i32 1), (1, deserInfoOnBackLam), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.tooltipBox
          [.custom "ComposableChild" [("target", "DeserializationInfoTopAppBar$lambda$1$0")] [] []] []
          [.custom "ComposableChild" [("target", "DeserializationInfoTopAppBar$lambda$1$1")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.ext (.user (.tagged 0 "Close"))] ∧
      (getLambda? endSt.heap 1).map Prod.snd =
        some [deserInfoOnBackLam, .ext (.iconVector "Icons.Filled.Close"), .ext (.user (.tagged 0 "Close"))]) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 150
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_1_prog
        (deserInfoInitState
          [(0, .i32 0), (1, deserInfoOnBackLam), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.tooltipBox
          [.custom "ComposableChild" [("target", "DeserializationInfoTopAppBar$lambda$1$0")] [] []] []
          [.custom "ComposableChild" [("target", "DeserializationInfoTopAppBar$lambda$1$1")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.ext (.user (.tagged 0 "Back"))] ∧
      (getLambda? endSt.heap 1).map Prod.snd =
        some [deserInfoOnBackLam, .ext (.iconVector "Icons.AutoMirrored.Filled.ArrowBack"),
              .ext (.user (.tagged 0 "Back"))]) := by
  jvm_prove

theorem deserializationInfoTopAppBar_succeeded_dialog_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 240
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_prog
        (deserInfoInitState
          [(0, .i32 1), (1, .i32 1), (2, .ext (.user (.tag 1))),
           (3, deserInfoOnBackLam), (4, .ext (.modifier [])),
           (5, .ext .composer), (6, .i32 0), (7, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "TopAppBar"
          [("title", "DeserializationInfoTopAppBar$lambda$0"),
           ("navigationIcon", "DeserializationInfoTopAppBar$lambda$1")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  jvm_prove

theorem deserializationInfoTopAppBar_failed_fullscreen_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 240
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_prog
        (deserInfoInitState
          [(0, .i32 0), (1, .i32 0), (2, .ext (.user (.tag 1))),
           (3, deserInfoOnBackLam), (4, .null),
           (5, .ext .composer), (6, .i32 0), (7, .i32 16)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "TopAppBar"
          [("title", "DeserializationInfoTopAppBar$lambda$0"),
           ("navigationIcon", "DeserializationInfoTopAppBar$lambda$1")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  jvm_prove

theorem deserializationInfoTopAppBar_lambda2_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooksRecomp 30
        DeserializationInfoPaneKt_DeserializationInfoTopAppBar_lambda_2_prog
        (deserInfoInitState
          [(0, .i32 1), (1, .i32 0), (2, .ext (.user (.tag 1))),
           (3, deserInfoOnBackLam), (4, .ext (.modifier [])),
           (5, .i32 0), (6, .i32 0), (7, .ext .composer), (8, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

private def deserInfoHasLazyColumnNode (tree : List UiNode) : Bool :=
  UiNode.existsNode
    (fun
      | .custom "LazyColumn" [_, ("content", "DeserializationInfoPane$lambda$0$0$2$0")] _ _ => true
      | _ => false)
    tree

theorem deserializationInfoPane_lambda0_emits_column_and_lazyColumn_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 550
        DeserializationInfoPaneKt_DeserializationInfoPane_lambda_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.deser 2 false (.unsuccessful ["w1"] ["e1"])))),
           (1, .ext (.user (.deser 0 true (.unsuccessful ["w1"] ["e1"])))),
           (2, deserInfoOnBackLam), (3, .ext .composer), (4, .i32 0)]
          (deserInfoLambdaInitHeap {}) deserInfoItems1JvmHeap) =
        some (.ext .unitObj, endSt) ∧
      deserInfoHasTopAppBarNode "false" "true" endSt.heap.rootNodes = true ∧
      deserInfoHasLazyColumnNode endSt.heap.rootNodes = true := by
  jvm_prove

theorem deserializationInfoPane_dialog_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 250
        DeserializationInfoPaneKt_DeserializationInfoPane_prog
        (deserInfoInitState
          [(0, .ext (.user (.deser 0 true (.unsuccessful ["w1"] ["e1", "e2"])))),
           (1, deserInfoOnBackLam), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 4)]
          { user := {} } deserInfoItems1JvmHeap) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "Surface" [("shape", "Large"), ("content", "DeserializationInfoPane$lambda$0")]
          [.custom "paddingValues" ["hv:0," ++ toString (Jvm.i32ToFloat32 48).toBits],
           .custom "consumeWindowInsets" ["hv:0," ++ toString (Jvm.i32ToFloat32 48).toBits]] []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  jvm_prove

theorem deserializationInfoPane_fullscreen_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 250
        DeserializationInfoPaneKt_DeserializationInfoPane_prog
        (deserInfoInitState
          [(0, .ext (.user (.deser 0 false (.successful ["w1"])))),
           (1, deserInfoOnBackLam), (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := {} } deserInfoItems1JvmHeap) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "Surface" [("shape", "Rectangle"), ("content", "DeserializationInfoPane$lambda$0")]
          [.fillMaxSize none] []] ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  jvm_prove

theorem deserializationInfoPane_lambda1_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooksRecomp 30
        DeserializationInfoPaneKt_DeserializationInfoPane_lambda_1_prog
        (deserInfoInitState
          [(0, .ext (.user (.deser 0 false (.successful [])))), (1, deserInfoOnBackLam),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0),
           (5, .ext .composer), (6, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

/-! ### Part 2: `CellUniverseInfoCardKt`, `$CellUniverseInfoCard$6$1$1$2$1`, and `CellUniverseInfoItemStateKt` (23 methods) -/

theorem rememberCellUniverseInfoItemState_lambda00_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        CellUniverseInfoItemStateKt_rememberCellUniverseInfoItemState_lambda_0_0_prog
        (deserInfoInitState [(0, .i32 1)]) =
        some (.ext (.user (.refId 3 10)), endSt) ∧
      deserInfoGetItemState endSt.heap.user 10 = some true) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 20
        CellUniverseInfoItemStateKt_rememberCellUniverseInfoItemState_lambda_0_0_prog
        (deserInfoInitState [(0, .i32 0)]) =
        some (.ext (.user (.refId 3 10)), endSt) ∧
      deserInfoGetItemState endSt.heap.user 10 = some false) := by
  jvm_prove

theorem rememberCellUniverseInfoItemState_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 150
        CellUniverseInfoItemStateKt_rememberCellUniverseInfoItemState_prog
        (deserInfoInitState [(0, .i32 0), (1, .ext .composer), (2, .i32 0), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext (.user (.refId 3 10)), endSt) ∧
      deserInfoGetItemState endSt.heap.user 10 = some false) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 150
        CellUniverseInfoItemStateKt_rememberCellUniverseInfoItemState_prog
        (deserInfoInitState [(0, .i32 0), (1, .ext .composer), (2, .i32 0), (3, .i32 1)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext (.user (.refId 3 10)), endSt) ∧
      deserInfoGetItemState endSt.heap.user 10 = some true) := by
  jvm_prove

theorem cellUniverseInfoCard_setIsExpandedRef_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_6_1_1_2_1_init_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .ext (.user (.refId 1 0)))] { user := {} }
          (deserInfoObjHeap (.instance deserInfoClsSetExpandedRef
            (deserInfoNewClassFields deserInfoClsSetExpandedRef)))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.user (.refId 1 0))) := by
  jvm_prove

theorem cellUniverseInfoCard_setIsExpandedRef_invoke_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_6_1_1_2_1_invoke_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .i32 1)]
          { user := { cardContents := [(0, { expanded := false })] } }
          (deserInfoObjHeap (.instance deserInfoClsSetExpandedRef [("receiver", .ext (.user (.refId 1 0)))]))) =
        some (.unit, endSt) ∧
      endSt.heap.user.lastSetIsExpanded = some true) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_6_1_1_2_1_invoke_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .i32 0)]
          { user := { cardContents := [(0, { expanded := true })] } }
          (deserInfoObjHeap (.instance deserInfoClsSetExpandedRef [("receiver", .ext (.user (.refId 1 0)))]))) =
        some (.unit, endSt) ∧
      endSt.heap.user.lastSetIsExpanded = some false) := by
  jvm_prove

theorem cellUniverseInfoCard_setIsExpandedRef_invoke_bridge_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 40
        CellUniverseInfoCardKt_CellUniverseInfoCard_6_1_1_2_1_invoke_1_prog
        (deserInfoInitState [(0, .heapRef 0), (1, .boxedBool true)]
          { user := { cardContents := [(0, { expanded := false })] } }
          (deserInfoObjHeap (.instance deserInfoClsSetExpandedRef [("receiver", .ext (.user (.refId 1 0)))]))) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.lastSetIsExpanded = some true := by
  jvm_prove

theorem cellUniverseInfoExpandButton_lambda00_text_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_0_prog
        (deserInfoInitState [(0, .i32 1), (1, .ext .composer), (2, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Collapse" []]) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_0_prog
        (deserInfoInitState [(0, .i32 0), (1, .ext .composer), (2, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text "Expand" []]) := by
  jvm_prove

theorem cellUniverseInfoExpandButton_lambda0_tooltip_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 120
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_prog
        (deserInfoInitState [(0, .i32 1), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.plainTooltip [] [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$0$0")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.i32 1]) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 120
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_0_prog
        (deserInfoInitState [(0, .i32 0), (1, .ext .tooltipScope), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.plainTooltip [] [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$0$0")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.i32 0]) := by
  jvm_prove

theorem cellUniverseInfoExpandButton_lambda10_icon_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_1_0_prog
        (deserInfoInitState [(0, .i32 1), (1, .ext .composer), (2, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon "Icons.Filled.ExpandLess" (some "Collapse") []]) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_1_0_prog
        (deserInfoInitState [(0, .i32 0), (1, .ext .composer), (2, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.icon "Icons.Filled.ExpandMore" (some "Expand") []]) := by
  jvm_prove

theorem cellUniverseInfoExpandButton_lambda1_toggleButton_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 120
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_1_prog
        (deserInfoInitState
          [(0, .i32 1), (1, deserInfoSetExpandedLam), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconToggleButton true "setIsExpanded" []
          [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$1$0")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.i32 1]) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 120
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_1_prog
        (deserInfoInitState
          [(0, .i32 0), (1, deserInfoSetExpandedLam), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.iconToggleButton false "setIsExpanded" []
          [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$1$0")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.i32 0]) := by
  jvm_prove

theorem cellUniverseInfoExpandButton_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 200
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_prog
        (deserInfoInitState
          [(0, .i32 1), (1, deserInfoSetExpandedLam), (2, .ext (.modifier [])),
           (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.tooltipBox
          [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$0")] [] []] []
          [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$1")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.i32 1] ∧
      (getLambda? endSt.heap 1).map Prod.snd = some [.i32 1, deserInfoSetExpandedLam] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 200
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_prog
        (deserInfoInitState
          [(0, .i32 0), (1, deserInfoSetExpandedLam), (2, .null),
           (3, .ext .composer), (4, .i32 0), (5, .i32 4)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.tooltipBox
          [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$0")] [] []] []
          [.custom "ComposableChild" [("target", "CellUniverseInfoExpandButton$lambda$1")] [] []]] ∧
      (getLambda? endSt.heap 0).map Prod.snd = some [.i32 0] ∧
      (getLambda? endSt.heap 1).map Prod.snd = some [.i32 0, deserInfoSetExpandedLam] ∧
      endSt.heap.updateScopeLambda.isSome = true) := by
  jvm_prove

theorem cellUniverseInfoExpandButton_lambda2_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooksRecomp 30
        CellUniverseInfoCardKt_CellUniverseInfoExpandButton_lambda_2_prog
        (deserInfoInitState
          [(0, .i32 1), (1, deserInfoSetExpandedLam), (2, .ext (.modifier [])),
           (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

private def deserInfoPausedStateHeap : DeserInfoHeap :=
  { composer := (Compose.allocMutableState (Compose.startRestartGroup {} 0) (.ext (.user (.tag 13)))).2,
    user := {} }

private def deserInfoRunningStateHeap : DeserInfoHeap :=
  { composer := (Compose.allocMutableState (Compose.startRestartGroup {} 0)
      (.ext (.user (.num64 0 0x404E000000000000)))).2,
    user := {} }

theorem cellUniverseInfoCard_lambda0_reads_evolutionStatus_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_0_prog
        (deserInfoInitState [(0, .ext (.stateRef 0))] deserInfoPausedStateHeap) =
        some (.ext (.user (.tag 13)), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_0_prog
        (deserInfoInitState [(0, .ext (.stateRef 0))] deserInfoRunningStateHeap) =
        some (.ext (.user (.num64 0 0x404E000000000000)), endSt)) := by
  jvm_prove

theorem cellUniverseInfoCard_lambda1_offsetMessage_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 100
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_1_prog
        (deserInfoInitState
          [(0, .ext (.user (.viewport 0x40000000 0x40400000 0x3F800000))),
           (1, .i32 0), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.str "Offset:1073741824,1077936128", endSt) := by
  jvm_prove

theorem cellUniverseInfoCard_lambda2_scaleMessage_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 60
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_2_prog
        (deserInfoInitState
          [(0, .ext (.user (.viewport 0 0 0x3F800000))),
           (1, .i32 0), (2, .ext .composer), (3, .i32 0)]
          (deserInfoLambdaInitHeap {})) =
        some (.str "Scale:1065353216", endSt) := by
  jvm_prove

theorem cellUniverseInfoCard_lambda3_evolutionMessage_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 140
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_3_prog
        (deserInfoInitState [(0, .ext (.stateRef 0)), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]
          deserInfoPausedStateHeap) =
        some (.str "PausedMessage", endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 140
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_3_prog
        (deserInfoInitState [(0, .ext (.stateRef 0)), (1, .i32 1), (2, .ext .composer), (3, .i32 0)]
          deserInfoRunningStateHeap) =
        some (.str "GpsLong:4633641066610819072", endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks1 140
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_3_prog
        (deserInfoInitState [(0, .ext (.stateRef 0)), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]
          deserInfoRunningStateHeap) =
        some (.str "GpsShort:4633641066610819072", endSt)) := by
  jvm_prove

theorem cellUniverseInfoCard_overload1_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 250
        CellUniverseInfoCardKt_CellUniverseInfoCard_prog
        (deserInfoInitState
          [(0, .ext (.user (.viewport 0x40000000 0x40400000 0x3F800000))),
           (1, .ext (.user (.tag 13))), (2, .ext (.user (.refId 0 0))),
           (3, .null), (4, .ext .composer), (5, .i32 0), (6, .i32 8)]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "CellUniverseInfoCard_overload2" [] [] []] ∧
      endSt.heap.user.lastInfoCard1Args = some (.ext (.user (.refId 4 10)), .ext (.user (.refId 0 0))) ∧
      (deserInfoGetList endSt.heap.user 10).map List.length = some 3 ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  jvm_prove

theorem cellUniverseInfoCard_lambda4_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooksRecomp 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_4_prog
        (deserInfoInitState
          [(0, .ext (.user (.viewport 0 0 0x3F800000))),
           (1, .ext (.user (.tag 13))), (2, .ext (.user (.refId 0 0))),
           (3, .ext (.modifier [])), (4, .i32 0), (5, .i32 0), (6, .ext .composer), (7, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

theorem cellUniverseInfoCard_overload2_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks2 350
        CellUniverseInfoCardKt_CellUniverseInfoCard_1_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 4 0))), (1, .ext (.user (.refId 0 0))),
           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { user := { lists := [(0, [.ext (.lambda "text0" 0 3)])] } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = [.custom "CellUniverseInfoCard_overload3" [] [] []] ∧
      endSt.heap.user.lastInfoCard2Content = some (.ext (.user (.refId 1 10))) ∧
      (deserInfoGetList endSt.heap.user 10).map List.length = some 1 ∧
      deserInfoGetItemState endSt.heap.user 10 = some true ∧
      endSt.heap.updateScopeLambda.isSome = true := by
  jvm_prove

theorem cellUniverseInfoCard_lambda7_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooksRecomp 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_7_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 4 0))), (1, .ext (.user (.refId 0 0))),
           (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

private def deserInfoCardHeapExpanded : DeserInfoHeap :=
  deserInfoLambdaInitHeap
    { lists := [(0, [.ext (.user (.refId 2 0))])],
      cardContents := [(0, { itemsList := .ext (.user (.refId 4 0)),
                             showColumn := true, expanded := true, editing := true })] }

private def deserInfoCardHeapCollapsed : DeserInfoHeap :=
  deserInfoLambdaInitHeap
    { lists := [(0, [.ext (.user (.refId 2 0)), .ext (.user (.refId 2 1))])],
      cardContents := [(0, { itemsList := .ext (.user (.refId 4 0)),
                             showColumn := false, expanded := false, editing := false })] }

theorem cellUniverseInfoCard_lambda80_row_and_column_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 700
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_8_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 1 0))), (1, .i32 1), (2, .ext .composer), (3, .i32 0)]
          deserInfoCardHeapExpanded) =
        some (.ext .unitObj, endSt) ∧
      deserInfoCountInfoItems endSt.heap.rootNodes = 1 ∧
      deserInfoHasExpandBtnNode "true" endSt.heap.rootNodes = true) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 450
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_8_0_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 1 0))), (1, .i32 0), (2, .ext .composer), (3, .i32 0)]
          deserInfoCardHeapCollapsed) =
        some (.ext .unitObj, endSt) ∧
      deserInfoCountInfoItems endSt.heap.rootNodes = 0 ∧
      deserInfoHasExpandBtnNode "false" endSt.heap.rootNodes = true) := by
  jvm_prove

theorem cellUniverseInfoCard_lambda8_animatedContent_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 150
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_8_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 1 0))), (1, .ext .columnScope),
           (2, .ext .composer), (3, .i32 0)]
          deserInfoCardHeapExpanded) =
        some (.ext .unitObj, endSt) ∧
      deserInfoHasAnimatedContent "true" endSt.heap.rootNodes = true ∧
      UiNode.existsNode
        (fun | .custom "AnimatedContentBody" [("content", "CellUniverseInfoCard$lambda$8$0")] _ _ => true | _ => false)
        endSt.heap.rootNodes = true := by
  jvm_prove

theorem cellUniverseInfoCard_overload3_equiv :
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 200
        CellUniverseInfoCardKt_CellUniverseInfoCard_2_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 1 0))), (1, .ext (.modifier [])),
           (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { user := deserInfoCardHeapExpanded.user }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "ElevatedCard" [("content", "CellUniverseInfoCard$lambda$8")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) ∧
    (∃ endSt,
      Jvm.runJvmRes deserInfoHooks0 200
        CellUniverseInfoCardKt_CellUniverseInfoCard_2_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 1 0))), (1, .null),
           (2, .ext .composer), (3, .i32 0), (4, .i32 2)]
          { user := deserInfoCardHeapCollapsed.user }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.custom "ElevatedCard" [("content", "CellUniverseInfoCard$lambda$8")] [] []] ∧
      endSt.heap.updateScopeLambda.isSome = true) := by
  jvm_prove

theorem cellUniverseInfoCard_lambda9_recompose_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooksRecomp 30
        CellUniverseInfoCardKt_CellUniverseInfoCard_lambda_9_prog
        (deserInfoInitState
          [(0, .ext (.user (.refId 1 0))), (1, .ext (.modifier [])),
           (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.recomposeCalls = 1 := by
  jvm_prove

end UiApp.KotlinJvmVerification
