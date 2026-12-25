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

/-! ### Self-Contained Semantics & Hooks for `InteractiveCellUniverseOverlay*`,
    `CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1`, and
    `CellUniverseInfoItemState$Companion` (37 programs) -/

private abbrev ompClsInfoItemStateComp : String :=
  "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState$Companion"
private abbrev ompClsActionCardMeasure : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1"
private abbrev ompClsInlinedLayout1 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$$inlined$Layout$1"
private abbrev ompClsOverlay11 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1"
private abbrev ompClsOverlay1111 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$1"
private abbrev ompClsOverlay1112 : String :=
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$2"
private abbrev ompClsAnimatable : String :=
  "androidx/compose/animation/core/Animatable"

/-- Layout keys for `CellUniverseActionCardLayoutTypes`. -/
inductive OmpActionCardLayoutType where
  | actionControlRow
  | navContainer
  deriving DecidableEq, Repr, Inhabited

/-- Layout keys for `InteractiveCellUniverseOverlayLayoutTypes`. -/
inductive OmpOverlayLayoutType where
  | topInsets
  | bottomInsets
  | infoCard
  | actionCard
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for all 37 programs in `OverlayAndMeasurePolicies`. -/
inductive OmpExt where
  | unitObj
  | coroutineSuspended
  | infoItemSerializer
  | actionCardKey (t : OmpActionCardLayoutType)
  | overlayKey (t : OmpOverlayLayoutType)
  | overlayLayoutCompanion
  | overlaySealedEnum (keys : List OmpOverlayLayoutType)
  | sealedEnumValues (keys : List OmpOverlayLayoutType)
  | sealedEnumMeasurePolicy (tag : String)
  | measureScope
  | placementScope
  | measurableList (keys : List OmpOverlayLayoutType)
  | measurableIter (idx : Nat)
  | actionCardMeasurableMap
  | overlayMeasurableMap
  | actionCardMeasurable (t : OmpActionCardLayoutType)
  | overlayMeasurable (t : OmpOverlayLayoutType)
  | actionCardPlaceable (t : OmpActionCardLayoutType) (width : UInt32) (height : UInt32)
  | overlayPlaceable (t : OmpOverlayLayoutType) (width : UInt32) (height : UInt32)
  | measureResult (width : UInt32) (height : UInt32) (tag : String)
  | placementLambda (tag : String)
  | mutableState (slotId : Nat)
  | animatable (curVal : Float32) (targetVal : Float32)
  | boxedFloat (v : Float32)
  | floatCompanion
  | vectorConverter
  | springSpec
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | job (id : Nat)
  | overlayState (id : Nat)
  | windowSizeClass (wide : Bool)
  | temporalState (id : Nat)
  | evolutionStatus (id : Nat)
  | infoCardState (id : Nat)
  | actionCardState (id : Nat)
  | viewportState (id : Nat)
  | actionCardContext (id : Nat)
  | callback (tag : String)
  | modifier (tag : String)
  | composer
  | composerCompanion
  | composerEmpty
  | applier
  | compositionLocalMap
  | composeUiNodeCompanion
  | scopeUpdateScope
  | recomposeLambda (changed : UInt32) (defaultMask : UInt32)
  | windowInsetsCompanion
  | windowInsets
  | alignmentCompanion
  | alignment (name : String)
  | boxScope
  | boxMeasurePolicy
  | localDensity
  | density
  | emptyCoroCtx
  | fn0 (tag : String)
  | fn1 (tag : String)
  | fn2 (tag : String)
  deriving Inhabited

abbrev OmpVal := Jvm.JvmVal OmpExt

/-- Domain heap tracking state slots, layout maps, placements, animations, and Compose calls. -/
structure OmpHeap where
  stateSlots : List (Nat × OmpVal) := []
  nextSlotId : Nat := 10
  maxWidthOf : UInt64 → UInt32 := fun c => (c >>> 32).toUInt32
  maxHeightOf : UInt64 → UInt32 := fun c => c.toUInt32
  minIntrinsicH : OmpActionCardLayoutType → UInt32 → UInt32 := fun _ _ => 40
  actionCardSize : OmpActionCardLayoutType → UInt64 → UInt32 × UInt32 :=
    fun t _ => match t with | .actionControlRow => (200, 48) | .navContainer => (160, 120)
  overlaySize : OmpOverlayLayoutType → UInt64 → UInt32 × UInt32 :=
    fun t _ =>
      match t with
      | .topInsets => (400, 24)
      | .bottomInsets => (400, 32)
      | .infoCard => (180, 100)
      | .actionCard => (220, 140)
  actionCardPlacements : List (OmpActionCardLayoutType × UInt32 × UInt32) := []
  overlayPlacements : List (OmpOverlayLayoutType × UInt32 × UInt32) := []
  isActionCardTop : Bool := true
  animatableSuspends : Bool := false
  animateToCalls : List Float32 := []
  launchedCoros : List (String × Float32) := []
  iterators : List (List OmpOverlayLayoutType) := []
  linkedMaps : List (Nat × List OmpOverlayLayoutType) := []
  intrinsicResult : UInt32 := 0
  overlayCalls : List (UInt32 × UInt32) := []
  composerShouldExecute : Bool := true
  composerInserting : Bool := true
  composerHasUpdateScope : Bool := true
  composerSkipCount : Nat := 0
  infoCardCalls : Nat := 0
  actionCardCalls : Nat := 0
  spacerCalls : Nat := 0
  updateScopeCalled : Option (UInt32 × UInt32) := none
  deriving Inhabited

abbrev OmpState := Jvm.JvmState OmpExt OmpHeap

def ompInit (slots : List (Nat × OmpVal))
    (hp : OmpHeap := {}) (jh : Jvm.JvmHeap OmpExt := {}) : OmpState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ompGetSlot (slots : List (Nat × OmpVal)) (id : Nat) : Option OmpVal :=
  (slots.find? (fun p => p.1 == id)).map Prod.snd

private def ompSetSlot (slots : List (Nat × OmpVal)) (id : Nat) (v : OmpVal) :
    List (Nat × OmpVal) :=
  (id, v) :: slots.filter (fun p => p.1 != id)

private def ompGetMap (maps : List (Nat × List OmpOverlayLayoutType)) (addr : Nat) :
    Option (List OmpOverlayLayoutType) :=
  (maps.find? (fun p => p.1 == addr)).map Prod.snd

private def ompPutMap (maps : List (Nat × List OmpOverlayLayoutType))
    (addr : Nat) (k : OmpOverlayLayoutType) : List (Nat × List OmpOverlayLayoutType) :=
  let cur := (ompGetMap maps addr).getD []
  let next := if cur.contains k then cur else cur ++ [k]
  (addr, next) :: maps.filter (fun p => p.1 != addr)

private def ompIterSet (iters : List (List OmpOverlayLayoutType)) (idx : Nat)
    (xs : List OmpOverlayLayoutType) : List (List OmpOverlayLayoutType) :=
  let rec go : Nat → List (List OmpOverlayLayoutType) → List (List OmpOverlayLayoutType)
    | _, [] => []
    | 0, _ :: rest => xs :: rest
    | n + 1, h :: rest => h :: go n rest
  go idx iters

private def ompSignedMax32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

private def ompSignedSdiv2 (a : UInt32) : UInt32 :=
  UInt32.ofBitVec (a.toBitVec.sdiv (2 : UInt32).toBitVec)

private def ompLerp (startVal stopVal : UInt32) (fraction : Float32) : UInt32 :=
  if fraction == Float32.ofBits 0 then startVal
  else if fraction == Float32.ofBits 0x3f800000 then stopVal
  else startVal

private def ompIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1",
      "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy"
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$$inlined$Layout$1",
      "androidx/compose/ui/layout/MeasurePolicy"
  | "java/util/LinkedHashMap", "java/util/Map" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def ompBeqExt : OmpExt → OmpExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .composerEmpty, .composerEmpty => true
  | _, _ => false

private def ompBeqRefExt : OmpExt → OmpExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def ompExtInstanceOf (cls : String) (e : OmpExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .infoItemSerializer => cls == "kotlinx/serialization/KSerializer"
  | .overlaySealedEnum _ => cls == "com/livefront/sealedenum/SealedEnum"
  | .sealedEnumMeasurePolicy _ => cls == "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy"
  | .actionCardMeasurable _ | .overlayMeasurable _ => cls == "androidx/compose/ui/layout/Measurable"
  | .measurableList _ => cls == "java/lang/Iterable" || cls == "java/util/List"
  | .mutableState _ => cls == "androidx/compose/runtime/MutableState" || cls == "androidx/compose/runtime/State"
  | .animatable _ _ => cls == "androidx/compose/animation/core/Animatable"
  | .boxedFloat _ => cls == "java/lang/Number" || cls == "java/lang/Float"
  | .springSpec => cls == "androidx/compose/animation/core/AnimationSpec"
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .continuation _ => cls == "kotlin/coroutines/Continuation"
  | .modifier _ => cls == "androidx/compose/ui/Modifier"
  | .emptyCoroCtx => cls == "kotlin/coroutines/CoroutineContext"
  | .applier => cls == "androidx/compose/runtime/Applier"
  | .boxScope => cls == "androidx/compose/foundation/layout/BoxScope"
  | .localDensity => cls == "androidx/compose/runtime/CompositionLocal"
  | .density => cls == "androidx/compose/ui/unit/Density"
  | .boxMeasurePolicy => cls == "androidx/compose/ui/layout/MeasurePolicy"
  | _ => false

private def ompExtCheckCast (cls : String) (e : OmpExt) : Option OmpVal :=
  if ompExtInstanceOf cls e then some (.ext e) else none

private def ompMkHooks
    (runInvokeSpecial : OmpState → String → String → String →
      Option (Option OmpState ⊕ Option OmpVal) := fun _ _ _ _ => none)
    (runInvokeStatic : OmpState → String → String → String →
      Option (Option OmpState ⊕ Option OmpVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : OmpState → String → String → String →
      Option (Option OmpState ⊕ Option OmpVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks OmpExt OmpHeap where
  isSubtypeOf := ompIsSubtypeOf
  beqExt := ompBeqExt
  beqRefExt := ompBeqRefExt
  extDisjointFromHeap := fun
    | .coroutineSuspended => true
    | .composerEmpty => true
    | _ => false
  checkInstanceOf := Jvm.defaultCheckInstanceOf ompExtInstanceOf
  checkCast := Jvm.defaultCheckCast ompExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState$Serializer", "INSTANCE" =>
      some (.ext .infoItemSerializer)
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$ActionControlRow",
        "INSTANCE" =>
      some (.ext (.actionCardKey .actionControlRow))
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardLayoutTypes$NavContainer",
        "INSTANCE" =>
      some (.ext (.actionCardKey .navContainer))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes", "Companion" =>
      some (.ext .overlayLayoutCompanion)
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$TopInsets", "INSTANCE" =>
      some (.ext (.overlayKey .topInsets))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$BottomInsets", "INSTANCE" =>
      some (.ext (.overlayKey .bottomInsets))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseInfoCard",
        "INSTANCE" =>
      some (.ext (.overlayKey .infoCard))
    | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$CellUniverseActionCard",
        "INSTANCE" =>
      some (.ext (.overlayKey .actionCard))
    | "kotlin/jvm/internal/FloatCompanionObject", "INSTANCE" => some (.ext .floatCompanion)
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier "Companion"))
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext .emptyCoroCtx)
    | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext .composeUiNodeCompanion)
    | "androidx/compose/foundation/layout/WindowInsets", "Companion" => some (.ext .windowInsetsCompanion)
    | "androidx/compose/ui/Alignment", "Companion" => some (.ext .alignmentCompanion)
    | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" => some (.ext .boxScope)
    | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard", "$stable" => some (.i32 0)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      if desc == "(Landroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;I)Lkotlin/jvm/functions/Function1;" then
        match st.stack with
        | _w :: _nav :: _row :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.placementLambda "actionCard") :: rest })
        | _ => .inr none
      else if desc == "(Landroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;JLandroidx/compose/ui/layout/Placeable;Landroidx/compose/ui/layout/Placeable;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lkotlinx/coroutines/CoroutineScope;Landroidx/window/core/layout/WindowSizeClass;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function1;" then
        match st.stack with
        | _actDel :: _infoDel :: _wsc :: _scope :: _st :: _actP :: _infoP :: _c :: _botP :: _topP :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.placementLambda "overlay") :: rest })
        | _ => .inr none
      else if desc == "(Lcom/alexvanyo/composelife/ui/app/action/CellUniverseActionCard;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeState;Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;Landroidx/window/core/layout/WindowSizeClass;Lkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;II)Lkotlin/jvm/functions/Function2;" then
        match st.stack with
        | defV :: chgV :: _mod :: _vdi :: _ois :: _sms :: _wsc :: _vp :: _is :: _ts :: _ctx :: rest =>
          match chgV.asI32?, defV.asI32? with
          | some chg, some defM =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLambda chg defM) :: rest })
          | _, _ => .inr none
        | _ => .inr none
      else .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match method, st.stack with
      | "minIntrinsicWidth", _h :: _ms :: _scope :: _self :: rest
      | "minIntrinsicHeight", _w :: _ms :: _scope :: _self :: rest
      | "maxIntrinsicWidth", _h :: _ms :: _scope :: _self :: rest
      | "maxIntrinsicHeight", _w :: _ms :: _scope :: _self :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.intrinsicResult :: rest })
      | "<init>", stk =>
        match cls, stk with
        | "java/lang/Object", .heapRef _ :: rest
        | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemState$Companion",
            .heapRef _ :: rest
        | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1",
            .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "java/util/LinkedHashMap", _cap :: .heapRef addr :: rest =>
          let hp' := { st.heap with
            linkedMaps := (addr, []) :: st.heap.linkedMaps.filter (fun p => p.1 != addr) }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "java/lang/IllegalStateException", .str msg :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cls [("message", .str msg)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | "kotlin/coroutines/jvm/internal/SuspendLambda",
            cont :: .i32 arity :: .heapRef addr :: rest =>
          let jh1 := st.jvmHeap.writeField addr "label" (.i32 0)
          let jh2 := jh1.writeField addr "arity" (.i32 arity)
          let jh3 := jh2.writeField addr "completion" cont
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh3 })
        | "androidx/compose/animation/core/Animatable",
            _def :: _mask :: _lbl :: _vis :: _conv :: .ext (.boxedFloat initF) :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr
            (.instance ompClsAnimatable [("value", .f32 initF), ("targetValue", .f32 initF)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1",
            actDel :: infoDel :: wsc :: scope :: ovSt :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cls
            [("$interactiveCellUniverseState", ovSt), ("$scope", scope),
             ("$windowSizeClass", wsc), ("$infoCardAnimatable$delegate", infoDel),
             ("$actionCardAnimatable$delegate", actDel)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$$inlined$Layout$1",
            mp :: se :: .heapRef addr :: rest =>
          let h' := st.jvmHeap.setFast addr (.instance cls
            [("$layoutIdTypes", se), ("$measurePolicy", mp)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      | _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match Jvm.composeStdStaticStep st method <|>
            Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
      | some r => r
      | none =>
        match method, st.stack with
        | "getValue", .ext (.actionCardKey t) :: .ext .actionCardMeasurableMap :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardMeasurable t) :: rest })
        | "getValue", .ext (.overlayKey t) :: .ext .overlayMeasurableMap :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayMeasurable t) :: rest })
        | "getMaxWidth-impl", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxWidthOf c) :: rest })
        | "getMaxHeight-impl", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxHeightOf c) :: rest })
        | "offset-NN6Ew-U$default", _def :: _mask :: _vert :: _horiz :: .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | "copy-Zbe2FdA$default", _def :: _mask :: _maxH :: _minH :: _maxW :: _minW :: .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | "max", bV :: aV :: rest =>
          match aV.asI32?, bV.asI32? with
          | some a, some b =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (ompSignedMax32 a b) :: rest })
          | _, _ => .inr none
        | "layout$default",
            _def :: _mask :: .ext (.placementLambda tag) :: _align :: hV :: wV :: .ext .measureScope :: rest =>
          match wV.asI32?, hV.asI32? with
          | some w, some h =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h tag) :: rest })
          | _, _ => .inr none
        | "placeRelative$default",
            _def :: _mask :: _z :: yV :: xV :: .ext (.actionCardPlaceable t _ _) :: .ext .placementScope :: rest =>
          match xV.asI32?, yV.asI32? with
          | some x, some y =>
            let hp' := { st.heap with actionCardPlacements := (t, x, y) :: st.heap.actionCardPlacements }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | _, _ => .inr none
        | "place$default",
            _def :: _mask :: _z :: yV :: xV :: .ext (.overlayPlaceable t _ _) :: .ext .placementScope :: rest =>
          match xV.asI32?, yV.asI32? with
          | some x, some y =>
            let hp' := { st.heap with overlayPlacements := (t, x, y) :: st.heap.overlayPlacements }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | _, _ => .inr none
        | "getSealedEnum", .ext .overlayLayoutCompanion :: rest
        | "get_sealedEnum", .ext .overlayLayoutCompanion :: rest =>
          let allKeys : List OmpOverlayLayoutType :=
            [.topInsets, .bottomInsets, .infoCard, .actionCard]
          .inl (some { st with pc := st.pc + 1, stack := .ext (.overlaySealedEnum allKeys) :: rest })
        | "collectionSizeOrDefault", _def :: .ext (.measurableList ks) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 ks.length.toUInt32 :: rest })
        | "mapCapacity", nV :: rest =>
          match nV.asI32? with
          | some n => .inl (some { st with pc := st.pc + 1, stack := .i32 (n + 1) :: rest })
          | none => .inr none
        | "coerceAtLeast", minV :: xV :: rest =>
          match xV.asI32?, minV.asI32? with
          | some x, some mn =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (ompSignedMax32 x mn) :: rest })
          | _, _ => .inr none
        | "getLayoutId", .ext (.overlayMeasurable t) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayKey t) :: rest })
        | "boxFloat", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | "valueOf", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | "valueOf", v :: rest =>
          match v.asI32? with
          | some n => .inl (some { st with pc := st.pc + 1, stack := .boxedInt n :: rest })
          | none => .inr none
        | "hashCode", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (v ^^^ (v >>> 32)).toUInt32 :: rest })
        | "spring$default", _def :: _mask :: _vis :: _stiff :: _damp :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .springSpec :: rest })
        | "animateTo$default",
            _def :: _mask :: _cont :: _block :: _vel :: _spec :: .ext (.boxedFloat tgt) :: _anim :: rest =>
          let hp' := { st.heap with animateToCalls := tgt :: st.heap.animateToCalls }
          let ret := if st.heap.animatableSuspends then .ext .coroutineSuspended else .ext .unitObj
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
        | "getVectorConverter", .ext .floatCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .vectorConverter :: rest })
        | "launch$default",
            _def :: _mask :: .heapRef coroAddr :: _start :: _ctx :: .ext (.coroutineScope _) :: rest =>
          let entry : String × Float32 :=
            match st.jvmHeap.get? coroAddr with
            | some (.instance cls fs) =>
              if cls == ompClsOverlay1111 then
                match fs.lookup "$targetInfoCardFractionOffscreen" with
                | some (.f32 f) => ("info", f)
                | _ => ("info", Float32.ofBits 0)
              else
                match fs.lookup "$targetActionCardFractionOffscreen" with
                | some (.f32 f) => ("action", f)
                | _ => ("action", Float32.ofBits 0)
            | _ => ("unknown", Float32.ofBits 0)
          let hp' := { st.heap with launchedCoros := entry :: st.heap.launchedCoros }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.job 0) :: rest, heap := hp' })
        | "lerp", .f32 frac :: stopV :: startV :: rest =>
          match startV.asI32?, stopV.asI32? with
          | some sv, some ev =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (ompLerp sv ev frac) :: rest })
          | _, _ => .inr none
        | "InteractiveCellUniverseOverlay",
            defV :: chgV :: _comp :: _mod :: _vdi :: _ois :: _sms :: _wsc :: _vp :: _is :: _ts :: _ctx :: rest =>
          match chgV.asI32?, defV.asI32? with
          | some chg, some defM =>
            let hp' := { st.heap with overlayCalls := (chg, defM) :: st.heap.overlayCalls }
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
          | _, _ => .inr none
        | "createCompositionCoroutineScope", _comp :: _ctx :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineScope 0) :: rest })
        | "mutableStateOf$default", _def :: _mask :: _pol :: initVal :: rest =>
          let sid := st.heap.nextSlotId
          let hp' := { st.heap with
            stateSlots := ompSetSlot st.heap.stateSlots sid initVal
            nextSlotId := sid + 1 }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState sid) :: rest, heap := hp' })
        | "getSafeDrawing", _chg :: _comp :: _winComp :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .windowInsets :: rest })
        | "windowInsetsTopHeight", _ins :: modV :: rest
        | "windowInsetsBottomHeight", _ins :: modV :: rest
        | "windowInsetsPadding", _ins :: modV :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
        | "layoutId", _id :: modV :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
        | "Spacer", _chg :: _comp :: _mod :: rest =>
          let hp' := { st.heap with spacerCalls := st.heap.spacerCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "fillMaxWidth$default", _def :: _mask :: _frac :: modV :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
        | "maybeCachedBoxMeasurePolicy", _prop :: _align :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .boxMeasurePolicy :: rest })
        | "padding-3ABfNKs", _dp :: modV :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
        | "getLocalDensity", rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .localDensity :: rest })
        | "getSp", v :: rest =>
          match v.asI32? with
          | some n => .inl (some { st with pc := st.pc + 1, stack := .i64 n.toUInt64 :: rest })
          | none => .inr none
        | "sizeIn-qDBjuR0$default", _def :: _mask :: _maxH :: _maxW :: _minH :: _minW :: modV :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
        | "testTag", _tag :: modV :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
        | "CellUniverseInfoCard", _def :: _chg :: _comp :: _mod :: _infoSt :: _status :: _vp :: rest =>
          let hp' := { st.heap with infoCardCalls := st.heap.infoCardCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | "CellUniverseActionCard", _chg :: _comp :: _mod :: _actSt :: _ois :: _sms :: _vdi :: _ts :: _ctx :: rest =>
          let hp' := { st.heap with actionCardCalls := st.heap.actionCardCalls + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match method, st.stack with
      | "getWidth", .ext (.actionCardPlaceable _ w _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
      | "getHeight", .ext (.actionCardPlaceable _ _ h) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | "getWidth", .ext (.overlayPlaceable _ w _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
      | "getHeight", .ext (.overlayPlaceable _ _ h) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | "getValue", .ext (.animatable cur _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat cur) :: rest })
      | "getTargetValue", .ext (.animatable _ tgt) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat tgt) :: rest })
      | "getValue", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "value" with
        | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | _ => .inr none
      | "getTargetValue", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "targetValue" with
        | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | _ => .inr none
      | "floatValue", .ext (.boxedFloat f) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
      | "isWidthAtLeastBreakpoint", _bp :: .ext (.windowSizeClass wide) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool wide :: rest })
      | "getEmpty", .ext .composerCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "getConstructor", .ext .composeUiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "constructor") :: rest })
      | "getSetMeasurePolicy", .ext .composeUiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setMeasurePolicy") :: rest })
      | "getSetResolvedCompositionLocals", .ext .composeUiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setResolvedCompositionLocals") :: rest })
      | "getSetCompositeKeyHash", .ext .composeUiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setCompositeKeyHash") :: rest })
      | "getApplyOnDeactivatedNodeAssertion", .ext .composeUiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1 "applyOnDeactivatedNodeAssertion") :: rest })
      | "getSetModifier", .ext .composeUiNodeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "setModifier") :: rest })
      | "getTopStart", .ext .alignmentCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "TopStart") :: rest })
      | "getCenterEnd", .ext .alignmentCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "CenterEnd") :: rest })
      | _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "minIntrinsicHeight", wV :: .ext (.actionCardMeasurable t) :: rest =>
      match wV.asI32? with
      | some w =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.minIntrinsicH t w) :: rest })
      | none => .inr none
    | "measure-BRTryo0", .i64 c :: .ext (.actionCardMeasurable t) :: rest =>
      let (w, h) := st.heap.actionCardSize t c
      .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardPlaceable t w h) :: rest })
    | "measure-BRTryo0", .i64 c :: .ext (.overlayMeasurable t) :: rest =>
      let (w, h) := st.heap.overlaySize t c
      .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayPlaceable t w h) :: rest })
    | "getValue", .ext (.mutableState sid) :: rest =>
      match ompGetSlot st.heap.stateSlots sid with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "setValue", v :: .ext (.mutableState sid) :: rest =>
      let hp' := { st.heap with stateSlots := ompSetSlot st.heap.stateSlots sid v }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "iterator", .ext (.measurableList ks) :: rest =>
      let idx := st.heap.iterators.length
      let hp' := { st.heap with iterators := st.heap.iterators ++ [ks] }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.measurableIter idx) :: rest, heap := hp' })
    | "hasNext", .ext (.measurableIter idx) :: rest =>
      match st.heap.iterators[idx]? with
      | some ks => .inl (some { st with pc := st.pc + 1, stack := .bool (!ks.isEmpty) :: rest })
      | none => .inr none
    | "next", .ext (.measurableIter idx) :: rest =>
      match st.heap.iterators[idx]? with
      | some (k :: ks) =>
        let hp' := { st.heap with iterators := ompIterSet st.heap.iterators idx ks }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.overlayMeasurable k) :: rest, heap := hp' })
      | _ => .inr none
    | "put", _val :: .ext (.overlayKey k) :: .heapRef addr :: rest =>
      let hp' := { st.heap with linkedMaps := ompPutMap st.heap.linkedMaps addr k }
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := hp' })
    | "size", .heapRef addr :: rest =>
      match ompGetMap st.heap.linkedMaps addr with
      | some ks => .inl (some { st with pc := st.pc + 1, stack := .i32 ks.length.toUInt32 :: rest })
      | none => .inr none
    | "size", .ext (.measurableList ks) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 ks.length.toUInt32 :: rest })
    | "size", .ext (.sealedEnumValues ks) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 ks.length.toUInt32 :: rest })
    | "getValues", .ext (.overlaySealedEnum ks) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sealedEnumValues ks) :: rest })
    | "measure-3p2s80s", .i64 c :: _map :: .ext .measureScope :: .ext (.sealedEnumMeasurePolicy tag) :: rest =>
      let w := st.heap.maxWidthOf c
      let h := st.heap.maxHeightOf c
      .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h tag) :: rest })
    | "isActionCardTopCard", .ext (.overlayState _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.isActionCardTop :: rest })
    | "getInfoCardState", .ext (.overlayState sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.infoCardState sid) :: rest })
    | "getActionCardState", .ext (.overlayState sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.actionCardState sid) :: rest })
    | "getStatus", .ext (.temporalState sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.evolutionStatus sid) :: rest })
    | "startRestartGroup", _key :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
    | "changed", _v :: .ext .composer :: rest
    | "changedInstance", _v :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest })
    | "shouldExecute", _fl :: _nonDefault :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerShouldExecute :: rest })
    | "skipToGroupEnd", .ext .composer :: rest =>
      let hp' := { st.heap with composerSkipCount := st.heap.composerSkipCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "endRestartGroup", .ext .composer :: rest =>
      let ret := if st.heap.composerHasUpdateScope then .ext .scopeUpdateScope else .null
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "updateScope", .ext (.recomposeLambda chg defM) :: .ext .scopeUpdateScope :: rest =>
      let hp' := { st.heap with updateScopeCalled := some (chg, defM) }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "rememberedValue", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "updateRememberedValue", _v :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .compositionLocalMap :: rest })
    | "getApplier", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
    | "startReusableNode", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "getInserting", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerInserting :: rest })
    | "createNode", _ctor :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "useNode", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "endNode", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "consume", .ext .localDensity :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .density :: rest })
    | "align", _align :: modV :: .ext .boxScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
    | "toDp-GaN1DYA", .i64 _sp :: .ext .density :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits 0) :: rest })
    | _, _ => .inr none

/-- Base hooks for leaf programs in `OverlayAndMeasurePolicies`. -/
def ompBaseHooks : Jvm.JvmHooks OmpExt OmpHeap := ompMkHooks

/-- Level-1 compositional hooks dispatching state-delegate lambdas, `get_sealedEnum`,
    measure-policy constructors, and animation coroutine constructors to their lifted bytecode. -/
def ompHooks1 : Jvm.JvmHooks OmpExt OmpHeap :=
  ompMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$1",
          "<init>", "(Landroidx/compose/animation/core/Animatable;FLkotlin/coroutines/Continuation;)V",
          cont :: .f32 tgt :: anim :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, anim), (2, .f32 tgt), (3, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_init_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$2",
          "<init>", "(Landroidx/compose/animation/core/Animatable;FLkotlin/coroutines/Continuation;)V",
          cont :: .f32 tgt :: anim :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, anim), (2, .f32 tgt), (3, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_init_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1",
          "<init>",
          "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseState;Lkotlinx/coroutines/CoroutineScope;Landroidx/window/core/layout/WindowSizeClass;Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/MutableState;)V",
          actDel :: infoDel :: wsc :: scope :: ovSt :: recv :: rest =>
        let subSt := ompInit
          [(0, recv), (1, ovSt), (2, scope), (3, wsc), (4, infoDel), (5, actDel)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 25
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_init_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$$inlined$Layout$1",
          "<init>",
          "(Lcom/livefront/sealedenum/SealedEnum;Lcom/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy;)V",
          mp :: se :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, se), (2, mp)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 15
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_init_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "InteractiveCellUniverseOverlay$lambda$1",
          "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
          ms :: rest =>
        let subSt := ompInit [(0, ms)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "InteractiveCellUniverseOverlay$lambda$2",
          "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
          anim :: ms :: rest =>
        let subSt := ompInit [(0, ms), (1, anim)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "InteractiveCellUniverseOverlay$lambda$4",
          "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
          ms :: rest =>
        let subSt := ompInit [(0, ms)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "InteractiveCellUniverseOverlay$lambda$5",
          "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
          anim :: ms :: rest =>
        let subSt := ompInit [(0, ms), (1, anim)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "access$InteractiveCellUniverseOverlay$lambda$1",
          "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
          ms :: rest =>
        let subSt := ompInit [(0, ms)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "access$InteractiveCellUniverseOverlay$lambda$2",
          "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
          anim :: ms :: rest =>
        let subSt := ompInit [(0, ms), (1, anim)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "access$InteractiveCellUniverseOverlay$lambda$4",
          "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/animation/core/Animatable;",
          ms :: rest =>
        let subSt := ompInit [(0, ms)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt",
          "access$InteractiveCellUniverseOverlay$lambda$5",
          "(Landroidx/compose/runtime/MutableState;Landroidx/compose/animation/core/Animatable;)V",
          anim :: ms :: rest =>
        let subSt := ompInit [(0, ms), (1, anim)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 20
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay_desktopKt",
          "get_sealedEnum",
          "(Lcom/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayLayoutTypes$Companion;)Lcom/livefront/sealedenum/SealedEnum;",
          comp :: rest =>
        let subSt := ompInit [(0, comp)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 15
            InteractiveCellUniverseOverlay_desktopKt_get_sealedEnum_prog 0
            InteractiveCellUniverseOverlay_desktopKt_get_sealedEnum_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-- Level-2 compositional hooks executing `$1$1$1$1` and `$1$1$1$2` `create` and `invokeSuspend`. -/
def ompHooks2 : Jvm.JvmHooks OmpExt OmpHeap :=
  ompMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$1",
          "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: obj :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompHooks1 25
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_create_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_create_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$1",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          res :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, res)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 60
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invokeSuspend_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invokeSuspend_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$2",
          "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: obj :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompHooks1 25
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_create_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_create_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$2",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          res :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, res)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompBaseHooks 60
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invokeSuspend_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invokeSuspend_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-- Level-3 compositional hooks executing `$1$1$1$1` and `$1$1$1$2` `invoke`. -/
def ompHooks3 : Jvm.JvmHooks OmpExt OmpHeap :=
  ompMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$1",
          "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompHooks2 25
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invoke_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invoke_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1$1$2",
          "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        let subSt := ompInit [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast ompHooks2 25
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invoke_prog 0
            InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invoke_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-! ### Group 1: `CellUniverseInfoItemState$Companion` (3 programs) -/

theorem omp_infoItemState_companion_equiv (hp : OmpHeap) :
    let jh0 : Jvm.JvmHeap OmpExt := { objects := #[.instance ompClsInfoItemStateComp []] }
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 10 CellUniverseInfoItemState_Companion_init_prog
        (ompInit [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 10 CellUniverseInfoItemState_Companion_serializer_prog
        (ompInit [(0, .heapRef 0)] hp jh0) = some (.ext .infoItemSerializer, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 10 CellUniverseInfoItemState_Companion_init_1_prog
        (ompInit [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### Group 2: `CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1` (4 programs) -/

theorem omp_actionCard_measurePolicy_init_and_clinit_equiv (hp : OmpHeap) :
    let jh0 : Jvm.JvmHeap OmpExt := { objects := #[.instance ompClsActionCardMeasure []] }
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 10 CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_init_prog
        (ompInit [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 15 CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_clinit_prog
        (ompInit [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ompClsActionCardMeasure "INSTANCE" = some (.heapRef 0)) := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> jvm_prove

theorem omp_actionCard_measurePolicy_measure_equiv
    (constraints : UInt64) (rowW rowH navW navH : UInt32) (hp : OmpHeap) :
    let jh0 : Jvm.JvmHeap OmpExt := { objects := #[.instance ompClsActionCardMeasure []] }
    let hp0 : OmpHeap :=
      { hp with
        actionCardSize := fun t _ =>
          match t with
          | .actionControlRow => (rowW, rowH)
          | .navContainer => (navW, navH) }
    ∃ endSt,
      Jvm.runJvmRes ompBaseHooks 80 CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_prog
        (ompInit
          [(0, .heapRef 0), (1, .ext .measureScope),
           (2, .ext .actionCardMeasurableMap), (3, .i64 constraints)] hp0 jh0) =
        some (.ext (.measureResult (ompSignedMax32 rowW navW) (rowH + navH) "actionCard"), endSt) := by
  jvm_prove

theorem omp_actionCard_measurePolicy_placement_lambda_equiv
    (rowW rowH navW navH totalW : UInt32) (hp : OmpHeap) :
    ∃ endSt,
      Jvm.runJvmRes ompBaseHooks 40
        CellUniverseActionCardKt_CellUniverseActionCard_4_1_2_1_measure_3p2s80s_lambda_0_prog
        (ompInit
          [(0, .ext (.actionCardPlaceable .actionControlRow rowW rowH)),
           (1, .ext (.actionCardPlaceable .navContainer navW navH)),
           (2, .i32 totalW),
           (3, .ext .placementScope)] hp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.actionCardPlacements =
        (.navContainer, ompSignedSdiv2 (totalW - navW), rowH) ::
          (.actionControlRow, 0, 0) :: hp.actionCardPlacements := by
  jvm_prove

/-! ### Group 3: `InteractiveCellUniverseOverlay_desktopKt` (1 program) -/

theorem omp_overlay_desktop_get_sealedEnum_equiv (hp : OmpHeap) :
    ∃ endSt,
      Jvm.runJvmRes ompBaseHooks 15 InteractiveCellUniverseOverlay_desktopKt_get_sealedEnum_prog
        (ompInit [(0, .ext .overlayLayoutCompanion)] hp {}) =
        some (.ext (.overlaySealedEnum [.topInsets, .bottomInsets, .infoCard, .actionCard]), endSt) := by
  jvm_prove

/-! ### Group 4: `InteractiveCellUniverseOverlayKt` Lambdas & Accessors (9 programs) -/

theorem omp_overlay_animatable_delegates_and_accessors_equiv
    (cur0 tgt0 cur1 tgt1 : Float32) (hp : OmpHeap) :
    let hp0 : OmpHeap :=
      { hp with
        stateSlots := [(0, .ext (.animatable cur0 tgt0)), (1, .ext (.animatable cur1 tgt1))] }
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 20
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_1_prog
        (ompInit [(0, .ext (.mutableState 0))] hp0 {}) =
        some (.ext (.animatable cur0 tgt0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 20
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_2_prog
        (ompInit [(0, .ext (.mutableState 0)), (1, .ext (.animatable cur1 tgt1))] hp0 {}) =
        some (.unit, endSt) ∧
      ompGetSlot endSt.heap.stateSlots 0 = some (.ext (.animatable cur1 tgt1))) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 20
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_4_prog
        (ompInit [(0, .ext (.mutableState 1))] hp0 {}) =
        some (.ext (.animatable cur1 tgt1), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 20
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_5_prog
        (ompInit [(0, .ext (.mutableState 1)), (1, .ext (.animatable cur0 tgt0))] hp0 {}) =
        some (.unit, endSt) ∧
      ompGetSlot endSt.heap.stateSlots 1 = some (.ext (.animatable cur0 tgt0))) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks1 10
        InteractiveCellUniverseOverlayKt_access_InteractiveCellUniverseOverlay_lambda_1_prog
        (ompInit [(0, .ext (.mutableState 0))] hp0 {}) =
        some (.ext (.animatable cur0 tgt0), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks1 10
        InteractiveCellUniverseOverlayKt_access_InteractiveCellUniverseOverlay_lambda_2_prog
        (ompInit [(0, .ext (.mutableState 0)), (1, .ext (.animatable cur1 tgt1))] hp0 {}) =
        some (.unit, endSt) ∧
      ompGetSlot endSt.heap.stateSlots 0 = some (.ext (.animatable cur1 tgt1))) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks1 10
        InteractiveCellUniverseOverlayKt_access_InteractiveCellUniverseOverlay_lambda_4_prog
        (ompInit [(0, .ext (.mutableState 1))] hp0 {}) =
        some (.ext (.animatable cur1 tgt1), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks1 10
        InteractiveCellUniverseOverlayKt_access_InteractiveCellUniverseOverlay_lambda_5_prog
        (ompInit [(0, .ext (.mutableState 1)), (1, .ext (.animatable cur0 tgt0))] hp0 {}) =
        some (.unit, endSt) ∧
      ompGetSlot endSt.heap.stateSlots 1 = some (.ext (.animatable cur0 tgt0))) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem omp_overlay_recompose_lambda_8_equiv (changed defaultMask : UInt32) (hp : OmpHeap) :
    ∃ endSt,
      Jvm.runJvmRes ompBaseHooks 30
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_lambda_8_prog
        (ompInit
          [(0, .ext (.actionCardContext 0)), (1, .ext (.temporalState 0)),
           (2, .ext (.overlayState 0)), (3, .ext (.viewportState 0)),
           (4, .ext (.windowSizeClass false)), (5, .ext (.callback "seeMore")),
           (6, .ext (.callback "openInSettings")), (7, .ext (.callback "viewDeser")),
           (8, .ext (.modifier "user")), (9, .i32 changed), (10, .i32 defaultMask),
           (11, .ext .composer)] hp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.overlayCalls = (changed ||| 1, defaultMask) :: hp.overlayCalls := by
  jvm_prove

/-! ### Group 5: `InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$$inlined$Layout$1` (6 programs) -/

theorem omp_inlined_layout_1_init_and_intrinsics_equiv (intrVal : UInt32) (hp : OmpHeap) :
    let allKeys : List OmpOverlayLayoutType := [.topInsets, .bottomInsets, .infoCard, .actionCard]
    let jh0 : Jvm.JvmHeap OmpExt := { objects := #[.instance ompClsInlinedLayout1 []] }
    let hp0 : OmpHeap := { hp with intrinsicResult := intrVal }
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 15
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_init_prog
        (ompInit
          [(0, .heapRef 0), (1, .ext (.overlaySealedEnum allKeys)),
           (2, .ext (.sealedEnumMeasurePolicy "overlay"))] hp0 jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$layoutIdTypes" = some (.ext (.overlaySealedEnum allKeys)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$measurePolicy" =
        some (.ext (.sealedEnumMeasurePolicy "overlay"))) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 15
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_minIntrinsicWidth_prog
        (ompInit [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList allKeys)), (3, .i32 100)]
          hp0 jh0) = some (.i32 intrVal, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 15
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_minIntrinsicHeight_prog
        (ompInit [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList allKeys)), (3, .i32 100)]
          hp0 jh0) = some (.i32 intrVal, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 15
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_maxIntrinsicWidth_prog
        (ompInit [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList allKeys)), (3, .i32 100)]
          hp0 jh0) = some (.i32 intrVal, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 15
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_maxIntrinsicHeight_prog
        (ompInit [(0, .heapRef 0), (1, .ext .measureScope), (2, .ext (.measurableList allKeys)), (3, .i32 100)]
          hp0 jh0) = some (.i32 intrVal, endSt)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem omp_inlined_layout_1_measure_equiv (constraints : UInt64) (hp : OmpHeap) :
    let allKeys : List OmpOverlayLayoutType := [.topInsets, .bottomInsets, .infoCard, .actionCard]
    let jh0 : Jvm.JvmHeap OmpExt :=
      { objects := #[.instance ompClsInlinedLayout1
          [("$layoutIdTypes", .ext (.overlaySealedEnum allKeys)),
           ("$measurePolicy", .ext (.sealedEnumMeasurePolicy "overlay"))]] }
    let hp0 : OmpHeap := { hp with iterators := [], linkedMaps := [] }
    ∃ endSt,
      Jvm.runJvmRes ompBaseHooks 200
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay__inlined_Layout_1_measure_prog
        (ompInit
          [(0, .heapRef 0), (1, .ext .measureScope),
           (2, .ext (.measurableList allKeys)), (3, .i64 constraints)] hp0 jh0) =
        some (.ext (.measureResult (hp.maxWidthOf constraints) (hp.maxHeightOf constraints) "overlay"), endSt) := by
  jvm_prove

/-! ### Group 6: Animation Coroutines `$1$1$1$1` and `$1$1$1$2` (10 programs) -/

theorem omp_overlay_1_1_1_1_equiv (cur tgt : Float32) (scopeId cid : Nat) (suspends : Bool) (hp : OmpHeap) :
    let jhEmpty : Jvm.JvmHeap OmpExt := { objects := #[.instance ompClsOverlay1111 []] }
    let jhLabel0 : Jvm.JvmHeap OmpExt :=
      { objects := #[.instance ompClsOverlay1111
          [("$infoAnim", .ext (.animatable cur tgt)),
           ("$targetInfoCardFractionOffscreen", .f32 tgt),
           ("label", .i32 0)]] }
    let jhLabel1 : Jvm.JvmHeap OmpExt :=
      { objects := #[.instance ompClsOverlay1111
          [("$infoAnim", .ext (.animatable cur tgt)),
           ("$targetInfoCardFractionOffscreen", .f32 tgt),
           ("label", .i32 1)]] }
    let hp0 : OmpHeap := { hp with animatableSuspends := suspends }
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 20
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_init_prog
        (ompInit [(0, .heapRef 0), (1, .ext (.animatable cur tgt)), (2, .f32 tgt),
                  (3, .ext (.continuation cid))] hp0 jhEmpty) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$targetInfoCardFractionOffscreen" = some (.f32 tgt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 60
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invokeSuspend_prog
        (ompInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jhLabel0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.animateToCalls = tgt :: hp.animateToCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 30
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invokeSuspend_prog
        (ompInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jhLabel1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.animateToCalls = hp.animateToCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks1 25
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_create_prog
        (ompInit [(0, .heapRef 0), (1, .null), (2, .ext (.continuation cid))] hp0 jhLabel0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$targetInfoCardFractionOffscreen" = some (.f32 tgt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks2 25
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invoke_prog
        (ompInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
                  (2, .ext (.continuation cid))] hp0 jhLabel0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.animateToCalls = tgt :: hp.animateToCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks3 25
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_1_invoke_1_prog
        (ompInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
                  (2, .ext (.continuation cid))] hp0 jhLabel0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.animateToCalls = tgt :: hp.animateToCalls) := by
  dsimp only
  cases suspends <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem omp_overlay_1_1_1_2_equiv (cur tgt : Float32) (scopeId cid : Nat) (suspends : Bool) (hp : OmpHeap) :
    let jhEmpty : Jvm.JvmHeap OmpExt := { objects := #[.instance ompClsOverlay1112 []] }
    let jhLabel0 : Jvm.JvmHeap OmpExt :=
      { objects := #[.instance ompClsOverlay1112
          [("$actionAnim", .ext (.animatable cur tgt)),
           ("$targetActionCardFractionOffscreen", .f32 tgt),
           ("label", .i32 0)]] }
    let jhLabel1 : Jvm.JvmHeap OmpExt :=
      { objects := #[.instance ompClsOverlay1112
          [("$actionAnim", .ext (.animatable cur tgt)),
           ("$targetActionCardFractionOffscreen", .f32 tgt),
           ("label", .i32 1)]] }
    let hp0 : OmpHeap := { hp with animatableSuspends := suspends }
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 20
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_init_prog
        (ompInit [(0, .heapRef 0), (1, .ext (.animatable cur tgt)), (2, .f32 tgt),
                  (3, .ext (.continuation cid))] hp0 jhEmpty) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$targetActionCardFractionOffscreen" = some (.f32 tgt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 60
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invokeSuspend_prog
        (ompInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jhLabel0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.animateToCalls = tgt :: hp.animateToCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 30
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invokeSuspend_prog
        (ompInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jhLabel1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.animateToCalls = hp.animateToCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks1 25
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_create_prog
        (ompInit [(0, .heapRef 0), (1, .null), (2, .ext (.continuation cid))] hp0 jhLabel0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$targetActionCardFractionOffscreen" = some (.f32 tgt)) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks2 25
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invoke_prog
        (ompInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
                  (2, .ext (.continuation cid))] hp0 jhLabel0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.animateToCalls = tgt :: hp.animateToCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes ompHooks3 25
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_1_2_invoke_1_prog
        (ompInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)),
                  (2, .ext (.continuation cid))] hp0 jhLabel0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.animateToCalls = tgt :: hp.animateToCalls) := by
  dsimp only
  cases suspends <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### Group 7: `InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1` (3 programs) -/

theorem omp_overlay_1_1_init_and_measure_equiv (constraints : UInt64) (wide : Bool) (hp : OmpHeap) :
    let jhEmpty : Jvm.JvmHeap OmpExt := { objects := #[.instance ompClsOverlay11 []] }
    let jhInit : Jvm.JvmHeap OmpExt :=
      { objects := #[.instance ompClsOverlay11
          [("$interactiveCellUniverseState", .ext (.overlayState 0)),
           ("$scope", .ext (.coroutineScope 0)),
           ("$windowSizeClass", .ext (.windowSizeClass wide)),
           ("$infoCardAnimatable$delegate", .ext (.mutableState 0)),
           ("$actionCardAnimatable$delegate", .ext (.mutableState 1))]] }
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 25
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_init_prog
        (ompInit
          [(0, .heapRef 0), (1, .ext (.overlayState 0)), (2, .ext (.coroutineScope 0)),
           (3, .ext (.windowSizeClass wide)), (4, .ext (.mutableState 0)),
           (5, .ext (.mutableState 1))] hp jhEmpty) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$interactiveCellUniverseState" = some (.ext (.overlayState 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$windowSizeClass" = some (.ext (.windowSizeClass wide))) ∧
    (∃ endSt,
      Jvm.runJvmRes ompBaseHooks 80
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_prog
        (ompInit
          [(0, .heapRef 0), (1, .ext .measureScope),
           (2, .ext .overlayMeasurableMap), (3, .i64 constraints)] hp jhInit) =
        some (.ext (.measureResult (hp.maxWidthOf constraints) (hp.maxHeightOf constraints) "overlay"), endSt)) := by
  dsimp only
  refine ⟨?_, ?_⟩ <;> jvm_prove

/-- Placement lambda when both cards fit within `maxHeight`: neither card moves offscreen,
    lazy `Animatable` delegates are created at `0f`, and action card X adapts to `wide`. -/
theorem omp_overlay_1_1_placement_fits_equiv (wide : Bool) (hp : OmpHeap) :
    let constraints : UInt64 := ((800 : UInt64) <<< 32) ||| 600
    let hp0 : OmpHeap :=
      { hp with
        maxWidthOf := fun c => (c >>> 32).toUInt32
        maxHeightOf := fun c => c.toUInt32
        stateSlots := [(0, .null), (1, .null)]
        overlayPlacements := []
        launchedCoros := [] }
    let expectedActionX : UInt32 := if wide then 800 - 200 else (800 - 200) / 2
    ∃ endSt,
      Jvm.runJvmRes ompHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (ompInit
          [(0, .ext (.overlayPlaceable .topInsets 800 20)),
           (1, .ext (.overlayPlaceable .bottomInsets 800 30)),
           (2, .i64 constraints),
           (4, .ext (.overlayPlaceable .infoCard 180 100)),
           (5, .ext (.overlayPlaceable .actionCard 200 140)),
           (6, .ext (.overlayState 0)),
           (7, .ext (.coroutineScope 0)),
           (8, .ext (.windowSizeClass wide)),
           (9, .ext (.mutableState 0)),
           (10, .ext (.mutableState 1)),
           (11, .ext .placementScope)] hp0 {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.launchedCoros = [] ∧
      endSt.heap.overlayPlacements =
        [(.actionCard, expectedActionX, 600 - 140),
         (.infoCard, 0, 0),
         (.bottomInsets, 0, 600 - 30),
         (.topInsets, 0, 0)] := by
  cases wide <;> jvm_prove

/-- Placement lambda when cards overlap (`infoH + actionH - topH - bottomH > maxH`):
    the non-top card animates offscreen (`target = 1f`), launching the matching coroutine. -/
theorem omp_overlay_1_1_placement_overflow_equiv (actionTop : Bool) (hp : OmpHeap) :
    let constraints : UInt64 := ((400 : UInt64) <<< 32) ||| 200
    let hp0 : OmpHeap :=
      { hp with
        maxWidthOf := fun c => (c >>> 32).toUInt32
        maxHeightOf := fun c => c.toUInt32
        stateSlots :=
          [(0, .ext (.animatable (Float32.ofBits 0) (Float32.ofBits 0))),
           (1, .ext (.animatable (Float32.ofBits 0) (Float32.ofBits 0)))]
        isActionCardTop := actionTop
        overlayPlacements := []
        launchedCoros := [] }
    ∃ endSt,
      Jvm.runJvmRes ompHooks1 260
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_1_1_measure_3p2s80s_lambda_0_prog
        (ompInit
          [(0, .ext (.overlayPlaceable .topInsets 400 20)),
           (1, .ext (.overlayPlaceable .bottomInsets 400 20)),
           (2, .i64 constraints),
           (4, .ext (.overlayPlaceable .infoCard 180 150)),
           (5, .ext (.overlayPlaceable .actionCard 200 150)),
           (6, .ext (.overlayState 0)),
           (7, .ext (.coroutineScope 0)),
           (8, .ext (.windowSizeClass false)),
           (9, .ext (.mutableState 0)),
           (10, .ext (.mutableState 1)),
           (11, .ext .placementScope)] hp0 {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.launchedCoros =
        [if actionTop then ("info", Float32.ofBits 0x3f800000)
         else ("action", Float32.ofBits 0x3f800000)] := by
  cases actionTop <;> jvm_prove

/-! ### Group 8: `InteractiveCellUniverseOverlayKt.InteractiveCellUniverseOverlay` (1 program) -/

/-- Skip path (`shouldExecute = false`): skips to group end and registers the recomposition scope. -/
theorem omp_overlay_composable_skip_equiv (hp : OmpHeap) :
    let hp0 : OmpHeap :=
      { hp with
        composerShouldExecute := false
        composerHasUpdateScope := true
        composerSkipCount := 0
        infoCardCalls := 0
        actionCardCalls := 0
        spacerCalls := 0
        updateScopeCalled := none }
    ∃ endSt,
      Jvm.runJvmRes ompHooks1 300
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog
        (ompInit
          [(0, .ext (.actionCardContext 0)), (1, .ext (.temporalState 0)),
           (2, .ext (.overlayState 0)), (3, .ext (.viewportState 0)),
           (4, .ext (.windowSizeClass false)), (5, .ext (.callback "seeMore")),
           (6, .ext (.callback "openInSettings")), (7, .ext (.callback "viewDeser")),
           (8, .ext (.modifier "user")), (9, .ext .composer),
           (10, .i32 0), (11, .i32 0)] hp0 {}) =
        some (.unit, endSt) ∧
      endSt.heap.composerSkipCount = 1 ∧
      endSt.heap.infoCardCalls = 0 ∧
      endSt.heap.actionCardCalls = 0 ∧
      endSt.heap.updateScopeCalled = some (0, 0) := by
  jvm_prove

/-- Execute path (`shouldExecute = true`): emits 2 inset spacers, `CellUniverseInfoCard`,
    `CellUniverseActionCard`, and registers the recomposition scope. -/
theorem omp_overlay_composable_exec_equiv :
    let hp0 : OmpHeap :=
      { composerShouldExecute := true
        composerInserting := true
        composerHasUpdateScope := true
        composerSkipCount := 0
        infoCardCalls := 0
        actionCardCalls := 0
        spacerCalls := 0
        updateScopeCalled := none }
    ∃ endSt,
      Jvm.runJvmRes ompBaseHooks 1000
        InteractiveCellUniverseOverlayKt_InteractiveCellUniverseOverlay_prog
        (ompInit
          [(0, .ext (.actionCardContext 0)), (1, .ext (.temporalState 0)),
           (2, .ext (.overlayState 0)), (3, .ext (.viewportState 0)),
           (4, .ext (.windowSizeClass false)), (5, .ext (.callback "seeMore")),
           (6, .ext (.callback "openInSettings")), (7, .ext (.callback "viewDeser")),
           (8, .null), (9, .ext .composer),
           (10, .i32 76695844), (11, .i32 128)] hp0 {}) =
        some (.unit, endSt) ∧
      endSt.heap.composerSkipCount = 0 ∧
      endSt.heap.spacerCalls = 2 ∧
      endSt.heap.infoCardCalls = 1 ∧
      endSt.heap.actionCardCalls = 1 ∧
      endSt.heap.updateScopeCalled = some (76695844, 128) := by
  jvm_prove

end UiApp.KotlinJvmVerification
