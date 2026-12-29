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
import KotlinJvmBytecode

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

/-! ### Local JVM Semantics & Hooks for `NavDisplayKt` Material Transition & GraphicsLayer Lambdas (12 methods) -/

/-- Predictive-back content visibility status modeled from `ContentStatus`. -/
inductive NdContentStatus where
  | appearing
  | disappearing (progress : Float32) (swipeEdge : UInt32)
  | notVisible
  | visible
  deriving Inhabited

/-- Animation specification produced by `AnimationSpecKt.{spring$default, tween$default}`. -/
inductive NdAnimSpec where
  | spring (visThreshold : Option Float32)
  | tween (durationMillis : UInt32) (delayMillis : UInt32)
  deriving Inhabited

/-- Domain extension values for `MaterialPredictiveNavDisplay` transition lambdas. -/
inductive NdTransExt where
  | unitObj
  | composer
  | composerCompanion
  | composerEmpty
  | snapshotCompanion
  | alignmentCompanion
  | alignmentTopStart
  | modifierCompanion
  | modifier (tag : String)
  | boxScopeInstance
  | composeUiNodeCompanion
  | uiNodeFn (tag : String)
  | applier
  | compLocalMap
  | measurePolicy
  | dpCompanion
  | floatCompanion
  | offsetCompanion
  | twoWayConverter (kind : String)
  | boxedFloat (v : Float32)
  | dpBox (v : Float32)
  | animSpec (spec : NdAnimSpec)
  | contentStatus (s : NdContentStatus)
  | navEvent (swipeEdge : UInt32)
  | navTransitionInProgress (swipeEdge : UInt32)
  | transition (cur tgt : NdContentStatus) (seeking : Bool)
  | segment (init tgt : NdContentStatus)
  | stateRef (id : Nat)
  | mutStateRef (id : Nat)
  | derivedTargetState (tgt : NdContentStatus)
  | derivedSegmentState (init tgt : NdContentStatus)
  | layoutBounds (posInWindow : UInt64)
  | windowShape (pathId : Nat)
  | path (id : Nat) (translated : Option UInt64) (intersectedWith : Option Nat)
  | rect (sizeBits : UInt64)
  | roundRect (sizeBits : UInt64) (cornerBits : UInt64)
  | roundedCornerShape (radius : Float32)
  | graphicsLayerScope (sizeBits : UInt64)
  | alphaSpecLambda
  | layoutRectLambda (boundsState : Jvm.JvmVal NdTransExt)
  | graphicsLayerLambda (captured : List (Jvm.JvmVal NdTransExt))
  | defaultDpSpec
  | defaultFloatSpec
  | contentFn (id : Nat)
  deriving Inhabited

abbrev NdTransVal := Jvm.JvmVal NdTransExt

/-- Recorded graphicsLayer properties written inside `MaterialPredictiveNavDisplay$lambda$0$0$18$0`. -/
structure NdGraphicsLayerLog where
  shape : Option NdTransVal := none
  shadowElevation : Option Float32 := none
  translationX : Option Float32 := none
  alpha : Option Float32 := none
  scaleX : Option Float32 := none
  scaleY : Option Float32 := none
  transformOrigin : Option UInt64 := none
  clip : Option Bool := none
  deriving Inhabited

/-- Recorded transition animation created via `TransitionKt.createTransitionAnimation`. -/
structure NdCreatedAnim where
  label : String
  initialVal : NdTransVal
  targetVal : NdTransVal
  deriving Inhabited

/-- Heap and Composer audit state for `MaterialPredictiveNavDisplay` transition lambdas. -/
structure NdTransHeap where
  shouldExecute : Bool := true
  composerChanged : Bool := false
  composerInserting : Bool := false
  skippedToGroupEnd : Bool := false
  rememberedSlots : List NdTransVal := []
  states : Array NdTransVal := #[]
  createdAnims : List NdCreatedAnim := []
  layerLog : NdGraphicsLayerLog := {}
  nextPathId : Nat := 100
  contentInvocations : List Nat := []
  deriving Inhabited

abbrev NdTransState := Jvm.JvmState NdTransExt NdTransHeap

private def ndTransInitState (slots : List (Nat × NdTransVal))
    (hp : NdTransHeap := {}) (jh : Jvm.JvmHeap NdTransExt := {}) : NdTransState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ndStatusEq : NdContentStatus → NdContentStatus → Bool
  | .appearing, .appearing => true
  | .notVisible, .notVisible => true
  | .visible, .visible => true
  | .disappearing p1 e1, .disappearing p2 e2 => p1.toBits == p2.toBits && e1 == e2
  | _, _ => false

private def ndTransBeqExt : NdTransExt → NdTransExt → Bool
  | .unitObj, .unitObj => true
  | .composerEmpty, .composerEmpty => true
  | .contentStatus a, .contentStatus b => ndStatusEq a b
  | .boxedFloat a, .boxedFloat b => a.toBits == b.toBits
  | .dpBox a, .dpBox b => a.toBits == b.toBits
  | _, _ => false

private def ndTransBeqRefExt : NdTransExt → NdTransExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def ndTransIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  supCls == "kotlin/jvm/functions/Function0" ||
  (subCls == "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$1$1$2$1$1" &&
    supCls == "androidx/compose/ui/graphics/Shape") ||
  Jvm.defaultIsSubtypeOf subCls supCls

private def ndTransCheckInstanceOf (cls : String) (v : NdTransVal) : Bool :=
  match v with
  | .ext (.contentStatus .appearing) =>
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing" ||
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus" || cls == "java/lang/Object"
  | .ext (.contentStatus (.disappearing _ _)) =>
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing" ||
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus" || cls == "java/lang/Object"
  | .ext (.contentStatus .notVisible) =>
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus$NotVisible" ||
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus" || cls == "java/lang/Object"
  | .ext (.contentStatus .visible) =>
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus$Visible" ||
    cls == "com/alexvanyo/composelife/ui/util/ContentStatus" || cls == "java/lang/Object"
  | .ext .applier => cls == "androidx/compose/runtime/Applier" || cls == "java/lang/Object"
  | .ext _ => cls == "java/lang/Object"
  | _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def ndTransCheckCast (cls : String) (v : NdTransVal) : Option NdTransVal :=
  match v with
  | .null => some .null
  | .heapRef _ | .ext _ | .boxedInt _ => some v
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ndPackTwoFloats (a b : Float32) : UInt64 :=
  (a.toBits.toUInt64 <<< 32) ||| (b.toBits.toUInt64 &&& 0xFFFFFFFF)

private def ndReadState (hp : NdTransHeap) (id : Nat) : Option NdTransVal :=
  hp.states[id]?

private def ndWriteState (hp : NdTransHeap) (id : Nat) (v : NdTransVal) : Option NdTransHeap :=
  if h : id < hp.states.size then
    some { hp with states := hp.states.set id v h }
  else none

private def ndAllocState (hp : NdTransHeap) (v : NdTransVal) : Nat × NdTransHeap :=
  (hp.states.size, { hp with states := hp.states.push v })

private def ndIsTargetAnimCls : String → Bool
  | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$2"
  | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$5"
  | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$1"
  | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$4"
  | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$7" =>
    true
  | _ => false

private def ndTransMkHooks
    (runInvokeStatic : NdTransState → String → String → String →
      Option (Option NdTransState ⊕ Option NdTransVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : NdTransState → String → String → String →
      Option (Option NdTransState ⊕ Option NdTransVal) := fun _ _ _ _ => none)
    (runInvokeInterface : NdTransState → String → String → String →
      Option (Option NdTransState ⊕ Option NdTransVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks NdTransExt NdTransHeap where
  beqExt := ndTransBeqExt
  beqRefExt := ndTransBeqRefExt
  extDisjointFromHeap := fun e => match e with | .composerEmpty => true | _ => false
  isSubtypeOf := ndTransIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  checkInstanceOf := ndTransCheckInstanceOf
  checkCast := ndTransCheckCast
  resolveStatic st cls field _desc :=
    match field, cls with
    | "INSTANCE", "kotlin/Unit" => some (.ext .unitObj)
    | "INSTANCE", "com/alexvanyo/composelife/ui/util/ContentStatus$NotVisible" =>
      some (.ext (.contentStatus .notVisible))
    | "INSTANCE", "com/alexvanyo/composelife/ui/util/ContentStatus$Visible" =>
      some (.ext (.contentStatus .visible))
    | "INSTANCE", "androidx/compose/foundation/layout/BoxScopeInstance" => some (.ext .boxScopeInstance)
    | "INSTANCE", "kotlin/jvm/internal/FloatCompanionObject" => some (.ext .floatCompanion)
    | "INSTANCE", "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$1"
    | "INSTANCE", "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$4" =>
      some (.ext .defaultDpSpec)
    | "INSTANCE", "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$3"
    | "INSTANCE", "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$6" =>
      some (.ext .defaultFloatSpec)
    | "Companion", "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
    | "Companion", "androidx/compose/runtime/snapshots/Snapshot" => some (.ext .snapshotCompanion)
    | "Companion", "androidx/compose/ui/Alignment" => some (.ext .alignmentCompanion)
    | "Companion", "androidx/compose/ui/Modifier" => some (.ext .modifierCompanion)
    | "Companion", "androidx/compose/ui/node/ComposeUiNode" => some (.ext .composeUiNodeCompanion)
    | "Companion", "androidx/compose/ui/unit/Dp" => some (.ext .dpCompanion)
    | "Companion", "androidx/compose/ui/geometry/Offset" => some (.ext .offsetCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind != "LambdaMetafactory" then .inr none
    else match st.stack with
    | .ext (.stateRef _) :: .ext (.stateRef _) :: .ext (.stateRef _) :: .ext (.stateRef _) ::
        .ext (.mutStateRef _) :: .ext (.stateRef _) :: .ext (.windowShape _) :: .i32 _ :: rest =>
      let cap := st.stack.take 8
      .inl (some { st with pc := st.pc + 1, stack := .ext (.graphicsLayerLambda cap) :: rest })
    | .ext (.mutStateRef id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.layoutRectLambda (.ext (.mutStateRef id))) :: rest })
    | rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alphaSpecLambda :: rest })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls, method, st.stack with
      | "java/lang/Object", "<init>", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, "<init>", trVal :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "$this_animateValue" trVal
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _, _, _ => .inr none
  stepInvokeVirtual st _cls method _desc :=
    match method, st.stack with
    | "floatValue", .ext (.boxedFloat v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
    | "unbox-impl", .ext (.dpBox v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
    | "intValue", .boxedInt n :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
    | "getEmpty", .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "getCurrentState", .ext (.transition cur _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus cur) :: rest })
    | "getTargetState", .ext (.transition _ tgt _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus tgt) :: rest })
    | "isSeeking", .ext (.transition _ _ sk) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if sk then 1 else 0) :: rest })
    | "getProgressToNotVisible", .ext (.contentStatus (.disappearing p _)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 p :: rest })
    | "getMetadata", .ext (.contentStatus (.disappearing _ e)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navTransitionInProgress e) :: rest })
    | "getLatestEvent", .ext (.navTransitionInProgress e) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEvent e) :: rest })
    | "getSwipeEdge", .ext (.navEvent e) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 e :: rest })
    | "getCurrentThreadSnapshot", .ext .snapshotCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "makeCurrentNonObservable", _ :: .ext .snapshotCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "restoreNonObservable", _ :: _ :: _ :: .ext .snapshotCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "getTopStart", .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alignmentTopStart :: rest })
    | "getConstructor", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "ctor") :: rest })
    | "getSetMeasurePolicy", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "measure") :: rest })
    | "getSetResolvedCompositionLocals", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "locals") :: rest })
    | "getApplyOnDeactivatedNodeAssertion", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "deact") :: rest })
    | "getSetCompositeKeyHash", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "hash") :: rest })
    | "getSetModifier", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeFn "mod") :: rest })
    | "getPositionInWindow-nOcc-ac", .ext (.layoutBounds pos) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
    | "getZero-F1C5BW0", .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match runInvokeInterface st cls method desc with
    | some r => r
    | none =>
      match method, st.stack with
      | "getValue", .ext (.stateRef id) :: rest
      | "getValue", .ext (.mutStateRef id) :: rest =>
        match ndReadState st.heap id with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "getValue", .ext (.derivedTargetState tgt) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus tgt) :: rest })
      | "getValue", .ext (.derivedSegmentState init tgt) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.segment init tgt) :: rest })
      | "setValue", v :: .ext (.mutStateRef id) :: rest =>
        match ndWriteState st.heap id v with
        | some hp' => .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | none => .inr none
      | "getInitialState", .ext (.segment init _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus init) :: rest })
      | "getTargetState", .ext (.segment _ tgt) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus tgt) :: rest })
      | "startReplaceGroup", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "changed", _ :: .ext .composer :: rest
      | "changedInstance", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerChanged then 1 else 0) :: rest })
      | "shouldExecute", _ :: _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.shouldExecute then 1 else 0) :: rest })
      | "skipToGroupEnd", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with skippedToGroupEnd := true } })
      | "rememberedValue", .ext .composer :: rest =>
        match st.heap.rememberedSlots with
        | v :: rem =>
          let hp' := { st.heap with rememberedSlots := rem }
          .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := hp' })
        | [] =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getApplier", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | "getInserting", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerInserting then 1 else 0) :: rest })
      | "startReusableNode", .ext .composer :: rest
      | "useNode", .ext .composer :: rest
      | "endNode", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "createNode", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getSize-NH-jbRc", .ext (.graphicsLayerScope sz) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
      | "toPx-0680j_4", .f32 dp :: .ext (.graphicsLayerScope _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 dp :: rest })
      | "setShape", sh :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with shape := some sh }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "setShadowElevation", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with shadowElevation := some v }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "setTranslationX", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with translationX := some v }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "setAlpha", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with alpha := some v }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "setScaleX", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with scaleX := some v }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "setScaleY", .f32 v :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with scaleY := some v }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "setTransformOrigin-__ExYCQ", .i64 orig :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with transformOrigin := some orig }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "setClip", .i32 b :: .ext (.graphicsLayerScope _) :: rest =>
        let ll := { st.heap.layerLog with clip := some (b != 0) }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with layerLog := ll } })
      | "getPath", .ext (.windowShape pid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.path pid none none) :: rest })
      | "translate-k-4lQ0M", .i64 _ :: .ext (.path _ _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "and", .ext (.path p2 _ _) :: .ext (.path p1 tr _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.path p1 tr (some p2)) :: rest })
      | "invoke", _ :: _ :: .ext (.contentFn cid) :: rest =>
        let hp' := { st.heap with contentInvocations := st.heap.contentInvocations ++ [cid] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
      | "invoke", _ :: _ :: _ :: .ext .defaultDpSpec :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec (.spring (some (0.1 : Float32)))) :: rest })
      | "invoke", _ :: _ :: _ :: .ext .defaultFloatSpec :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec (.spring none)) :: rest })
      | _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match runInvokeStatic st cls method desc with
      | some r => r
      | none =>
        match method, st.stack with
        | "checkNotNullParameter", .str _ :: obj :: rest =>
          match obj with | .null => .inr none | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
        | "areEqual", b :: a :: rest =>
          let eq := Jvm.JvmVal.beqVal ndTransBeqExt a b
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
        | "valueOf", .f32 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat v) :: rest })
        | "valueOf", .i32 n :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .boxedInt n :: rest })
        | "hashCode", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
        | "floatToRawIntBits", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 f.toBits :: rest })
        | "spring$default", _ :: .i32 _ :: vt :: .f32 _ :: .f32 _ :: rest =>
          let vtOpt : Option Float32 := match vt with | .ext (.dpBox f) => some f | _ => none
          .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec (.spring vtOpt)) :: rest })
        | "tween$default", _ :: .i32 _ :: _ :: .i32 del :: .i32 dur :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec (.tween dur del)) :: rest })
        | "constructor-impl", .f32 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
        | "constructor-impl", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | "box-impl", .f32 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.dpBox v) :: rest })
        | "lerp", .f32 frac :: .f32 stop :: .f32 start :: rest
        | "lerp-Md-fbLM", .f32 frac :: .f32 stop :: .f32 start :: rest =>
          let res := start + (stop - start) * frac
          .inl (some { st with pc := st.pc + 1, stack := .f32 res :: rest })
        | "getVectorConverter", .ext .dpCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.twoWayConverter "dp") :: rest })
        | "getVectorConverter", .ext .floatCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.twoWayConverter "float") :: rest })
        | "derivedStateOf", .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance fnCls _) =>
            match st.jvmHeap.readField? (.heapRef addr) "$this_animateValue" with
            | some (.ext (.transition cur tgt _)) =>
              let dv : NdTransExt :=
                if ndIsTargetAnimCls fnCls then .derivedTargetState tgt else .derivedSegmentState cur tgt
              .inl (some { st with pc := st.pc + 1, stack := .ext dv :: rest })
            | _ => .inr none
          | _ => .inr none
        | "mutableStateOf$default", _ :: .i32 _ :: _ :: initVal :: rest =>
          let (sid, hp') := ndAllocState st.heap initVal
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutStateRef sid) :: rest, heap := hp' })
        | "createTransitionAnimation",
            .i32 _ :: .ext .composer :: .str lbl :: _ :: _ :: tgtVal :: initVal :: _ :: rest =>
          let (sid, hp1) := ndAllocState st.heap tgtVal
          let hp2 := { hp1 with createdAnims := hp1.createdAnims ++ [{ label := lbl, initialVal := initVal, targetVal := tgtVal }] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateRef sid) :: rest, heap := hp2 })
        | "currentWindowShape", .i32 _ :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.windowShape 77) :: rest })
        | "onLayoutRectChanged", _ :: .i64 _ :: .i64 _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier "onLayoutRectChanged") :: rest })
        | "graphicsLayer", _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier "graphicsLayer") :: rest })
        | "maybeCachedBoxMeasurePolicy", .i32 _ :: .ext .alignmentTopStart :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
        | "Path", rest =>
          let pid := st.heap.nextPathId
          let hp' := { st.heap with nextPathId := pid + 1 }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.path pid none none) :: rest, heap := hp' })
        | "toRect-uvyYCjk", .i64 sz :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rect sz) :: rest })
        | "RoundRect-sniSvfs", .i64 cr :: .ext (.rect sz) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.roundRect sz cr) :: rest })
        | "addRoundRect$default", _ :: .i32 _ :: _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | "copy", .ext (.path pid tr inter) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.path (pid + 1000) tr inter) :: rest })
        | "getX-impl", .i64 packed :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (packed >>> 32).toUInt32 :: rest })
        | "getY-impl", .i64 packed :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 packed.toUInt32 :: rest })
        | "RoundedCornerShape-0680j_4", .f32 r :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.roundedCornerShape r) :: rest })
        | "TransformOrigin", .f32 py :: .f32 px :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 (ndPackTwoFloats px py) :: rest })
        | _, _ => .inr none

private def ndTransBaseHooks : Jvm.JvmHooks NdTransExt NdTransHeap := ndTransMkHooks

private def ndRunTransSubRet (prog : List Jvm.JvmInstr) (st : NdTransState)
    (args : List (Nat × NdTransVal)) (rest : List NdTransVal) (fuel : Nat := 120) :
    Option (Option NdTransState ⊕ Option NdTransVal) :=
  match Jvm.runJvmResFast ndTransBaseHooks fuel prog 0 prog (ndTransInitState args st.heap st.jvmHeap) with
  | some (rv, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }))
  | _ => some (.inr none)

private def ndRunTransSubVoid (prog : List Jvm.JvmInstr) (st : NdTransState)
    (args : List (Nat × NdTransVal)) (rest : List NdTransVal) (fuel : Nat := 40) :
    Option (Option NdTransState ⊕ Option NdTransVal) :=
  match Jvm.runJvmResFast ndTransBaseHooks fuel prog 0 prog (ndTransInitState args st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }))
  | _ => some (.inr none)

/-- Compositional hooks executing lifted `NavDisplayKt` state delegates, `lambda_0_0_0`, and `1$1$2$1$1.<init>`. -/
private def ndTransHooks : Jvm.JvmHooks NdTransExt NdTransHeap :=
  ndTransMkHooks
    (runInvokeStatic := fun st cls method _desc =>
      if cls != "com/alexvanyo/composelife/navigation/NavDisplayKt" then none
      else match method, st.stack with
      | "MaterialPredictiveNavDisplay$lambda$0$0$2", s :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_2_prog st [(0, s)] rest 30
      | "MaterialPredictiveNavDisplay$lambda$0$0$5", s :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_5_prog st [(0, s)] rest 30
      | "MaterialPredictiveNavDisplay$lambda$0$0$7", s :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_7_prog st [(0, s)] rest 30
      | "MaterialPredictiveNavDisplay$lambda$0$0$9", s :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_9_prog st [(0, s)] rest 30
      | "MaterialPredictiveNavDisplay$lambda$0$0$11", s :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_11_prog st [(0, s)] rest 30
      | "MaterialPredictiveNavDisplay$lambda$0$0$13", s :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_13_prog st [(0, s)] rest 30
      | "MaterialPredictiveNavDisplay$lambda$0$0$15", s :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_15_prog st [(0, s)] rest 30
      | "MaterialPredictiveNavDisplay$lambda$0$0$16", b :: s :: rest =>
        ndRunTransSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_16_prog st [(0, s), (1, b)] rest 30
      | _, _ => none)
    (runInvokeSpecial := fun st cls method _desc =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$1$1$2$1$1",
          "<init>", p :: recv :: rest =>
        ndRunTransSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_1_1_2_1_1_init_prog st [(0, recv), (1, p)] rest 30
      | _, _, _ => none)
    (runInvokeInterface := fun st _cls method _desc =>
      match method, st.stack with
      | "invoke", .boxedInt ch :: comp :: seg :: .ext .alphaSpecLambda :: rest =>
        ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
          st [(0, seg), (1, comp), (2, .i32 ch)] rest 140
      | _, _ => none)

/-! ### 1. State Delegate Getters & Setters (`lambda$0$0${2,5,7,9,11,13,15,16}`) -/

theorem navDisplay_transition_state_delegates_equiv (f : Float32) (pos : UInt64) :
    let hpF : NdTransHeap := { states := #[.ext (.boxedFloat f)] }
    let hpDp : NdTransHeap := { states := #[.ext (.dpBox f)] }
    let dis : NdTransVal := .ext (.contentStatus (.disappearing f 0))
    let hpDis : NdTransHeap := { states := #[dis] }
    let bnd : NdTransVal := .ext (.layoutBounds pos)
    let hpBnd : NdTransHeap := { states := #[bnd] }
    Jvm.runJvm ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_2_prog
      (ndTransInitState [(0, .ext (.stateRef 0))] hpF) = some (.f32 f) ∧
    Jvm.runJvm ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_5_prog
      (ndTransInitState [(0, .ext (.mutStateRef 0))] hpDis) = some dis ∧
    Jvm.runJvm ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_7_prog
      (ndTransInitState [(0, .ext (.stateRef 0))] hpF) = some (.f32 f) ∧
    Jvm.runJvm ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_9_prog
      (ndTransInitState [(0, .ext (.stateRef 0))] hpDp) = some (.f32 f) ∧
    Jvm.runJvm ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_11_prog
      (ndTransInitState [(0, .ext (.stateRef 0))] hpDp) = some (.f32 f) ∧
    Jvm.runJvm ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_13_prog
      (ndTransInitState [(0, .ext (.stateRef 0))] hpF) = some (.f32 f) ∧
    Jvm.runJvm ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_15_prog
      (ndTransInitState [(0, .ext (.mutStateRef 0))] hpBnd) = some bnd ∧
    (∃ endSt,
      Jvm.runJvmRes ndTransBaseHooks 25 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_16_prog
        (ndTransInitState [(0, .ext (.mutStateRef 0)), (1, bnd)] { states := #[.null] }) =
        some (.unit, endSt) ∧
      endSt.heap.states[0]? = some bnd) := by
  jvm_prove

/-! ### 2. Alpha `transitionSpec` (`lambda$0$0$0`) -/

/-- Exact specification of `MaterialPredictiveNavDisplay`'s alpha `transitionSpec` across all 6 transition classes:
    - From `Appearing` or `Disappearing` → `spring()`
    - From `Visible`/`NotVisible` to `Appearing`/`Disappearing` → `spring()`
    - From `Visible`/`NotVisible` to `NotVisible` → `tween(durationMillis = 90, delayMillis = 0)`
    - From `Visible`/`NotVisible` to `Visible` → `tween(durationMillis = 220, delayMillis = 90)` -/
theorem navDisplay_alphaTransitionSpec_equiv (p : Float32) (edge : UInt32) :
    Jvm.runJvm ndTransBaseHooks 120 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
      (ndTransInitState [(0, .ext (.segment .appearing .visible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec (.spring none))) ∧
    Jvm.runJvm ndTransBaseHooks 120 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
      (ndTransInitState [(0, .ext (.segment (.disappearing p edge) .notVisible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec (.spring none))) ∧
    Jvm.runJvm ndTransBaseHooks 120 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
      (ndTransInitState [(0, .ext (.segment .visible (.disappearing p edge))), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec (.spring none))) ∧
    Jvm.runJvm ndTransBaseHooks 120 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
      (ndTransInitState [(0, .ext (.segment .notVisible .appearing)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec (.spring none))) ∧
    Jvm.runJvm ndTransBaseHooks 120 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
      (ndTransInitState [(0, .ext (.segment .visible .notVisible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec (.tween 90 0))) ∧
    Jvm.runJvm ndTransBaseHooks 120 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
      (ndTransInitState [(0, .ext (.segment .notVisible .visible)), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext (.animSpec (.tween 220 90))) := by
  jvm_prove

/-! ### 3. `onLayoutRectChanged` (`lambda$0$0$17$0`) & `graphicsLayer` (`lambda$0$0$18$0`) -/

theorem navDisplay_onLayoutRectChanged_equiv (pos : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes ndTransHooks 40 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog
        (ndTransInitState [(0, .ext (.mutStateRef 0)), (1, .ext (.layoutBounds pos))] { states := #[.null] }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.states[0]? = some (.ext (.layoutBounds pos)) := by
  jvm_prove

/-- `graphicsLayer` lambda (`lambda$0$0$18$0`) on both `clipUsingWindowShape = false` (`RoundedCornerShape`)
    and `clipUsingWindowShape = true` (custom `Shape` intersecting `cornerRadiusPath` and translated `windowShape.path`,
    for both non-null `RelativeLayoutBounds` and `null` fallback to `Offset.Zero`). -/
theorem navDisplay_graphicsLayer_equiv :
    let hp : NdTransHeap := {
      states := #[
        .ext (.dpBox (14.0 : Float32)),     -- 0: cornerRadius
        .ext (.layoutBounds 0x0000000A00000014), -- 1: relativeLayoutBounds
        .ext (.dpBox (-4.0 : Float32)),     -- 2: translationX
        .ext (.boxedFloat (1.0 : Float32)), -- 3: alpha
        .ext (.boxedFloat (0.95 : Float32)), -- 4: scale
        .ext (.boxedFloat (1.0 : Float32))  -- 5: pivotFractionX
      ]
    }
    let hpNull : NdTransHeap := { hp with states := hp.states.set! 1 .null }
    let baseSlots (clipWin : UInt32) : List (Nat × NdTransVal) := [
      (0, .i32 clipWin), (1, .ext (.windowShape 77)),
      (2, .ext (.stateRef 0)), (3, .ext (.mutStateRef 1)),
      (4, .ext (.stateRef 2)), (5, .ext (.stateRef 3)),
      (6, .ext (.stateRef 4)), (7, .ext (.stateRef 5)),
      (8, .ext (.graphicsLayerScope 0x42C8000043480000))
    ]
    (∃ endSt,
      Jvm.runJvmRes ndTransHooks 220 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState (baseSlots 0) hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.layerLog.shape = some (.ext (.roundedCornerShape (14.0 : Float32))) ∧
      endSt.heap.layerLog.shadowElevation = some (Jvm.i32ToFloat32 6) ∧
      endSt.heap.layerLog.translationX = some (-4.0 : Float32) ∧
      endSt.heap.layerLog.alpha = some (1.0 : Float32) ∧
      endSt.heap.layerLog.scaleX = some (0.95 : Float32) ∧
      endSt.heap.layerLog.scaleY = some (0.95 : Float32) ∧
      endSt.heap.layerLog.clip = some true) ∧
    (∃ endSt,
      Jvm.runJvmRes ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState (baseSlots 1) hp) = some (.ext .unitObj, endSt) ∧
      endSt.heap.layerLog.shape = some (.heapRef 0) ∧
      endSt.heap.layerLog.clip = some true) ∧
    (∃ endSt,
      Jvm.runJvmRes ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState (baseSlots 1) hpNull) = some (.ext .unitObj, endSt) ∧
      endSt.heap.layerLog.shape = some (.heapRef 0) ∧
      endSt.heap.layerLog.clip = some true) := by
  jvm_prove

/-! ### 4. Main `transitionSpec` Composable (`MaterialPredictiveNavDisplay$lambda$0$0`) -/

/-- Recomposition skip path of `MaterialPredictiveNavDisplay$lambda$0$0`: when `shouldExecute = false`,
    calls `skipToGroupEnd()`, creates zero animations, and performs zero content invocations. -/
theorem navDisplay_materialTransitionSpec_skip_equiv (clipWin : UInt32) (cid : Nat) :
    let hp0 : NdTransHeap := { shouldExecute := false }
    ∃ endSt,
      Jvm.runJvmResWithHandlers ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 80 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 clipWin), (1, .ext (.transition .visible .visible false)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.createdAnims = [] ∧
      endSt.heap.contentInvocations = [] := by
  jvm_prove

private def ndWarmSlotsSeeking (cur tgt : NdContentStatus) : List NdTransVal :=
  let dt := Jvm.JvmVal.ext (.derivedTargetState tgt)
  let ds := Jvm.JvmVal.ext (.derivedSegmentState cur tgt)
  [ dt, ds,
    .ext (.mutStateRef 0),
    dt, ds,
    dt, ds,
    dt, ds,
    dt, ds,
    .ext (.mutStateRef 1),
    .ext (.layoutRectLambda (.ext (.mutStateRef 1))),
    .ext (.graphicsLayerLambda []) ]

/-- Full execution of `MaterialPredictiveNavDisplay$lambda$0$0` in steady `Visible` state:
    creates all 5 animations (`alpha = 1f`, `scale = 1f`, `translationX = 0dp`, `cornerRadius = 0dp`,
    `pivotFractionX = 0.5f`), clears `lastDisappearingValue`, and invokes `contentWithStatus` exactly once. -/
theorem navDisplay_materialTransitionSpec_visible_equiv (cid : Nat) :
    let hp0 : NdTransHeap := {
      shouldExecute := true
      composerChanged := false
      composerInserting := true
      rememberedSlots := ndWarmSlotsSeeking .visible .visible
      states := #[.null, .null]
    }
    let f1 : Float32 := Float32.ofBits 1065353216
    let fHalf : Float32 := Float32.ofBits 1056964608
    let f0 : Float32 := Jvm.i32ToFloat32 0
    ∃ endSt,
      Jvm.runJvmResWithHandlers ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2000 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 0), (1, .ext (.transition .visible .visible true)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.createdAnims = [
        { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
        { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
        { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox f0) },
        { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox f0) },
        { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat fHalf) }
      ] ∧
      endSt.heap.contentInvocations = [cid] := by
  jvm_prove

/-- Full execution of `MaterialPredictiveNavDisplay$lambda$0$0` during `Appearing` → `NotVisible`
    seeking transition (with `clipUsingWindowShape = true`): computes `alpha = 1f → 0f`, `scale = 1f → 1f`,
    `translationX = 0dp → 0dp`, `cornerRadius = 0dp → 0dp`, `pivotFractionX = 0.5f → 0.5f`,
    and invokes `contentWithStatus` exactly once. -/
theorem navDisplay_materialTransitionSpec_appearing_to_notVisible_equiv (cid : Nat) :
    let hp0 : NdTransHeap := {
      shouldExecute := true
      composerChanged := false
      composerInserting := false
      rememberedSlots := ndWarmSlotsSeeking .appearing .notVisible
      states := #[.null, .null]
    }
    let f0Bits : Float32 := Float32.ofBits 0
    let f1 : Float32 := Float32.ofBits 1065353216
    let fHalf : Float32 := Float32.ofBits 1056964608
    let f0i : Float32 := Jvm.i32ToFloat32 0
    let f8i : Float32 := Jvm.i32ToFloat32 8
    ∃ endSt,
      Jvm.runJvmResWithHandlers ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2200 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.transition .appearing .notVisible true)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.skippedToGroupEnd = false ∧
      endSt.heap.createdAnims = [
        { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f0Bits) },
        { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
        { label := "translationX", initialVal := .ext (.dpBox f0i), targetVal := .ext (.dpBox (f8i * f0Bits + f0Bits)) },
        { label := "cornerRadius", initialVal := .ext (.dpBox f0i), targetVal := .ext (.dpBox f0i) },
        { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat fHalf) }
      ] ∧
      endSt.heap.contentInvocations = [cid] := by
  jvm_prove

end Navigation.KotlinJvmVerification
