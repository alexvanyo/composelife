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

/-- Heap-resident `androidx.compose.ui.graphics.Path` model tracking rounded-rect additions,
    in-place `translate-k-4lQ0M(Offset)` mutations, and `and` path intersections. -/
structure NdPathObj where
  sourceId : Nat := 0
  roundRect : Option (UInt64 × UInt64) := none
  translationX : Float32 := Float32.ofBits 0
  translationY : Float32 := Float32.ofBits 0
  translatedOffsetBits : Option UInt64 := none
  intersectedWith : Option Nat := none
  deriving Inhabited

/-- Domain extension values for `MaterialPredictiveNavDisplay` transition lambdas. -/
inductive NdTransExt where
  | unitObj
  | composer
  | composerCompanion
  | composerEmpty
  | snapshotCompanion
  | snapshotObj (id : Nat)
  | readObserver (id : Nat)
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
  | pathRef (id : Nat)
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
  rememberMissCount : Nat := 0
  snapshotEnterCount : Nat := 0
  snapshotRestoreCount : Nat := 0
  states : Array NdTransVal := #[]
  paths : List (Nat × NdPathObj) := []
  nextPathId : Nat := 0
  createdAnims : List NdCreatedAnim := []
  layerLog : NdGraphicsLayerLog := {}
  capturedLayoutRectBoundsRef : Option NdTransVal := none
  capturedGraphicsLayerArgs : Option (List NdTransVal) := none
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

private def ndTransUnpackOffset (packed : UInt64) : Float32 × Float32 :=
  (Float32.ofBits (packed >>> 32).toUInt32, Float32.ofBits packed.toUInt32)

/-- Exact negated `Offset` bit-packing produced by `-(IntOffset(pos).toOffset())` in JVM bytecode:
    flips the IEEE-754 sign bit of both `x.toFloat()` and `y.toFloat()`. -/
private def ndTransNegOffsetOfIntOffset (pos : UInt64) : UInt64 :=
  let xb := (Jvm.i32ToFloat32 (pos >>> 32).toUInt32).toBits
  let yb := (Jvm.i32ToFloat32 pos.toUInt32).toBits
  let x64 := UInt64.ofBitVec (xb.toBitVec.signExtend 64)
  let y64 := UInt64.ofBitVec (yb.toBitVec.signExtend 64)
  (((x64 <<< ((32 : UInt32) &&& 63).toUInt64) ||| (y64 &&& 4294967295)) ^^^ 9223372039002259456)

private def ndTransAllocPath (hp : NdTransHeap) (obj : NdPathObj) : Nat × NdTransHeap :=
  let pid := hp.nextPathId
  (pid, { hp with paths := (pid, obj) :: hp.paths, nextPathId := pid + 1 })

private def ndTransReadPath (hp : NdTransHeap) (pid : Nat) : Option NdPathObj :=
  (hp.paths.find? (fun p => p.1 == pid)).map Prod.snd

private def ndTransWritePath (hp : NdTransHeap) (pid : Nat) (obj : NdPathObj) : Option NdTransHeap :=
  if hp.paths.any (fun p => p.1 == pid) then
    some { hp with paths := hp.paths.map (fun p => if p.1 == pid then (pid, obj) else p) }
  else none

private def ndReadState (hp : NdTransHeap) (id : Nat) : Option NdTransVal :=
  hp.states[id]?

private def ndWriteState (hp : NdTransHeap) (id : Nat) (v : NdTransVal) : Option NdTransHeap :=
  if h : id < hp.states.size then
    some { hp with states := hp.states.set id v h }
  else none

private def ndAllocState (hp : NdTransHeap) (v : NdTransVal) : Nat × NdTransHeap :=
  (hp.states.size, { hp with states := hp.states.push v })

private def ndIsTargetAnimCls (cls : String) : Bool :=
  let c := cls.back
  (cls.utf8ByteSize == 113 && (c == '1' || c == '4' || c == '7')) ||
    (cls.utf8ByteSize == 110 && (c == '2' || c == '5'))

private def ndIsAnimHelperCls (cls : String) : Bool :=
  let c := cls.back
  (cls.utf8ByteSize == 113 && (c == '1' || c == '2' || c == '4' || c == '5' || c == '7' || c == '8')) ||
    (cls.utf8ByteSize == 110 && (c == '2' || c == '3' || c == '5' || c == '6'))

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
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind != "LambdaMetafactory" then .inr none
    else match st.stack with
    | a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: a0 :: rest =>
      match a7, a6, a5, a4, a3, a2, a1, a0 with
      | .ext (.stateRef _), .ext (.stateRef _), .ext (.stateRef _), .ext (.stateRef _),
          .ext (.mutStateRef _), .ext (.stateRef _), .ext (.windowShape _), .i32 _ =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.graphicsLayerLambda [a0, a1, a2, a3, a4, a5, a6, a7]) :: rest })
      | _, _, _, _, _, _, _, _ => .inr none
    | .ext (.mutStateRef id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.layoutRectLambda (.ext (.mutStateRef id))) :: rest })
    | rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alphaSpecLambda :: rest })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      if method != "<init>" then .inr none
      else match cls, desc, st.stack with
      | "java/lang/Object", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/ui/graphics/Outline$Generic", "(Landroidx/compose/ui/graphics/Path;)V",
          p :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "path" p
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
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
      if cls == "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing" && desc == "()F" then
        .inl (some { st with pc := st.pc + 1, stack := .f32 p :: rest })
      else .inr none
    | "getMetadata", .ext (.contentStatus (.disappearing _ e)) :: rest =>
      if cls == "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing" && desc == "()Ljava/lang/Object;" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navTransitionInProgress e) :: rest })
      else .inr none
    | "getLatestEvent", .ext (.navTransitionInProgress e) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEvent e) :: rest })
    | "getSwipeEdge", .ext (.navEvent e) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 e :: rest })
    | "getCurrentThreadSnapshot", .ext .snapshotCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.snapshotObj 1) :: rest })
    | "getReadObserver", .ext (.snapshotObj sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.readObserver sid) :: rest })
    | "makeCurrentNonObservable", _ :: .ext .snapshotCompanion :: rest =>
      let hp' := { st.heap with snapshotEnterCount := st.heap.snapshotEnterCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.snapshotObj 99) :: rest, heap := hp' })
    | "restoreNonObservable", _ :: _ :: _ :: .ext .snapshotCompanion :: rest =>
      let hp' := { st.heap with snapshotRestoreCount := st.heap.snapshotRestoreCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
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
      if desc == "()J" then
        .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
      else .inr none
    | "getZero-F1C5BW0", .ext .offsetCompanion :: rest =>
      if desc == "()J" then
        .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
      else .inr none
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
      | "changed", _ :: .ext .composer :: rest =>
        if desc == "(Ljava/lang/Object;)Z" || desc == "(Z)Z" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.composerChanged then 1 else 0) :: rest })
        else .inr none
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
        let hp' := { st.heap with rememberMissCount := st.heap.rememberMissCount + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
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
      | "getPath", .ext (.windowShape wid) :: rest =>
        if cls == "com/alexvanyo/composelife/ui/util/WindowShape" && desc == "()Landroidx/compose/ui/graphics/Path;" then
          let (pid, hp') := ndTransAllocPath st.heap { sourceId := wid }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.pathRef pid) :: rest, heap := hp' })
        else .inr none
      | "translate-k-4lQ0M", .i64 packedOffset :: .ext (.pathRef pid) :: rest =>
        if cls == "androidx/compose/ui/graphics/Path" && desc == "(J)V" then
          match ndTransReadPath st.heap pid with
          | some p =>
            let (dx, dy) := ndTransUnpackOffset packedOffset
            let (tx', ty') :=
              match p.translatedOffsetBits with
              | none => (dx, dy)
              | some _ => (p.translationX + dx, p.translationY + dy)
            let p' : NdPathObj := {
              p with
                translationX := tx'
                translationY := ty'
                translatedOffsetBits := some packedOffset
            }
            match ndTransWritePath st.heap pid p' with
            | some hp' => .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
            | none => .inr none
          | none => .inr none
        else .inr none
      | "and", .ext (.pathRef pid2) :: .ext (.pathRef pid1) :: rest =>
        if cls == "androidx/compose/ui/graphics/Path" &&
            desc == "(Landroidx/compose/ui/graphics/Path;)Landroidx/compose/ui/graphics/Path;" then
          match ndTransReadPath st.heap pid1 with
          | some p1 =>
            let (newPid, hp') := ndTransAllocPath st.heap { p1 with intersectedWith := some pid2 }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.pathRef newPid) :: rest, heap := hp' })
          | none => .inr none
        else .inr none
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
          if desc == "(F)Ljava/lang/Float;" then
            .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat v) :: rest })
          else .inr none
        | "valueOf", .i32 n :: rest =>
          if desc == "(I)Ljava/lang/Integer;" then
            .inl (some { st with pc := st.pc + 1, stack := .boxedInt n :: rest })
          else .inr none
        | "hashCode", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
        | "floatToRawIntBits", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 f.toBits :: rest })
        | "spring$default", .null :: .i32 mask :: vt :: .f32 _ :: .f32 _ :: rest =>
          let effVt := if (mask &&& 4) != 0 then .null else vt
          let vtOpt : Option Float32 := match effVt with | .ext (.dpBox f) => some f | _ => none
          .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec (.spring vtOpt)) :: rest })
        | "tween$default", .null :: .i32 mask :: _ :: .i32 del :: .i32 dur :: rest =>
          let effDur : UInt32 := if (mask &&& 1) != 0 then 300 else dur
          let effDel : UInt32 := if (mask &&& 2) != 0 then 0 else del
          .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec (.tween effDur effDel)) :: rest })
        | "constructor-impl", .f32 v :: rest =>
          if desc == "(F)F" then
            .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
          else .inr none
        | "constructor-impl", .i64 v :: rest =>
          if desc == "(J)J" then
            .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          else .inr none
        | "box-impl", .f32 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.dpBox v) :: rest })
        | "lerp", .f32 frac :: .f32 stop :: .f32 start :: rest =>
          if desc == "(FFF)F" then
            let res := start + (stop - start) * frac
            .inl (some { st with pc := st.pc + 1, stack := .f32 res :: rest })
          else .inr none
        | "lerp-Md-fbLM", .f32 frac :: .f32 stop :: .f32 start :: rest =>
          if desc == "(FFF)F" then
            let res := start + (stop - start) * frac
            .inl (some { st with pc := st.pc + 1, stack := .f32 res :: rest })
          else .inr none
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
        | "mutableStateOf$default", .null :: .i32 _ :: _ :: initVal :: rest =>
          let (sid, hp') := ndAllocState st.heap initVal
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutStateRef sid) :: rest, heap := hp' })
        | "createTransitionAnimation",
            .i32 _ :: .ext .composer :: .str lbl :: _ :: _ :: tgtVal :: initVal :: _ :: rest =>
          let (sid, hp1) := ndAllocState st.heap tgtVal
          let hp2 := { hp1 with createdAnims := hp1.createdAnims ++ [{ label := lbl, initialVal := initVal, targetVal := tgtVal }] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.stateRef sid) :: rest, heap := hp2 })
        | "currentWindowShape", .i32 _ :: .ext .composer :: rest =>
          if cls == "com/alexvanyo/composelife/ui/util/LocalWindowShape_nonAndroidKt" &&
              desc == "(Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/ui/util/WindowShape;" then
            .inl (some { st with pc := st.pc + 1, stack := .ext (.windowShape 77) :: rest })
          else .inr none
        | "onLayoutRectChanged", fn :: .i64 _ :: .i64 _ :: _ :: rest =>
          let boundsOpt := match fn with | .ext (.layoutRectLambda b) => some b | _ => none
          let hp' := { st.heap with capturedLayoutRectBoundsRef := boundsOpt }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier "onLayoutRectChanged") :: rest, heap := hp' })
        | "graphicsLayer", fn :: _ :: rest =>
          let argsOpt := match fn with | .ext (.graphicsLayerLambda cap) => some cap | _ => none
          let hp' := { st.heap with capturedGraphicsLayerArgs := argsOpt }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier "graphicsLayer") :: rest, heap := hp' })
        | "maybeCachedBoxMeasurePolicy", .i32 _ :: .ext .alignmentTopStart :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
        | "Path", rest =>
          if cls == "androidx/compose/ui/graphics/Path_nonAndroidKt" && desc == "()Landroidx/compose/ui/graphics/Path;" then
            let (pid, hp') := ndTransAllocPath st.heap {}
            .inl (some { st with pc := st.pc + 1, stack := .ext (.pathRef pid) :: rest, heap := hp' })
          else .inr none
        | "toRect-uvyYCjk", .i64 sz :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rect sz) :: rest })
        | "RoundRect-sniSvfs", .i64 cr :: .ext (.rect sz) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.roundRect sz cr) :: rest })
        | "addRoundRect$default", .null :: .i32 _ :: _ :: .ext (.roundRect sz cr) :: .ext (.pathRef pid) :: rest =>
          if cls == "androidx/compose/ui/graphics/Path" &&
              desc == "(Landroidx/compose/ui/graphics/Path;Landroidx/compose/ui/geometry/RoundRect;Landroidx/compose/ui/graphics/Path$Direction;ILjava/lang/Object;)V" then
            match ndTransReadPath st.heap pid with
            | some p =>
              match ndTransWritePath st.heap pid { p with roundRect := some (sz, cr) } with
              | some hp' => .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
              | none => .inr none
            | none => .inr none
          else .inr none
        | "copy", .ext (.pathRef pid) :: rest =>
          if cls == "androidx/compose/ui/graphics/PathKt" &&
              desc == "(Landroidx/compose/ui/graphics/Path;)Landroidx/compose/ui/graphics/Path;" then
            match ndTransReadPath st.heap pid with
            | some p =>
              let (newPid, hp') := ndTransAllocPath st.heap p
              .inl (some { st with pc := st.pc + 1, stack := .ext (.pathRef newPid) :: rest, heap := hp' })
            | none => .inr none
          else .inr none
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

/-- Compositional hooks executing lifted `NavDisplayKt` state delegates, `lambda_0_0_0`,
    `1$1$2$1$1.<init>`, and all 10 `$$inlined$animate{Dp,Float}$*` `<init>` constructors with exact
    JVM descriptors (method-first dispatch to minimize kernel string comparison overhead). -/
private def ndTransHooks : Jvm.JvmHooks NdTransExt NdTransHeap :=
  ndTransMkHooks
    (runInvokeStatic := fun st cls method desc =>
      match method, st.stack with
      | "MaterialPredictiveNavDisplay$lambda$0$0$2", s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/State;)F" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_2_prog st [(0, s)] rest 30
        else none
      | "MaterialPredictiveNavDisplay$lambda$0$0$5", s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/MutableState;)Lcom/alexvanyo/composelife/ui/util/ContentStatus$Disappearing;" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_5_prog st [(0, s)] rest 30
        else none
      | "MaterialPredictiveNavDisplay$lambda$0$0$7", s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/State;)F" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_7_prog st [(0, s)] rest 30
        else none
      | "MaterialPredictiveNavDisplay$lambda$0$0$9", s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/State;)F" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_9_prog st [(0, s)] rest 30
        else none
      | "MaterialPredictiveNavDisplay$lambda$0$0$11", s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/State;)F" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_11_prog st [(0, s)] rest 30
        else none
      | "MaterialPredictiveNavDisplay$lambda$0$0$13", s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/State;)F" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_13_prog st [(0, s)] rest 30
        else none
      | "MaterialPredictiveNavDisplay$lambda$0$0$15", s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/MutableState;)Landroidx/compose/ui/spatial/RelativeLayoutBounds;" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_15_prog st [(0, s)] rest 30
        else none
      | "MaterialPredictiveNavDisplay$lambda$0$0$16", b :: s :: rest =>
        if cls == "com/alexvanyo/composelife/navigation/NavDisplayKt" &&
            desc == "(Landroidx/compose/runtime/MutableState;Landroidx/compose/ui/spatial/RelativeLayoutBounds;)V" then
          ndRunTransSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_16_prog st [(0, s), (1, b)] rest 30
        else none
      | _, _ => none)
    (runInvokeSpecial := fun st cls method desc =>
      if method != "<init>" then none
      else match st.stack with
      | p :: recv :: rest =>
        if desc == "(Landroidx/compose/ui/graphics/Path;)V" &&
            cls == "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$1$1$2$1$1" then
          ndRunTransSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_1_1_2_1_1_init_prog st [(0, recv), (1, p)] rest 30
        else if desc == "(Landroidx/compose/animation/core/Transition;)V" && ndIsAnimHelperCls cls then
          match recv with
          | .heapRef addr =>
            let jh' := st.jvmHeap.writeField addr "$this_animateValue" p
            some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' }))
          | _ => none
        else none
      | _ => none)
    (runInvokeInterface := fun st cls method desc =>
      match method, st.stack with
      | "invoke", .boxedInt ch :: comp :: seg :: .ext .alphaSpecLambda :: rest =>
        if cls == "kotlin/jvm/functions/Function3" &&
            desc == "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;" then
          ndRunTransSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_0_prog
            st [(0, seg), (1, comp), (2, .i32 ch)] rest 140
        else none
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
    and `clipUsingWindowShape = true` (custom `Shape` intersecting `cornerRadiusPath` and in-place
    translated `windowShape.path` via `Path.translate-k-4lQ0M`), parameterized over ANY `pos : UInt64`
    for `RelativeLayoutBounds` (plus `null` fallback to `-Offset.Zero` = `0x8000000080000000`). -/
theorem navDisplay_graphicsLayer_equiv (pos : UInt64) :
    let hp : NdTransHeap := {
      states := #[
        .ext (.dpBox (14.0 : Float32)),     -- 0: cornerRadius
        .ext (.layoutBounds pos),           -- 1: relativeLayoutBounds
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
    let negOff : UInt64 := ndTransNegOffsetOfIntOffset pos
    let negZeroOff : UInt64 := 0x8000000080000000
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
      endSt.jvmHeap.readField? (.heapRef 0) "$clippingPath" = some (.ext (.pathRef 3)) ∧
      ((ndTransReadPath endSt.heap 3).map (fun p => (p.roundRect, p.intersectedWith))) =
        some (some (0x42C8000043480000, ndPackTwoFloats (14.0 : Float32) (14.0 : Float32)), some 2) ∧
      ((ndTransReadPath endSt.heap 2).map (fun p => (p.sourceId, p.translationX, p.translationY, p.translatedOffsetBits))) =
        some (77, (ndTransUnpackOffset negOff).1, (ndTransUnpackOffset negOff).2, some negOff) ∧
      endSt.heap.layerLog.clip = some true) ∧
    (∃ endSt,
      Jvm.runJvmRes ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState (baseSlots 1) hpNull) = some (.ext .unitObj, endSt) ∧
      endSt.heap.layerLog.shape = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$clippingPath" = some (.ext (.pathRef 3)) ∧
      ((ndTransReadPath endSt.heap 2).map (fun p => (p.sourceId, p.translationX, p.translationY, p.translatedOffsetBits))) =
        some (77, (ndTransUnpackOffset negZeroOff).1, (ndTransUnpackOffset negZeroOff).2, some negZeroOff) ∧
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

/-! ### 5. Two-Phase Stepping Helpers for Cold-Cache `ContentStatus.Disappearing` Predictive-Back Paths -/

private def ndTransDrop1137 : List Jvm.JvmInstr := NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog.drop 1137

private def ndTransDrop1843 : List Jvm.JvmInstr := NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog.drop 1843

private def ndTransSetLocals (locs : Nat → NdTransVal) : List (Nat × NdTransVal) → (Nat → NdTransVal)
  | [] => locs
  | (k, v) :: rest => ndTransSetLocals (Jvm.setLocal locs k v) rest

private theorem ndTransSetLocals_eq_self (locs : Nat → NdTransVal) :
    ∀ (checks : List (Nat × NdTransVal)),
      (∀ p ∈ checks, locs p.1 = p.2) → ndTransSetLocals locs checks = locs
  | [], _ => rfl
  | (k, v) :: rest, h => by
    have hk : locs k = v := h (k, v) (List.mem_cons_self ..)
    have hset : Jvm.setLocal locs k v = locs := by
      funext i; unfold Jvm.setLocal; by_cases hi : i = k <;> simp [hi, hk]
    simp only [ndTransSetLocals, hset]
    exact ndTransSetLocals_eq_self locs rest (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem ndRunWithHandlersFast_of_stepUntil_clean
    (startPc stopPc fuel rem : Nat) (instrs instrs' : List Jvm.JvmInstr) (st : NdTransState)
    (jh' : Jvm.JvmHeap NdTransExt) (hp' : NdTransHeap)
    (checks : List (Nat × NdTransVal))
    (h : (Jvm.stepFastWithHandlersUntil ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
            (fun _ _ => none) stopPc fuel NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog startPc
            instrs st).map
      (fun t => (t.1, t.2.1, t.2.2.pc, t.2.2.stack, t.2.2.jvmHeap, t.2.2.heap,
                 checks.map (fun p => t.2.2.locals p.1))) =
      some (rem, instrs', stopPc, [], jh', hp', checks.map Prod.snd)) :
    ∃ locs',
      (∀ p ∈ checks, locs' p.1 = p.2) ∧
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) fuel NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog startPc
        instrs st =
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) rem NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog stopPc
        instrs' ⟨stopPc, [], locs', jh', hp'⟩ := by
  cases hs : Jvm.stepFastWithHandlersUntil ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
      (fun _ _ => none) stopPc fuel NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog startPc
      instrs st with
  | none => simp [hs] at h
  | some t =>
    rcases t with ⟨r, ins, st'⟩
    simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, hPc, hStk, hJh, hHp, hLocs⟩
    have hForall : ∀ p ∈ checks, st'.locals p.1 = p.2 := by
      have aux : ∀ (cs : List (Nat × NdTransVal)),
          cs.map (fun p => st'.locals p.1) = cs.map Prod.snd → ∀ p ∈ cs, st'.locals p.1 = p.2 := by
        intro cs
        induction cs with
        | nil => intro _ p hp; cases hp
        | cons x xs ih =>
          intro hm p hp
          simp only [List.map_cons, List.cons.injEq] at hm
          rcases List.mem_cons.mp hp with rfl | hmem
          · exact hm.1
          · exact ih hm.2 p hmem
      exact aux checks hLocs
    refine ⟨st'.locals, hForall, ?_⟩
    have hEq := Jvm.runJvmResWithHandlersFast_of_stepUntil ndTransHooks
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers (fun _ _ => none)
      stopPc fuel NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog startPc
      instrs st r _ st' hs
    cases st'
    simp only at hPc hStk hJh hHp hEq
    subst hPc; subst hStk; subst hJh; subst hHp
    exact hEq

private def ndTransMid1137Jh (edge : UInt32) : Jvm.JvmHeap NdTransExt :=
  let tr : NdTransVal := .ext (.transition .visible (.disappearing (Float32.ofBits 0x3F000000) edge) false)
  { objects := Array.mk [
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$1" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$2" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$4" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$5" [("$this_animateValue", tr)]
    ] }

private def ndTransMid1137Hp (edge : UInt32) : NdTransHeap :=
  let pHalf : Float32 := Float32.ofBits 0x3F000000
  let f1 : Float32 := Float32.ofBits 0x3F800000
  let f09 : Float32 := Float32.ofBits 0x3F666666
  let fScale : Float32 := f1 + (f09 - f1) * pHalf
  { shouldExecute := true
    composerChanged := false
    composerInserting := true
    rememberedSlots := []
    rememberMissCount := 7
    snapshotEnterCount := 2
    snapshotRestoreCount := 2
    states := #[
      .ext (.boxedFloat f1),
      .ext (.contentStatus (.disappearing pHalf edge)),
      .ext (.boxedFloat fScale)
    ]
    createdAnims := [
      { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
      { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) }
    ] }

private def ndTransMid1137Chk (edge : UInt32) (cid : Nat) : List (Nat × NdTransVal) :=
  let pHalf : Float32 := Float32.ofBits 0x3F000000
  let tr : NdTransVal := .ext (.transition .visible (.disappearing pHalf edge) false)
  [ (0, .i32 1), (1, tr), (2, .ext (.contentFn cid)), (3, .ext .composer),
    (4, .i32 0), (5, .i32 18), (6, .ext (.contentStatus (.disappearing pHalf edge))),
    (7, .ext (.stateRef 0)), (8, .ext (.mutStateRef 1)), (9, .ext (.stateRef 2)) ]

private def ndTransMidJh (edge : UInt32) (sk : Bool) : Jvm.JvmHeap NdTransExt :=
  let tr : NdTransVal := .ext (.transition .visible (.disappearing (Float32.ofBits 0x3F000000) edge) sk)
  { objects := Array.mk [
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$1" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$2" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$4" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$5" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$2" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$3" [("$this_animateValue", tr)]
    ] }

private def ndTransMidHp (edge : UInt32) (sk : Bool) : NdTransHeap :=
  let pHalf : Float32 := Float32.ofBits 0x3F000000
  let f0 : Float32 := Jvm.i32ToFloat32 0
  let f1 : Float32 := Float32.ofBits 0x3F800000
  let f09 : Float32 := Float32.ofBits 0x3F666666
  let fScale : Float32 := f1 + (f09 - f1) * pHalf
  let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
  let fTrans : Float32 :=
    if edge == 0 then f4 * Float32.ofBits 0xBF800000 + Float32.ofBits 0
    else f4 * f1 + Float32.ofBits 0
  { shouldExecute := true
    composerChanged := false
    composerInserting := true
    rememberedSlots := []
    rememberMissCount := if sk then 7 else 10
    snapshotEnterCount := if sk then 0 else 3
    snapshotRestoreCount := if sk then 0 else 3
    states := #[
      .ext (.boxedFloat f1),
      .ext (.contentStatus (.disappearing pHalf edge)),
      .ext (.boxedFloat fScale),
      .ext (.dpBox fTrans)
    ]
    createdAnims := [
      { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
      { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
      { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTrans) }
    ] }

private def ndTransMidChk (clip edge : UInt32) (sk : Bool) (cid : Nat) : List (Nat × NdTransVal) :=
  let pHalf : Float32 := Float32.ofBits 0x3F000000
  let tr : NdTransVal := .ext (.transition .visible (.disappearing pHalf edge) sk)
  [ (0, .i32 clip), (1, tr), (2, .ext (.contentFn cid)), (3, .ext .composer),
    (4, .i32 0), (5, .i32 18), (6, .ext (.contentStatus (.disappearing pHalf edge))),
    (7, .ext (.stateRef 0)), (8, .ext (.mutStateRef 1)), (9, .ext (.stateRef 2)),
    (10, .ext (.stateRef 3)), (11, tr) ]

private theorem ndDisappearing_left_nonSeeking_phase1a (cid : Nat) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let hp0 : NdTransHeap := {
      shouldExecute := true, composerChanged := false, composerInserting := true,
      rememberedSlots := [], states := #[]
    }
    ∃ locs1,
      (∀ p ∈ ndTransMid1137Chk 0 cid, locs1 p.1 = p.2) ∧
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.transition .visible (.disappearing pHalf 0) false)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1880 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1137 ndTransDrop1137
        ⟨1137, [], locs1, ndTransMid1137Jh 0, ndTransMid1137Hp 0⟩ :=
  ndRunWithHandlersFast_of_stepUntil_clean 0 1137 2800 1880
    NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog ndTransDrop1137 _
    (ndTransMid1137Jh 0) (ndTransMid1137Hp 0) (ndTransMid1137Chk 0 cid) (by jvm_rfl)

private theorem ndDisappearing_left_nonSeeking_phase1b (cid : Nat) (locs : Nat → NdTransVal) :
    ∃ locs2,
      (∀ p ∈ ndTransMidChk 1 0 false cid, locs2 p.1 = p.2) ∧
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1880 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1137 ndTransDrop1137
        ⟨1137, [], ndTransSetLocals locs (ndTransMid1137Chk 0 cid), ndTransMid1137Jh 0, ndTransMid1137Hp 0⟩ =
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1437 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
        ⟨1843, [], locs2, ndTransMidJh 0 false, ndTransMidHp 0 false⟩ :=
  ndRunWithHandlersFast_of_stepUntil_clean 1137 1843 1880 1437
    ndTransDrop1137 ndTransDrop1843 _
    (ndTransMidJh 0 false) (ndTransMidHp 0 false) (ndTransMidChk 1 0 false cid) (by jvm_rfl)

private def ndTransEndJh (edge : UInt32) : Jvm.JvmHeap NdTransExt :=
  let tr : NdTransVal := .ext (.transition .visible (.disappearing (Float32.ofBits 0x3F000000) edge) false)
  { objects := Array.mk [
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$1" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$2" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$4" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$5" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$2" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$3" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$5" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$6" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$7" [("$this_animateValue", tr)],
      .instance "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$8" [("$this_animateValue", tr)]
    ] }

private def ndTransEndHp (edge : UInt32) (cid : Nat) : NdTransHeap :=
  let pHalf : Float32 := Float32.ofBits 0x3F000000
  let f0 : Float32 := Jvm.i32ToFloat32 0
  let f1 : Float32 := Float32.ofBits 0x3F800000
  let fHalf : Float32 := Float32.ofBits 0x3F000000
  let f09 : Float32 := Float32.ofBits 0x3F666666
  let fScale : Float32 := f1 + (f09 - f1) * pHalf
  let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
  let fTrans : Float32 :=
    if edge == 0 then f4 * Float32.ofBits 0xBF800000 + Float32.ofBits 0
    else f4 * f1 + Float32.ofBits 0
  let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
  let fPivot : Float32 := if edge == 0 then f1 else Float32.ofBits 0
  { shouldExecute := true
    composerChanged := false
    composerInserting := true
    skippedToGroupEnd := false
    rememberedSlots := []
    rememberMissCount := 19
    snapshotEnterCount := 5
    snapshotRestoreCount := 5
    states := #[
      .ext (.boxedFloat f1),
      .ext (.contentStatus (.disappearing pHalf edge)),
      .ext (.boxedFloat fScale),
      .ext (.dpBox fTrans),
      .ext (.dpBox fCorner),
      .ext (.boxedFloat fPivot),
      .null
    ]
    paths := []
    nextPathId := 0
    createdAnims := [
      { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
      { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
      { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTrans) },
      { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fCorner) },
      { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat fPivot) }
    ]
    layerLog := {}
    capturedLayoutRectBoundsRef := some (.ext (.mutStateRef 6))
    capturedGraphicsLayerArgs := some [
      .i32 1, .ext (.windowShape 77), .ext (.stateRef 4), .ext (.mutStateRef 6),
      .ext (.stateRef 3), .ext (.stateRef 0), .ext (.stateRef 2), .ext (.stateRef 5)
    ]
    contentInvocations := [cid] }

private theorem ndDisappearing_left_nonSeeking_phase2 (cid : Nat) (locs : Nat → NdTransVal) :
    (Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
      (fun _ _ => none) 1437 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
      ⟨1843, [], ndTransSetLocals locs (ndTransMidChk 1 0 false cid), ndTransMidJh 0 false, ndTransMidHp 0 false⟩).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.returned (.ext .unitObj), ndTransEndHp 0 cid, ndTransEndJh 0) := by
  jvm_rfl

private def ndTransPackCornerRadius (r : Float32) : UInt64 :=
  let rb := r.toBits
  let r64 := UInt64.ofBitVec (rb.toBitVec.signExtend 64)
  (r64 <<< ((32 : UInt32) &&& 63).toUInt64) ||| (r64 &&& 4294967295)

private theorem ndTransPackCornerRadius_eq (r : Float32) :
    ndTransPackCornerRadius r = ndPackTwoFloats r r := by
  unfold ndTransPackCornerRadius ndPackTwoFloats
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((r.toBits.toBitVec.signExtend 64) <<< 32) |||
      ((r.toBits.toBitVec.signExtend 64) &&& 4294967295#64)).getLsbD i =
    (((r.toBits.toBitVec.setWidth 64) <<< 32) |||
      ((r.toBits.toBitVec.setWidth 64) &&& 4294967295#64)).getLsbD i
  by_cases h32 : i < 32
  · simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, h32, decide_true,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_or, ↓reduceIte]
  · have hsub : i - 32 < 32 := by omega
    have hmask : (4294967295#64).getLsbD i = false := by
      rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
      simp [hi, h32]
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
      BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, hi, h32, hsub, hmask,
      decide_true, decide_false, Bool.and_false, Bool.or_false, ↓reduceIte]

private def ndTransPostLayoutHp (edge : UInt32) (cid : Nat) (pos : UInt64) : NdTransHeap :=
  let hp := ndTransEndHp edge cid
  { hp with states := hp.states.set! 6 (.ext (.layoutBounds pos)) }

private theorem ndDisappearing_left_nonSeeking_phase3 (cid : Nat) (pos : UInt64) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransLeft : Float32 := f4 * Float32.ofBits 0xBF800000 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    let negOff : UInt64 := ndTransNegOffsetOfIntOffset pos
    (((Jvm.runJvmRes ndTransHooks 40 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog
        (ndTransInitState [(0, .ext (.mutStateRef 6)), (1, .ext (.layoutBounds pos))]
          (ndTransEndHp 0 cid) (ndTransEndJh 0))).bind (fun (_, st2) =>
      Jvm.runJvmRes ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.windowShape 77)), (2, .ext (.stateRef 4)), (3, .ext (.mutStateRef 6)),
           (4, .ext (.stateRef 3)), (5, .ext (.stateRef 0)), (6, .ext (.stateRef 2)), (7, .ext (.stateRef 5)),
           (8, .ext (.graphicsLayerScope 0x42C8000043480000))]
          st2.heap st2.jvmHeap))).map (fun (_, st3) =>
      (st3.heap.layerLog.alpha, st3.heap.layerLog.scaleX, st3.heap.layerLog.scaleY,
       st3.heap.layerLog.translationX, st3.heap.layerLog.transformOrigin,
       st3.heap.layerLog.shadowElevation, st3.heap.layerLog.clip,
       (ndTransReadPath st3.heap 3).map (fun q => (q.roundRect, q.intersectedWith)),
       (ndTransReadPath st3.heap 2).map (fun q => (q.sourceId, q.translationX, q.translationY, q.translatedOffsetBits))))) =
      some (some f1, some fScale, some fScale, some fTransLeft, some (ndPackTwoFloats f1 fHalf),
            some (Jvm.i32ToFloat32 6), some true,
            some (some (0x42C8000043480000, ndPackTwoFloats fCorner fCorner), some 2),
            some (77, (ndTransUnpackOffset negOff).1, (ndTransUnpackOffset negOff).2, some negOff)) := by
  have h17f :
      (Jvm.runJvmResFast ndTransHooks 40 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog
        (ndTransInitState [(0, .ext (.mutStateRef 6)), (1, .ext (.layoutBounds pos))]
          (ndTransEndHp 0 cid) (ndTransEndJh 0))).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitObj, ndTransPostLayoutHp 0 cid pos, ndTransEndJh 0) := by
    jvm_rfl
  rcases Option.map_eq_some_iff.mp h17f with ⟨⟨v17, st2⟩, h17run, h17proj⟩
  simp only [Prod.mk.injEq] at h17proj
  rcases h17proj with ⟨rfl, h17hp, h17jh⟩
  have h17 := Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h17run
  have h18f :
      (Jvm.runJvmResFast ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.windowShape 77)), (2, .ext (.stateRef 4)), (3, .ext (.mutStateRef 6)),
           (4, .ext (.stateRef 3)), (5, .ext (.stateRef 0)), (6, .ext (.stateRef 2)), (7, .ext (.stateRef 5)),
           (8, .ext (.graphicsLayerScope 0x42C8000043480000))]
          (ndTransPostLayoutHp 0 cid pos) (ndTransEndJh 0))).map (fun (_, st3) =>
        (st3.heap.layerLog.alpha, st3.heap.layerLog.scaleX, st3.heap.layerLog.scaleY,
         st3.heap.layerLog.translationX, st3.heap.layerLog.transformOrigin,
         st3.heap.layerLog.shadowElevation, st3.heap.layerLog.clip,
         (ndTransReadPath st3.heap 3).map (fun q => (q.roundRect, q.intersectedWith)),
         (ndTransReadPath st3.heap 2).map (fun q => (q.sourceId, q.translationX, q.translationY, q.translatedOffsetBits)))) =
      some (some (Float32.ofBits 0x3F800000),
            some (Float32.ofBits 0x3F800000 + (Float32.ofBits 0x3F666666 - Float32.ofBits 0x3F800000) * Float32.ofBits 0x3F000000),
            some (Float32.ofBits 0x3F800000 + (Float32.ofBits 0x3F666666 - Float32.ofBits 0x3F800000) * Float32.ofBits 0x3F000000),
            some ((Jvm.i32ToFloat32 0 + (Jvm.i32ToFloat32 8 - Jvm.i32ToFloat32 0) * Float32.ofBits 0x3F000000) * Float32.ofBits 0xBF800000 + Float32.ofBits 0),
            some (ndPackTwoFloats (Float32.ofBits 0x3F800000) (Float32.ofBits 0x3F000000)),
            some (Jvm.i32ToFloat32 6), some true,
            some (some (0x42C8000043480000, ndTransPackCornerRadius (Jvm.i32ToFloat32 0 + (Jvm.i32ToFloat32 28 - Jvm.i32ToFloat32 0) * Float32.ofBits 0x3F000000)), some 2),
            some (77, (ndTransUnpackOffset (ndTransNegOffsetOfIntOffset pos)).1, (ndTransUnpackOffset (ndTransNegOffsetOfIntOffset pos)).2, some (ndTransNegOffsetOfIntOffset pos))) := by
    jvm_rfl
  rcases Option.map_eq_some_iff.mp h18f with ⟨⟨v18, st3⟩, h18run, h18proj⟩
  have h18 := Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h18run
  dsimp only
  rw [ndTransPackCornerRadius_eq] at h18proj
  rw [h17, Option.bind_some, h17hp, h17jh, h18, Option.map_some]
  exact congrArg some h18proj

/-- Cold-cache (`remember` miss, `isSeeking = false`) full end-to-end execution of
    `MaterialPredictiveNavDisplay$lambda$0$0` in the `ContentStatus.Disappearing(progress = 0.5f, swipeEdge = 0)`
    (EDGE_LEFT) predictive-back branch, followed by executing the real captured `onLayoutRectChanged`
    (`lambda$0$0$17$0`) and `graphicsLayer` (`lambda$0$0$18$0`) lambdas with `clipUsingWindowShape = true`
    and `RelativeLayoutBounds(pos)`:
    - Balances `Snapshot.withoutReadObservation` across all 5 `animate*` blocks (`5 = 5`),
    - Populates `lastDisappearingValue` since `0.5f >= 0.01f`,
    - Computes exact `scale = 0.95f`, `cornerRadius = 14dp`, `alpha = 1f`,
      `translationX = -4dp`, `pivotFractionX = 1f`,
    - Applies genuine non-zero `Path.translate-k-4lQ0M(-(pos.toOffset()))` onto the copied `WindowShape`
      path and intersects it with the 14dp rounded-rect clipping path! -/
theorem navDisplay_materialTransitionSpec_disappearing_left_coldCache_nonSeeking_equiv (cid : Nat) (pos : UInt64) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransLeft : Float32 := f4 * Float32.ofBits 0xBF800000 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    let negOff : UInt64 := ndTransNegOffsetOfIntOffset pos
    let hp0 : NdTransHeap := {
      shouldExecute := true
      composerChanged := false
      composerInserting := true
      rememberedSlots := []
      states := #[]
    }
    ∃ st1,
      Jvm.runJvmResWithHandlers ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.transition .visible (.disappearing pHalf 0) false)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
        some (.returned (.ext .unitObj), st1) ∧
      st1.heap.skippedToGroupEnd = false ∧
      st1.heap.snapshotEnterCount = 5 ∧
      st1.heap.snapshotRestoreCount = 5 ∧
      st1.heap.rememberMissCount = 19 ∧
      st1.heap.states[1]? = some (.ext (.contentStatus (.disappearing pHalf 0))) ∧
      st1.heap.createdAnims = [
        { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
        { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
        { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTransLeft) },
        { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fCorner) },
        { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat f1) }
      ] ∧
      st1.heap.contentInvocations = [cid] ∧
      st1.heap.capturedLayoutRectBoundsRef = some (.ext (.mutStateRef 6)) ∧
      st1.heap.capturedGraphicsLayerArgs = some [
        .i32 1, .ext (.windowShape 77), .ext (.stateRef 4), .ext (.mutStateRef 6),
        .ext (.stateRef 3), .ext (.stateRef 0), .ext (.stateRef 2), .ext (.stateRef 5)
      ] ∧
      (((Jvm.runJvmRes ndTransHooks 40 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog
          (ndTransInitState [(0, .ext (.mutStateRef 6)), (1, .ext (.layoutBounds pos))]
            st1.heap st1.jvmHeap)).bind (fun (_, st2) =>
        Jvm.runJvmRes ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
          (ndTransInitState
            [(0, .i32 1), (1, .ext (.windowShape 77)), (2, .ext (.stateRef 4)), (3, .ext (.mutStateRef 6)),
             (4, .ext (.stateRef 3)), (5, .ext (.stateRef 0)), (6, .ext (.stateRef 2)), (7, .ext (.stateRef 5)),
             (8, .ext (.graphicsLayerScope 0x42C8000043480000))]
            st2.heap st2.jvmHeap))).map (fun (_, st3) =>
        (st3.heap.layerLog.alpha, st3.heap.layerLog.scaleX, st3.heap.layerLog.scaleY,
         st3.heap.layerLog.translationX, st3.heap.layerLog.transformOrigin,
         st3.heap.layerLog.shadowElevation, st3.heap.layerLog.clip,
         (ndTransReadPath st3.heap 3).map (fun p => (p.roundRect, p.intersectedWith)),
         (ndTransReadPath st3.heap 2).map (fun p => (p.sourceId, p.translationX, p.translationY, p.translatedOffsetBits))))) =
      some (some f1, some fScale, some fScale, some fTransLeft, some (ndPackTwoFloats f1 fHalf),
            some (Jvm.i32ToFloat32 6), some true,
            some (some (0x42C8000043480000, ndPackTwoFloats fCorner fCorner), some 2),
            some (77, (ndTransUnpackOffset negOff).1, (ndTransUnpackOffset negOff).2, some negOff)) := by
  rcases ndDisappearing_left_nonSeeking_phase1a cid with ⟨locs1, hchk1, h1a⟩
  rcases ndDisappearing_left_nonSeeking_phase1b cid locs1 with ⟨locs2, hchk2, h1b⟩
  have h2 := ndDisappearing_left_nonSeeking_phase2 cid locs2
  dsimp only at h1a h1b h2 ⊢
  rw [ndTransSetLocals_eq_self locs1 (ndTransMid1137Chk 0 cid) hchk1] at h1b
  rw [ndTransSetLocals_eq_self locs2 (ndTransMidChk 1 0 false cid) hchk2, ← h1b, ← h1a] at h2
  rcases Option.map_eq_some_iff.mp h2 with ⟨⟨out, st1⟩, hfast, hproj⟩
  simp only [Prod.mk.injEq] at hproj
  rcases hproj with ⟨rfl, hhp, hjh⟩
  refine ⟨st1, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hfast, ?_⟩
  rw [hhp, hjh]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ndDisappearing_left_nonSeeking_phase3 cid pos⟩

private theorem ndDisappearing_right_nonSeeking_phase1a (cid : Nat) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let hp0 : NdTransHeap := {
      shouldExecute := true, composerChanged := false, composerInserting := true,
      rememberedSlots := [], states := #[]
    }
    ∃ locs1,
      (∀ p ∈ ndTransMid1137Chk 1 cid, locs1 p.1 = p.2) ∧
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.transition .visible (.disappearing pHalf 1) false)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1880 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1137 ndTransDrop1137
        ⟨1137, [], locs1, ndTransMid1137Jh 1, ndTransMid1137Hp 1⟩ :=
  ndRunWithHandlersFast_of_stepUntil_clean 0 1137 2800 1880
    NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog ndTransDrop1137 _
    (ndTransMid1137Jh 1) (ndTransMid1137Hp 1) (ndTransMid1137Chk 1 cid) (by jvm_rfl)

private theorem ndDisappearing_right_nonSeeking_phase1b (cid : Nat) (locs : Nat → NdTransVal) :
    ∃ locs2,
      (∀ p ∈ ndTransMidChk 1 1 false cid, locs2 p.1 = p.2) ∧
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1880 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1137 ndTransDrop1137
        ⟨1137, [], ndTransSetLocals locs (ndTransMid1137Chk 1 cid), ndTransMid1137Jh 1, ndTransMid1137Hp 1⟩ =
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1437 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
        ⟨1843, [], locs2, ndTransMidJh 1 false, ndTransMidHp 1 false⟩ :=
  ndRunWithHandlersFast_of_stepUntil_clean 1137 1843 1880 1437
    ndTransDrop1137 ndTransDrop1843 _
    (ndTransMidJh 1 false) (ndTransMidHp 1 false) (ndTransMidChk 1 1 false cid) (by jvm_rfl)

private theorem ndDisappearing_right_nonSeeking_phase2 (cid : Nat) (locs : Nat → NdTransVal) :
    (Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
      (fun _ _ => none) 1437 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
      ⟨1843, [], ndTransSetLocals locs (ndTransMidChk 1 1 false cid), ndTransMidJh 1 false, ndTransMidHp 1 false⟩).map
      (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.returned (.ext .unitObj), ndTransEndHp 1 cid, ndTransEndJh 1) := by
  jvm_rfl

private theorem ndDisappearing_right_nonSeeking_phase3 (cid : Nat) (pos : UInt64) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransRight : Float32 := f4 * f1 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    let negOff : UInt64 := ndTransNegOffsetOfIntOffset pos
    (((Jvm.runJvmRes ndTransHooks 40 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog
        (ndTransInitState [(0, .ext (.mutStateRef 6)), (1, .ext (.layoutBounds pos))]
          (ndTransEndHp 1 cid) (ndTransEndJh 1))).bind (fun (_, st2) =>
      Jvm.runJvmRes ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.windowShape 77)), (2, .ext (.stateRef 4)), (3, .ext (.mutStateRef 6)),
           (4, .ext (.stateRef 3)), (5, .ext (.stateRef 0)), (6, .ext (.stateRef 2)), (7, .ext (.stateRef 5)),
           (8, .ext (.graphicsLayerScope 0x42C8000043480000))]
          st2.heap st2.jvmHeap))).map (fun (_, st3) =>
      (st3.heap.layerLog.alpha, st3.heap.layerLog.scaleX, st3.heap.layerLog.scaleY,
       st3.heap.layerLog.translationX, st3.heap.layerLog.transformOrigin,
       st3.heap.layerLog.shadowElevation, st3.heap.layerLog.clip,
       (ndTransReadPath st3.heap 3).map (fun q => (q.roundRect, q.intersectedWith)),
       (ndTransReadPath st3.heap 2).map (fun q => (q.sourceId, q.translationX, q.translationY, q.translatedOffsetBits))))) =
      some (some f1, some fScale, some fScale, some fTransRight, some (ndPackTwoFloats (Float32.ofBits 0) fHalf),
            some (Jvm.i32ToFloat32 6), some true,
            some (some (0x42C8000043480000, ndPackTwoFloats fCorner fCorner), some 2),
            some (77, (ndTransUnpackOffset negOff).1, (ndTransUnpackOffset negOff).2, some negOff)) := by
  have h17f :
      (Jvm.runJvmResFast ndTransHooks 40 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog
        (ndTransInitState [(0, .ext (.mutStateRef 6)), (1, .ext (.layoutBounds pos))]
          (ndTransEndHp 1 cid) (ndTransEndJh 1))).map (fun p => (p.1, p.2.heap, p.2.jvmHeap)) =
      some (.ext .unitObj, ndTransPostLayoutHp 1 cid pos, ndTransEndJh 1) := by
    jvm_rfl
  rcases Option.map_eq_some_iff.mp h17f with ⟨⟨v17, st2⟩, h17run, h17proj⟩
  simp only [Prod.mk.injEq] at h17proj
  rcases h17proj with ⟨rfl, h17hp, h17jh⟩
  have h17 := Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h17run
  have h18f :
      (Jvm.runJvmResFast ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.windowShape 77)), (2, .ext (.stateRef 4)), (3, .ext (.mutStateRef 6)),
           (4, .ext (.stateRef 3)), (5, .ext (.stateRef 0)), (6, .ext (.stateRef 2)), (7, .ext (.stateRef 5)),
           (8, .ext (.graphicsLayerScope 0x42C8000043480000))]
          (ndTransPostLayoutHp 1 cid pos) (ndTransEndJh 1))).map (fun (_, st3) =>
        (st3.heap.layerLog.alpha, st3.heap.layerLog.scaleX, st3.heap.layerLog.scaleY,
         st3.heap.layerLog.translationX, st3.heap.layerLog.transformOrigin,
         st3.heap.layerLog.shadowElevation, st3.heap.layerLog.clip,
         (ndTransReadPath st3.heap 3).map (fun q => (q.roundRect, q.intersectedWith)),
         (ndTransReadPath st3.heap 2).map (fun q => (q.sourceId, q.translationX, q.translationY, q.translatedOffsetBits)))) =
      some (some (Float32.ofBits 0x3F800000),
            some (Float32.ofBits 0x3F800000 + (Float32.ofBits 0x3F666666 - Float32.ofBits 0x3F800000) * Float32.ofBits 0x3F000000),
            some (Float32.ofBits 0x3F800000 + (Float32.ofBits 0x3F666666 - Float32.ofBits 0x3F800000) * Float32.ofBits 0x3F000000),
            some ((Jvm.i32ToFloat32 0 + (Jvm.i32ToFloat32 8 - Jvm.i32ToFloat32 0) * Float32.ofBits 0x3F000000) * Float32.ofBits 0x3F800000 + Float32.ofBits 0),
            some (ndPackTwoFloats (Float32.ofBits 0) (Float32.ofBits 0x3F000000)),
            some (Jvm.i32ToFloat32 6), some true,
            some (some (0x42C8000043480000, ndTransPackCornerRadius (Jvm.i32ToFloat32 0 + (Jvm.i32ToFloat32 28 - Jvm.i32ToFloat32 0) * Float32.ofBits 0x3F000000)), some 2),
            some (77, (ndTransUnpackOffset (ndTransNegOffsetOfIntOffset pos)).1, (ndTransUnpackOffset (ndTransNegOffsetOfIntOffset pos)).2, some (ndTransNegOffsetOfIntOffset pos))) := by
    jvm_rfl
  rcases Option.map_eq_some_iff.mp h18f with ⟨⟨v18, st3⟩, h18run, h18proj⟩
  have h18 := Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl h18run
  dsimp only
  rw [ndTransPackCornerRadius_eq] at h18proj
  rw [h17, Option.bind_some, h17hp, h17jh, h18, Option.map_some]
  exact congrArg some h18proj

/-- Cold-cache (`remember` miss, `isSeeking = false`) full end-to-end execution of
    `MaterialPredictiveNavDisplay$lambda$0$0` in the `ContentStatus.Disappearing(progress = 0.5f, swipeEdge = 1)`
    (EDGE_RIGHT) predictive-back branch, followed by executing the real captured `onLayoutRectChanged`
    (`lambda$0$0$17$0`) and `graphicsLayer` (`lambda$0$0$18$0`) lambdas with `clipUsingWindowShape = true`
    and `RelativeLayoutBounds(pos)`:
    - Computes exact `translationX = +4dp`, `pivotFractionX = 0f`, `scale = 0.95f`, `cornerRadius = 14dp`,
      `alpha = 1f`, and applies genuine `Path.translate-k-4lQ0M(-(pos.toOffset()))`! -/
theorem navDisplay_materialTransitionSpec_disappearing_right_coldCache_nonSeeking_equiv (cid : Nat) (pos : UInt64) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransRight : Float32 := f4 * f1 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    let negOff : UInt64 := ndTransNegOffsetOfIntOffset pos
    let hp0 : NdTransHeap := {
      shouldExecute := true
      composerChanged := false
      composerInserting := true
      rememberedSlots := []
      states := #[]
    }
    ∃ st1,
      Jvm.runJvmResWithHandlers ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 1), (1, .ext (.transition .visible (.disappearing pHalf 1) false)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
        some (.returned (.ext .unitObj), st1) ∧
      st1.heap.skippedToGroupEnd = false ∧
      st1.heap.snapshotEnterCount = 5 ∧
      st1.heap.snapshotRestoreCount = 5 ∧
      st1.heap.rememberMissCount = 19 ∧
      st1.heap.states[1]? = some (.ext (.contentStatus (.disappearing pHalf 1))) ∧
      st1.heap.createdAnims = [
        { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
        { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
        { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTransRight) },
        { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fCorner) },
        { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat (Float32.ofBits 0)) }
      ] ∧
      st1.heap.contentInvocations = [cid] ∧
      (((Jvm.runJvmRes ndTransHooks 40 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_17_0_prog
          (ndTransInitState [(0, .ext (.mutStateRef 6)), (1, .ext (.layoutBounds pos))]
            st1.heap st1.jvmHeap)).bind (fun (_, st2) =>
        Jvm.runJvmRes ndTransHooks 260 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_18_0_prog
          (ndTransInitState
            [(0, .i32 1), (1, .ext (.windowShape 77)), (2, .ext (.stateRef 4)), (3, .ext (.mutStateRef 6)),
             (4, .ext (.stateRef 3)), (5, .ext (.stateRef 0)), (6, .ext (.stateRef 2)), (7, .ext (.stateRef 5)),
             (8, .ext (.graphicsLayerScope 0x42C8000043480000))]
            st2.heap st2.jvmHeap))).map (fun (_, st3) =>
        (st3.heap.layerLog.alpha, st3.heap.layerLog.scaleX, st3.heap.layerLog.scaleY,
         st3.heap.layerLog.translationX, st3.heap.layerLog.transformOrigin,
         st3.heap.layerLog.shadowElevation, st3.heap.layerLog.clip,
         (ndTransReadPath st3.heap 3).map (fun p => (p.roundRect, p.intersectedWith)),
         (ndTransReadPath st3.heap 2).map (fun p => (p.sourceId, p.translationX, p.translationY, p.translatedOffsetBits))))) =
      some (some f1, some fScale, some fScale, some fTransRight, some (ndPackTwoFloats (Float32.ofBits 0) fHalf),
            some (Jvm.i32ToFloat32 6), some true,
            some (some (0x42C8000043480000, ndPackTwoFloats fCorner fCorner), some 2),
            some (77, (ndTransUnpackOffset negOff).1, (ndTransUnpackOffset negOff).2, some negOff)) := by
  rcases ndDisappearing_right_nonSeeking_phase1a cid with ⟨locs1, hchk1, h1a⟩
  rcases ndDisappearing_right_nonSeeking_phase1b cid locs1 with ⟨locs2, hchk2, h1b⟩
  have h2 := ndDisappearing_right_nonSeeking_phase2 cid locs2
  dsimp only at h1a h1b h2 ⊢
  rw [ndTransSetLocals_eq_self locs1 (ndTransMid1137Chk 1 cid) hchk1] at h1b
  rw [ndTransSetLocals_eq_self locs2 (ndTransMidChk 1 1 false cid) hchk2, ← h1b, ← h1a] at h2
  rcases Option.map_eq_some_iff.mp h2 with ⟨⟨out, st1⟩, hfast, hproj⟩
  simp only [Prod.mk.injEq] at hproj
  rcases hproj with ⟨rfl, hhp, hjh⟩
  refine ⟨st1, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hfast, ?_⟩
  rw [hhp, hjh]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ndDisappearing_right_nonSeeking_phase3 cid pos⟩

private theorem ndDisappearing_left_seeking_phase1 (cid : Nat) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let hp0 : NdTransHeap := {
      shouldExecute := true, composerChanged := false, composerInserting := true,
      rememberedSlots := [], states := #[]
    }
    ∃ locs1,
      (∀ p ∈ ndTransMidChk 0 0 true cid, locs1 p.1 = p.2) ∧
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 0), (1, .ext (.transition .visible (.disappearing pHalf 0) true)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1683 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
        ⟨1843, [], locs1, ndTransMidJh 0 true, ndTransMidHp 0 true⟩ :=
  ndRunWithHandlersFast_of_stepUntil_clean 0 1843 2800 1683
    NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog ndTransDrop1843 _
    (ndTransMidJh 0 true) (ndTransMidHp 0 true) (ndTransMidChk 0 0 true cid) (by jvm_rfl)

private theorem ndDisappearing_left_seeking_phase2 (cid : Nat) (locs : Nat → NdTransVal) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransLeft : Float32 := f4 * Float32.ofBits 0xBF800000 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    (Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
      (fun _ _ => none) 1683 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
      ⟨1843, [], ndTransSetLocals locs (ndTransMidChk 0 0 true cid), ndTransMidJh 0 true, ndTransMidHp 0 true⟩).map
      (fun p =>
        (p.1, p.2.heap.snapshotEnterCount, p.2.heap.snapshotRestoreCount, p.2.heap.rememberMissCount,
         p.2.heap.states[1]?, p.2.heap.createdAnims, p.2.heap.contentInvocations)) =
      some (.returned (.ext .unitObj), 0, 0, 14,
            some (.ext (.contentStatus (.disappearing pHalf 0))),
            [ { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
              { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
              { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTransLeft) },
              { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fCorner) },
              { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat f1) } ],
            [cid]) := by
  dsimp only
  jvm_rfl

/-- Cold-cache (`remember` miss, `isSeeking = true`) execution of `MaterialPredictiveNavDisplay$lambda$0$0`
    in the `ContentStatus.Disappearing(progress = 0.5f, swipeEdge = 0)` (EDGE_LEFT) branch,
    bypassing `Snapshot.withoutReadObservation` (`0 = 0`). -/
theorem navDisplay_materialTransitionSpec_disappearing_left_coldCache_seeking_equiv (cid : Nat) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransLeft : Float32 := f4 * Float32.ofBits 0xBF800000 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    let hp0 : NdTransHeap := {
      shouldExecute := true
      composerChanged := false
      composerInserting := true
      rememberedSlots := []
      states := #[]
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 0), (1, .ext (.transition .visible (.disappearing pHalf 0) true)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.snapshotEnterCount = 0 ∧
      endSt.heap.snapshotRestoreCount = 0 ∧
      endSt.heap.rememberMissCount = 14 ∧
      endSt.heap.states[1]? = some (.ext (.contentStatus (.disappearing pHalf 0))) ∧
      endSt.heap.createdAnims = [
        { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
        { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
        { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTransLeft) },
        { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fCorner) },
        { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat f1) }
      ] ∧
      endSt.heap.contentInvocations = [cid] := by
  rcases ndDisappearing_left_seeking_phase1 cid with ⟨locs1, hchk, h1⟩
  have h2 := ndDisappearing_left_seeking_phase2 cid locs1
  dsimp only at h1 h2 ⊢
  rw [ndTransSetLocals_eq_self locs1 (ndTransMidChk 0 0 true cid) hchk, ← h1] at h2
  rcases Option.map_eq_some_iff.mp h2 with ⟨⟨out, endSt⟩, hfast, hproj⟩
  simp only [Prod.mk.injEq] at hproj
  rcases hproj with ⟨rfl, hse, hsr, hrm, hst1, hanim, hinv⟩
  exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hfast,
    hse, hsr, hrm, hst1, hanim, hinv⟩

private theorem ndDisappearing_right_seeking_phase1 (cid : Nat) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let hp0 : NdTransHeap := {
      shouldExecute := true, composerChanged := false, composerInserting := true,
      rememberedSlots := [], states := #[]
    }
    ∃ locs1,
      (∀ p ∈ ndTransMidChk 0 1 true cid, locs1 p.1 = p.2) ∧
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 0
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 0), (1, .ext (.transition .visible (.disappearing pHalf 1) true)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
      Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 1683 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
        ⟨1843, [], locs1, ndTransMidJh 1 true, ndTransMidHp 1 true⟩ :=
  ndRunWithHandlersFast_of_stepUntil_clean 0 1843 2800 1683
    NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog ndTransDrop1843 _
    (ndTransMidJh 1 true) (ndTransMidHp 1 true) (ndTransMidChk 0 1 true cid) (by jvm_rfl)

private theorem ndDisappearing_right_seeking_phase2 (cid : Nat) (locs : Nat → NdTransVal) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransRight : Float32 := f4 * f1 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    (Jvm.runJvmResWithHandlersFast ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
      (fun _ _ => none) 1683 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog 1843 ndTransDrop1843
      ⟨1843, [], ndTransSetLocals locs (ndTransMidChk 0 1 true cid), ndTransMidJh 1 true, ndTransMidHp 1 true⟩).map
      (fun p =>
        (p.1, p.2.heap.snapshotEnterCount, p.2.heap.snapshotRestoreCount, p.2.heap.rememberMissCount,
         p.2.heap.states[1]?, p.2.heap.createdAnims, p.2.heap.contentInvocations)) =
      some (.returned (.ext .unitObj), 0, 0, 14,
            some (.ext (.contentStatus (.disappearing pHalf 1))),
            [ { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
              { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
              { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTransRight) },
              { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fCorner) },
              { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat (Float32.ofBits 0)) } ],
            [cid]) := by
  dsimp only
  jvm_rfl

/-- Cold-cache (`remember` miss, `isSeeking = true`) execution of `MaterialPredictiveNavDisplay$lambda$0$0`
    in the `ContentStatus.Disappearing(progress = 0.5f, swipeEdge = 1)` (EDGE_RIGHT) branch,
    bypassing `Snapshot.withoutReadObservation` (`0 = 0`). -/
theorem navDisplay_materialTransitionSpec_disappearing_right_coldCache_seeking_equiv (cid : Nat) :
    let pHalf : Float32 := Float32.ofBits 0x3F000000
    let f0 : Float32 := Jvm.i32ToFloat32 0
    let f1 : Float32 := Float32.ofBits 0x3F800000
    let fHalf : Float32 := Float32.ofBits 0x3F000000
    let f09 : Float32 := Float32.ofBits 0x3F666666
    let fScale : Float32 := f1 + (f09 - f1) * pHalf
    let f4 : Float32 := f0 + (Jvm.i32ToFloat32 8 - f0) * pHalf
    let fTransRight : Float32 := f4 * f1 + Float32.ofBits 0
    let fCorner : Float32 := f0 + (Jvm.i32ToFloat32 28 - f0) * pHalf
    let hp0 : NdTransHeap := {
      shouldExecute := true
      composerChanged := false
      composerInserting := true
      rememberedSlots := []
      states := #[]
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers ndTransHooks NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_handlers
        (fun _ _ => none) 2800 NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0_prog
        (ndTransInitState
          [(0, .i32 0), (1, .ext (.transition .visible (.disappearing pHalf 1) true)),
           (2, .ext (.contentFn cid)), (3, .ext .composer), (4, .i32 0)] hp0) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.snapshotEnterCount = 0 ∧
      endSt.heap.snapshotRestoreCount = 0 ∧
      endSt.heap.rememberMissCount = 14 ∧
      endSt.heap.states[1]? = some (.ext (.contentStatus (.disappearing pHalf 1))) ∧
      endSt.heap.createdAnims = [
        { label := "alpha", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat f1) },
        { label := "scale", initialVal := .ext (.boxedFloat f1), targetVal := .ext (.boxedFloat fScale) },
        { label := "translationX", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fTransRight) },
        { label := "cornerRadius", initialVal := .ext (.dpBox f0), targetVal := .ext (.dpBox fCorner) },
        { label := "pivotFractionX", initialVal := .ext (.boxedFloat fHalf), targetVal := .ext (.boxedFloat (Float32.ofBits 0)) }
      ] ∧
      endSt.heap.contentInvocations = [cid] := by
  rcases ndDisappearing_right_seeking_phase1 cid with ⟨locs1, hchk, h1⟩
  have h2 := ndDisappearing_right_seeking_phase2 cid locs1
  dsimp only at h1 h2 ⊢
  rw [ndTransSetLocals_eq_self locs1 (ndTransMidChk 0 1 true cid) hchk, ← h1] at h2
  rcases Option.map_eq_some_iff.mp h2 with ⟨⟨out, endSt⟩, hfast, hproj⟩
  simp only [Prod.mk.injEq] at hproj
  rcases hproj with ⟨rfl, hse, hsr, hrm, hst1, hanim, hinv⟩
  exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hfast,
    hse, hsr, hrm, hst1, hanim, hinv⟩

end Navigation.KotlinJvmVerification
