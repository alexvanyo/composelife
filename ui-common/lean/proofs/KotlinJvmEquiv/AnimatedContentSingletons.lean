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
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 8000

/-! ### Self-Contained Semantics & Hooks for `AnimatedContentDefaults` & `ComposableSingletons$AnimatedContentKt` -/

/-- Exact Lean model of `ContentStatus` (`Appearing`, `Disappearing`, `NotVisible`, `Visible`). -/
inductive ContentStatusVal where
  | appearing (progressToVisible : Float32)
  | disappearing (progressToNotVisible : Float32)
  | notVisible
  | visible
  deriving Inhabited

/-- Exact Lean model of `FiniteAnimationSpec` returned by `lambda__1055582925$lambda$0$1`. -/
inductive AcAnimSpec where
  | spring
  | tween (durationMs delayMs : UInt32)
  deriving DecidableEq, Inhabited

/-- Standalone mathematical specification of the target alpha value for a `ContentStatus`. -/
def expectedContentAlpha (easingFn : Float32 → Float32) : ContentStatusVal → Float32
  | .appearing p => easingFn p
  | .disappearing p => easingFn (Float32.ofBits 1065353216 - p)
  | .notVisible => Float32.ofBits 0
  | .visible => Float32.ofBits 1065353216

/-- Standalone mathematical specification of the transition `FiniteAnimationSpec` for `(init, target)`. -/
def expectedTransitionSpec : ContentStatusVal → ContentStatusVal → AcAnimSpec
  | .appearing _, _ => .spring
  | .disappearing _, _ => .spring
  | _, .appearing _ => .spring
  | _, .disappearing _ => .spring
  | _, .notVisible => .tween 90 0
  | _, .visible => .tween 220 90

/-- Minimal domain extension for `AnimatedContentDefaults` and `ComposableSingletons$AnimatedContentKt`. -/
inductive AcSingExt where
  | unitObj
  | composer
  | composerCompanion
  | composerEmpty
  | applier
  | compLocalMap
  | composeUiNodeCompanion
  | uiNodeCb (name : String)
  | boxScopeInstance
  | alignmentCompanion
  | alignment (name : String)
  | measurePolicy (align : String) (propagateMin : Bool)
  | modifier (tag : String)
  | animatedContentScope
  | transition
  | transitionSegment (initSt tgtSt : ContentStatusVal)
  | contentStatus (s : ContentStatusVal)
  | boxedFloat (v : Float32)
  | floatCompanion
  | floatVectorConverter
  | easing (tag : String)
  | animSpec (spec : AcAnimSpec)
  | snapshotCompanion
  | snapshotCurrent
  | snapshotNonObservable
  | readObserver
  | graphicsLayerScope
  | fn2 (tag : String)
  | fn3 (bsm : String)
  | fn4 (bsm : String)
  | composableLambda (key : UInt32)
  deriving Inhabited

abbrev AcSingVal := Jvm.JvmVal AcSingExt

/-- Domain heap tracking Compose emission, `Snapshot.withoutReadObservation` balance, and animation params. -/
structure AcSingHeap where
  composerChanged : Bool := true
  composerShouldExecute : Bool := true
  composerInserting : Bool := true
  compositeKeyHash : UInt64 := 0
  transitionIsSeeking : Bool := false
  transitionCurrentState : ContentStatusVal := .notVisible
  transitionTargetState : ContentStatusVal := .visible
  easingFn : Float32 → Float32 := fun f => f
  snapshotEnterCount : Nat := 0
  snapshotRestoreCount : Nat := 0
  rememberedUpdates : Nat := 0
  replaceGroupDepth : Nat := 0
  reusableNodeCount : Nat := 0
  contentLambdaCalls : Nat := 0
  skipToGroupEndCount : Nat := 0
  spacerCalls : Nat := 0
  lastSpacerMod : Option String := none
  graphicsLayerAlpha : Option Float32 := none
  animInitAlpha : Option Float32 := none
  animTargetAlpha : Option Float32 := none
  animSpec : Option AcAnimSpec := none
  animLabel : Option String := none
  deriving Inhabited

abbrev AcSingState := Jvm.JvmState AcSingExt AcSingHeap

def initAcSingState (slots : List (Nat × AcSingVal))
    (hp : AcSingHeap := {}) (jh : Jvm.JvmHeap AcSingExt := {}) : AcSingState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def acSingGetField? (jh : Jvm.JvmHeap AcSingExt) (addr : Nat) (field : String) : Option AcSingVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def acSingIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  (sub == "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$1" &&
    sup == "kotlin/jvm/functions/Function0") ||
  (sub == "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$2" &&
    sup == "kotlin/jvm/functions/Function0") ||
  (sub == "androidx/compose/runtime/DerivedState" && sup == "androidx/compose/runtime/State")

def acSingBeqExt : AcSingExt → AcSingExt → Bool
  | .unitObj, .unitObj => true
  | .contentStatus .notVisible, .contentStatus .notVisible => true
  | .contentStatus .visible, .contentStatus .visible => true
  | .contentStatus (.appearing a), .contentStatus (.appearing b) => a.toBits == b.toBits
  | .contentStatus (.disappearing a), .contentStatus (.disappearing b) => a.toBits == b.toBits
  | .animSpec a, .animSpec b => a == b
  | .composableLambda a, .composableLambda b => a == b
  | _, _ => false

def acSingBeqRefExt : AcSingExt → AcSingExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

/-- Base (level 0) hooks for `AnimatedContentDefaults` & `ComposableSingletons$AnimatedContentKt`. -/
def acSingHooks0 : Jvm.JvmHooks AcSingExt AcSingHeap where
  beqExt := acSingBeqExt
  beqRefExt := acSingBeqRefExt
  isSubtypeOf := acSingIsSubtype
  checkInstanceOf cls v :=
    match cls, v with
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing", .ext (.contentStatus (.appearing _)) => true
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing", .ext (.contentStatus (.disappearing _)) => true
    | "androidx/compose/runtime/Applier", .ext .applier => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "com/alexvanyo/composelife/ui/util/ContentStatus", .ext (.contentStatus _) => some v
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing", .ext (.contentStatus (.appearing _)) => some v
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing", .ext (.contentStatus (.disappearing _)) => some v
    | "androidx/compose/animation/core/Easing", .ext (.easing _) => some v
    | "androidx/compose/animation/core/FiniteAnimationSpec", .ext (.animSpec _) => some v
    | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
    | "androidx/compose/foundation/layout/BoxScope", .ext .boxScopeInstance => some v
    | "kotlin/jvm/functions/Function4", .ext (.composableLambda _) => some v
    | "java/lang/Number", .ext (.boxedFloat _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "kotlin/jvm/internal/FloatCompanionObject", "INSTANCE" => some (.ext .floatCompanion)
    | "androidx/compose/runtime/snapshots/Snapshot", "Companion" => some (.ext .snapshotCompanion)
    | "com/alexvanyo/composelife/ui/util/ContentStatus$NotVisible", "INSTANCE" =>
      some (.ext (.contentStatus .notVisible))
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Visible", "INSTANCE" =>
      some (.ext (.contentStatus .visible))
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier "Modifier"))
    | "androidx/compose/ui/Alignment", "Companion" => some (.ext .alignmentCompanion)
    | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext .composeUiNodeCompanion)
    | "androidx/compose/foundation/layout/BoxScopeInstance", "INSTANCE" => some (.ext .boxScopeInstance)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      match desc, st.stack with
      | "()Landroidx/compose/animation/core/Easing;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.easing bsmArg) :: rest })
      | "()Lkotlin/jvm/functions/Function3;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn3 bsmArg) :: rest })
      | "()Lkotlin/jvm/functions/Function4;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fn4 bsmArg) :: rest })
      | "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function1;", c0 :: rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function1" [("bsm", .str bsmArg), ("c0", c0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V", _ :: _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/internal/ComposableLambdaKt", "composableLambdaInstance",
        "(IZLjava/lang/Object;)Landroidx/compose/runtime/internal/ComposableLambda;",
        _ :: _ :: keyV :: rest =>
      match keyV.asI32? with
      | some k => .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLambda k) :: rest })
      | none => .inr none
    | "androidx/compose/foundation/layout/SizeKt", "fillMaxSize$default",
        "(Landroidx/compose/ui/Modifier;FILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
        _ :: _ :: _ :: .ext (.modifier _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier "fillMaxSize") :: rest })
    | "androidx/compose/foundation/layout/SpacerKt", "Spacer",
        "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;I)V",
        _ :: .ext .composer :: .ext (.modifier tag) :: rest =>
      let hp' := { st.heap with spacerCalls := st.heap.spacerCalls + 1, lastSpacerMod := some tag }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "java/lang/Float", "valueOf", "(F)Ljava/lang/Float;", .f32 f :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
    | "androidx/compose/animation/core/EasingFunctionsKt", "getEaseInOut",
        "()Landroidx/compose/animation/core/Easing;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.easing "EaseInOut") :: rest })
    | "kotlin/TuplesKt", "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;", b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | "com/alexvanyo/composelife/ui/util/EasingPiecewiseKt", "Easing",
        "(Landroidx/compose/animation/core/Easing;[Lkotlin/Pair;)Landroidx/compose/animation/core/Easing;",
        _pairs :: _base :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.easing "piecewiseAlpha") :: rest })
    | "androidx/compose/animation/core/VectorConvertersKt", "getVectorConverter",
        "(Lkotlin/jvm/internal/FloatCompanionObject;)Landroidx/compose/animation/core/TwoWayConverter;",
        .ext .floatCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .floatVectorConverter :: rest })
    | "androidx/compose/animation/core/AnimationSpecKt", "spring$default",
        "(FFLjava/lang/Object;ILjava/lang/Object;)Landroidx/compose/animation/core/SpringSpec;",
        _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec .spring) :: rest })
    | "androidx/compose/animation/core/AnimationSpecKt", "tween$default",
        "(IILandroidx/compose/animation/core/Easing;ILjava/lang/Object;)Landroidx/compose/animation/core/TweenSpec;",
        _ :: _ :: _ :: delayV :: durV :: rest =>
      match durV.asI32?, delayV.asI32? with
      | some dur, some delay =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.animSpec (.tween dur delay)) :: rest })
      | _, _ => .inr none
    | "androidx/compose/animation/core/TransitionKt", "createTransitionAnimation",
        "(Landroidx/compose/animation/core/Transition;Ljava/lang/Object;Ljava/lang/Object;Landroidx/compose/animation/core/FiniteAnimationSpec;Landroidx/compose/animation/core/TwoWayConverter;Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;",
        _ch :: .ext .composer :: .str lbl :: .ext .floatVectorConverter :: .ext (.animSpec sp) ::
        .ext (.boxedFloat tgtF) :: .ext (.boxedFloat initF) :: .ext .transition :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "androidx/compose/runtime/State" [("value", .ext (.boxedFloat tgtF))])
      let hp' := { st.heap with
        animInitAlpha := some initF, animTargetAlpha := some tgtF,
        animSpec := some sp, animLabel := some lbl }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h', heap := hp' })
    | "androidx/compose/ui/graphics/GraphicsLayerModifierKt", "graphicsLayer",
        "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
        _fn :: .ext (.modifier _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier "graphicsLayer") :: rest })
    | "androidx/compose/foundation/layout/BoxKt", "maybeCachedBoxMeasurePolicy",
        "(Landroidx/compose/ui/Alignment;Z)Landroidx/compose/ui/layout/MeasurePolicy;",
        propV :: .ext (.alignment al) :: rest =>
      match propV.asI32? with
      | some p =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy al (p != 0)) :: rest })
      | none => .inr none
    | "androidx/compose/runtime/ComposablesKt", "getCurrentCompositeKeyHashCode",
        "(Landroidx/compose/runtime/Composer;I)J", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.compositeKeyHash :: rest })
    | "java/lang/Long", "hashCode", "(J)I", .i64 x :: rest =>
      let h : UInt32 := x.toUInt32 ^^^ (x >>> 32).toUInt32
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | "androidx/compose/ui/ComposedModifierKt", "materializeModifier",
        "(Landroidx/compose/runtime/Composer;Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        modV :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := modV :: rest })
    | "androidx/compose/runtime/Updater", "constructor-impl",
        "(Landroidx/compose/runtime/Composer;)Landroidx/compose/runtime/Composer;",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
    | "androidx/compose/runtime/Updater", "set-impl",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V",
        _cb :: _val :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Updater", "reconcile-impl",
        "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V",
        _cb :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "androidx/compose/animation/core/Transition", "isSeeking", "()Z",
        .ext .transition :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.transitionIsSeeking :: rest })
    | "androidx/compose/animation/core/Transition", "getCurrentState", "()Ljava/lang/Object;",
        .ext .transition :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus st.heap.transitionCurrentState) :: rest })
    | "androidx/compose/animation/core/Transition", "getTargetState", "()Ljava/lang/Object;",
        .ext .transition :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus st.heap.transitionTargetState) :: rest })
    | "androidx/compose/animation/core/Transition", "getSegment",
        "()Landroidx/compose/animation/core/Transition$Segment;",
        .ext .transition :: rest =>
      let seg := AcSingExt.transitionSegment st.heap.transitionCurrentState st.heap.transitionTargetState
      .inl (some { st with pc := st.pc + 1, stack := .ext seg :: rest })
    | "androidx/compose/runtime/snapshots/Snapshot$Companion", "getCurrentThreadSnapshot",
        "()Landroidx/compose/runtime/snapshots/Snapshot;", .ext .snapshotCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .snapshotCurrent :: rest })
    | "androidx/compose/runtime/snapshots/Snapshot", "getReadObserver",
        "()Lkotlin/jvm/functions/Function1;", .ext .snapshotCurrent :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .readObserver :: rest })
    | "androidx/compose/runtime/snapshots/Snapshot$Companion", "makeCurrentNonObservable",
        "(Landroidx/compose/runtime/snapshots/Snapshot;)Landroidx/compose/runtime/snapshots/Snapshot;",
        .ext .snapshotCurrent :: .ext .snapshotCompanion :: rest =>
      let hp' := { st.heap with snapshotEnterCount := st.heap.snapshotEnterCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .snapshotNonObservable :: rest, heap := hp' })
    | "androidx/compose/runtime/snapshots/Snapshot$Companion", "restoreNonObservable",
        "(Landroidx/compose/runtime/snapshots/Snapshot;Landroidx/compose/runtime/snapshots/Snapshot;Lkotlin/jvm/functions/Function1;)V",
        .ext .readObserver :: .ext .snapshotNonObservable :: .ext .snapshotCurrent ::
        .ext .snapshotCompanion :: rest =>
      let hp' := { st.heap with snapshotRestoreCount := st.heap.snapshotRestoreCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Appearing", "getProgressToVisible", "()F",
        .ext (.contentStatus (.appearing p)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 p :: rest })
    | "com/alexvanyo/composelife/ui/util/ContentStatus$Disappearing", "getProgressToNotVisible", "()F",
        .ext (.contentStatus (.disappearing p)) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 p :: rest })
    | "androidx/compose/ui/Alignment$Companion", "getTopStart", "()Landroidx/compose/ui/Alignment;",
        .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment "TopStart") :: rest })
    | "androidx/compose/ui/node/ComposeUiNode$Companion", m, _,
        .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCb m) :: rest })
    | "java/lang/Number", "floatValue", "()F", .ext (.boxedFloat f) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z",
        _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
    | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z",
        _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
    | "androidx/compose/runtime/Composer", "shouldExecute", "(ZI)Z",
        _ :: _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerShouldExecute :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        _ :: .ext .composer :: rest =>
      let hp' := { st.heap with rememberedUpdates := st.heap.rememberedUpdates + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "startReplaceGroup", "(I)V",
        _ :: .ext .composer :: rest =>
      let hp' := { st.heap with replaceGroupDepth := st.heap.replaceGroupDepth + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "endReplaceGroup", "()V",
        .ext .composer :: rest =>
      let hp' := { st.heap with replaceGroupDepth := st.heap.replaceGroupDepth - 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "getCurrentCompositionLocalMap",
        "()Landroidx/compose/runtime/CompositionLocalMap;", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
    | "androidx/compose/runtime/Composer", "getApplier", "()Landroidx/compose/runtime/Applier;",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
    | "androidx/compose/runtime/Composer", "startReusableNode", "()V",
        .ext .composer :: rest =>
      let hp' := { st.heap with reusableNodeCount := st.heap.reusableNodeCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "getInserting", "()Z",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerInserting :: rest })
    | "androidx/compose/runtime/Composer", "createNode", "(Lkotlin/jvm/functions/Function0;)V",
        _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "useNode", "()V",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "endNode", "()V",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "skipToGroupEnd", "()V",
        .ext .composer :: rest =>
      let hp' := { st.heap with skipToGroupEndCount := st.heap.skipToGroupEndCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/animation/core/Easing", "transform", "(F)F",
        .f32 f :: .ext (.easing _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 (st.heap.easingFn f) :: rest })
    | "androidx/compose/animation/core/Transition$Segment", "getInitialState", "()Ljava/lang/Object;",
        .ext (.transitionSegment initSt _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus initSt) :: rest })
    | "androidx/compose/animation/core/Transition$Segment", "getTargetState", "()Ljava/lang/Object;",
        .ext (.transitionSegment _ tgtSt) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.contentStatus tgtSt) :: rest })
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;",
        .heapRef addr :: rest =>
      match acSingGetField? st.jvmHeap addr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "kotlin/jvm/functions/Function2", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        _ch :: .ext .composer :: .ext (.fn2 _) :: rest =>
      let hp' := { st.heap with contentLambdaCalls := st.heap.contentLambdaCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "androidx/compose/ui/graphics/GraphicsLayerScope", "setAlpha", "(F)V",
        .f32 f :: .ext .graphicsLayerScope :: rest =>
      let hp' := { st.heap with graphicsLayerAlpha := some f }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _, _ => .inr none

/-- Level 1 hooks: dispatch leaf lifted constructors, getters, and bridge `invoke` to their `*_prog`s. -/
def acSingHooks1 : Jvm.JvmHooks AcSingExt AcSingHeap :=
  { acSingHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentDefaults", "<init>", "()V", recv :: rest =>
        match Jvm.runJvmResFast acSingHooks0 10 AnimatedContentDefaults_init_prog 0
            AnimatedContentDefaults_init_prog (initAcSingState [(0, recv)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt", "<init>", "()V",
          recv :: rest =>
        match Jvm.runJvmResFast acSingHooks0 10 ComposableSingletons_AnimatedContentKt_init_prog 0
            ComposableSingletons_AnimatedContentKt_init_prog
            (initAcSingState [(0, recv)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$1",
          "<init>", "(Landroidx/compose/animation/core/Transition;)V", tr :: recv :: rest =>
        match Jvm.runJvmResFast acSingHooks0 15
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_1_init_prog 0
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_1_init_prog
            (initAcSingState [(0, recv), (1, tr)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$2",
          "<init>", "(Landroidx/compose/animation/core/Transition;)V", tr :: recv :: rest =>
        match Jvm.runJvmResFast acSingHooks0 15
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_init_prog 0
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_init_prog
            (initAcSingState [(0, recv), (1, tr)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => acSingHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$2",
          "invoke", "()Landroidx/compose/animation/core/Transition$Segment;", recv :: rest =>
        match Jvm.runJvmResFast acSingHooks0 15
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_invoke_prog 0
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_invoke_prog
            (initAcSingState [(0, recv)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => acSingHooks0.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt",
          "_get_lambda__1055582925_$lambda$0$3", "(Landroidx/compose/runtime/State;)F", stateV :: rest =>
        match Jvm.runJvmResFast acSingHooks0 25 ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_3_prog 0
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_3_prog
            (initAcSingState [(0, stateV)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => acSingHooks0.stepInvokeStatic st cls method desc }

/-- Level 2 hooks: add `SnapshotStateKt.derivedStateOf` (running lifted `$inlined$animateFloat$1/$2`)
    and `Function3.invoke` (running lifted `_get_lambda__1055582925_$lambda$0$1`). -/
def acSingHooks2 : Jvm.JvmHooks AcSingExt AcSingHeap :=
  { acSingHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "androidx/compose/runtime/SnapshotStateKt", "derivedStateOf",
          "(Lkotlin/jvm/functions/Function0;)Landroidx/compose/runtime/State;",
          .heapRef fnAddr :: rest =>
        match st.jvmHeap.get? fnAddr with
        | some (.instance
            "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$1" _) =>
          match Jvm.runJvmResFast acSingHooks1 15
              ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_1_invoke_prog 0
              ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_1_invoke_prog
              (initAcSingState [(0, .heapRef fnAddr)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            let (dsAddr, h') := endSt.jvmHeap.alloc (.instance "androidx/compose/runtime/DerivedState" [("value", res)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef dsAddr :: rest, jvmHeap := h', heap := endSt.heap })
          | none => .inr none
        | some (.instance
            "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$2" _) =>
          match Jvm.runJvmResFast acSingHooks1 20
              ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_invoke_1_prog 0
              ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_invoke_1_prog
              (initAcSingState [(0, .heapRef fnAddr)] st.heap st.jvmHeap) with
          | some (res, endSt) =>
            let (dsAddr, h') := endSt.jvmHeap.alloc (.instance "androidx/compose/runtime/DerivedState" [("value", res)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef dsAddr :: rest, jvmHeap := h', heap := endSt.heap })
          | none => .inr none
        | _ => .inr none
      | _, _, _, _ => acSingHooks1.stepInvokeStatic st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/functions/Function3", "invoke",
          "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          .boxedInt ch :: .ext .composer :: segV ::
          .ext (.fn3 "REF_invokeStatic com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt._get_lambda__1055582925_$lambda$0$1:(Landroidx/compose/animation/core/Transition$Segment;Landroidx/compose/runtime/Composer;I)Landroidx/compose/animation/core/FiniteAnimationSpec;") :: rest =>
        match Jvm.runJvmResFast acSingHooks1 120 ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_1_prog 0
            ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_1_prog
            (initAcSingState [(0, segV), (1, .ext .composer), (2, .i32 ch)] st.heap st.jvmHeap) with
        | some (res, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => acSingHooks1.stepInvokeInterface st cls method desc }

/-! ### `AnimatedContentDefaults` & `ComposableSingletons` Boilerplate & Small Lambdas (15 methods) -/

theorem animatedContentDefaults_and_singletons_init_equiv (hp : AcSingHeap) :
    let jhDef : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/AnimatedContentDefaults" []] }
    let jhSing : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt" []] }
    let jhLazyInit : Jvm.JvmHeap AcSingExt :=
      { statics := [
          ("com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt",
            "lambda$-1055582925", .null),
          ("com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt",
            "lambda$-1239687544", .null)
        ] }
    let jhAfterClinit : Jvm.JvmHeap AcSingExt :=
      { statics := [
          ("com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt",
            "lambda$-1055582925", .ext (.composableLambda 3239384371)),
          ("com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt",
            "lambda$-1239687544", .ext (.composableLambda 3055279752))
        ] }
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 10 AnimatedContentDefaults_init_prog
        (initAcSingState [(0, .heapRef 0)] hp jhDef) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 15 AnimatedContentDefaults_clinit_prog
        (initAcSingState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/AnimatedContentDefaults" "INSTANCE" =
        some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 10 ComposableSingletons_AnimatedContentKt_init_prog
        (initAcSingState [(0, .heapRef 0)] hp jhSing) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 15 ComposableSingletons_AnimatedContentKt_clinit_prog
        (initAcSingState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt" "INSTANCE" =
        some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 15
        ComposableSingletons_AnimatedContentKt_getLambda__1055582925_ComposeLife_ui_common_prog
        (initAcSingState [] hp jhLazyInit) = some (.ext (.composableLambda 3239384371), endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt"
        "lambda$-1055582925" = some (.ext (.composableLambda 3239384371))) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 15
        ComposableSingletons_AnimatedContentKt_getLambda__1239687544_ComposeLife_ui_common_prog
        (initAcSingState [] hp jhLazyInit) = some (.ext (.composableLambda 3055279752), endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt"
        "lambda$-1239687544" = some (.ext (.composableLambda 3055279752))) ∧
    Jvm.runJvm acSingHooks2 10
      ComposableSingletons_AnimatedContentKt_getLambda__1055582925_ComposeLife_ui_common_prog
      (initAcSingState [] hp jhAfterClinit) = some (.ext (.composableLambda 3239384371)) ∧
    Jvm.runJvm acSingHooks2 10
      ComposableSingletons_AnimatedContentKt_getLambda__1239687544_ComposeLife_ui_common_prog
      (initAcSingState [] hp jhAfterClinit) = some (.ext (.composableLambda 3055279752)) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, rfl, rfl⟩

theorem animatedContent_inlined_animateFloat_and_helpers_equiv (alpha : Float32)
    (shouldExec : Bool) (hp : AcSingHeap) :
    let jh1Init : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$1" []] }
    let jh1 : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$1"
          [("$this_animateValue", .ext .transition)]] }
    let jh2Init : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$2" []] }
    let jh2 : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$2"
          [("$this_animateValue", .ext .transition)]] }
    let jhAlpha : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance "androidx/compose/runtime/State" [("value", .ext (.boxedFloat alpha))]] }
    let hpExec := { hp with composerShouldExecute := shouldExec }
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 15
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_1_init_prog
        (initAcSingState [(0, .heapRef 0), (1, .ext .transition)] hp jh1Init) = some (.unit, endSt) ∧
      acSingGetField? endSt.jvmHeap 0 "$this_animateValue" = some (.ext .transition)) ∧
    Jvm.runJvm acSingHooks2 10
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_1_invoke_prog
      (initAcSingState [(0, .heapRef 0)] hp jh1) = some (.ext (.contentStatus hp.transitionTargetState)) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 15
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_init_prog
        (initAcSingState [(0, .heapRef 0), (1, .ext .transition)] hp jh2Init) = some (.unit, endSt) ∧
      acSingGetField? endSt.jvmHeap 0 "$this_animateValue" = some (.ext .transition)) ∧
    Jvm.runJvm acSingHooks2 10
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_invoke_prog
      (initAcSingState [(0, .heapRef 0)] hp jh2) =
      some (.ext (.transitionSegment hp.transitionCurrentState hp.transitionTargetState)) ∧
    Jvm.runJvm acSingHooks2 15
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0__inlined_animateFloat_2_invoke_1_prog
      (initAcSingState [(0, .heapRef 0)] hp jh2) =
      some (.ext (.transitionSegment hp.transitionCurrentState hp.transitionTargetState)) ∧
    Jvm.runJvm acSingHooks2 10 ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_0_0_prog
      (initAcSingState [(0, .f32 alpha)] hp {}) = some (.f32 (Float32.ofBits 0)) ∧
    Jvm.runJvm acSingHooks2 20 ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_3_prog
      (initAcSingState [(0, .heapRef 0)] hp jhAlpha) = some (.f32 alpha) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 25 ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_4_0_prog
        (initAcSingState [(0, .heapRef 0), (1, .ext .graphicsLayerScope)] hp jhAlpha) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.graphicsLayerAlpha = some alpha) ∧
    (∃ endSt,
      Jvm.runJvmRes acSingHooks2 60 ComposableSingletons_AnimatedContentKt__get_lambda__1239687544__lambda_0_prog
        (initAcSingState [(0, .ext .animatedContentScope), (1, .ext .unitObj),
          (2, .ext .composer), (3, .i32 0)] hpExec {}) = some (.ext .unitObj, endSt) ∧
      endSt.heap.spacerCalls = hp.spacerCalls + (if shouldExec then 1 else 0) ∧
      endSt.heap.skipToGroupEndCount = hp.skipToGroupEndCount + (if shouldExec then 0 else 1)) := by
  cases shouldExec <;>
    exact ⟨⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩, rfl, rfl, rfl, rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-! ### `ComposableSingletons$AnimatedContentKt._get_lambda__1055582925_$lambda$0$1` (97 instrs: `transitionSpec`) -/

/-- Exact bytecode equivalence of the 97-instruction `transitionSpec` composable lambda for all
    16 `(initialState, targetState)` combinations of `ContentStatus`. -/
theorem animatedContent_transitionSpec_equiv (initSt tgtSt : ContentStatusVal) (ch : UInt32)
    (hp : AcSingHeap) (objs : Array (Jvm.HeapObj AcSingExt)) :
    let jh : Jvm.JvmHeap AcSingExt := { objects := objs }
    ∃ endSt,
      Jvm.runJvmRes acSingHooks1 120 ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_1_prog
        (initAcSingState [(0, .ext (.transitionSegment initSt tgtSt)),
          (1, .ext .composer), (2, .i32 ch)] hp jh) =
        some (.ext (.animSpec (expectedTransitionSpec initSt tgtSt)), endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = { hp with replaceGroupDepth := hp.replaceGroupDepth + 1 - 1 } := by
  cases initSt <;> cases tgtSt <;>
    jvm_prove

/-! ### `ComposableSingletons$AnimatedContentKt._get_lambda__1055582925_$lambda$0` (842 instrs + `try/finally` exception table!) -/

/-- Throw hook modeling an exception raised by `Transition.getCurrentState()` at PC 242 inside
    the `Snapshot.withoutReadObservation` `try` block `[238, 244)`. -/
def throwAtGetCurrentState (exVal : AcSingVal) : Jvm.JvmThrowHook AcSingExt AcSingHeap :=
  fun st instr =>
    match instr with
    | .invokevirtual "androidx/compose/animation/core/Transition" "getCurrentState" "()Ljava/lang/Object;" =>
      if st.pc == 242 then some (exVal, st.jvmHeap, st.heap) else none
    | _ => none

/-- Skip path of the 842-instruction composable lambda (`shouldExecute = false`):
    calls `composer.skipToGroupEnd()` and returns `Unit.INSTANCE`. -/
theorem animatedContent_lambda0_skip_equiv (hp : AcSingHeap) :
    let hpSkip := { hp with composerShouldExecute := false, composerChanged := false }
    ∃ endSt,
      Jvm.runJvmResWithHandlers acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) 100
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog
        (initAcSingState [(0, .ext .transition), (1, .ext (.fn2 "content")),
          (2, .ext .composer), (3, .i32 0)] hpSkip {}) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.skipToGroupEndCount = hp.skipToGroupEndCount + 1 ∧
      endSt.heap.contentLambdaCalls = hp.contentLambdaCalls := by
  refine ⟨_, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl rfl, rfl, rfl⟩

/-- Exception-safety (`try/finally`) proof for the 842-instruction composable lambda:
    when `Transition.getCurrentState()` throws `RuntimeException` at PC 242 inside the
    `Snapshot.withoutReadObservation` `try` region `[238, 244)`, the real JVM exception handler
    jumps to PC 251, executes `Snapshot.Companion.restoreNonObservable(...)` (restoring the
    snapshot balance so `snapshotRestoreCount = snapshotEnterCount`), and rethrows the exact
    same exception object at PC 258. -/
theorem animatedContent_lambda0_tryFinally_exception_equiv (errMsg : String) (hp : AcSingHeap) :
    let hpRun := { hp with composerShouldExecute := true, composerChanged := true, transitionIsSeeking := false }
    let jhEx : Jvm.JvmHeap AcSingExt :=
      { objects := #[.instance "java/lang/RuntimeException" [("message", .str errMsg)]] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (throwAtGetCurrentState (.heapRef 0)) 300
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog
        (initAcSingState [(0, .ext .transition), (1, .ext (.fn2 "content")),
          (2, .ext .composer), (3, .i32 0)] hpRun jhEx) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.heap.snapshotEnterCount = hp.snapshotEnterCount + 1 ∧
      endSt.heap.snapshotRestoreCount = hp.snapshotRestoreCount + 1 ∧
      endSt.heap.contentLambdaCalls = hp.contentLambdaCalls := by
  refine ⟨_, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl rfl, rfl, rfl, rfl⟩

private def acLambda0_d0 (isSeeking : Bool) : Nat :=
  if isSeeking then 170 else 249

private def acLambda0_d1 : ContentStatusVal → Nat
  | .appearing _ => 94
  | .disappearing _ => 99
  | .notVisible => 97
  | .visible => 101

private def acLambda0_d2 : ContentStatusVal → Nat
  | .appearing _ => 103
  | .disappearing _ => 108
  | .notVisible => 106
  | .visible => 110

private def acLambda0_fn3Bsm : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt._get_lambda__1055582925_$lambda$0$1:(Landroidx/compose/animation/core/Transition$Segment;Landroidx/compose/runtime/Composer;I)Landroidx/compose/animation/core/FiniteAnimationSpec;"

private def acLambda0_jh285 : Jvm.JvmHeap AcSingExt :=
  { objects := #[.objArray "kotlin/Pair"
      #[.pair (.ext (.boxedFloat (Float32.ofBits 1056964608))) (.ext (.easing "EaseInOut"))]] }

private def acLambda0_jh425 (tgtSt : ContentStatusVal) : Jvm.JvmHeap AcSingExt :=
  { objects := #[
      .objArray "kotlin/Pair"
        #[.pair (.ext (.boxedFloat (Float32.ofBits 1056964608))) (.ext (.easing "EaseInOut"))],
      .instance
        "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$1"
        [("$this_animateValue", .ext .transition)],
      .instance "androidx/compose/runtime/DerivedState" [("value", .ext (.contentStatus tgtSt))]
    ] }

private def acLambda0_jh574 (initSt tgtSt : ContentStatusVal) : Jvm.JvmHeap AcSingExt :=
  { objects := #[
      .objArray "kotlin/Pair"
        #[.pair (.ext (.boxedFloat (Float32.ofBits 1056964608))) (.ext (.easing "EaseInOut"))],
      .instance
        "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$1"
        [("$this_animateValue", .ext .transition)],
      .instance "androidx/compose/runtime/DerivedState" [("value", .ext (.contentStatus tgtSt))],
      .instance
        "com/alexvanyo/composelife/ui/util/ComposableSingletons$AnimatedContentKt$_get_lambda__1055582925_$lambda$0$$inlined$animateFloat$2"
        [("$this_animateValue", .ext .transition)],
      .instance "androidx/compose/runtime/DerivedState"
        [("value", .ext (.transitionSegment initSt tgtSt))]
    ] }

private theorem acLambda0_step_0_to_285 (isSeeking : Bool) (initSt tgtSt : ContentStatusVal)
    (hp : AcSingHeap) (f : Nat) :
    let hpRun : AcSingHeap := { hp with composerShouldExecute := true, composerChanged := true, transitionIsSeeking := isSeeking, transitionCurrentState := initSt, transitionTargetState := tgtSt }
    let st0 := initAcSingState [(0, .ext .transition), (1, .ext (.fn2 "content")),
      (2, .ext .composer), (3, .i32 0)] hpRun {}
    let hp285 : AcSingHeap :=
      if isSeeking then
        { hpRun with rememberedUpdates := hp.rememberedUpdates + 1, replaceGroupDepth := hp.replaceGroupDepth + 1 - 1 }
      else
        { hpRun with rememberedUpdates := hp.rememberedUpdates + 2, replaceGroupDepth := hp.replaceGroupDepth + 1 - 1, snapshotEnterCount := hp.snapshotEnterCount + 1, snapshotRestoreCount := hp.snapshotRestoreCount + 1 }
    ∃ locs285,
      Jvm.runJvmResWithHandlersFast acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) (f + acLambda0_d0 isSeeking)
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 0
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog st0 =
      Jvm.runJvmResWithHandlersFast acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) f
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 285
        (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 285)
        ⟨285, [.ext (.contentStatus initSt)], locs285, acLambda0_jh285, hp285⟩ ∧
      locs285 0 = .ext .transition ∧ locs285 1 = .ext (.fn2 "content") ∧
      locs285 2 = .ext .composer ∧ locs285 4 = .i32 36 ∧
      locs285 5 = .ext (.easing "piecewiseAlpha") ∧
      locs285 10 = .ext .composer ∧ locs285 13 = .ext .transition ∧
      locs285 14 = .ext .floatVectorConverter ∧
      locs285 15 = .ext (.fn3 acLambda0_fn3Bsm) ∧
      locs285 16 = .str "alpha" ∧ locs285 17 = .ext .composer ∧ locs285 18 = .i32 3076 := by
  cases isSeeking
  · refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [Jvm.setLocal, initAcSingState, Jvm.initJvmState, acLambda0_fn3Bsm]; try decide)
  · refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (simp [Jvm.setLocal, initAcSingState, Jvm.initJvmState, acLambda0_fn3Bsm]; try decide)

private theorem acLambda0_step_285_to_425 (initSt tgtSt : ContentStatusVal) (hp : AcSingHeap)
    (locs : Nat → AcSingVal) (f : Nat)
    (h5 : locs 5 = .ext (.easing "piecewiseAlpha"))
    (h13 : locs 13 = .ext .transition)
    (h17 : locs 17 = .ext .composer)
    (h18 : locs 18 = .i32 3076)
    (hCh : hp.composerChanged = true)
    (hTgt : hp.transitionTargetState = tgtSt) :
    let hpIn : AcSingHeap := { hp with composerChanged := true, transitionTargetState := tgtSt }
    let hp425 : AcSingHeap := { hpIn with replaceGroupDepth := hp.replaceGroupDepth + 1 - 1, rememberedUpdates := hp.rememberedUpdates + 1 }
    ∃ locs425,
      Jvm.runJvmResWithHandlersFast acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) (f + acLambda0_d1 initSt)
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 285
        (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 285)
        ⟨285, [.ext (.contentStatus initSt)], locs, acLambda0_jh285, hp⟩ =
      Jvm.runJvmResWithHandlersFast acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) f
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 425
        (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 425)
        ⟨425, [.ext (.contentStatus tgtSt)], locs425, acLambda0_jh425 tgtSt, hp425⟩ ∧
      locs425 0 = locs 0 ∧ locs425 1 = locs 1 ∧ locs425 2 = locs 2 ∧ locs425 4 = locs 4 ∧
      locs425 5 = .ext (.easing "piecewiseAlpha") ∧ locs425 10 = locs 10 ∧
      locs425 13 = .ext .transition ∧ locs425 14 = locs 14 ∧ locs425 15 = locs 15 ∧
      locs425 16 = locs 16 ∧ locs425 17 = .ext .composer ∧ locs425 18 = .i32 3076 ∧
      locs425 35 = .ext (.boxedFloat (expectedContentAlpha hp.easingFn initSt)) := by
  have hLocEq : locs = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      5 (.ext (.easing "piecewiseAlpha"))) 13 (.ext .transition))
      17 (.ext .composer)) 18 (.i32 3076) := by
    funext i; unfold Jvm.setLocal
    by_cases h18i : i = 18
    · subst h18i; simp [h18]
    · by_cases h17i : i = 17
      · subst h17i; simp [h17]
      · by_cases h13i : i = 13
        · subst h13i; simp [h13]
        · by_cases h5i : i = 5
          · subst h5i; simp [h5]
          · simp [h18i, h17i, h13i, h5i]
  have hHpEq : hp = { hp with composerChanged := true, transitionTargetState := tgtSt } := by
    cases hp; simp at hCh hTgt; subst hCh; subst hTgt; rfl
  cases initSt with
  | appearing p =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]
  | disappearing p =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]
  | notVisible =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]
  | visible =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]

private theorem acLambda0_step_425_to_574 (initSt tgtSt : ContentStatusVal) (hp : AcSingHeap)
    (locs : Nat → AcSingVal) (f : Nat)
    (h5 : locs 5 = .ext (.easing "piecewiseAlpha"))
    (h13 : locs 13 = .ext .transition)
    (h15 : locs 15 = .ext (.fn3 acLambda0_fn3Bsm))
    (h17 : locs 17 = .ext .composer)
    (h18 : locs 18 = .i32 3076)
    (hCh : hp.composerChanged = true)
    (hInit : hp.transitionCurrentState = initSt)
    (hTgt : hp.transitionTargetState = tgtSt) :
    let hpIn : AcSingHeap := { hp with composerChanged := true, transitionCurrentState := initSt, transitionTargetState := tgtSt }
    let hp574 : AcSingHeap := { hpIn with replaceGroupDepth := hp.replaceGroupDepth + 1 - 1, rememberedUpdates := hp.rememberedUpdates + 1 }
    ∃ locs574,
      Jvm.runJvmResWithHandlersFast acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) (f + acLambda0_d2 tgtSt)
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 425
        (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 425)
        ⟨425, [.ext (.contentStatus tgtSt)], locs, acLambda0_jh425 tgtSt, hp⟩ =
      Jvm.runJvmResWithHandlersFast acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) f
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 574
        (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 574)
        ⟨574,
          [.boxedInt 0, .ext .composer,
           .ext (.transitionSegment initSt tgtSt),
           .ext (.fn3 acLambda0_fn3Bsm)],
          locs574, acLambda0_jh574 initSt tgtSt, hp574⟩ ∧
      locs574 1 = locs 1 ∧ locs574 2 = locs 2 ∧ locs574 4 = locs 4 ∧
      locs574 10 = locs 10 ∧ locs574 13 = .ext .transition ∧ locs574 14 = locs 14 ∧
      locs574 16 = locs 16 ∧ locs574 17 = .ext .composer ∧ locs574 18 = .i32 3076 ∧
      locs574 34 = .ext (.boxedFloat (expectedContentAlpha hp.easingFn tgtSt)) ∧
      locs574 35 = locs 35 := by
  have hLocEq : locs = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      5 (.ext (.easing "piecewiseAlpha"))) 13 (.ext .transition))
      15 (.ext (.fn3 acLambda0_fn3Bsm)))
      17 (.ext .composer)) 18 (.i32 3076) := by
    funext i; unfold Jvm.setLocal
    by_cases h18i : i = 18
    · subst h18i; simp [h18]
    · by_cases h17i : i = 17
      · subst h17i; simp [h17]
      · by_cases h15i : i = 15
        · subst h15i; simp [h15]
        · by_cases h13i : i = 13
          · subst h13i; simp [h13]
          · by_cases h5i : i = 5
            · subst h5i; simp [h5]
            · simp [h18i, h17i, h15i, h13i, h5i]
  have hHpEq : hp = { hp with composerChanged := true, transitionCurrentState := initSt, transitionTargetState := tgtSt } := by
    cases hp; simp at hCh hInit hTgt; subst hCh; subst hInit; subst hTgt; rfl
  cases tgtSt with
  | appearing p =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]
  | disappearing p =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]
  | notVisible =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]
  | visible =>
    refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Jvm.setLocal, expectedContentAlpha]

private theorem acLambda0_step_574_to_575 (initSt tgtSt : ContentStatusVal) (hp : AcSingHeap)
    (locs : Nat → AcSingVal) (f : Nat) :
    Jvm.runJvmResWithHandlersFast acSingHooks2
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
      (fun _ _ => none) (f + 1)
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 574
      (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 574)
      ⟨574,
        [.boxedInt 0, .ext .composer,
         .ext (.transitionSegment initSt tgtSt),
         .ext (.fn3 acLambda0_fn3Bsm)],
        locs, acLambda0_jh574 initSt tgtSt, hp⟩ =
    Jvm.runJvmResWithHandlersFast acSingHooks2
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
      (fun _ _ => none) f
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 575
      (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 575)
      ⟨575, [.ext (.animSpec (expectedTransitionSpec initSt tgtSt))], locs,
        acLambda0_jh574 initSt tgtSt,
        { hp with replaceGroupDepth := hp.replaceGroupDepth + 1 - 1 }⟩ := by
  cases initSt <;> cases tgtSt <;> rfl

private theorem acLambda0_step_575_to_end (initSt tgtSt : ContentStatusVal)
    (initF tgtF : Float32) (sp : AcAnimSpec)
    (ins : Bool) (hp : AcSingHeap) (locs : Nat → AcSingVal) (f : Nat)
    (h1 : locs 1 = .ext (.fn2 "content")) (h2 : locs 2 = .ext .composer)
    (h4 : locs 4 = .i32 36) (h10 : locs 10 = .ext .composer)
    (h13 : locs 13 = .ext .transition) (h14 : locs 14 = .ext .floatVectorConverter)
    (h16 : locs 16 = .str "alpha") (h17 : locs 17 = .ext .composer)
    (h18 : locs 18 = .i32 3076) (h34 : locs 34 = .ext (.boxedFloat tgtF))
    (h35 : locs 35 = .ext (.boxedFloat initF))
    (hCh : hp.composerChanged = true) (hIns : hp.composerInserting = ins) :
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) (f + 260)
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 575
        (ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog.drop 575)
        ⟨575, [.ext (.animSpec sp)], locs, acLambda0_jh574 initSt tgtSt, hp⟩ =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.animInitAlpha = some initF ∧
      endSt.heap.animTargetAlpha = some tgtF ∧
      endSt.heap.animSpec = some sp ∧
      endSt.heap.animLabel = some "alpha" ∧
      endSt.heap.reusableNodeCount = hp.reusableNodeCount + 1 ∧
      endSt.heap.contentLambdaCalls = hp.contentLambdaCalls + 1 ∧
      endSt.heap.snapshotEnterCount = hp.snapshotEnterCount ∧
      endSt.heap.snapshotRestoreCount = hp.snapshotRestoreCount := by
  have hLocEq : locs = Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      1 (.ext (.fn2 "content"))) 2 (.ext .composer)) 4 (.i32 36)) 10 (.ext .composer))
      13 (.ext .transition)) 14 (.ext .floatVectorConverter)) 16 (.str "alpha"))
      17 (.ext .composer)) 18 (.i32 3076)) 34 (.ext (.boxedFloat tgtF)))
      35 (.ext (.boxedFloat initF)) := by
    funext i; unfold Jvm.setLocal
    by_cases h35i : i = 35
    · subst h35i; simp [h35]
    · by_cases h34i : i = 34
      · subst h34i; simp [h34]
      · by_cases h18i : i = 18
        · subst h18i; simp [h18]
        · by_cases h17i : i = 17
          · subst h17i; simp [h17]
          · by_cases h16i : i = 16
            · subst h16i; simp [h16]
            · by_cases h14i : i = 14
              · subst h14i; simp [h14]
              · by_cases h13i : i = 13
                · subst h13i; simp [h13]
                · by_cases h10i : i = 10
                  · subst h10i; simp [h10]
                  · by_cases h4i : i = 4
                    · subst h4i; simp [h4]
                    · by_cases h2i : i = 2
                      · subst h2i; simp [h2]
                      · by_cases h1i : i = 1
                        · subst h1i; simp [h1]
                        · simp [h35i, h34i, h18i, h17i, h16i, h14i, h13i, h10i, h4i, h2i, h1i]
  have hHpEq : hp = { hp with composerChanged := true, composerInserting := ins } := by
    cases hp; simp at hCh hIns; subst hCh; subst hIns; rfl
  cases ins
  · refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨_, by (conv => lhs; rw [hLocEq, hHpEq]); rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Universal full-path bytecode equivalence of the 842-instruction production Composable lambda
    `ComposableSingletons$AnimatedContentKt._get_lambda__1055582925_$lambda$0` under real JVM exception-table
    semantics (`Jvm.runJvmResWithHandlers` + `_get_lambda__1055582925__lambda_0_handlers`) across ALL
    `ContentStatus` `(initSt, tgtSt)` pairs, both `isSeeking` modes, and both `inserting` modes:
    - Preserves `Snapshot.withoutReadObservation` enter/restore balance (`+1/+1` when not seeking, `+0/+0` when seeking).
    - Computes exact `expectedContentAlpha` for both initial and target states.
    - Invokes the real lifted `_get_lambda__1055582925_$lambda$0$1` transitionSpec to pick `expectedTransitionSpec initSt tgtSt`.
    - Creates the `"alpha"` transition animation, wraps in `graphicsLayer`, emits the `Box` node, and invokes `contentWithStatus`. -/
theorem animatedContent_lambda0_normal_equiv (isSeeking inserting : Bool)
    (initSt tgtSt : ContentStatusVal) (hp : AcSingHeap) :
    let hpRun := { hp with
      composerShouldExecute := true, composerChanged := true,
      composerInserting := inserting,
      transitionIsSeeking := isSeeking,
      transitionCurrentState := initSt, transitionTargetState := tgtSt }
    ∃ endSt,
      Jvm.runJvmResWithHandlers acSingHooks2
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
        (fun _ _ => none) 800
        ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog
        (initAcSingState [(0, .ext .transition), (1, .ext (.fn2 "content")),
          (2, .ext .composer), (3, .i32 0)] hpRun {}) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.animInitAlpha = some (expectedContentAlpha hp.easingFn initSt) ∧
      endSt.heap.animTargetAlpha = some (expectedContentAlpha hp.easingFn tgtSt) ∧
      endSt.heap.animSpec = some (expectedTransitionSpec initSt tgtSt) ∧
      endSt.heap.animLabel = some "alpha" ∧
      endSt.heap.reusableNodeCount = hp.reusableNodeCount + 1 ∧
      endSt.heap.contentLambdaCalls = hp.contentLambdaCalls + 1 ∧
      endSt.heap.snapshotEnterCount = hp.snapshotEnterCount + (if isSeeking then 0 else 1) ∧
      endSt.heap.snapshotRestoreCount = hp.snapshotRestoreCount + (if isSeeking then 0 else 1) := by
  let hpBase : AcSingHeap := { hp with composerInserting := inserting }
  let hpRun : AcSingHeap := { hpBase with composerShouldExecute := true, composerChanged := true, transitionIsSeeking := isSeeking, transitionCurrentState := initSt, transitionTargetState := tgtSt }
  let d0 := acLambda0_d0 isSeeking
  let d1 := acLambda0_d1 initSt
  let d2 := acLambda0_d2 tgtSt
  have hd0Le : d0 ≤ 249 := by cases isSeeking <;> simp [d0, acLambda0_d0]
  have hd1Le : d1 ≤ 101 := by cases initSt <;> simp [d1, acLambda0_d1]
  have hd2Le : d2 ≤ 110 := by cases tgtSt <;> simp [d2, acLambda0_d2]
  let fEnd : Nat := 800 - d0 - d1 - d2 - 261
  obtain ⟨locs285, hStep0, _, h1, h2, h4, h5, h10, h13, h14, h15, h16, h17, h18⟩ :=
    acLambda0_step_0_to_285 isSeeking initSt tgtSt hpBase (800 - d0)
  let hp285 : AcSingHeap :=
    if isSeeking then
      { hpRun with rememberedUpdates := hpBase.rememberedUpdates + 1, replaceGroupDepth := hpBase.replaceGroupDepth + 1 - 1 }
    else
      { hpRun with rememberedUpdates := hpBase.rememberedUpdates + 2, replaceGroupDepth := hpBase.replaceGroupDepth + 1 - 1, snapshotEnterCount := hpBase.snapshotEnterCount + 1, snapshotRestoreCount := hpBase.snapshotRestoreCount + 1 }
  have hCh285 : hp285.composerChanged = true := by cases isSeeking <;> rfl
  have hIns285 : hp285.composerInserting = inserting := by cases isSeeking <;> rfl
  have hTgt285 : hp285.transitionTargetState = tgtSt := by cases isSeeking <;> rfl
  have hInit285 : hp285.transitionCurrentState = initSt := by cases isSeeking <;> rfl
  have hEase285 : hp285.easingFn = hp.easingFn := by cases isSeeking <;> rfl
  have hNode285 : hp285.reusableNodeCount = hp.reusableNodeCount := by cases isSeeking <;> rfl
  have hCont285 : hp285.contentLambdaCalls = hp.contentLambdaCalls := by cases isSeeking <;> rfl
  have hSnapE285 : hp285.snapshotEnterCount = hp.snapshotEnterCount + (if isSeeking then 0 else 1) := by
    cases isSeeking <;> rfl
  have hSnapR285 : hp285.snapshotRestoreCount = hp.snapshotRestoreCount + (if isSeeking then 0 else 1) := by
    cases isSeeking <;> rfl
  obtain ⟨locs425, hStep1, _, h1a, h2a, h4a, h5a, h10a, h13a, h14a, h15a, h16a, h17a, h18a, h35a⟩ :=
    acLambda0_step_285_to_425 initSt tgtSt hp285 locs285 (800 - d0 - d1) h5 h13 h17 h18 hCh285 hTgt285
  let hp425 : AcSingHeap := { hp285 with composerChanged := true, transitionTargetState := tgtSt, replaceGroupDepth := hp285.replaceGroupDepth + 1 - 1, rememberedUpdates := hp285.rememberedUpdates + 1 }
  have hInit425 : hp425.transitionCurrentState = initSt := by simpa [hp425] using hInit285
  obtain ⟨locs574, hStep2, h1b, h2b, h4b, h10b, h13b, h14b, h16b, h17b, h18b, h34b, h35b⟩ :=
    acLambda0_step_425_to_574 initSt tgtSt hp425 locs425 (800 - d0 - d1 - d2) h5a h13a (by rw [h15a, h15]) h17a h18a rfl hInit425 rfl
  let hp574 : AcSingHeap := { hp425 with composerChanged := true, transitionCurrentState := initSt, transitionTargetState := tgtSt, replaceGroupDepth := hp425.replaceGroupDepth + 1 - 1, rememberedUpdates := hp425.rememberedUpdates + 1 }
  have hStep3 := acLambda0_step_574_to_575 initSt tgtSt hp574 locs574 (fEnd + 260)
  let hp575 : AcSingHeap := { hp574 with replaceGroupDepth := hp574.replaceGroupDepth + 1 - 1 }
  obtain ⟨endSt, hStep4, hInitA, hTgtA, hSpA, hLblA, hNodeA, hContA, hSnapEA, hSnapRA⟩ :=
    acLambda0_step_575_to_end initSt tgtSt
      (expectedContentAlpha hp.easingFn initSt)
      (expectedContentAlpha hp.easingFn tgtSt)
      (expectedTransitionSpec initSt tgtSt)
      inserting hp575 locs574 fEnd
      (by rw [h1b, h1a, h1]) (by rw [h2b, h2a, h2]) (by rw [h4b, h4a, h4])
      (by rw [h10b, h10a, h10]) h13b (by rw [h14b, h14a, h14]) (by rw [h16b, h16a, h16])
      h17b h18b (by simpa [hp425, hEase285] using h34b) (by rw [h35b, h35a, hEase285])
      rfl (by simpa [hp575, hp574, hp425] using hIns285)
  have hFast : Jvm.runJvmResWithHandlersFast acSingHooks2
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_handlers
      (fun _ _ => none) 800
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog 0
      ComposableSingletons_AnimatedContentKt__get_lambda__1055582925__lambda_0_prog
      (initAcSingState [(0, .ext .transition), (1, .ext (.fn2 "content")),
        (2, .ext .composer), (3, .i32 0)] hpRun {}) =
      some (.returned (.ext .unitObj), endSt) := by
    rw [show (800 : Nat) = (800 - d0) + d0 by omega, hStep0]
    rw [show 800 - d0 = (800 - d0 - d1) + d1 by omega, hStep1]
    rw [show 800 - d0 - d1 = (800 - d0 - d1 - d2) + d2 by omega, hStep2]
    rw [show 800 - d0 - d1 - d2 = (fEnd + 260) + 1 by omega, hStep3]
    exact hStep4
  refine ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hFast,
    hInitA, hTgtA, hSpA, hLblA, ?_, ?_, ?_, ?_⟩
  · simpa [hp575, hp574, hp425, hNode285] using hNodeA
  · simpa [hp575, hp574, hp425, hCont285] using hContA
  · simpa [hp575, hp574, hp425, hSnapE285] using hSnapEA
  · simpa [hp575, hp574, hp425, hSnapR285] using hSnapRA

end UiCommon.KotlinJvmVerification
