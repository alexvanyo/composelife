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

import Jvm
import models.RuntimeUtilsModel

namespace UiCommon.RuntimeUtilsJvmSemantics

export Jvm (JvmInstr setLocal)

open UiCommon.Model
open UiCommon.RuntimeUtilsModel

/-- Exact `java.lang.Float.compare(float, float)` returning `-1`, `0`, or `1` (`Int32`). -/
def javaFloatCompare (a b : Float32) : Int32 :=
  if a.isNaN then
    if b.isNaN then 0 else 1
  else if b.isNaN then -1
  else if a < b then -1
  else if b < a then 1
  else if a.toBits == b.toBits then 0
  else if a.toBits == 0x80000000 then -1
  else 1

/-- Exact `java.lang.Float.hashCode(float)` / `floatToIntBits`. -/
def javaFloatHashCode (v : Float32) : UInt32 :=
  if v.isNaN then 0x7fc00000 else v.toBits

/-- Deterministic `Float32` formatter for `makeConcatWithConstants`. -/
def runtimeFormatFloat32 (v : Float32) : String :=
  "Float(" ++ Nat.repr v.toBits.toNat ++ ")"

/-- Exact `BackEventEdge.toString` label for `makeConcatWithConstants`. -/
def backEventEdgeToString : BackEventEdge → String
  | .left => "Left"
  | .right => "Right"
  | .none => "None"

/-- Deterministic hashCode for `BackEventEdge` singletons. -/
def backEventEdgeHashCode : BackEventEdge → UInt32
  | .left => 101
  | .right => 102
  | .none => 103

/-- Exact JVM `String.hashCode()` over UTF-16 code units. -/
def runtimeStringHashCode (s : String) : UInt32 :=
  s.toList.foldl (fun h c =>
    let cp := c.toNat
    if cp < 0x10000 then
      h * 31 + UInt32.ofNat cp
    else
      let u := cp - 0x10000
      let hi := 0xD800 + (u >>> 10)
      let lo := 0xDC00 + (u &&& 0x3FF)
      (h * 31 + UInt32.ofNat hi) * 31 + UInt32.ofNat lo
  ) 0

/-- Extension values for Wave 3 `:ui-common` runtime utilities (`PredictiveBackHandler`,
    `AnimatedWindowInsetsPadding`, `SealedEnumLayout`, and `AnimatedContent` helpers). -/
inductive RuntimeExt where
  | unitObj
  | uuidCompanion
  | uuidSerializer
  | uuid (id : String)
  | backEventEdge (e : BackEventEdge)
  | backStateNotRunning
  | backStateCompleted
  | localNavDispatcherOwner
  | navDispatcherOwner
  | navDispatcher
  | stateFlow (kind : String)
  | navHistory (merged : List (Option String)) (currentIndex : UInt32)
  | navInfoList (items : List (Option String))
  | navInfoOther (tag : String)
  | navTransIdle
  | navTransInProgress (ev : NavigationEventSnapshot)
  | navEvent (ev : NavigationEventSnapshot)
  | navEventState (infoId : String)
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | composeUiNodeCompanion
  | uiNodeCallback (name : String)
  | emptyCoroutineContext
  | coroutineScope
  | job
  | intCompanion
  | twoWayConverter
  | animationSpec (tag : String)
  | windowInsetsCompanion
  | windowInsets (v : WindowInsetsValues)
  | density
  | layoutDir (isRtl : Bool)
  | layoutCoords
  | modifier (tag : String)
  | boxedFloat (v : Float32)
  | sealedEnum (values : List String)
  | stringList (xs : List String)
  | measurable (layoutId : String) (tag : String)
  | measurableList (xs : List (String × String))
  | measurableMap (entries : List (String × String))
  | measureScope
  | sealedEnumMeasurePolicy
  | measureResult (mapSize : Nat) (constraints : UInt64)
  | snapshotStateMap
  | callback (tag : String)
  deriving Inhabited

/-- Structured heap state for Wave 3 `:ui-common` runtime utility hooks. -/
structure RuntimeHeap where
  randomUuid : String := "uuid-0"
  hasDispatcherOwner : Bool := true
  historyMerged : List (Option String) := []
  historyCurrentIndex : UInt32 := 0
  transitionState : NavTransitionState := .idle
  composerShouldExecute : Bool := true
  composerInserting : Bool := true
  composerChanged : Bool := true
  composerHasUpdateScope : Bool := true
  composerCompositeKeyHash : UInt64 := 0
  onBackCalls : Nat := 0
  navBackHandlerCalls : List (String × Bool) := []
  recomposeScopeUpdates : Nat := 0
  reusableNodeCount : Nat := 0
  contentLambdaCalls : Nat := 0
  rememberedUpdates : Nat := 0
  launchedInsetTargets : List UInt32 := []
  excludeInsets : WindowInsetsValues → WindowInsetsValues → WindowInsetsValues :=
    fun t c => {
      left := if t.left ≥ c.left then t.left - c.left else 0
      top := if t.top ≥ c.top then t.top - c.top else 0
      right := if t.right ≥ c.right then t.right - c.right else 0
      bottom := if t.bottom ≥ c.bottom then t.bottom - c.bottom else 0
    }
  intrinsicWidthVal : UInt32 := 0
  intrinsicHeightVal : UInt32 := 0
  deriving Inhabited

abbrev RVal := Jvm.JvmVal RuntimeExt
abbrev RState := Jvm.JvmState RuntimeExt RuntimeHeap

def initRuntimeJvmState (slots : List (Nat × RVal))
    (hp : RuntimeHeap := {}) (jh : Jvm.JvmHeap RuntimeExt := {}) : RState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def rGetField? (jh : Jvm.JvmHeap RuntimeExt) (addr : Nat) (field : String) : Option RVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

/-- Subtype relation for Wave 3 `:ui-common` classes and JVM/Compose interfaces. -/
def runtimeIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  (sub == "androidx/compose/runtime/MutableState" && sup == "androidx/compose/runtime/State") ||
  (sub == "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" &&
    sup == "androidx/navigationevent/NavigationEventInfo") ||
  (sub == "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Running" &&
    sup == "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState") ||
  (sub == "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt$rememberCompletablePredictiveBackStateHolder$1$1" &&
    (sup == "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolderImpl" ||
     sup == "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder")) ||
  (sub == "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1" &&
    sup == "androidx/compose/foundation/layout/WindowInsets") ||
  (sub == "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1" &&
    sup == "kotlin/jvm/functions/Function2") ||
  (sub == "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt$Layout$1$1" &&
    sup == "androidx/compose/ui/layout/MeasurePolicy") ||
  (sub == "java/util/LinkedHashMap" && sup == "java/util/Map") ||
  (sub == "com/alexvanyo/composelife/ui/util/TargetState$InProgress" &&
    sup == "com/alexvanyo/composelife/ui/util/TargetState") ||
  (sub == "com/alexvanyo/composelife/ui/util/TargetState$Single" &&
    sup == "com/alexvanyo/composelife/ui/util/TargetState") ||
  (sub == "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1" &&
    sup == "java/util/Comparator")

/-- Whitelisted extensional equality on `RuntimeExt`; fails closed (`false`) on opaque handles. -/
def runtimeBeqExt : RuntimeExt → RuntimeExt → Bool
  | .unitObj, .unitObj => true
  | .uuid a, .uuid b => a == b
  | .backEventEdge a, .backEventEdge b => a == b
  | .backStateNotRunning, .backStateNotRunning => true
  | .backStateCompleted, .backStateCompleted => true
  | .navTransIdle, .navTransIdle => true
  | .navTransInProgress a, .navTransInProgress b =>
    floatBitEq a.touchX b.touchX && floatBitEq a.touchY b.touchY &&
    floatBitEq a.progress b.progress && a.swipeEdge == b.swipeEdge
  | .boxedFloat a, .boxedFloat b => floatBitEq a b
  | .layoutDir a, .layoutDir b => a == b
  | .windowInsets a, .windowInsets b => a == b
  | .animationSpec a, .animationSpec b => a == b
  | .modifier a, .modifier b => a == b
  | _, _ => false

/-- Reference-identity equality (`if_acmpeq`/`if_acmpne`) on whitelisted singleton/sentinel `RuntimeExt`
    values; fails closed (`none`) otherwise. -/
def runtimeBeqRefExt : RuntimeExt → RuntimeExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .backEventEdge a, .backEventEdge b => some (a == b)
  | .backStateNotRunning, .backStateNotRunning => some true
  | .backStateCompleted, .backStateCompleted => some true
  | .backStateNotRunning, .backStateCompleted => some false
  | .backStateCompleted, .backStateNotRunning => some false
  | .navTransIdle, .navTransIdle => some true
  | .navTransIdle, .navTransInProgress _ => some false
  | .navTransInProgress _, .navTransIdle => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

/-- Deterministic `makeConcatWithConstants` formatter for `RuntimeExt` and primitive `Float32`. -/
def runtimeFormatConcatArg (_jh : Jvm.JvmHeap RuntimeExt) (_hp : RuntimeHeap) : RVal → Option String
  | .f32 f => some (runtimeFormatFloat32 f)
  | .ext (.boxedFloat f) => some (runtimeFormatFloat32 f)
  | .ext (.uuid id) => some id
  | .ext (.backEventEdge e) => some (backEventEdgeToString e)
  | _ => none

/-- Deterministic `hashCode` model for `Object.hashCode()` / `Uuid.hashCode()`. -/
def runtimeHashCode : RVal → Option UInt32
  | .str s => some (runtimeStringHashCode s)
  | .boxedInt n => some n
  | .boxedBool b => some (if b then 1231 else 1237)
  | .ext (.boxedFloat f) => some (javaFloatHashCode f)
  | .ext (.uuid id) => some (runtimeStringHashCode id)
  | .ext (.backEventEdge e) => some (backEventEdgeHashCode e)
  | _ => none

/-- Minimal, fail-closed JVM hooks for Wave 3 `:ui-common` runtime utility classes.
    Intra-module calls within Wave 3 classes are intentionally not stubbed here; proof modules wrap
    `runtimeBaseHooks` to dispatch directly to the lifted `*_prog`s. -/
def runtimeBaseHooks : Jvm.JvmHooks RuntimeExt RuntimeHeap where
  beqExt := runtimeBeqExt
  beqRefExt := runtimeBeqRefExt
  isSubtypeOf := runtimeIsSubtype
  formatConcatArgExt := runtimeFormatConcatArg
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/runtime/Applier", .ext .applier => true
    | "androidx/navigationevent/NavigationEventTransitionState$InProgress", .ext (.navTransInProgress _) => true
    | "androidx/navigationevent/NavigationEventTransitionState$Idle", .ext .navTransIdle => true
    | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Completed", .ext .backStateCompleted => true
    | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$NotRunning", .ext .backStateNotRunning => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
    | "com/alexvanyo/composelife/ui/util/BackEventEdge", .ext (.backEventEdge _) => some v
    | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState", .ext .backStateNotRunning => some v
    | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState", .ext .backStateCompleted => some v
    | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Completed", .ext .backStateCompleted => some v
    | "androidx/navigationevent/NavigationEventHistory", .ext (.navHistory _ _) => some v
    | "androidx/navigationevent/NavigationEventInfo", .ext (.navInfoOther _) => some v
    | "androidx/navigationevent/NavigationEventTransitionState", .ext .navTransIdle => some v
    | "androidx/navigationevent/NavigationEventTransitionState", .ext (.navTransInProgress _) => some v
    | "androidx/navigationevent/NavigationEventTransitionState$InProgress", .ext (.navTransInProgress _) => some v
    | "androidx/compose/runtime/Applier", .ext .applier => some v
    | "kotlin/coroutines/CoroutineContext", .ext .emptyCoroutineContext => some v
    | "kotlinx/coroutines/CoroutineScope", .ext .coroutineScope => some v
    | "androidx/compose/animation/core/AnimationSpec", .ext (.animationSpec _) => some v
    | "androidx/compose/foundation/layout/WindowInsets", .ext (.windowInsets _) => some v
    | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
    | "java/lang/Comparable", .ext (.boxedFloat _) => some v
    | "java/lang/Iterable", .ext (.measurableList _) => some v
    | "androidx/compose/ui/layout/Measurable", .ext (.measurable _ _) => some v
    | "kotlin/jvm/functions/Function0", .ext (.callback _) => some v
    | "kotlin/jvm/functions/Function1", .ext (.callback _) => some v
    | "kotlin/jvm/functions/Function2", .ext (.callback _) => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
    | "kotlinx/serialization/internal/UuidSerializer", "INSTANCE" => some (.ext .uuidSerializer)
    | "com/alexvanyo/composelife/ui/util/BackEventEdge$Left", "INSTANCE" => some (.ext (.backEventEdge .left))
    | "com/alexvanyo/composelife/ui/util/BackEventEdge$Right", "INSTANCE" => some (.ext (.backEventEdge .right))
    | "com/alexvanyo/composelife/ui/util/BackEventEdge$None", "INSTANCE" => some (.ext (.backEventEdge .none))
    | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$NotRunning", "INSTANCE" =>
      some (.ext .backStateNotRunning)
    | "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState$Completed", "INSTANCE" =>
      some (.ext .backStateCompleted)
    | "androidx/navigationevent/NavigationEventTransitionState$Idle", "INSTANCE" =>
      some (.ext .navTransIdle)
    | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner", "INSTANCE" =>
      some (.ext .localNavDispatcherOwner)
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext (.modifier "Modifier"))
    | "androidx/compose/ui/node/ComposeUiNode", "Companion" => some (.ext .composeUiNodeCompanion)
    | "androidx/compose/foundation/layout/WindowInsets", "Companion" => some (.ext .windowInsetsCompanion)
    | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext .emptyCoroutineContext)
    | "kotlin/jvm/internal/IntCompanionObject", "INSTANCE" => some (.ext .intCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    if bsmKind == "LambdaMetafactory" then
      match desc, st.stack with
      | "()Lkotlin/jvm/functions/Function0;", rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function0" [("bsm", .str bsmArg)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "(Landroidx/compose/runtime/MutableState;)Lkotlin/jvm/functions/Function1;", c0 :: rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function1" [("bsm", .str bsmArg), ("c0", c0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "(Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder;Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function0;",
          c1 :: c0 :: rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function0" [("bsm", .str bsmArg), ("c0", c0), ("c1", c1)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "(Lcom/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateHolder;ZLkotlin/jvm/functions/Function0;I)Lkotlin/jvm/functions/Function2;",
          c3 :: c2 :: c1 :: c0 :: rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function2"
            [("bsm", .str bsmArg), ("c0", c0), ("c1", c1), ("c2", c2), ("c3", c3)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "(Landroidx/compose/foundation/layout/WindowInsets;Landroidx/compose/animation/core/AnimationSpec;Ljava/lang/String;)Lkotlin/jvm/functions/Function3;",
          c2 :: c1 :: c0 :: rest =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "kotlin/jvm/functions/Function3"
            [("bsm", .str bsmArg), ("c0", c0), ("c1", c1), ("c2", c2)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/navigationevent/NavigationEventInfo", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalArgumentException" _) =>
        let h' := st.jvmHeap.set addr (.instance "java/lang/IllegalArgumentException" [("message", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let h' := st.jvmHeap.set addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/NoWhenBranchMatchedException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "androidx/compose/animation/core/Animatable", "<init>",
        "(Ljava/lang/Object;Landroidx/compose/animation/core/TwoWayConverter;Ljava/lang/Object;Ljava/lang/String;)V",
        .str lbl :: .boxedInt _thr :: .ext .twoWayConverter :: .boxedInt initVal :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/compose/animation/core/Animatable" _) =>
        let h' := st.jvmHeap.set addr (.instance "androidx/compose/animation/core/Animatable"
          [("value", .boxedInt initVal), ("targetValue", .boxedInt initVal), ("label", .str lbl)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt$animatedWindowInsetsPadding$1$animatedInsets$1$1$animateTo$animatable$1$1",
        "<init>",
        "(Landroidx/compose/animation/core/Animatable;ILandroidx/compose/animation/core/AnimationSpec;Lkotlin/coroutines/Continuation;)V",
        .null :: .ext (.animationSpec specTag) :: targetVal :: .heapRef animAddr :: .heapRef addr :: rest =>
      match targetVal.asI32?, st.jvmHeap.get? addr with
      | some t, some (.instance c _) =>
        let h' := st.jvmHeap.set addr (.instance c
          [("$this_apply", .heapRef animAddr), ("$target", .i32 t), ("$animationSpec", .ext (.animationSpec specTag))])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "java/util/LinkedHashMap", "<init>", "(I)V", capVal :: .heapRef addr :: rest =>
      match capVal.asI32?, st.jvmHeap.get? addr with
      | some _, some (.instance "java/util/LinkedHashMap" _) =>
        let h' := st.jvmHeap.set addr (.instance "java/util/LinkedHashMap" [("entries", .ext (.measurableMap []))])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | "androidx/compose/ui/layout/MeasurePolicy", "minIntrinsicWidth",
        "(Landroidx/compose/ui/layout/IntrinsicMeasureScope;Ljava/util/List;I)I",
        hVal :: .ext (.measurableList _) :: .ext .measureScope :: recv :: rest =>
      match hVal.asI32? with
      | some _ =>
        if recv.isRef && !recv.isNull then
          .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.intrinsicWidthVal :: rest })
        else .inr none
      | none => .inr none
    | "androidx/compose/ui/layout/MeasurePolicy", "maxIntrinsicWidth",
        "(Landroidx/compose/ui/layout/IntrinsicMeasureScope;Ljava/util/List;I)I",
        hVal :: .ext (.measurableList _) :: .ext .measureScope :: recv :: rest =>
      match hVal.asI32? with
      | some _ =>
        if recv.isRef && !recv.isNull then
          .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.intrinsicWidthVal :: rest })
        else .inr none
      | none => .inr none
    | "androidx/compose/ui/layout/MeasurePolicy", "minIntrinsicHeight",
        "(Landroidx/compose/ui/layout/IntrinsicMeasureScope;Ljava/util/List;I)I",
        wVal :: .ext (.measurableList _) :: .ext .measureScope :: recv :: rest =>
      match wVal.asI32? with
      | some _ =>
        if recv.isRef && !recv.isNull then
          .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.intrinsicHeightVal :: rest })
        else .inr none
      | none => .inr none
    | "androidx/compose/ui/layout/MeasurePolicy", "maxIntrinsicHeight",
        "(Landroidx/compose/ui/layout/IntrinsicMeasureScope;Ljava/util/List;I)I",
        wVal :: .ext (.measurableList _) :: .ext .measureScope :: recv :: rest =>
      match wVal.asI32? with
      | some _ =>
        if recv.isRef && !recv.isNull then
          .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.intrinsicHeightVal :: rest })
        else .inr none
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some fa, some fb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (javaFloatCompare fa fb).toUInt32 :: rest })
      | _, _ => .inr none
    | "java/lang/Float", "hashCode", "(F)I", a :: rest =>
      match a.asF32? with
      | some fa => .inl (some { st with pc := st.pc + 1, stack := .i32 (javaFloatHashCode fa) :: rest })
      | none => .inr none
    | "java/lang/Float", "valueOf", "(F)Ljava/lang/Float;", a :: rest =>
      match a.asF32? with
      | some fa => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat fa) :: rest })
      | none => .inr none
    | "kotlin/comparisons/ComparisonsKt", "compareValues", "(Ljava/lang/Comparable;Ljava/lang/Comparable;)I",
        b :: a :: rest =>
      match a, b with
      | .ext (.boxedFloat fa), .ext (.boxedFloat fb) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (javaFloatCompare fa fb).toUInt32 :: rest })
      | .null, .null => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | .null, _ => .inl (some { st with pc := st.pc + 1, stack := .i32 (Int32.toUInt32 (-1)) :: rest })
      | _, .null => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | _, _ => .inr none
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V", .str _ :: _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V", .str _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "androidx/compose/runtime/RecomposeScopeImplKt", "updateChangedFlags", "(I)I", v :: rest =>
      match v.asI32? with
      | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest })
      | none => .inr none
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
        "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
        .null :: _mask :: .null :: initVal :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "androidx/compose/runtime/MutableState" [("value", initVal)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateMapOf",
        "()Landroidx/compose/runtime/snapshots/SnapshotStateMap;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .snapshotStateMap :: rest })
    | "androidx/compose/runtime/SnapshotStateKt", "rememberUpdatedState",
        "(Ljava/lang/Object;Landroidx/compose/runtime/Composer;I)Landroidx/compose/runtime/State;",
        _ch :: .ext .composer :: v :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "androidx/compose/runtime/MutableState" [("value", v)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "androidx/compose/runtime/SnapshotStateKt", "collectAsState",
        "(Lkotlinx/coroutines/flow/StateFlow;Lkotlin/coroutines/CoroutineContext;Landroidx/compose/runtime/SnapshotMutationPolicy;Landroidx/compose/runtime/Composer;II)Landroidx/compose/runtime/State;",
        _def :: _ch :: .ext .composer :: .null :: .null :: .ext (.stateFlow kind) :: rest =>
      let valOpt : Option RVal :=
        if kind == "history" then
          some (.ext (.navHistory st.heap.historyMerged st.heap.historyCurrentIndex))
        else if kind == "transitionState" then
          match st.heap.transitionState with
          | .idle => some (.ext .navTransIdle)
          | .inProgress ev => some (.ext (.navTransInProgress ev))
        else none
      match valOpt with
      | some v =>
        let (addr, h') := st.jvmHeap.alloc
          (.instance "androidx/compose/runtime/MutableState" [("value", v)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/compose/runtime/saveable/RememberSerializableKt", "rememberSerializable",
        "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;",
        _def :: _ch :: .ext .composer :: _initFn :: .null :: .ext .uuidSerializer :: _keys :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.randomUuid) :: rest })
    | "androidx/compose/runtime/saveable/RememberSaveableKt", "rememberSaveable",
        "([Ljava/lang/Object;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;I)Ljava/lang/Object;",
        _ch :: .ext .composer :: _initFn :: _keys :: rest =>
      let (addr, h') := st.jvmHeap.alloc
        (.instance "androidx/compose/runtime/MutableState" [("value", .boxedBool false)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "kotlin/collections/CollectionsKt", "getOrNull", "(Ljava/util/List;I)Ljava/lang/Object;",
        idxVal :: .ext (.navInfoList items) :: rest =>
      match idxVal.asI32? with
      | some idx =>
        if idx.toBitVec.slt 0#32 then
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        else
          match items[idx.toNat]? with
          | none => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
          | some none => .inl (some { st with pc := st.pc + 1, stack := .ext (.navInfoOther "other") :: rest })
          | some (some id) =>
            let (addr, h') := st.jvmHeap.alloc
              (.instance "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo" [("id", .ext (.uuid id))])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/navigationevent/compose/RememberNavigationEventStateKt", "rememberNavigationEventState",
        "(Landroidx/navigationevent/NavigationEventInfo;Ljava/util/List;Ljava/util/List;Landroidx/compose/runtime/Composer;II)Landroidx/navigationevent/compose/NavigationEventState;",
        _def :: _ch :: .ext .composer :: .null :: .null :: .heapRef infoAddr :: rest =>
      match rGetField? st.jvmHeap infoAddr "id" with
      | some (.ext (.uuid id)) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.navEventState id) :: rest })
      | _ => .inr none
    | "androidx/navigationevent/compose/NavigationEventHandlerKt", "NavigationBackHandler",
        "(Landroidx/navigationevent/compose/NavigationEventState;ZLkotlin/jvm/functions/Function0;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)V",
        _def :: _ch :: .ext .composer :: _onCompleted :: .null :: enabledVal :: .ext (.navEventState infoId) :: rest =>
      match enabledVal.asI32? with
      | some eb =>
        let hp' := { st.heap with navBackHandlerCalls := st.heap.navBackHandlerCalls ++ [(infoId, eb != 0)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "androidx/compose/animation/core/VisibilityThresholdsKt", "getVisibilityThreshold",
        "(Lkotlin/jvm/internal/IntCompanionObject;)I", .ext .intCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
    | "androidx/compose/animation/core/VectorConvertersKt", "getVectorConverter",
        "(Lkotlin/jvm/internal/IntCompanionObject;)Landroidx/compose/animation/core/TwoWayConverter;",
        .ext .intCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .twoWayConverter :: rest })
    | "androidx/compose/animation/core/AnimationSpecKt", "spring$default",
        "(FFLjava/lang/Object;ILjava/lang/Object;)Landroidx/compose/animation/core/SpringSpec;",
        .null :: _mask :: .boxedInt thr :: _stiff :: _damp :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.animationSpec ("spring:" ++ toString thr.toNat)) :: rest })
    | "androidx/compose/ui/ComposedModifierKt", "composed$default",
        "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function3;ILjava/lang/Object;)Landroidx/compose/ui/Modifier;",
        .null :: _mask :: .heapRef lamAddr :: .null :: .ext (.modifier baseTag) :: rest =>
      match rGetField? st.jvmHeap lamAddr "c2" with
      | some (.str lbl) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (baseTag ++ "+composed:" ++ lbl)) :: rest })
      | _ => .inr none
    | "androidx/compose/ui/ComposedModifierKt", "materializeModifier",
        "(Landroidx/compose/runtime/Composer;Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        .ext (.modifier tag) :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier tag) :: rest })
    | "androidx/compose/runtime/EffectsKt", "createCompositionCoroutineScope",
        "(Lkotlin/coroutines/CoroutineContext;Landroidx/compose/runtime/Composer;)Lkotlinx/coroutines/CoroutineScope;",
        .ext .composer :: .ext .emptyCoroutineContext :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest })
    | "com/alexvanyo/composelife/ui/util/WindowInsetsExtensionsKt", "getZero",
        "(Landroidx/compose/foundation/layout/WindowInsets$Companion;)Landroidx/compose/foundation/layout/WindowInsets;",
        .ext .windowInsetsCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets ⟨0, 0, 0, 0⟩) :: rest })
    | "androidx/compose/ui/layout/OnPlacedModifierKt", "onPlaced",
        "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
        _cb :: .ext (.modifier tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tag ++ "+onPlaced")) :: rest })
    | "androidx/compose/foundation/layout/WindowInsetsPaddingKt", "onConsumedWindowInsetsChanged",
        "(Landroidx/compose/ui/Modifier;Lkotlin/jvm/functions/Function1;)Landroidx/compose/ui/Modifier;",
        _cb :: .ext (.modifier tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tag ++ "+onConsumed")) :: rest })
    | "androidx/compose/foundation/layout/WindowInsetsPaddingKt", "windowInsetsPadding",
        "(Landroidx/compose/ui/Modifier;Landroidx/compose/foundation/layout/WindowInsets;)Landroidx/compose/ui/Modifier;",
        .heapRef _ :: .ext (.modifier tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (tag ++ "+insetsPadding")) :: rest })
    | "androidx/compose/foundation/layout/WindowInsetsKt", "exclude",
        "(Landroidx/compose/foundation/layout/WindowInsets;Landroidx/compose/foundation/layout/WindowInsets;)Landroidx/compose/foundation/layout/WindowInsets;",
        .ext (.windowInsets consumed) :: .ext (.windowInsets target) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.windowInsets (st.heap.excludeInsets target consumed)) :: rest })
    | "kotlinx/coroutines/BuildersKt", "launch$default",
        "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;",
        .null :: _mask :: .heapRef blkAddr :: .null :: .null :: .ext .coroutineScope :: rest =>
      match rGetField? st.jvmHeap blkAddr "$target" >>= Jvm.JvmVal.asI32? with
      | some t =>
        let hp' := { st.heap with launchedInsetTargets := st.heap.launchedInsetTargets ++ [t] }
        .inl (some { st with pc := st.pc + 1, stack := .ext .job :: rest, heap := hp' })
      | none => .inr none
    | "androidx/compose/runtime/ComposablesKt", "getCurrentCompositeKeyHashCode",
        "(Landroidx/compose/runtime/Composer;I)J", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.composerCompositeKeyHash :: rest })
    | "androidx/compose/runtime/ComposablesKt", "invalidApplier", "()V", _ =>
      .inr none
    | "androidx/compose/runtime/Updater", "constructor-impl",
        "(Landroidx/compose/runtime/Composer;)Landroidx/compose/runtime/Composer;",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
    | "androidx/compose/runtime/Updater", "set-impl",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V",
        .ext (.uiNodeCallback _) :: _val :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Updater", "reconcile-impl",
        "(Landroidx/compose/runtime/Composer;Lkotlin/jvm/functions/Function1;)V",
        .ext (.uiNodeCallback _) :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault",
        "(Ljava/lang/Iterable;I)I", _def :: .ext (.measurableList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "kotlin/collections/MapsKt", "mapCapacity", "(I)I", nVal :: rest =>
      match nVal.asI32? with
      | some n => .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
      | none => .inr none
    | "kotlin/ranges/RangesKt", "coerceAtLeast", "(II)I", minVal :: vVal :: rest =>
      match vVal.asI32?, minVal.asI32? with
      | some v, some m =>
        let res := if v.toBitVec.slt m.toBitVec then m else v
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/layout/LayoutIdKt", "getLayoutId",
        "(Landroidx/compose/ui/layout/Measurable;)Ljava/lang/Object;",
        .ext (.measurable lid _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str lid :: rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/uuid/Uuid$Companion", "random", "()Lkotlin/uuid/Uuid;", .ext .uuidCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid st.heap.randomUuid) :: rest })
    | "kotlin/uuid/Uuid", "hashCode", "()I", .ext (.uuid id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (runtimeStringHashCode id) :: rest })
    | "java/lang/Object", "hashCode", "()I", recv :: rest =>
      match runtimeHashCode recv with
      | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | none => .inr none
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "androidx/compose/runtime/Composer$Companion", "getEmpty", "()Ljava/lang/Object;",
        .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner", "getCurrent",
        "(Landroidx/compose/runtime/Composer;I)Landroidx/navigationevent/NavigationEventDispatcherOwner;",
        _ :: .ext .composer :: .ext .localNavDispatcherOwner :: rest =>
      let res : RVal := if st.heap.hasDispatcherOwner then .ext .navDispatcherOwner else .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "androidx/navigationevent/NavigationEventDispatcher", "getHistory",
        "()Lkotlinx/coroutines/flow/StateFlow;", .ext .navDispatcher :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.stateFlow "history") :: rest })
    | "androidx/navigationevent/NavigationEventDispatcher", "getTransitionState",
        "()Lkotlinx/coroutines/flow/StateFlow;", .ext .navDispatcher :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.stateFlow "transitionState") :: rest })
    | "androidx/navigationevent/NavigationEventHistory", "getMergedHistory",
        "()Ljava/util/List;", .ext (.navHistory merged _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navInfoList merged) :: rest })
    | "androidx/navigationevent/NavigationEventHistory", "getCurrentIndex",
        "()I", .ext (.navHistory _ idx) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest })
    | "androidx/navigationevent/NavigationEventTransitionState$InProgress", "getLatestEvent",
        "()Landroidx/navigationevent/NavigationEvent;", .ext (.navTransInProgress ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.navEvent ev) :: rest })
    | "androidx/navigationevent/NavigationEvent", "getTouchX", "()F", .ext (.navEvent ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 ev.touchX :: rest })
    | "androidx/navigationevent/NavigationEvent", "getTouchY", "()F", .ext (.navEvent ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 ev.touchY :: rest })
    | "androidx/navigationevent/NavigationEvent", "getProgress", "()F", .ext (.navEvent ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 ev.progress :: rest })
    | "androidx/navigationevent/NavigationEvent", "getSwipeEdge", "()I", .ext (.navEvent ev) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 ev.swipeEdge :: rest })
    | "androidx/compose/animation/core/Animatable", "getValue", "()Ljava/lang/Object;",
        .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/animation/core/Animatable", "getTargetValue", "()Ljava/lang/Object;",
        .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "targetValue" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/ui/node/ComposeUiNode$Companion", "getConstructor",
        "()Lkotlin/jvm/functions/Function0;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCallback "Constructor") :: rest })
    | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetMeasurePolicy",
        "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCallback "SetMeasurePolicy") :: rest })
    | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetResolvedCompositionLocals",
        "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCallback "SetResolvedCompositionLocals") :: rest })
    | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetCompositeKeyHash",
        "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCallback "SetCompositeKeyHash") :: rest })
    | "androidx/compose/ui/node/ComposeUiNode$Companion", "getApplyOnDeactivatedNodeAssertion",
        "()Lkotlin/jvm/functions/Function1;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCallback "ApplyOnDeactivatedNodeAssertion") :: rest })
    | "androidx/compose/ui/node/ComposeUiNode$Companion", "getSetModifier",
        "()Lkotlin/jvm/functions/Function2;", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeCallback "SetModifier") :: rest })
    | "com/alexvanyo/composelife/ui/util/TargetState$InProgress", "getCurrent",
        "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "current" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/TargetState$InProgress", "getProvisional",
        "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "provisional" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/util/TargetState$Single", "getCurrent",
        "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "current" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableState", "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
        v :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/compose/runtime/MutableState" _) =>
        let h' := st.jvmHeap.set addr (.instance "androidx/compose/runtime/MutableState" [("value", v)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "androidx/navigationevent/NavigationEventDispatcherOwner", "getNavigationEventDispatcher",
        "()Landroidx/navigationevent/NavigationEventDispatcher;", .ext .navDispatcherOwner :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .navDispatcher :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        _v :: .ext .composer :: rest =>
      let hp' := { st.heap with rememberedUpdates := st.heap.rememberedUpdates + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "startReplaceGroup", "(I)V",
        _k :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "endReplaceGroup", "()V",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "startRestartGroup", "(I)Landroidx/compose/runtime/Composer;",
        _k :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
    | "androidx/compose/runtime/Composer", "endRestartGroup", "()Landroidx/compose/runtime/ScopeUpdateScope;",
        .ext .composer :: rest =>
      let res : RVal := if st.heap.composerHasUpdateScope then .ext .scopeUpdateScope else .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "androidx/compose/runtime/Composer", "startMovableGroup", "(ILjava/lang/Object;)V",
        _key :: _id :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "endMovableGroup", "()V",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "changed", "(Ljava/lang/Object;)Z",
        _v :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
    | "androidx/compose/runtime/Composer", "changed", "(Z)Z",
        _v :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
    | "androidx/compose/runtime/Composer", "changedInstance", "(Ljava/lang/Object;)Z",
        _v :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
    | "androidx/compose/runtime/Composer", "shouldExecute", "(ZI)Z",
        _flags :: condVal :: .ext .composer :: rest =>
      match condVal.asI32? with
      | some c =>
        let exec := st.heap.composerShouldExecute && (c != 0)
        .inl (some { st with pc := st.pc + 1, stack := .bool exec :: rest })
      | none => .inr none
    | "androidx/compose/runtime/Composer", "skipToGroupEnd", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "getApplier", "()Landroidx/compose/runtime/Applier;",
        .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
    | "androidx/compose/runtime/Composer", "getCurrentCompositionLocalMap",
        "()Landroidx/compose/runtime/CompositionLocalMap;", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
    | "androidx/compose/runtime/Composer", "startReusableNode", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer", "getInserting", "()Z", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerInserting :: rest })
    | "androidx/compose/runtime/Composer", "createNode", "(Lkotlin/jvm/functions/Function0;)V",
        .ext (.uiNodeCallback "Constructor") :: .ext .composer :: rest =>
      let hp' := { st.heap with reusableNodeCount := st.heap.reusableNodeCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "useNode", "()V", .ext .composer :: rest =>
      let hp' := { st.heap with reusableNodeCount := st.heap.reusableNodeCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "endNode", "()V", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ScopeUpdateScope", "updateScope", "(Lkotlin/jvm/functions/Function2;)V",
        _fn :: .ext .scopeUpdateScope :: rest =>
      let hp' := { st.heap with recomposeScopeUpdates := st.heap.recomposeScopeUpdates + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext (.callback "onBack") :: rest =>
      let hp' := { st.heap with onBackCalls := st.heap.onBackCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function2", "invoke", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .boxedInt _ :: .ext .composer :: .ext (.callback "content") :: rest =>
      let hp' := { st.heap with contentLambdaCalls := st.heap.contentLambdaCalls + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "androidx/compose/foundation/layout/WindowInsets", "getLeft",
        "(Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;)I",
        .ext (.layoutDir _) :: .ext .density :: .ext (.windowInsets w) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w.left :: rest })
    | "androidx/compose/foundation/layout/WindowInsets", "getRight",
        "(Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;)I",
        .ext (.layoutDir _) :: .ext .density :: .ext (.windowInsets w) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w.right :: rest })
    | "androidx/compose/foundation/layout/WindowInsets", "getTop",
        "(Landroidx/compose/ui/unit/Density;)I",
        .ext .density :: .ext (.windowInsets w) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w.top :: rest })
    | "androidx/compose/foundation/layout/WindowInsets", "getBottom",
        "(Landroidx/compose/ui/unit/Density;)I",
        .ext .density :: .ext (.windowInsets w) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w.bottom :: rest })
    | "com/livefront/sealedenum/SealedEnum", "getValues", "()Ljava/util/List;",
        .ext (.sealedEnum vals) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.stringList vals) :: rest })
    | "java/util/List", "size", "()I", .ext (.stringList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "java/util/List", "size", "()I", .ext (.measurableList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.measurableList xs) :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance "MeasurableIter" [("rem", .ext (.measurableList xs))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "java/util/Iterator", "hasNext", "()Z", .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "rem" with
      | some (.ext (.measurableList xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (!xs.isEmpty) :: rest })
      | _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "MeasurableIter" fields) =>
        match fields.lookup "rem" with
        | some (.ext (.measurableList ((lid, tag) :: xs))) =>
          let h' := st.jvmHeap.set addr (.instance "MeasurableIter" [("rem", .ext (.measurableList xs))])
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measurable lid tag) :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.measurable _ tag) :: .str key :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/LinkedHashMap" fields) =>
        match fields.lookup "entries" with
        | some (.ext (.measurableMap entries)) =>
          let prev : RVal := match entries.find? (fun p => p.1 == key) with
            | some (_, oldTag) => .ext (.measurable key oldTag)
            | none => .null
          let entries' := mapPutEntry entries key tag
          let h' := st.jvmHeap.set addr (.instance "java/util/LinkedHashMap" [("entries", .ext (.measurableMap entries'))])
          .inl (some { st with pc := st.pc + 1, stack := prev :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | "java/util/Map", "size", "()I", .heapRef addr :: rest =>
      match rGetField? st.jvmHeap addr "entries" with
      | some (.ext (.measurableMap entries)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat entries.length) :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/util/SealedEnumMeasurePolicy", "measure-3p2s80s",
        "(Landroidx/compose/ui/layout/MeasureScope;Ljava/util/Map;J)Landroidx/compose/ui/layout/MeasureResult;",
        cVal :: .heapRef mapAddr :: .ext .measureScope :: .ext .sealedEnumMeasurePolicy :: rest =>
      match cVal.asI64?, rGetField? st.jvmHeap mapAddr "entries" with
      | some c, some (.ext (.measurableMap entries)) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult entries.length c) :: rest })
      | _, _ => .inr none
    | _, _, _, _ => .inr none

end UiCommon.RuntimeUtilsJvmSemantics
