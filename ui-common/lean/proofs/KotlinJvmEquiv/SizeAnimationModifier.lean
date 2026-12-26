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
import Jvm.Coroutines
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 24000

/-!
# Direct JVM Bytecode Verification of `SizeAnimationModifier` Closure (6 Classes, 61 Methods)

Verifies all 61 lifted desktop JVM bytecode methods across the 6-class `SizeAnimationModifier`
closure in `:ui-common`:
1. `LayoutModifierNodeWithPassThroughIntrinsics` (6 methods)
2. `SizeAnimationModifierElement` (17 methods)
3. `SizeAnimationModifierNode` (15 methods)
4. `SizeAnimationModifierNode$AnimData` (13 methods)
5. `SizeAnimationModifierNode$animateTo$1` (5 methods)
6. `SizeAnimationModifierNode$animateTo$2$1` (5 methods)

All intra-closure calls dispatch directly to the real lifted `*_prog` bytecode via a 4-tier
acyclic hook hierarchy (`sizeAnimHooks0` -> `sizeAnimHooks1` -> `sizeAnimHooks2` -> `sizeAnimHooks3`).
Section 7 additionally proves cooperative coroutine suspend/resume/cancellation properties on
`SizeAnimationModifierNode$animateTo$2$1.invokeSuspend` and
`SizeAnimationModifierNode$animateTo$1.invokeSuspend` using `Jvm.Coroutines.runSchedule`.
-/

/-! ### Self-Contained Semantics, Pure Helpers, and 4-Tier Hooks -/

private abbrev sizeAnimClsPassThrough : String :=
  "com/alexvanyo/composelife/ui/util/LayoutModifierNodeWithPassThroughIntrinsics"
private abbrev sizeAnimClsElement : String :=
  "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement"
private abbrev sizeAnimClsNode : String :=
  "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode"
private abbrev sizeAnimClsAnimData : String :=
  "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData"
private abbrev sizeAnimClsAnimateTo1 : String :=
  "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1"
private abbrev sizeAnimClsAnimateTo21 : String :=
  "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1"
private abbrev sizeAnimClsAnimatable : String :=
  "androidx/compose/animation/core/Animatable"
private abbrev sizeAnimClsMutableState : String :=
  "androidx/compose/runtime/MutableState"

/-- Exact packed 64-bit `InvalidSize = IntSize(Int.MIN_VALUE, Int.MIN_VALUE)`. -/
private def sizeAnimInvalidSize : UInt64 := 0x8000000080000000

/-- Sign-extension of `UInt32` to `UInt64` matching JVM `i2l`. -/
private def sizeAnimSignExt32To64 (x : UInt32) : UInt64 :=
  UInt64.ofBitVec (x.toBitVec.signExtend 64)

/-- Exact packed `IntSize(w, h)` matching Compose's inline bit-packing (`i2l; iconst 32; lshl; i2l; lconst 0xFFFFFFFF; land; lor`). -/
private def sizeAnimPackIntSize (w h : UInt32) : UInt64 :=
  (sizeAnimSignExt32To64 w <<< ((32 : UInt32) &&& 63).toUInt64) ||| h.toUInt64

/-- Exact `IntSize.width` extraction matching JVM `iconst 32; lshr; l2i`. -/
private def sizeAnimUnpackW (sz : UInt64) : UInt32 :=
  (UInt64.ofBitVec (sz.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32

/-- Exact `IntSize.height` extraction matching JVM `land 0xFFFFFFFFL; l2i`. -/
private def sizeAnimUnpackH (sz : UInt64) : UInt32 :=
  (sz &&& 4294967295).toUInt32

/-- Exact `Long.hashCode` / `IntSize.hashCode-impl`. -/
private def sizeAnimLongHashCode (v : UInt64) : UInt32 :=
  (v ^^^ (v >>> 32)).toUInt32

/-- Exact Compose `IntSize.toString-impl`. -/
private def sizeAnimFormatIntSize (v : UInt64) : String :=
  s!"{Jvm.i32ToDecimalString (sizeAnimUnpackW v)} x {Jvm.i32ToDecimalString (sizeAnimUnpackH v)}"

/-- Minimal domain extension values for the 6-class `SizeAnimationModifier` closure. -/
private inductive SizeAnimExt where
  | unitObj
  | coroutineSuspended
  | cancelEx
  | resultFailure (ex : SizeAnimExt)
  | intSizeCompanion
  | intSizeConverter
  | boxedIntSize (bits : UInt64)
  | animSpec (id : UInt32)
  | snapSpec (delay : UInt32)
  | alignment (id : UInt32)
  | listener (id : UInt32)
  | intrinsicMeasureScope
  | intrinsicMeasurable (id : UInt32)
  | measureScope (id : UInt32)
  | measurable (id : UInt32)
  | placeable (id : UInt32) (w h : UInt32)
  | placementLambda (placeableId : UInt32) (nodeAddr : Nat) (w h : UInt32) (scopeId : UInt32)
  | measureResult (w h : UInt32) (placementLambda : SizeAnimExt)
  | placementScope (id : UInt32)
  | layoutDirection (id : UInt32)
  | inspectorInfo (id : UInt32)
  | valueElementSeq (id : UInt32)
  | coroutineScope (id : UInt32)
  | job (id : Nat)
  | continuation (id : UInt32)
  | endReasonFinished
  | endReasonBoundReached
  | animState (valBits : UInt64)
  | animResult (finished : Bool) (endBits : UInt64)
  deriving Inhabited

private abbrev SizeAnimVal := Jvm.JvmVal SizeAnimExt

/-- Domain heap tracking Compose layout, inspection, animation, and coroutine side effects. -/
private structure SizeAnimHeap where
  minWFn : UInt32 → UInt32 → UInt32 := fun _ h => h
  minHFn : UInt32 → UInt32 → UInt32 := fun _ w => w
  maxWFn : UInt32 → UInt32 → UInt32 := fun _ h => h
  maxHFn : UInt32 → UInt32 → UInt32 := fun _ w => w
  defaultConstraints : UInt64 := 0
  constrainFn : UInt64 → UInt64 → UInt64 := fun _ sz => sz
  alignFn : UInt32 → UInt64 → UInt64 → UInt32 → UInt64 := fun _ _ _ _ => 0
  isLookingAhead : Bool := false
  layoutDirectionId : UInt32 := 0
  measuredW : UInt32 := 0
  measuredH : UInt32 := 0
  lastMeasuredConstraints : Option UInt64 := none
  superOnAttachCalls : Nat := 0
  inspectorName : Option String := none
  inspectorProps : List (String × SizeAnimVal) := []
  placedItems : List (UInt32 × UInt32 × UInt64) := []
  launchedBlocks : List Nat := []
  stopSuspends : Bool := false
  stopCalls : Nat := 0
  animateToSuspends : Bool := false
  animateToCalls : Nat := 0
  lastAnimateToTarget : Option UInt64 := none
  animEndFinished : Bool := true
  animEndBits : UInt64 := 0
  listenerCalls : List (UInt32 × UInt64 × UInt64) := []
  deriving Inhabited

private abbrev SizeAnimState := Jvm.JvmState SizeAnimExt SizeAnimHeap

private def sizeAnimInitState (slots : List (Nat × SizeAnimVal))
    (hp : SizeAnimHeap := {}) (jh : Jvm.JvmHeap SizeAnimExt := {}) : SizeAnimState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def sizeAnimBeqExt : SizeAnimExt → SizeAnimExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .cancelEx, .cancelEx => true
  | .endReasonFinished, .endReasonFinished => true
  | .endReasonBoundReached, .endReasonBoundReached => true
  | .animSpec a, .animSpec b => a == b
  | .snapSpec a, .snapSpec b => a == b
  | .alignment a, .alignment b => a == b
  | .listener a, .listener b => a == b
  | .boxedIntSize a, .boxedIntSize b => a == b
  | _, _ => false

private def sizeAnimBeqRefExt : SizeAnimExt → SizeAnimExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ | _, .coroutineSuspended => some false
  | .endReasonFinished, .endReasonFinished => some true
  | .endReasonFinished, .endReasonBoundReached
  | .endReasonBoundReached, .endReasonFinished => some false
  | .endReasonBoundReached, .endReasonBoundReached => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def sizeAnimExtDisjointFromHeap : SizeAnimExt → Bool
  | .coroutineSuspended => true
  | .endReasonFinished => true
  | .endReasonBoundReached => true
  | _ => false

private def sizeAnimAreEqual : SizeAnimVal → SizeAnimVal → Bool
  | .null, .null => true
  | .null, _ | _, .null => false
  | .heapRef a, .heapRef b => a == b
  | .str a, .str b => a == b
  | .ext a, .ext b => sizeAnimBeqExt a b
  | _, _ => false

private def sizeAnimIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
      "com/alexvanyo/composelife/ui/util/LayoutModifierNodeWithPassThroughIntrinsics"
  | "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
      "androidx/compose/ui/Modifier$Node"
  | "com/alexvanyo/composelife/ui/util/LayoutModifierNodeWithPassThroughIntrinsics",
      "androidx/compose/ui/Modifier$Node"
  | "androidx/compose/runtime/MutableState",
      "androidx/compose/runtime/State"
  | "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1",
      "kotlin/jvm/functions/Function2"
  | "java/util/concurrent/CancellationException", "java/lang/Exception"
  | "java/util/concurrent/CancellationException", "java/lang/RuntimeException"
  | "java/util/concurrent/CancellationException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def sizeAnimCheckInstanceOf (cls : String) (v : SizeAnimVal) : Bool :=
  match cls, v with
  | "androidx/compose/animation/core/SnapSpec", .ext (.snapSpec _) => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def sizeAnimCheckCast (cls : String) (v : SizeAnimVal) : Option SizeAnimVal :=
  match cls, v with
  | "androidx/compose/animation/core/AnimationSpec", .ext (.animSpec _) => some v
  | "androidx/compose/animation/core/AnimationSpec", .ext (.snapSpec _) => some v
  | "androidx/compose/animation/core/SnapSpec", .ext (.snapSpec _) => some v
  | "androidx/compose/ui/unit/IntSize", .ext (.boxedIntSize _) => some v
  | "androidx/compose/animation/core/AnimationResult", .ext (.animResult _ _) => some v
  | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.listener _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def sizeAnimHashExt : SizeAnimExt → UInt32
  | .animSpec id => id
  | .snapSpec d => d + 1000
  | .alignment id => id
  | .listener id => id
  | _ => 0

private def sizeAnimFormatConcat (_jh : Jvm.JvmHeap SizeAnimExt) (_hp : SizeAnimHeap) :
    SizeAnimVal → Option String
  | .ext (.animSpec id) => some s!"AnimSpec({id.toNat})"
  | .ext (.snapSpec d) => some s!"SnapSpec({d.toNat})"
  | .ext (.alignment id) => some s!"Alignment({id.toNat})"
  | .ext (.listener id) => some s!"Listener({id.toNat})"
  | .heapRef addr => some s!"Animatable@{addr}"
  | _ => none

private def sizeAnimExtractFailure? : SizeAnimVal → Option SizeAnimVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-- Helper to invoke a lifted void method and propagate `jvmHeap` and `heap`. -/
private def sizeAnimCallVoid (hooks : Jvm.JvmHooks SizeAnimExt SizeAnimHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × SizeAnimVal))
    (st : SizeAnimState) (rest : List SizeAnimVal) :
    Option (Option SizeAnimState ⊕ Option SizeAnimVal) :=
  let subSt := sizeAnimInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

/-- Helper to invoke a lifted value-returning method and push its return value. -/
private def sizeAnimCallVal (hooks : Jvm.JvmHooks SizeAnimExt SizeAnimHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × SizeAnimVal))
    (st : SizeAnimState) (rest : List SizeAnimVal) :
    Option (Option SizeAnimState ⊕ Option SizeAnimVal) :=
  let subSt := sizeAnimInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

/-- Parameterized hook builder with fast method-name-first dispatch. -/
private def sizeAnimMkHooks
    (runInvokeSpecial : SizeAnimState → String → String → String →
      Option (Option SizeAnimState ⊕ Option SizeAnimVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : SizeAnimState → String → String → String →
      Option (Option SizeAnimState ⊕ Option SizeAnimVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks SizeAnimExt SizeAnimHeap where
  beqExt := sizeAnimBeqExt
  beqRefExt := sizeAnimBeqRefExt
  extDisjointFromHeap := sizeAnimExtDisjointFromHeap
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := sizeAnimIsSubtypeOf
  checkInstanceOf := sizeAnimCheckInstanceOf
  checkCast := sizeAnimCheckCast
  formatConcatArgExt := sizeAnimFormatConcat
  resolveStatic st cls field _desc :=
    match field, cls with
    | "INSTANCE", "kotlin/Unit" => some (.ext .unitObj)
    | "Companion", "androidx/compose/ui/unit/IntSize" => some (.ext .intSizeCompanion)
    | "Finished", "androidx/compose/animation/core/AnimationEndReason" =>
      some (.ext .endReasonFinished)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      Jvm.stepInvokeDynamicPopN st 5 fun captured =>
        match captured with
        | [.ext (.measureScope sid), .i32 h, .i32 w, .heapRef nodeAddr, .ext (.placeable pid _ _)] =>
          .ext (.placementLambda pid nodeAddr w h sid)
        | _ => .ext (.placementLambda 0 0 0 0 0)
    else
      .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match method, cls, st.stack with
      | "<init>", "java/lang/Object", _ :: rest
      | "<init>", "androidx/compose/ui/Modifier$Node", _ :: rest
      | "<init>", "androidx/compose/ui/node/ModifierNodeElement", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "<init>", "kotlin/coroutines/jvm/internal/SuspendLambda",
          cont :: .i32 arity :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "label" (.i32 0)
        let jh2 := jh1.writeField addr "arity" (.i32 arity)
        let jh3 := jh2.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh3 })
      | "<init>", "java/lang/IllegalStateException",
          .str msg :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.setFast addr (.instance cls [("message", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | "<init>", "androidx/compose/animation/core/Animatable",
          _marker :: _mask :: _label :: visThresh :: _conv :: initVal :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.setFast addr (.instance sizeAnimClsAnimatable [
          ("value", initVal),
          ("targetValue", initVal),
          ("isRunning", .i32 0),
          ("visibilityThreshold", visThresh),
          ("hash", .i32 addr.toUInt32)
        ])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | "onAttach", "com/alexvanyo/composelife/ui/util/LayoutModifierNodeWithPassThroughIntrinsics",
          .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with superOnAttachCalls := st.heap.superOnAttachCalls + 1 } })
      | _, _, _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match method, st.stack with
      | "checkNotNullParameter", .str _ :: v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | "areEqual", b :: a :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .i32 (if sizeAnimAreEqual a b then 1 else 0) :: rest })
      | "constructor-impl", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | "box-impl", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntSize bits) :: rest })
      | "equals-impl0", .i64 b :: .i64 a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
      | "hashCode-impl", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (sizeAnimLongHashCode v) :: rest })
      | "toString-impl", .i64 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (sizeAnimFormatIntSize v) :: rest })
      | "getInvalidSize", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 sizeAnimInvalidSize :: rest })
      | "isValid-ozmzZPI", .i64 sz :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .i32 (if sz == sizeAnimInvalidSize then 0 else 1) :: rest })
      | "Constraints$default", _marker :: _mask :: _maxH :: _minH :: _maxW :: _minW :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.defaultConstraints :: rest })
      | "constrain-4WqzIAM", .i64 sz :: .i64 c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.constrainFn c sz) :: rest })
      | "mutableStateOf$default", _marker :: _mask :: _policy :: initVal :: rest =>
        let (addr, h') := st.jvmHeap.allocFast (.instance sizeAnimClsMutableState [("value", initVal)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "getVectorConverter", .ext .intSizeCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .intSizeConverter :: rest })
      | "layout$default", _marker :: _mask :: .ext lam :: _lines :: .i32 h :: .i32 w ::
          .ext (.measureScope _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h lam) :: rest })
      | "getSize", .ext (.placeable _ w h) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (sizeAnimPackIntSize w h) :: rest })
      | "place-70tqf50$default", _marker :: _mask :: .f32 _ :: .i64 off ::
          .ext (.placeable pid _ _) :: .ext (.placementScope sid) :: rest =>
        let hp' := { st.heap with placedItems := st.heap.placedItems ++ [(sid, pid, off)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "launch$default", _marker :: _mask :: .heapRef blkAddr :: _start :: _ctx ::
          .ext (.coroutineScope _) :: rest =>
        let hp' := { st.heap with launchedBlocks := st.heap.launchedBlocks ++ [blkAddr] }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.job blkAddr) :: rest, heap := hp' })
      | "animateTo$default", _marker :: _mask :: _cont :: _block :: _initVel :: _spec ::
          .ext (.boxedIntSize tgtBits) :: .heapRef _animAddr :: rest =>
        let hp' := { st.heap with
          animateToCalls := st.heap.animateToCalls + 1
          lastAnimateToTarget := some tgtBits }
        let ret :=
          if st.heap.animateToSuspends then .ext .coroutineSuspended
          else .ext (.animResult st.heap.animEndFinished st.heap.animEndBits)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _ =>
        let _ := cls
        .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match method, st.stack with
      | "hashCode", .ext e :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (sizeAnimHashExt e) :: rest })
      | "hashCode", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "hash" with
        | some (.i32 h) => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
        | _ => .inl (some { st with pc := st.pc + 1, stack := .i32 addr.toUInt32 :: rest })
      | "setName", .str nm :: .ext (.inspectorInfo _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with inspectorName := some nm } })
      | "getProperties", .ext (.inspectorInfo id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valueElementSeq id) :: rest })
      | "set", v :: .str k :: .ext (.valueElementSeq _) :: rest =>
        let hp' := { st.heap with inspectorProps := st.heap.inspectorProps ++ [(k, v)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | "getWidth", .ext (.placeable _ w _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
      | "getHeight", .ext (.placeable _ _ h) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | "getDelay", .ext (.snapSpec d) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 d :: rest })
      | "isRunning", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "isRunning" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "getTargetValue", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "targetValue" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "getValue", .heapRef addr :: rest =>
        match st.jvmHeap.readField? (.heapRef addr) "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | "getValue", .ext (.animState bits) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntSize bits) :: rest })
      | "unbox-impl", .ext (.boxedIntSize bits) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | "getCoroutineScope", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineScope 0) :: rest })
      | "stop", _cont :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "isRunning" (.i32 0)
        let hp' := { st.heap with stopCalls := st.heap.stopCalls + 1 }
        let ret := if st.heap.stopSuspends then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := jh', heap := hp' })
      | "getEndReason", .ext (.animResult fin _) :: rest =>
        let r := if fin then SizeAnimExt.endReasonFinished else SizeAnimExt.endReasonBoundReached
        .inl (some { st with pc := st.pc + 1, stack := .ext r :: rest })
      | "getEndState", .ext (.animResult _ bits) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.animState bits) :: rest })
      | _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "minIntrinsicWidth", .i32 h :: .ext (.intrinsicMeasurable id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.minWFn id h) :: rest })
    | "minIntrinsicHeight", .i32 w :: .ext (.intrinsicMeasurable id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.minHFn id w) :: rest })
    | "maxIntrinsicWidth", .i32 h :: .ext (.intrinsicMeasurable id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxWFn id h) :: rest })
    | "maxIntrinsicHeight", .i32 w :: .ext (.intrinsicMeasurable id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.maxHFn id w) :: rest })
    | "getValue", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "setValue", v :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.writeField addr "value" v
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "isLookingAhead", .ext (.measureScope _) :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .i32 (if st.heap.isLookingAhead then 1 else 0) :: rest })
    | "getLayoutDirection", .ext (.measureScope _) :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .ext (.layoutDirection st.heap.layoutDirectionId) :: rest })
    | "measure-BRTryo0", .i64 c :: .ext (.measurable mid) :: rest =>
      let hp' := { st.heap with lastMeasuredConstraints := some c }
      .inl (some { st with pc := st.pc + 1,
                           stack := .ext (.placeable mid st.heap.measuredW st.heap.measuredH) :: rest,
                           heap := hp' })
    | "align-KFBX0sM", .ext (.layoutDirection dir) :: .i64 space :: .i64 sz ::
        .ext (.alignment aid) :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .i64 (st.heap.alignFn aid sz space dir) :: rest })
    | "invoke", .ext (.boxedIntSize endBits) :: .ext (.boxedIntSize startBits) ::
        .ext (.listener lid) :: rest =>
      let hp' := { st.heap with listenerCalls := st.heap.listenerCalls ++ [(lid, startBits, endBits)] }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | _, _ => .inr none

/-- Tier 0 hooks: leaf methods and external Compose/Kotlin runtime calls. -/
private def sizeAnimHooks0 : Jvm.JvmHooks SizeAnimExt SizeAnimHeap := sizeAnimMkHooks

/-- Tier 1 hooks: dispatches direct intra-closure calls to Tier 0 lifted programs. -/
private def sizeAnimHooks1 : Jvm.JvmHooks SizeAnimExt SizeAnimHeap :=
  sizeAnimMkHooks
    (runInvokeSpecial := fun st cls method _desc =>
      match method, cls, st.stack with
      | "<init>", "com/alexvanyo/composelife/ui/util/LayoutModifierNodeWithPassThroughIntrinsics",
          recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 10 LayoutModifierNodeWithPassThroughIntrinsics_init_prog
          [(0, recv)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement",
          lis :: al :: spec :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 25 SizeAnimationModifierElement_init_prog
          [(0, recv), (1, spec), (2, al), (3, lis)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          .i64 sz :: anim :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 20 SizeAnimationModifierNode_AnimData_init_prog
          [(0, recv), (1, anim), (2, .i64 sz)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1",
          cont :: oldData :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 20 SizeAnimationModifierNode_animateTo_1_init_prog
          [(0, recv), (1, oldData), (2, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1",
          cont :: node :: spec :: .i64 tgt :: runData :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 30 SizeAnimationModifierNode_animateTo_2_1_init_prog
          [(0, recv), (1, runData), (2, .i64 tgt), (4, spec), (5, node), (6, cont)] st rest
      | _, _, _ => none)
    (runInvokeVirtual := fun st cls method _desc =>
      match method, cls, st.stack with
      | "setAnimationSpec", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          spec :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 15 SizeAnimationModifierNode_setAnimationSpec_prog
          [(0, recv), (1, spec)] st rest
      | "setListener", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          lis :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 15 SizeAnimationModifierNode_setListener_prog
          [(0, recv), (1, lis)] st rest
      | "getListener", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          recv :: rest =>
        sizeAnimCallVal sizeAnimHooks0 15 SizeAnimationModifierNode_getListener_prog
          [(0, recv)] st rest
      | "getAnimData", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          recv :: rest =>
        sizeAnimCallVal sizeAnimHooks0 25 SizeAnimationModifierNode_getAnimData_prog
          [(0, recv)] st rest
      | "setAnimData", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          ad :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 25 SizeAnimationModifierNode_setAnimData_prog
          [(0, recv), (1, ad)] st rest
      | "getAnim", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          recv :: rest =>
        sizeAnimCallVal sizeAnimHooks0 15 SizeAnimationModifierNode_AnimData_getAnim_prog
          [(0, recv)] st rest
      | "getStartSize-YbymL2g", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          recv :: rest =>
        sizeAnimCallVal sizeAnimHooks0 15 SizeAnimationModifierNode_AnimData_getStartSize_prog
          [(0, recv)] st rest
      | "setStartSize-ozmzZPI", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          .i64 sz :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 15 SizeAnimationModifierNode_AnimData_setStartSize_prog
          [(0, recv), (1, .i64 sz)] st rest
      | _, _, _ => none)

/-- Tier 2 hooks: dispatches intra-closure calls to Tier 1 and Tier 0 lifted programs. -/
private def sizeAnimHooks2 : Jvm.JvmHooks SizeAnimExt SizeAnimHeap :=
  sizeAnimMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match method, cls, desc, st.stack with
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          "(Landroidx/compose/animation/core/AnimationSpec;Landroidx/compose/ui/Alignment;Lkotlin/jvm/functions/Function2;)V",
          lis :: al :: spec :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks1 50 SizeAnimationModifierNode_init_prog
          [(0, recv), (1, spec), (2, al), (3, lis)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          "(Landroidx/compose/animation/core/Animatable;JLkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _marker :: .i64 sz :: anim :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks1 25 SizeAnimationModifierNode_AnimData_init_1_prog
          [(0, recv), (1, anim), (2, .i64 sz)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1",
          _, cont :: oldData :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 20 SizeAnimationModifierNode_animateTo_1_init_prog
          [(0, recv), (1, oldData), (2, cont)] st rest
      | "<init>", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1",
          _, cont :: node :: spec :: .i64 tgt :: runData :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 30 SizeAnimationModifierNode_animateTo_2_1_init_prog
          [(0, recv), (1, runData), (2, .i64 tgt), (4, spec), (5, node), (6, cont)] st rest
      | _, _, _, _ => none)
    (runInvokeVirtual := fun st cls method _desc =>
      match method, cls, st.stack with
      | "copy", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement",
          lis :: al :: spec :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks1 30 SizeAnimationModifierElement_copy_prog
          [(0, recv), (1, spec), (2, al), (3, lis)] st rest
      | "update", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement",
          node :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks1 30 SizeAnimationModifierElement_update_prog
          [(0, recv), (1, node)] st rest
      | "getAnimData", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          recv :: rest =>
        sizeAnimCallVal sizeAnimHooks0 25 SizeAnimationModifierNode_getAnimData_prog
          [(0, recv)] st rest
      | "setAnimData", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          ad :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 25 SizeAnimationModifierNode_setAnimData_prog
          [(0, recv), (1, ad)] st rest
      | "getAnim", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          recv :: rest =>
        sizeAnimCallVal sizeAnimHooks0 15 SizeAnimationModifierNode_AnimData_getAnim_prog
          [(0, recv)] st rest
      | "setStartSize-ozmzZPI", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          .i64 sz :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 15 SizeAnimationModifierNode_AnimData_setStartSize_prog
          [(0, recv), (1, .i64 sz)] st rest
      | "create", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1",
          cont :: obj :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks1 25 SizeAnimationModifierNode_animateTo_1_create_prog
          [(0, recv), (1, obj), (2, cont)] st rest
      | "invokeSuspend", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1",
          res :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks1 50 SizeAnimationModifierNode_animateTo_1_invokeSuspend_prog
          [(0, recv), (1, res)] st rest
      | "create", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1",
          cont :: obj :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks1 30 SizeAnimationModifierNode_animateTo_2_1_create_prog
          [(0, recv), (1, obj), (2, cont)] st rest
      | "invokeSuspend", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1",
          res :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks1 80 SizeAnimationModifierNode_animateTo_2_1_invokeSuspend_prog
          [(0, recv), (1, res)] st rest
      | _, _, _ => none)

/-- Tier 3 hooks: dispatches intra-closure calls to Tier 2, Tier 1, and Tier 0 lifted programs. -/
private def sizeAnimHooks3 : Jvm.JvmHooks SizeAnimExt SizeAnimHeap :=
  sizeAnimMkHooks
    (runInvokeSpecial := fun st cls method _desc =>
      match method, cls, st.stack with
      | "setLookaheadConstraints-BRTryo0",
          "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          .i64 c :: recv :: rest =>
        sizeAnimCallVoid sizeAnimHooks0 20 SizeAnimationModifierNode_setLookaheadConstraints_prog
          [(0, recv), (1, .i64 c)] st rest
      | "targetConstraints-ZezNO4M",
          "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          .i64 c :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks0 20 SizeAnimationModifierNode_targetConstraints_prog
          [(0, recv), (1, .i64 c)] st rest
      | _, _, _ => none)
    (runInvokeVirtual := fun st cls method _desc =>
      match method, cls, st.stack with
      | "create", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierElement",
          recv :: rest =>
        sizeAnimCallVal sizeAnimHooks2 35 SizeAnimationModifierElement_create_prog
          [(0, recv)] st rest
      | "copy-O0kMr_c", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$AnimData",
          .i64 sz :: anim :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks2 30 SizeAnimationModifierNode_AnimData_copy_prog
          [(0, recv), (1, anim), (2, .i64 sz)] st rest
      | "animateTo-mzRDjE0", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode",
          .i64 tgt :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog
          [(0, recv), (1, .i64 tgt)] st rest
      | "invoke", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$1",
          cont :: scope :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks2 30 SizeAnimationModifierNode_animateTo_1_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | "invoke", "com/alexvanyo/composelife/ui/util/SizeAnimationModifierNode$animateTo$2$1",
          cont :: scope :: recv :: rest =>
        sizeAnimCallVal sizeAnimHooks2 30 SizeAnimationModifierNode_animateTo_2_1_invoke_prog
          [(0, recv), (1, scope), (2, cont)] st rest
      | _, _, _ => none)

/-! ### Section 1: `LayoutModifierNodeWithPassThroughIntrinsics` (6 methods) -/

theorem layoutModifierNodeWithPassThroughIntrinsics_init_and_clinit_equiv
    (stableVal : UInt32) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsPassThrough []]
        statics := [("androidx/compose/ui/Modifier$Node", "$stable", .i32 stableVal)] }
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 10 LayoutModifierNodeWithPassThroughIntrinsics_init_prog
        (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 10 LayoutModifierNodeWithPassThroughIntrinsics_clinit_prog
        (sizeAnimInitState [] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? sizeAnimClsPassThrough "$stable" = some (.i32 stableVal)) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

theorem layoutModifierNodeWithPassThroughIntrinsics_intrinsics_equiv
    (mid dim : UInt32) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt := { objects := #[.instance sizeAnimClsPassThrough []] }
    let slots := [(0, .heapRef 0), (1, .ext .intrinsicMeasureScope),
                  (2, .ext (.intrinsicMeasurable mid)), (3, .i32 dim)]
    Jvm.runJvm sizeAnimHooks0 20 LayoutModifierNodeWithPassThroughIntrinsics_minIntrinsicWidth_prog
      (sizeAnimInitState slots hp jh0) = some (.i32 (hp.minWFn mid dim)) ∧
    Jvm.runJvm sizeAnimHooks0 20 LayoutModifierNodeWithPassThroughIntrinsics_minIntrinsicHeight_prog
      (sizeAnimInitState slots hp jh0) = some (.i32 (hp.minHFn mid dim)) ∧
    Jvm.runJvm sizeAnimHooks0 20 LayoutModifierNodeWithPassThroughIntrinsics_maxIntrinsicWidth_prog
      (sizeAnimInitState slots hp jh0) = some (.i32 (hp.maxWFn mid dim)) ∧
    Jvm.runJvm sizeAnimHooks0 20 LayoutModifierNodeWithPassThroughIntrinsics_maxIntrinsicHeight_prog
      (sizeAnimInitState slots hp jh0) = some (.i32 (hp.maxHFn mid dim)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

/-! ### Section 2: `SizeAnimationModifierElement` (17 methods) -/

theorem sizeAnimationModifierElement_init_getters_components_equiv
    (specId alId lisId : UInt32) (hasLis : Bool) (hp : SizeAnimHeap) :
    let lisVal : SizeAnimVal := if hasLis then .ext (.listener lisId) else .null
    let jhBlank : Jvm.JvmHeap SizeAnimExt := { objects := #[.instance sizeAnimClsElement []] }
    let jhInit : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsElement [
          ("animationSpec", .ext (.animSpec specId)),
          ("alignment", .ext (.alignment alId)),
          ("finishedListener", lisVal)]] }
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 25 SizeAnimationModifierElement_init_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.animSpec specId)), (2, .ext (.alignment alId)), (3, lisVal)]
          hp jhBlank) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "animationSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "alignment" = some (.ext (.alignment alId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "finishedListener" = some lisVal) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierElement_getAnimationSpec_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.ext (.animSpec specId)) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierElement_getAlignment_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.ext (.alignment alId)) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierElement_getFinishedListener_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some lisVal ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierElement_component1_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.ext (.animSpec specId)) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierElement_component2_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.ext (.alignment alId)) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierElement_component3_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some lisVal := by
  cases hasLis <;> refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
                           by jvm_prove, by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierElement_create_and_bridge_equiv
    (specId alId lisId : UInt32) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsElement [
          ("animationSpec", .ext (.animSpec specId)),
          ("alignment", .ext (.alignment alId)),
          ("finishedListener", .ext (.listener lisId))]] }
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 35 SizeAnimationModifierElement_create_prog
        (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "animationSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "alignment" = some (.ext (.alignment alId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "listener" = some (.ext (.listener lisId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "lookaheadSize" = some (.i64 sizeAnimInvalidSize) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "lookaheadConstraints" = some (.i64 hp.defaultConstraints)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks3 20 SizeAnimationModifierElement_create_1_prog
        (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "animationSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "alignment" = some (.ext (.alignment alId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "listener" = some (.ext (.listener lisId))) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierElement_update_and_bridge_equiv
    (oldSpec newSpec oldAl newAl oldLis newLis : UInt32) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsElement [
            ("animationSpec", .ext (.animSpec newSpec)),
            ("alignment", .ext (.alignment newAl)),
            ("finishedListener", .ext (.listener newLis))],
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec oldSpec)),
            ("alignment", .ext (.alignment oldAl)),
            ("listener", .ext (.listener oldLis))]] }
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 30 SizeAnimationModifierElement_update_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "animationSpec" = some (.ext (.animSpec newSpec)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "alignment" = some (.ext (.alignment oldAl)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "listener" = some (.ext (.listener newLis))) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 20 SizeAnimationModifierElement_update_1_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "animationSpec" = some (.ext (.animSpec newSpec)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "alignment" = some (.ext (.alignment oldAl)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "listener" = some (.ext (.listener newLis))) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierElement_inspectableProperties_equiv
    (specId alId lisId infoId : UInt32) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsElement [
          ("animationSpec", .ext (.animSpec specId)),
          ("alignment", .ext (.alignment alId)),
          ("finishedListener", .ext (.listener lisId))]] }
    ∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 30 SizeAnimationModifierElement_inspectableProperties_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext (.inspectorInfo infoId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.heap.inspectorName = some "animateContentSize" ∧
      endSt.heap.inspectorProps =
        hp.inspectorProps ++
          [("animationSpec", .ext (.animSpec specId)),
           ("finishedListener", .ext (.listener lisId))] := by
  have h : ∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 30 SizeAnimationModifierElement_inspectableProperties_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext (.inspectorInfo infoId))] hp
          { objects := #[.instance sizeAnimClsElement [
              ("animationSpec", .ext (.animSpec specId)),
              ("alignment", .ext (.alignment alId)),
              ("finishedListener", .ext (.listener lisId))]] }) =
        some (.unit, endSt) ∧
      endSt.heap.inspectorName = some "animateContentSize" ∧
      endSt.heap.inspectorProps =
        (hp.inspectorProps ++ [("animationSpec", .ext (.animSpec specId))]) ++
          [("finishedListener", .ext (.listener lisId))] := by
    jvm_prove
  rcases h with ⟨endSt, h1, h2, h3⟩
  exact ⟨endSt, h1, h2, by simpa [List.append_assoc] using h3⟩

theorem sizeAnimationModifierElement_copy_and_default_equiv
    (s0 a0 l0 s1 a1 l1 : UInt32) (useS useA useL : Bool) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsElement [
          ("animationSpec", .ext (.animSpec s0)),
          ("alignment", .ext (.alignment a0)),
          ("finishedListener", .ext (.listener l0))]] }
    let mask : UInt32 :=
      (if useS then 1 else 0) ||| (if useA then 2 else 0) ||| (if useL then 4 else 0)
    let expS := if useS then s0 else s1
    let expA := if useA then a0 else a1
    let expL := if useL then l0 else l1
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 30 SizeAnimationModifierElement_copy_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.animSpec s1)), (2, .ext (.alignment a1)),
           (3, .ext (.listener l1))] hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "animationSpec" = some (.ext (.animSpec s1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "alignment" = some (.ext (.alignment a1)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "finishedListener" = some (.ext (.listener l1))) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 45 SizeAnimationModifierElement_copy_default_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.animSpec s1)), (2, .ext (.alignment a1)),
           (3, .ext (.listener l1)), (4, .i32 mask), (5, .null)] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "animationSpec" = some (.ext (.animSpec expS)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "alignment" = some (.ext (.alignment expA)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "finishedListener" = some (.ext (.listener expL))) := by
  refine ⟨by jvm_prove, ?_⟩
  cases useS <;> cases useA <;> cases useL <;> jvm_prove

theorem sizeAnimationModifierElement_toString_and_hashCode_equiv
    (specId alId lisId : UInt32) (hasLis : Bool) (hp : SizeAnimHeap) :
    let lisVal : SizeAnimVal := if hasLis then .ext (.listener lisId) else .null
    let lisStr : String := if hasLis then s!"Listener({lisId.toNat})" else "null"
    let lisHash : UInt32 := if hasLis then lisId else 0
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsElement [
          ("animationSpec", .ext (.animSpec specId)),
          ("alignment", .ext (.alignment alId)),
          ("finishedListener", lisVal)]] }
    Jvm.runJvm sizeAnimHooks0 15 SizeAnimationModifierElement_toString_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) =
      some (.str s!"SizeAnimationModifierElement(animationSpec=AnimSpec({specId.toNat}), alignment=Alignment({alId.toNat}), finishedListener={lisStr})") ∧
    Jvm.runJvm sizeAnimHooks0 35 SizeAnimationModifierElement_hashCode_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) =
      some (.i32 (((specId * 31) + alId) * 31 + lisHash)) := by
  cases hasLis
  · refine ⟨?_, by jvm_prove⟩
    have h :
        Jvm.runJvm sizeAnimHooks0 15 SizeAnimationModifierElement_toString_prog
          (sizeAnimInitState [(0, .heapRef 0)] hp
            { objects := #[.instance sizeAnimClsElement [
                ("animationSpec", .ext (.animSpec specId)),
                ("alignment", .ext (.alignment alId)),
                ("finishedListener", .null)]] }) =
        some (.str ("SizeAnimationModifierElement(animationSpec=" ++
          ("AnimSpec(" ++ toString specId.toNat ++ ")") ++
          (", alignment=" ++ ("Alignment(" ++ toString alId.toNat ++ ")") ++
            (", finishedListener=" ++ ("null" ++ ")"))))) := by
      jvm_prove
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [h]; congr 2
    simp only [toString, String.append_assoc]
    rw [← @String.append_assoc "SizeAnimationModifierElement(animationSpec=" "AnimSpec(",
        ← @String.append_assoc ")" ", alignment=",
        ← @String.append_assoc (")" ++ ", alignment=") "Alignment(",
        ← @String.append_assoc ")" ", finishedListener="]
    rfl
  · refine ⟨?_, by jvm_prove⟩
    have h :
        Jvm.runJvm sizeAnimHooks0 15 SizeAnimationModifierElement_toString_prog
          (sizeAnimInitState [(0, .heapRef 0)] hp
            { objects := #[.instance sizeAnimClsElement [
                ("animationSpec", .ext (.animSpec specId)),
                ("alignment", .ext (.alignment alId)),
                ("finishedListener", .ext (.listener lisId))]] }) =
        some (.str ("SizeAnimationModifierElement(animationSpec=" ++
          ("AnimSpec(" ++ toString specId.toNat ++ ")") ++
          (", alignment=" ++ ("Alignment(" ++ toString alId.toNat ++ ")") ++
            (", finishedListener=" ++ (("Listener(" ++ toString lisId.toNat ++ ")") ++ ")"))))) := by
      jvm_prove
    simp only [↓reduceIte]
    rw [h]; congr 2
    simp only [toString, String.append_assoc]
    rw [← @String.append_assoc "SizeAnimationModifierElement(animationSpec=" "AnimSpec(",
        ← @String.append_assoc ")" ", alignment=",
        ← @String.append_assoc (")" ++ ", alignment=") "Alignment(",
        ← @String.append_assoc ")" ", finishedListener="]
    rfl

private theorem sizeAnim_u32_beq_add_one (x : UInt32) : (x == x + 1) = false := by
  change decide (x = x + 1) = false
  rw [decide_eq_false_iff_not]
  intro h
  have hnat : x.toNat = (x + 1).toNat := congrArg UInt32.toNat h
  rw [UInt32.toNat_add, UInt32.toNat_one] at hnat
  have hlt := x.toNat_lt
  omega

private theorem sizeAnim_u64_beq_add_one (x : UInt64) : (x == x + 1) = false := by
  change decide (x = x + 1) = false
  rw [decide_eq_false_iff_not]
  intro h
  have hnat : x.toNat = (x + 1).toNat := congrArg UInt64.toNat h
  rw [UInt64.toNat_add, UInt64.toNat_one] at hnat
  have hlt := x.toNat_lt
  omega

private theorem sizeAnim_u64_add_one_beq (x : UInt64) : (x + 1 == x) = false := by
  change decide (x + 1 = x) = false
  rw [decide_eq_false_iff_not]
  intro h
  have hnat : (x + 1).toNat = x.toNat := congrArg UInt64.toNat h
  rw [UInt64.toNat_add, UInt64.toNat_one] at hnat
  have hlt := x.toNat_lt
  omega

private theorem sizeAnim_step_areEqual_ext {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {e1 e2 : SizeAnimExt} {s : List SizeAnimVal} {locs : Nat → SizeAnimVal}
    {jh : Jvm.JvmHeap SizeAnimExt} {hp : SizeAnimHeap}
    (he1 : sizeAnimBeqExt e1 e1 = true) (he2 : sizeAnimBeqExt e2 e2 = true) :
    Jvm.runJvmResFast sizeAnimHooks0 (f + 1) prog pc
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
      ⟨pc, .ext e2 :: .ext e1 :: s, locs, jh, hp⟩ =
    Jvm.runJvmResFast sizeAnimHooks0 f prog (pc + 1) rest
      ⟨pc + 1, .bool (sizeAnimBeqExt e1 e2) :: s, locs, jh, hp⟩ := by
  have hstep :
      Jvm.stepInstr sizeAnimHooks0
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z")
        ⟨pc, .ext e2 :: .ext e1 :: s, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .bool (sizeAnimBeqExt e1 e2) :: s, locs, jh, hp⟩) := by
    let nextSt : SizeAnimState :=
      ⟨pc + 1, .bool (sizeAnimBeqExt e1 e2) :: s, locs, jh, hp⟩
    change (if (sizeAnimBeqExt e1 e1 && sizeAnimBeqExt e2 e2) = true then
      Sum.inl (some nextSt) else _) = _
    rw [he1, he2]
    rfl
  rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ _ _ _ rfl (by rintro ⟨h, _⟩; cases h), hstep]
  simp only [↓reduceIte]

theorem sizeAnimationModifierElement_equals_allBranches_equiv
    (s0 a0 l0 : UInt32) (hp : SizeAnimHeap) :
    let mkEl := fun (s a l : UInt32) =>
      Jvm.HeapObj.instance sizeAnimClsElement [
        ("animationSpec", .ext (.animSpec s)),
        ("alignment", .ext (.alignment a)),
        ("finishedListener", .ext (.listener l))]
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          mkEl s0 a0 l0,
          mkEl s0 a0 l0,
          mkEl (s0 + 1) a0 l0,
          mkEl s0 (a0 + 1) l0,
          mkEl s0 a0 (l0 + 1),
          .instance sizeAnimClsNode []] }
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 50 SizeAnimationModifierElement_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 0)] hp jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 50 SizeAnimationModifierElement_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 50 SizeAnimationModifierElement_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 5)] hp jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 50 SizeAnimationModifierElement_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 50 SizeAnimationModifierElement_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 2)] hp jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 50 SizeAnimationModifierElement_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 3)] hp jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 50 SizeAnimationModifierElement_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 4)] hp jh0) = some (.i32 0, endSt)) := by
  have hs : sizeAnimBeqExt (.animSpec s0) (.animSpec s0) = true := by simp [sizeAnimBeqExt]
  have hs1 : sizeAnimBeqExt (.animSpec (s0 + 1)) (.animSpec (s0 + 1)) = true := by simp [sizeAnimBeqExt]
  have ha : sizeAnimBeqExt (.alignment a0) (.alignment a0) = true := by simp [sizeAnimBeqExt]
  have ha1 : sizeAnimBeqExt (.alignment (a0 + 1)) (.alignment (a0 + 1)) = true := by simp [sizeAnimBeqExt]
  have hl : sizeAnimBeqExt (.listener l0) (.listener l0) = true := by simp [sizeAnimBeqExt]
  have hl1 : sizeAnimBeqExt (.listener (l0 + 1)) (.listener (l0 + 1)) = true := by simp [sizeAnimBeqExt]
  have h1 : sizeAnimBeqExt (.animSpec s0) (.animSpec (s0 + 1)) = false := sizeAnim_u32_beq_add_one s0
  have h2 : sizeAnimBeqExt (.alignment a0) (.alignment (a0 + 1)) = false := sizeAnim_u32_beq_add_one a0
  have h3 : sizeAnimBeqExt (.listener l0) (.listener (l0 + 1)) = false := sizeAnim_u32_beq_add_one l0
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 36) (he1 := hs) (he2 := hs)) ?_
    simp only [hs]
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 30) (he1 := ha) (he2 := ha)) ?_
    simp only [ha]
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 24) (he1 := hl) (he2 := hl)) ?_
    simp only [hl]
    jvm_auto_step
  · jvm_to_fast
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 36) (he1 := hs) (he2 := hs1)) ?_
    simp only [h1]
    jvm_auto_step
  · jvm_to_fast
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 36) (he1 := hs) (he2 := hs)) ?_
    simp only [hs]
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 30) (he1 := ha) (he2 := ha1)) ?_
    simp only [h2]
    jvm_auto_step
  · jvm_to_fast
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 36) (he1 := hs) (he2 := hs)) ?_
    simp only [hs]
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 30) (he1 := ha) (he2 := ha)) ?_
    simp only [ha]
    jvm_auto_step
    refine Eq.trans (sizeAnim_step_areEqual_ext (f := 24) (he1 := hl) (he2 := hl1)) ?_
    simp only [h3]
    jvm_auto_step

/-! ### Section 3: `SizeAnimationModifierNode` (15 methods) -/

theorem sizeAnimationModifierNode_init_and_default_equiv
    (specId alId lisId : UInt32) (useDefaultLis : Bool) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt := { objects := #[.instance sizeAnimClsNode []] }
    let mask : UInt32 := if useDefaultLis then 4 else 0
    let expLis : SizeAnimVal := if useDefaultLis then .null else .ext (.listener lisId)
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 50 SizeAnimationModifierNode_init_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.animSpec specId)), (2, .ext (.alignment alId)),
           (3, .ext (.listener lisId))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "animationSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "alignment" = some (.ext (.alignment alId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "listener" = some (.ext (.listener lisId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadSize" = some (.i64 sizeAnimInvalidSize) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadConstraints" = some (.i64 hp.defaultConstraints) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "animData$delegate" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some .null) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 30 SizeAnimationModifierNode_init_1_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.animSpec specId)), (2, .ext (.alignment alId)),
           (3, .ext (.listener lisId)), (4, .i32 mask), (5, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "animationSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "alignment" = some (.ext (.alignment alId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "listener" = some expLis) := by
  refine ⟨by jvm_prove, ?_⟩
  cases useDefaultLis <;> jvm_prove

theorem sizeAnimationModifierNode_properties_and_lifecycle_equiv
    (spec0 spec1 al0 lis0 lis1 : UInt32) (c0 c1 : UInt64) (avail : Bool) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec spec0)),
            ("alignment", .ext (.alignment al0)),
            ("listener", .ext (.listener lis0)),
            ("lookaheadSize", .i64 c0),
            ("lookaheadConstraints", .i64 c0),
            ("lookaheadConstraintsAvailable", .i32 (if avail then 1 else 0)),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .heapRef 2)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 c0)],
          .instance sizeAnimClsAnimatable [("value", .ext (.boxedIntSize c0))]] }
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierNode_getAnimationSpec_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.ext (.animSpec spec0)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 15 SizeAnimationModifierNode_setAnimationSpec_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext (.animSpec spec1))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "animationSpec" = some (.ext (.animSpec spec1))) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierNode_getAlignment_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.ext (.alignment al0)) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierNode_getListener_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.ext (.listener lis0)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 15 SizeAnimationModifierNode_setListener_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext (.listener lis1))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "listener" = some (.ext (.listener lis1))) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 15 SizeAnimationModifierNode_setLookaheadConstraints_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 c1)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadConstraints" = some (.i64 c1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadConstraintsAvailable" = some (.i32 1)) ∧
    Jvm.runJvm sizeAnimHooks0 15 SizeAnimationModifierNode_targetConstraints_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .i64 c1)] hp jh0) =
      some (.i64 (if avail then c0 else c1)) ∧
    Jvm.runJvm sizeAnimHooks0 25 SizeAnimationModifierNode_getAnimData_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.heapRef 2) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 25 SizeAnimationModifierNode_setAnimData_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some .null) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 25 SizeAnimationModifierNode_onAttach_prog
        (sizeAnimInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) ∧
      endSt.heap.superOnAttachCalls = hp.superOnAttachCalls + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadSize" = some (.i64 sizeAnimInvalidSize) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadConstraintsAvailable" = some (.i32 0)) := by
  cases avail <;>
    refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
            by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierNode_measure_lambda_1_equiv
    (pid alId sid pScopeId dirId w h pw ph : UInt32) (hp : SizeAnimHeap) :
    let hp0 : SizeAnimHeap := { hp with layoutDirectionId := dirId }
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsNode [("alignment", .ext (.alignment alId))]] }
    let expOff := hp.alignFn alId (sizeAnimPackIntSize pw ph) (sizeAnimPackIntSize w h) dirId
    ∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 45 SizeAnimationModifierNode_measure_3p2s80s_lambda_1_prog
        (sizeAnimInitState
          [(0, .ext (.placeable pid pw ph)), (1, .heapRef 0), (2, .i32 w), (3, .i32 h),
           (4, .ext (.measureScope sid)), (5, .ext (.placementScope pScopeId))] hp0 jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.placedItems = hp.placedItems ++ [(pScopeId, pid, expOff)] := by
  jvm_prove

/-- Zero-materialization C++ kernel split for `SizeAnimationModifierNode_animateTo_prog` at PC 104
(`ifne 129` on `IntSize.equals-impl0(targetSize, targetSize)`). -/
private theorem sizeAnim_animateTo_split_pc104
    {β : Type} (st0 : SizeAnimState) (targetSize : UInt64)
    (retVal : SizeAnimVal) (proj : SizeAnimState → β) (expected : β)
    (hSplit :
      ((Jvm.stepFastUntil sizeAnimHooks2 104 200 SizeAnimationModifierNode_animateTo_prog 0
          SizeAnimationModifierNode_animateTo_prog st0).bind fun (rem, instrsMid, stMid) =>
        match rem with
        | rem' + 1 =>
          (Jvm.runJvmResFast sizeAnimHooks2 rem' SizeAnimationModifierNode_animateTo_prog 129
            (SizeAnimationModifierNode_animateTo_prog.drop 129) { stMid with pc := 129, stack := [] }).map
              fun (v, endSt) => (instrsMid.head?, stMid.stack, v, proj endSt)
        | 0 => none) =
      some (some (.ifne 129), [.i32 (if targetSize == targetSize then 1 else 0)], retVal, expected)) :
    ∃ endSt,
      Jvm.runJvmResFast sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog 0
        SizeAnimationModifierNode_animateTo_prog st0 = some (retVal, endSt) ∧
      proj endSt = expected := by
  cases hU : Jvm.stepFastUntil sizeAnimHooks2 104 200 SizeAnimationModifierNode_animateTo_prog 0
      SizeAnimationModifierNode_animateTo_prog st0 with
  | none => simp [hU] at hSplit
  | some triple =>
    rcases triple with ⟨rem, instrsMid, stMid⟩
    simp only [hU, Option.bind_some] at hSplit
    cases rem with
    | zero => simp at hSplit
    | succ rem' =>
      cases hTail : Jvm.runJvmResFast sizeAnimHooks2 rem' SizeAnimationModifierNode_animateTo_prog 129
          (SizeAnimationModifierNode_animateTo_prog.drop 129) { stMid with pc := 129, stack := [] } with
      | none => simp [hTail] at hSplit
      | some res =>
        rcases res with ⟨v, endSt⟩
        simp only [hTail, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hSplit
        rcases hSplit with ⟨hHead, hStk, hV, hProj⟩
        cases instrsMid with
        | nil => simp at hHead
        | cons hd tl =>
          simp only [List.head?_cons, Option.some.injEq] at hHead
          subst hHead
          refine ⟨endSt, ?_, hProj⟩
          rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ hU]
          rw [Jvm.runJvmResFast_at_branch_cons _ _ _ _ _ _ _ rfl]
          have hStk1 : stMid.stack = [.i32 1] := by simpa [beq_self_eq_true] using hStk
          have hZ : sizeAnimHooks2.isZero? (.i32 1) = some false := rfl
          simpa only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, hStk1, hZ,
            Bool.false_eq_true, ↓reduceIte, hV] using hTail

/-- `SizeAnimationModifierNode.animateTo` initial-measurement branch (`oldData = null`):
allocates a fresh `Animatable(targetSize)` and `AnimData`, launches `$animateTo$1(null)`,
skips `$animateTo$2$1` (target already matches), updates `animData`, and returns `targetSize`. -/
theorem sizeAnimationModifierNode_animateTo_initial_equiv
    (specId : UInt32) (targetSize : UInt64) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec specId)),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 targetSize)] hp jh0) =
        some (.i64 targetSize, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "anim" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "startSize" = some (.i64 targetSize) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "value" = some (.ext (.boxedIntSize targetSize)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "targetValue" = some (.ext (.boxedIntSize targetSize)) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "visibilityThreshold" =
        some (.ext (.boxedIntSize (sizeAnimPackIntSize 1 1))) ∧
      endSt.heap.launchedBlocks = hp.launchedBlocks ++ [4] ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$oldData" = some .null := by
  dsimp only
  let jh0 : Jvm.JvmHeap SizeAnimExt :=
    { objects := #[
        .instance sizeAnimClsNode [
          ("animationSpec", .ext (.animSpec specId)),
          ("animData$delegate", .heapRef 1)],
        .instance sizeAnimClsMutableState [("value", .null)]] }
  let st0 := sizeAnimInitState [(0, .heapRef 0), (1, .i64 targetSize)] hp jh0
  let proj := fun endSt : SizeAnimState =>
    (endSt.jvmHeap.readField? (.heapRef 1) "value",
     endSt.jvmHeap.readField? (.heapRef 2) "anim",
     endSt.jvmHeap.readField? (.heapRef 2) "startSize",
     endSt.jvmHeap.readField? (.heapRef 3) "value",
     endSt.jvmHeap.readField? (.heapRef 3) "targetValue",
     endSt.jvmHeap.readField? (.heapRef 3) "visibilityThreshold",
     endSt.heap.launchedBlocks,
     endSt.jvmHeap.readField? (.heapRef 4) "$oldData")
  have ⟨endSt, hFast, hP⟩ := sizeAnim_animateTo_split_pc104 st0 targetSize (.i64 targetSize) proj
    (some (.heapRef 2), some (.heapRef 3), some (.i64 targetSize),
     some (.ext (.boxedIntSize targetSize)), some (.ext (.boxedIntSize targetSize)),
     some (.ext (.boxedIntSize (sizeAnimPackIntSize 1 1))),
     hp.launchedBlocks ++ [4], some .null)
    (by jvm_rfl)
  rcases Prod.mk.inj hP with ⟨p1, hP⟩; rcases Prod.mk.inj hP with ⟨p2, hP⟩
  rcases Prod.mk.inj hP with ⟨p3, hP⟩; rcases Prod.mk.inj hP with ⟨p4, hP⟩
  rcases Prod.mk.inj hP with ⟨p5, hP⟩; rcases Prod.mk.inj hP with ⟨p6, hP⟩
  rcases Prod.mk.inj hP with ⟨p7, p8⟩
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hFast, p1, p2, p3, p4, p5, p6, p7, p8⟩

/-- `SizeAnimationModifierNode.animateTo` synchronous-snap branch (`oldData != null`,
`SnapSpec(delay = 0)` and `oldData.anim.isRunning = true`): replaces `AnimData`, launches
`$animateTo$1(oldData)` to cancel the old animation, skips `$animateTo$2$1`, and returns `targetSize`. -/
theorem sizeAnimationModifierNode_animateTo_syncSnap_equiv
    (curVal oldTarget targetSize : UInt64) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.snapSpec 0)),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .heapRef 2)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 curVal)],
          .instance sizeAnimClsAnimatable [
            ("value", .ext (.boxedIntSize curVal)),
            ("targetValue", .ext (.boxedIntSize oldTarget)),
            ("isRunning", .i32 1)]] }
    ∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 targetSize)] hp jh0) =
        some (.i64 targetSize, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "startSize" = some (.i64 targetSize) ∧
      endSt.heap.launchedBlocks = hp.launchedBlocks ++ [6] ∧
      endSt.jvmHeap.readField? (.heapRef 6) "$oldData" = some (.heapRef 2) := by
  dsimp only
  let jh0 : Jvm.JvmHeap SizeAnimExt :=
    { objects := #[
        .instance sizeAnimClsNode [
          ("animationSpec", .ext (.snapSpec 0)),
          ("animData$delegate", .heapRef 1)],
        .instance sizeAnimClsMutableState [("value", .heapRef 2)],
        .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 curVal)],
        .instance sizeAnimClsAnimatable [
          ("value", .ext (.boxedIntSize curVal)),
          ("targetValue", .ext (.boxedIntSize oldTarget)),
          ("isRunning", .i32 1)]] }
  let st0 := sizeAnimInitState [(0, .heapRef 0), (1, .i64 targetSize)] hp jh0
  let proj := fun endSt : SizeAnimState =>
    (endSt.jvmHeap.readField? (.heapRef 1) "value",
     endSt.jvmHeap.readField? (.heapRef 4) "startSize",
     endSt.heap.launchedBlocks,
     endSt.jvmHeap.readField? (.heapRef 6) "$oldData")
  have ⟨endSt, hFast, hP⟩ := sizeAnim_animateTo_split_pc104 st0 targetSize (.i64 targetSize) proj
    (some (.heapRef 4), some (.i64 targetSize), hp.launchedBlocks ++ [6], some (.heapRef 2))
    (by jvm_rfl)
  rcases Prod.mk.inj hP with ⟨p1, hP⟩; rcases Prod.mk.inj hP with ⟨p2, hP⟩
  rcases Prod.mk.inj hP with ⟨p3, p4⟩
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hFast, p1, p2, p3, p4⟩

/-- `SizeAnimationModifierNode.animateTo` reuse branches (`oldData != null`, non-`SnapSpec`):
- When `targetSize == oldTarget`, keeps `oldData`, launches 0 coroutines, and returns `curVal`.
- When `targetSize != oldTarget`, keeps `oldData`, updates `oldData.startSize := curVal`,
  launches `$animateTo$2$1(oldData, targetSize, animSpec, this)`, and returns `curVal`. -/
theorem sizeAnimationModifierNode_animateTo_reuse_equiv
    (specId : UInt32) (curVal oldTarget oldStart : UInt64) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec specId)),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .heapRef 2)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 oldStart)],
          .instance sizeAnimClsAnimatable [
            ("value", .ext (.boxedIntSize curVal)),
            ("targetValue", .ext (.boxedIntSize oldTarget)),
            ("isRunning", .i32 0)]] }
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 oldTarget)] hp jh0) =
        some (.i64 curVal, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "startSize" = some (.i64 oldStart) ∧
      endSt.heap.launchedBlocks = hp.launchedBlocks) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 (oldTarget + 1))] hp jh0) =
        some (.i64 curVal, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "startSize" = some (.i64 curVal) ∧
      endSt.heap.launchedBlocks = hp.launchedBlocks ++ [4] ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$this_run" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$targetSize" = some (.i64 (oldTarget + 1)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$animSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "this$0" = some (.heapRef 0)) := by
  have hNe := sizeAnim_u64_add_one_beq oldTarget
  refine ⟨?_, ?_⟩
  · jvm_to_fast
    · jvm_auto_step
      simp only [beq_self_eq_true]
      jvm_auto_step
    · repeat constructor
  · jvm_to_fast
    · jvm_auto_step
      simp only [hNe]
      jvm_auto_step
    · repeat constructor

/-- `SizeAnimationModifierNode.measure` lookahead pass (`isLookingAhead = true`):
stores `lookaheadConstraints`, sets `lookaheadConstraintsAvailable = 1`, measures child with
incoming `constraints`, stores `lookaheadSize = measuredSize`, and lays out at `(w, h)`. -/
theorem sizeAnimationModifierNode_measure_lookahead_equiv
    (specId alId sid mid w h : UInt32) (constraints : UInt64) (hp : SizeAnimHeap) :
    let hp0 : SizeAnimHeap := { hp with isLookingAhead := true, measuredW := w, measuredH := h }
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec specId)),
            ("alignment", .ext (.alignment alId)),
            ("lookaheadSize", .i64 sizeAnimInvalidSize),
            ("lookaheadConstraints", .i64 0),
            ("lookaheadConstraintsAvailable", .i32 0),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .null)]] }
    let measuredSz := sizeAnimPackIntSize w h
    let outW := sizeAnimUnpackW measuredSz
    let outH := sizeAnimUnpackH measuredSz
    ∃ endSt,
      Jvm.runJvmRes sizeAnimHooks3 150 SizeAnimationModifierNode_measure_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.measureScope sid)), (2, .ext (.measurable mid)),
           (3, .i64 constraints)] hp0 jh0) =
        some (.ext (.measureResult outW outH (.placementLambda mid 0 outW outH sid)), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadConstraints" = some (.i64 constraints) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadConstraintsAvailable" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lookaheadSize" = some (.i64 measuredSz) ∧
      endSt.heap.lastMeasuredConstraints = some constraints := by
  jvm_prove

/-- Symbolic helper for `SizeAnimationModifierNode.animateTo` invoked from `measure`
when `animData` is initially `null` (100% C++ kernel via `sizeAnim_animateTo_split_pc104`). -/
private theorem sizeAnim_animateTo_initial_measure_fast
    (specId alId : UInt32) (lookaheadC targetSize : UInt64) (availI : UInt32) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec specId)),
            ("alignment", .ext (.alignment alId)),
            ("lookaheadSize", .i64 sizeAnimInvalidSize),
            ("lookaheadConstraints", .i64 lookaheadC),
            ("lookaheadConstraintsAvailable", .i32 availI),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .null)]] }
    ∃ endSt,
      Jvm.runJvmResFast sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog 0
        SizeAnimationModifierNode_animateTo_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 targetSize)] hp jh0) =
        some (.i64 targetSize, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "startSize" = some (.i64 targetSize) ∧
      endSt.heap.lastMeasuredConstraints = hp.lastMeasuredConstraints ∧
      endSt.heap.constrainFn = hp.constrainFn := by
  dsimp only
  let jh0 : Jvm.JvmHeap SizeAnimExt :=
    { objects := #[
        .instance sizeAnimClsNode [
          ("animationSpec", .ext (.animSpec specId)),
          ("alignment", .ext (.alignment alId)),
          ("lookaheadSize", .i64 sizeAnimInvalidSize),
          ("lookaheadConstraints", .i64 lookaheadC),
          ("lookaheadConstraintsAvailable", .i32 availI),
          ("animData$delegate", .heapRef 1)],
        .instance sizeAnimClsMutableState [("value", .null)]] }
  let st0 := sizeAnimInitState [(0, .heapRef 0), (1, .i64 targetSize)] hp jh0
  let proj := fun endSt : SizeAnimState =>
    (endSt.jvmHeap.readField? (.heapRef 1) "value",
     endSt.jvmHeap.readField? (.heapRef 2) "startSize",
     endSt.heap.lastMeasuredConstraints,
     endSt.heap.constrainFn)
  have ⟨endSt, hFast, hP⟩ := sizeAnim_animateTo_split_pc104 st0 targetSize (.i64 targetSize) proj
    (some (.heapRef 2), some (.i64 targetSize), hp.lastMeasuredConstraints, hp.constrainFn)
    (by jvm_rfl)
  rcases Prod.mk.inj hP with ⟨p1, hP⟩; rcases Prod.mk.inj hP with ⟨p2, hP⟩
  rcases Prod.mk.inj hP with ⟨p3, p4⟩
  exact ⟨endSt, hFast, p1, p2, p3, p4⟩

/-- Zero-materialization C++ kernel split for `SizeAnimationModifierNode_measure_prog` at PC 64
(`invokevirtual animateTo-mzRDjE0`), splicing in `hcall` for symbolic `measuredSz`. -/
private theorem sizeAnim_measure_split_pc64
    (st0 : SizeAnimState) (targetSize : UInt64) (subEnd : SizeAnimState)
    (hpSub : SizeAnimHeap) (jhSub : Jvm.JvmHeap SizeAnimExt)
    (hcall : Jvm.runJvmResFast sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog 0
        SizeAnimationModifierNode_animateTo_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 targetSize)] hpSub jhSub) =
        some (.i64 targetSize, subEnd))
    (expRet : SizeAnimVal)
    (hPre :
      ((Jvm.stepFastUntil sizeAnimHooks3 64 150 SizeAnimationModifierNode_measure_prog 0
          SizeAnimationModifierNode_measure_prog st0).bind fun (rem, instrsMid, stMid) =>
        match rem, instrsMid with
        | rem' + 1, _ :: tl =>
          (Jvm.runJvmResFast sizeAnimHooks3 rem' SizeAnimationModifierNode_measure_prog 65 tl
            { stMid with pc := 65, stack := [.i64 targetSize],
                         jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }).map
            fun (v, endSt) =>
              (instrsMid.head?, stMid.stack, stMid.jvmHeap, stMid.heap,
               v, endSt.jvmHeap, endSt.heap)
        | _, _ => none) =
      some (some (.invokevirtual sizeAnimClsNode "animateTo-mzRDjE0" "(J)J"),
            [.i64 targetSize, .heapRef 0], jhSub, hpSub,
            expRet, subEnd.jvmHeap, subEnd.heap)) :
    ∃ endSt,
      Jvm.runJvmResFast sizeAnimHooks3 150 SizeAnimationModifierNode_measure_prog 0
        SizeAnimationModifierNode_measure_prog st0 = some (expRet, endSt) ∧
      endSt.jvmHeap = subEnd.jvmHeap ∧
      endSt.heap = subEnd.heap := by
  cases hU : Jvm.stepFastUntil sizeAnimHooks3 64 150 SizeAnimationModifierNode_measure_prog 0
      SizeAnimationModifierNode_measure_prog st0 with
  | none => simp [hU] at hPre
  | some triple =>
    rcases triple with ⟨rem, instrsMid, stMid⟩
    simp only [hU, Option.bind_some] at hPre
    cases rem with
    | zero => simp at hPre
    | succ rem' =>
      cases instrsMid with
      | nil => simp at hPre
      | cons hd tl =>
        cases hTail : Jvm.runJvmResFast sizeAnimHooks3 rem' SizeAnimationModifierNode_measure_prog 65 tl
            { stMid with pc := 65, stack := [.i64 targetSize],
                         jvmHeap := subEnd.jvmHeap, heap := subEnd.heap } with
        | none => simp [hTail] at hPre
        | some res =>
          rcases res with ⟨v, endSt⟩
          simp only [hTail, Option.map_some, Option.some.injEq, Prod.mk.injEq,
            List.head?_cons] at hPre
          rcases hPre with ⟨hHd, hStk, hJh, hHp, hV, hEndJh, hEndHp⟩
          subst hHd; subst hV
          refine ⟨endSt, ?_, hEndJh, hEndHp⟩
          rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ hU]
          have hstep :
              Jvm.stepInstr sizeAnimHooks3
                (.invokevirtual sizeAnimClsNode "animateTo-mzRDjE0" "(J)J")
                { stMid with pc := 64 } =
              Sum.inl (some { stMid with pc := 65, stack := [.i64 targetSize],
                                         jvmHeap := subEnd.jvmHeap, heap := subEnd.heap }) := by
            cases stMid with
            | mk pcMid stkMid locsMid jhMid hpMid =>
              dsimp only at hStk hJh hHp ⊢
              subst hStk; subst hJh; subst hHp
              have hcv :
                  sizeAnimCallVal sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog
                    [(0, .heapRef 0), (1, .i64 targetSize)]
                    ⟨64, [.i64 targetSize, .heapRef 0], locsMid, jhMid, hpMid⟩ [] =
                  some (Sum.inl (some ({ pc := 65, stack := [.i64 targetSize], locals := locsMid,
                                         jvmHeap := subEnd.jvmHeap, heap := subEnd.heap } : SizeAnimState))) := by
                unfold sizeAnimCallVal
                dsimp only
                rw [hcall]
              change (match sizeAnimCallVal sizeAnimHooks2 200 SizeAnimationModifierNode_animateTo_prog
                  [(0, .heapRef 0), (1, .i64 targetSize)]
                  ⟨64, [.i64 targetSize, .heapRef 0], locsMid, jhMid, hpMid⟩ [] with
                | some (r : Option SizeAnimState ⊕ Option SizeAnimVal) => r
                | none => _) = _
              rw [hcv]
          rw [Jvm.runJvmResFast_step_nonbranch _ _ _ _ _ _ _ rfl (by rintro ⟨h, _⟩; cases h), hstep]
          simpa only [↓reduceIte] using hTail

/-- `SizeAnimationModifierNode.measure` approach/non-lookahead pass (`isLookingAhead = false`):
uses `targetConstraints` (`lookaheadConstraints` when available, else incoming `constraints`),
feeds `lookaheadSize` (if valid) or `measuredSize` into the real lifted `animateTo`, constrains
the result with `ConstraintsKt.constrain`, and returns the constrained `MeasureResult`. -/
theorem sizeAnimationModifierNode_measure_approach_equiv
    (specId alId sid mid w h : UInt32) (constraints lookaheadC : UInt64)
    (avail hasValidLookahead : Bool) (hp : SizeAnimHeap) :
    let hp0 : SizeAnimHeap := { hp with isLookingAhead := false, measuredW := w, measuredH := h }
    let validLookaheadSz : UInt64 := sizeAnimPackIntSize 100 200
    let lookaheadSz : UInt64 := if hasValidLookahead then validLookaheadSz else sizeAnimInvalidSize
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec specId)),
            ("alignment", .ext (.alignment alId)),
            ("lookaheadSize", .i64 lookaheadSz),
            ("lookaheadConstraints", .i64 lookaheadC),
            ("lookaheadConstraintsAvailable", .i32 (if avail then 1 else 0)),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .null)]] }
    let expC := if avail then lookaheadC else constraints
    let expTarget := if hasValidLookahead then validLookaheadSz else sizeAnimPackIntSize w h
    let outSz := hp.constrainFn constraints expTarget
    let outW := sizeAnimUnpackW outSz
    let outH := sizeAnimUnpackH outSz
    ∃ endSt,
      Jvm.runJvmRes sizeAnimHooks3 150 SizeAnimationModifierNode_measure_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.measureScope sid)), (2, .ext (.measurable mid)),
           (3, .i64 constraints)] hp0 jh0) =
        some (.ext (.measureResult outW outH (.placementLambda mid 0 outW outH sid)), endSt) ∧
      endSt.heap.lastMeasuredConstraints = some expC ∧
      endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "startSize" = some (.i64 expTarget) := by
  cases avail <;> cases hasValidLookahead <;> dsimp only
  · let hpSub : SizeAnimHeap :=
      { hp with isLookingAhead := false, measuredW := w, measuredH := h,
                lastMeasuredConstraints := some constraints }
    let jhSub : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec specId)),
            ("alignment", .ext (.alignment alId)),
            ("lookaheadSize", .i64 sizeAnimInvalidSize),
            ("lookaheadConstraints", .i64 lookaheadC),
            ("lookaheadConstraintsAvailable", .i32 0),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .null)]] }
    have ⟨subEnd, hcall, hVal, hStart, hLast, hCon⟩ :=
      sizeAnim_animateTo_initial_measure_fast specId alId lookaheadC (sizeAnimPackIntSize w h) 0 hpSub
    let st0 := sizeAnimInitState
      [(0, .heapRef 0), (1, .ext (.measureScope sid)), (2, .ext (.measurable mid)),
       (3, .i64 constraints)]
      { hp with isLookingAhead := false, measuredW := w, measuredH := h } jhSub
    let outSzSub := subEnd.heap.constrainFn constraints (sizeAnimPackIntSize w h)
    let outWSub := sizeAnimUnpackW outSzSub
    let outHSub := sizeAnimUnpackH outSzSub
    have ⟨endSt, hFast, hJh, hHp⟩ := sizeAnim_measure_split_pc64 st0 (sizeAnimPackIntSize w h)
      subEnd hpSub jhSub hcall
      (.ext (.measureResult outWSub outHSub (.placementLambda mid 0 outWSub outHSub sid)))
      (by jvm_rfl)
    refine ⟨endSt, ?_, by rw [hHp]; exact hLast, by rw [hJh]; exact hVal, by rw [hJh]; exact hStart⟩
    have hRun := Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hFast
    simpa only [outWSub, outHSub, outSzSub, hCon, hpSub, jhSub, st0, Bool.false_eq_true, ↓reduceIte] using hRun
  · jvm_prove
  · let hpSub : SizeAnimHeap :=
      { hp with isLookingAhead := false, measuredW := w, measuredH := h,
                lastMeasuredConstraints := some lookaheadC }
    let jhSub : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsNode [
            ("animationSpec", .ext (.animSpec specId)),
            ("alignment", .ext (.alignment alId)),
            ("lookaheadSize", .i64 sizeAnimInvalidSize),
            ("lookaheadConstraints", .i64 lookaheadC),
            ("lookaheadConstraintsAvailable", .i32 1),
            ("animData$delegate", .heapRef 1)],
          .instance sizeAnimClsMutableState [("value", .null)]] }
    have ⟨subEnd, hcall, hVal, hStart, hLast, hCon⟩ :=
      sizeAnim_animateTo_initial_measure_fast specId alId lookaheadC (sizeAnimPackIntSize w h) 1 hpSub
    let st0 := sizeAnimInitState
      [(0, .heapRef 0), (1, .ext (.measureScope sid)), (2, .ext (.measurable mid)),
       (3, .i64 constraints)]
      { hp with isLookingAhead := false, measuredW := w, measuredH := h } jhSub
    let outSzSub := subEnd.heap.constrainFn constraints (sizeAnimPackIntSize w h)
    let outWSub := sizeAnimUnpackW outSzSub
    let outHSub := sizeAnimUnpackH outSzSub
    have ⟨endSt, hFast, hJh, hHp⟩ := sizeAnim_measure_split_pc64 st0 (sizeAnimPackIntSize w h)
      subEnd hpSub jhSub hcall
      (.ext (.measureResult outWSub outHSub (.placementLambda mid 0 outWSub outHSub sid)))
      (by jvm_rfl)
    refine ⟨endSt, ?_, by rw [hHp]; exact hLast, by rw [hJh]; exact hVal, by rw [hJh]; exact hStart⟩
    have hRun := Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hFast
    simpa only [outWSub, outHSub, outSzSub, hCon, hpSub, jhSub, st0, Bool.false_eq_true, ↓reduceIte] using hRun
  · jvm_prove

/-! ### Section 4: `SizeAnimationModifierNode$AnimData` (13 methods) -/

theorem sizeAnimationModifierNode_animData_init_getters_mutator_clinit_equiv
    (sz0 sz1 : UInt64) (hp : SizeAnimHeap) :
    let jhBlank : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsAnimData [], .instance sizeAnimClsAnimatable []] }
    let jhInit : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsAnimData [("anim", .heapRef 1), ("startSize", .i64 sz0)],
          .instance sizeAnimClsAnimatable [("hash", .i32 7)]] }
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 20 SizeAnimationModifierNode_AnimData_init_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .i64 sz0)] hp jhBlank) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "anim" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startSize" = some (.i64 sz0)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 25 SizeAnimationModifierNode_AnimData_init_1_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .i64 sz0), (4, .null)] hp jhBlank) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "anim" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startSize" = some (.i64 sz0)) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierNode_AnimData_getAnim_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.heapRef 1) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierNode_AnimData_getStartSize_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.i64 sz0) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 15 SizeAnimationModifierNode_AnimData_setStartSize_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .i64 sz1)] hp jhInit) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "startSize" = some (.i64 sz1)) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierNode_AnimData_component1_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.heapRef 1) ∧
    Jvm.runJvm sizeAnimHooks0 10 SizeAnimationModifierNode_AnimData_component2_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jhInit) = some (.i64 sz0) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 10 SizeAnimationModifierNode_AnimData_clinit_prog
        (sizeAnimInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? sizeAnimClsAnimData "$stable" = some (.i32 8)) := by
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
          by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierNode_animData_copy_and_default_equiv
    (sz0 sz1 : UInt64) (useAnim useSz : Bool) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsAnimData [("anim", .heapRef 1), ("startSize", .i64 sz0)],
          .instance sizeAnimClsAnimatable [],
          .instance sizeAnimClsAnimatable []] }
    let mask : UInt32 := (if useAnim then 1 else 0) ||| (if useSz then 2 else 0)
    let expAnim : SizeAnimVal := if useAnim then .heapRef 1 else .heapRef 2
    let expSz : UInt64 := if useSz then sz0 else sz1
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 30 SizeAnimationModifierNode_AnimData_copy_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 2), (2, .i64 sz1)] hp jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "anim" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "startSize" = some (.i64 sz1)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks3 40 SizeAnimationModifierNode_AnimData_copy_O0kMr_c_default_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .heapRef 2), (2, .i64 sz1), (4, .i32 mask), (5, .null)] hp jh0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "anim" = some expAnim ∧
      endSt.jvmHeap.readField? (.heapRef 3) "startSize" = some (.i64 expSz)) := by
  refine ⟨by jvm_prove, ?_⟩
  cases useAnim <;> cases useSz <;> jvm_prove

theorem sizeAnimationModifierNode_animData_toString_hashCode_equals_equiv
    (animHash : UInt32) (sz0 : UInt64) (hp : SizeAnimHeap) :
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsAnimData [("anim", .heapRef 4), ("startSize", .i64 sz0)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 4), ("startSize", .i64 sz0)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 5), ("startSize", .i64 sz0)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 4), ("startSize", .i64 (sz0 + 1))],
          .instance sizeAnimClsAnimatable [("hash", .i32 animHash)],
          .instance sizeAnimClsAnimatable [("hash", .i32 (animHash + 1))]] }
    Jvm.runJvm sizeAnimHooks0 20 SizeAnimationModifierNode_AnimData_toString_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) =
      some (.str s!"AnimData(anim=Animatable@4, startSize={sizeAnimFormatIntSize sz0})") ∧
    Jvm.runJvm sizeAnimHooks0 25 SizeAnimationModifierNode_AnimData_hashCode_prog
      (sizeAnimInitState [(0, .heapRef 0)] hp jh0) =
      some (.i32 (animHash * 31 + sizeAnimLongHashCode sz0)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 40 SizeAnimationModifierNode_AnimData_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 0)] hp jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 40 SizeAnimationModifierNode_AnimData_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 40 SizeAnimationModifierNode_AnimData_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 4)] hp jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 40 SizeAnimationModifierNode_AnimData_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 1)] hp jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 40 SizeAnimationModifierNode_AnimData_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 2)] hp jh0) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes sizeAnimHooks0 40 SizeAnimationModifierNode_AnimData_equals_prog
      (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 3)] hp jh0) = some (.i32 0, endSt)) := by
  have hNe := sizeAnim_u64_beq_add_one sz0
  refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
          by jvm_prove, ?_, by jvm_prove, ?_⟩
  · jvm_to_fast
    jvm_auto_step
    simp only [beq_self_eq_true]
    jvm_auto_step
  · jvm_to_fast
    jvm_auto_step
    simp only [hNe]
    jvm_auto_step

/-! ### Section 5: `SizeAnimationModifierNode$animateTo$1` (5 methods) -/

theorem sizeAnimationModifierNode_animateTo_1_lifecycle_equiv
    (cid sid : UInt32) (stopSuspends : Bool) (hp : SizeAnimHeap) :
    let hp0 : SizeAnimHeap := { hp with stopSuspends := stopSuspends }
    let jhBlank : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsAnimateTo1 [],
                     .instance sizeAnimClsAnimData [("anim", .heapRef 2)],
                     .instance sizeAnimClsAnimatable [("isRunning", .i32 1)]] }
    let jhReady : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsAnimateTo1 [("$oldData", .heapRef 1), ("label", .i32 0)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 2)],
          .instance sizeAnimClsAnimatable [("isRunning", .i32 1)]] }
    let jhNullData : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsAnimateTo1 [("$oldData", .null), ("label", .i32 0)]] }
    let jhLabel1 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsAnimateTo1 [("$oldData", .heapRef 1), ("label", .i32 1)]] }
    let expRet : SizeAnimVal := if stopSuspends then .ext .coroutineSuspended else .ext .unitObj
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 20 SizeAnimationModifierNode_animateTo_1_init_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.continuation cid))] hp jhBlank) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$oldData" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 25 SizeAnimationModifierNode_animateTo_1_create_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext (.coroutineScope sid)), (2, .ext (.continuation cid))] hp jhReady) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "$oldData" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 50 SizeAnimationModifierNode_animateTo_1_invokeSuspend_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jhReady) =
        some (expRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "isRunning" = some (.i32 0) ∧
      endSt.heap.stopCalls = hp.stopCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 40 SizeAnimationModifierNode_animateTo_1_invokeSuspend_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jhNullData) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.stopCalls = hp.stopCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 30 SizeAnimationModifierNode_animateTo_1_invokeSuspend_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jhLabel1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.stopCalls = hp.stopCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 30 SizeAnimationModifierNode_animateTo_1_invoke_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext (.coroutineScope sid)), (2, .ext (.continuation cid))] hp0 jhReady) =
        some (expRet, endSt) ∧
      endSt.heap.stopCalls = hp.stopCalls + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks3 25 SizeAnimationModifierNode_animateTo_1_invoke_1_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext (.coroutineScope sid)), (2, .ext (.continuation cid))] hp0 jhReady) =
        some (expRet, endSt) ∧
      endSt.heap.stopCalls = hp.stopCalls + 1) := by
  cases stopSuspends <;>
    refine ⟨by jvm_prove, by jvm_prove, by jvm_prove, by jvm_prove,
            by jvm_prove, by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierNode_animateTo_1_invalidLabel_throws (hp : SizeAnimHeap) :
    let jhBad : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsAnimateTo1 [("$oldData", .null), ("label", .i32 2)]] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers sizeAnimHooks1 [] (fun _ _ => none) 30
        SizeAnimationModifierNode_animateTo_1_invokeSuspend_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jhBad) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  jvm_prove

/-! ### Section 6: `SizeAnimationModifierNode$animateTo$2$1` (5 methods) -/

theorem sizeAnimationModifierNode_animateTo_2_1_init_and_create_equiv
    (specId sid cid : UInt32) (tgtSz : UInt64) (hp : SizeAnimHeap) :
    let jhBlank : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsAnimateTo21 [],
          .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 0)],
          .instance sizeAnimClsNode [("listener", .null)],
          .instance sizeAnimClsAnimatable []] }
    let jhReady : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsAnimateTo21 [
            ("$this_run", .heapRef 1),
            ("$targetSize", .i64 tgtSz),
            ("$animSpec", .ext (.animSpec specId)),
            ("this$0", .heapRef 2),
            ("label", .i32 0)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 0)],
          .instance sizeAnimClsNode [("listener", .null)],
          .instance sizeAnimClsAnimatable []] }
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks0 30 SizeAnimationModifierNode_animateTo_2_1_init_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .heapRef 1), (2, .i64 tgtSz),
           (4, .ext (.animSpec specId)), (5, .heapRef 2), (6, .ext (.continuation cid))] hp jhBlank) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_run" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$targetSize" = some (.i64 tgtSz) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$animSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 30 SizeAnimationModifierNode_animateTo_2_1_create_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope sid)), (2, .ext (.continuation cid))] hp jhReady) =
        some (.heapRef 4, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$this_run" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$targetSize" = some (.i64 tgtSz) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "$animSpec" = some (.ext (.animSpec specId)) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "this$0" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "label" = some (.i32 0)) := by
  refine ⟨by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierNode_animateTo_2_1_invoke_and_invokeSuspend_equiv
    (specId lisId sid cid : UInt32) (startSz tgtSz endSz : UInt64)
    (suspends finished hasLis : Bool) (hp : SizeAnimHeap) :
    let hp0 : SizeAnimHeap := { hp with
      animateToSuspends := suspends
      animEndFinished := finished
      animEndBits := endSz }
    let lisVal : SizeAnimVal := if hasLis then .ext (.listener lisId) else .null
    let jh0 : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[
          .instance sizeAnimClsAnimateTo21 [
            ("$this_run", .heapRef 1),
            ("$targetSize", .i64 tgtSz),
            ("$animSpec", .ext (.animSpec specId)),
            ("this$0", .heapRef 2),
            ("label", .i32 0)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 startSz)],
          .instance sizeAnimClsNode [("listener", lisVal)],
          .instance sizeAnimClsAnimatable []] }
    let expRet : SizeAnimVal := if suspends then .ext .coroutineSuspended else .ext .unitObj
    let expCalls :=
      if !suspends && finished && hasLis then
        hp.listenerCalls ++ [(lisId, startSz, endSz)]
      else
        hp.listenerCalls
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks1 80 SizeAnimationModifierNode_animateTo_2_1_invokeSuspend_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0) =
        some (expRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.animateToCalls = hp.animateToCalls + 1 ∧
      endSt.heap.lastAnimateToTarget = some tgtSz ∧
      endSt.heap.listenerCalls = expCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks2 35 SizeAnimationModifierNode_animateTo_2_1_invoke_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope sid)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (expRet, endSt) ∧
      endSt.heap.animateToCalls = hp.animateToCalls + 1 ∧
      endSt.heap.listenerCalls = expCalls) ∧
    (∃ endSt,
      Jvm.runJvmRes sizeAnimHooks3 30 SizeAnimationModifierNode_animateTo_2_1_invoke_1_prog
        (sizeAnimInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope sid)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (expRet, endSt) ∧
      endSt.heap.animateToCalls = hp.animateToCalls + 1 ∧
      endSt.heap.listenerCalls = expCalls) := by
  cases suspends <;> cases finished <;> cases hasLis <;>
    refine ⟨by jvm_prove, by jvm_prove, by jvm_prove⟩

theorem sizeAnimationModifierNode_animateTo_2_1_invalidLabel_throws (hp : SizeAnimHeap) :
    let jhBad : Jvm.JvmHeap SizeAnimExt :=
      { objects := #[.instance sizeAnimClsAnimateTo21 [("label", .i32 2)]] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers sizeAnimHooks1 [] (fun _ _ => none) 30
        SizeAnimationModifierNode_animateTo_2_1_invokeSuspend_prog
        (sizeAnimInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jhBad) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  jvm_prove

/-! ### Section 7: `Jvm.Coroutines` Cooperative Suspend/Resume/Cancellation Proofs -/

private theorem sizeAnimCoro_exists_of_map {α β : Type} (x : Option α) (proj : α → β)
    (expected : β) (h : x.map proj = some expected) :
    ∃ a, x = some a ∧ proj a = expected := by
  cases hx : x with
  | none => simp [hx] at h
  | some a =>
    simp only [hx, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

private theorem sizeAnimCoro_exists_start_and_run {α β γ : Type}
    (startOpt : Option α) (runFn : α → Option β) (proj : α → β → γ) (expected : γ)
    (h : (startOpt.bind fun s0 => (runFn s0).map fun sEnd => proj s0 sEnd) = some expected) :
    ∃ s0 sEnd, startOpt = some s0 ∧ runFn s0 = some sEnd ∧ proj s0 sEnd = expected := by
  cases hs0 : startOpt with
  | none => simp [hs0] at h
  | some s0 =>
    simp only [hs0, Option.bind_some] at h
    cases hrun : runFn s0 with
    | none => simp [hrun] at h
    | some sEnd =>
      simp only [hrun, Option.map_some, Option.some.injEq] at h
      exact ⟨s0, sEnd, rfl, hrun, h⟩

/-- Cooperative coroutine scheduler configuration for `SizeAnimationModifierNode$animateTo$2$1`
and `SizeAnimationModifierNode$animateTo$1`. -/
private def sizeAnimCoroSchedCfg : Jvm.Coroutines.SchedulerConfig SizeAnimExt SizeAnimHeap := {
  hooks := sizeAnimHooks1
  lookupProgram := fun
    | "animateTo_2_1" =>
      some {
        prog := SizeAnimationModifierNode_animateTo_2_1_invokeSuspend_prog
        handlers := []
        fuel := 80
      }
    | "animateTo_1" =>
      some {
        prog := SizeAnimationModifierNode_animateTo_1_invokeSuspend_prog
        handlers := []
        fuel := 50
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := sizeAnimExtractFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .coroutineSuspended, .ext .coroutineSuspended => true
    | _, _ => false
}

/-- Initial scheduler state for `SizeAnimationModifierNode$animateTo$2$1.invokeSuspend` with
parent UI job `0` and ready child task `1` (`contRef = 0`, `label = 0`). -/
private def sizeAnimCoroInitAnimateTo21
    (specId lisId : UInt32) (startSz tgtSz : UInt64) (hasLis : Bool) :
    Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap :=
  let lisVal : SizeAnimVal := if hasLis then .ext (.listener lisId) else .null
  {
    tasks := [
      { id := 1, parent? := some 0, contRef := 0, programKey := "animateTo_2_1",
        status := .ready, pendingResume := .ok (.ext .unitObj) },
      { id := 0, parent? := none, contRef := 99, programKey := "parentUiJob",
        status := .suspended }
    ]
    jvmHeap := {
      objects := #[
        .instance sizeAnimClsAnimateTo21 [
          ("$this_run", .heapRef 1),
          ("$targetSize", .i64 tgtSz),
          ("$animSpec", .ext (.animSpec specId)),
          ("this$0", .heapRef 2),
          ("label", .i32 0)],
        .instance sizeAnimClsAnimData [("anim", .heapRef 3), ("startSize", .i64 startSz)],
        .instance sizeAnimClsNode [("listener", lisVal)],
        .instance sizeAnimClsAnimatable []]
    }
    heap := { animateToSuspends := true }
    suspendedSentinel := .ext .coroutineSuspended
    cancelExVal := .ext .cancelEx
  }

/-- Initial suspension of `SizeAnimationModifierNode$animateTo$2$1.invokeSuspend` under
`Jvm.Coroutines.runSchedule`: executes `stepTask 1`, calls `Animatable.animateTo$default` once
with `tgtSz`, parks task `1` in `.suspended` with `label = 1`, and does NOT invoke `listener`. -/
theorem sizeAnimationModifierNode_animateTo_2_1_coro_initialSuspend
    (specId lisId : UInt32) (startSz tgtSz : UInt64) (hasLis : Bool) :
    let sInit := sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz hasLis
    ∃ sSusp,
      Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.stepTask 1] sInit = some sSusp ∧
      (sSusp.findTask? 1).map (fun t => t.status) = some .suspended ∧
      sSusp.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      sSusp.heap.animateToCalls = 1 ∧
      sSusp.heap.lastAnimateToTarget = some tgtSz ∧
      sSusp.heap.listenerCalls = [] := by
  dsimp only
  let proj := fun sSusp : Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap =>
    ((sSusp.findTask? 1).map (fun t => t.status),
     sSusp.jvmHeap.readField? (.heapRef 0) "label",
     sSusp.heap.animateToCalls,
     sSusp.heap.lastAnimateToTarget,
     sSusp.heap.listenerCalls)
  cases hasLis
  · have ⟨sSusp, hrun, hp⟩ :=
      sizeAnimCoro_exists_of_map
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.stepTask 1]
          (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz false))
        proj (some .suspended, some (.i32 1), 1, some tgtSz, []) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, hp⟩
    rcases Prod.mk.inj hp with ⟨h3, hp⟩; rcases Prod.mk.inj hp with ⟨h4, h5⟩
    exact ⟨sSusp, hrun, h1, h2, h3, h4, h5⟩
  · have ⟨sSusp, hrun, hp⟩ :=
      sizeAnimCoro_exists_of_map
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.stepTask 1]
          (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz true))
        proj (some .suspended, some (.i32 1), 1, some tgtSz, []) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, hp⟩
    rcases Prod.mk.inj hp with ⟨h3, hp⟩; rcases Prod.mk.inj hp with ⟨h4, h5⟩
    exact ⟨sSusp, hrun, h1, h2, h3, h4, h5⟩

/-- Cooperative suspend -> resume completion for `SizeAnimationModifierNode$animateTo$2$1.invokeSuspend`:
after suspending at `Animatable.animateTo$default`, resuming with `AnimationResult(finished, endSz)`
completes with `Unit` and invokes `listener(startSz, endSz)` iff `finished && hasLis`. -/
theorem sizeAnimationModifierNode_animateTo_2_1_coro_resumeCompletion
    (specId lisId : UInt32) (startSz tgtSz endSz : UInt64) (finished hasLis : Bool) :
    let sInit := sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz hasLis
    let sched : List (Jvm.Coroutines.ScheduleAction SizeAnimExt) := [
      .stepTask 1,
      .deliverResume 1 (.ok (.ext (.animResult finished endSz))),
      .stepTask 1
    ]
    let expListenerCalls := if finished && hasLis then [(lisId, startSz, endSz)] else []
    ∃ sEnd,
      Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg sched sInit = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some false ∧
      sEnd.heap.animateToCalls = 1 ∧
      sEnd.heap.listenerCalls = expListenerCalls := by
  dsimp only
  let proj := fun sEnd : Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap =>
    ((sEnd.findTask? 1).map (fun t => t.status),
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     sEnd.heap.animateToCalls,
     sEnd.heap.listenerCalls)
  cases finished <;> cases hasLis
  · have ⟨sEnd, hrun, hp⟩ :=
      sizeAnimCoro_exists_of_map
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
          [.stepTask 1, .deliverResume 1 (.ok (.ext (.animResult false endSz))), .stepTask 1]
          (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz false))
        proj (some (.completed (.ext .unitObj)), some false, 1, []) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, hp⟩
    rcases Prod.mk.inj hp with ⟨h3, h4⟩
    exact ⟨sEnd, hrun, h1, h2, h3, h4⟩
  · have ⟨sEnd, hrun, hp⟩ :=
      sizeAnimCoro_exists_of_map
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
          [.stepTask 1, .deliverResume 1 (.ok (.ext (.animResult false endSz))), .stepTask 1]
          (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz true))
        proj (some (.completed (.ext .unitObj)), some false, 1, []) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, hp⟩
    rcases Prod.mk.inj hp with ⟨h3, h4⟩
    exact ⟨sEnd, hrun, h1, h2, h3, h4⟩
  · have ⟨sEnd, hrun, hp⟩ :=
      sizeAnimCoro_exists_of_map
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
          [.stepTask 1, .deliverResume 1 (.ok (.ext (.animResult true endSz))), .stepTask 1]
          (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz false))
        proj (some (.completed (.ext .unitObj)), some false, 1, []) (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, hp⟩
    rcases Prod.mk.inj hp with ⟨h3, h4⟩
    exact ⟨sEnd, hrun, h1, h2, h3, h4⟩
  · have ⟨sEnd, hrun, hp⟩ :=
      sizeAnimCoro_exists_of_map
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
          [.stepTask 1, .deliverResume 1 (.ok (.ext (.animResult true endSz))), .stepTask 1]
          (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz true))
        proj (some (.completed (.ext .unitObj)), some false, 1, [(lisId, startSz, endSz)])
        (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, hp⟩
    rcases Prod.mk.inj hp with ⟨h3, h4⟩
    exact ⟨sEnd, hrun, h1, h2, h3, h4⟩

/-- Structured parent-job cancellation (`ScheduleAction.cancelTree 0`) and direct failure resume
for `SizeAnimationModifierNode$animateTo$2$1.invokeSuspend`:
both propagate `CancellationException` out of `ResultKt.throwOnFailure` (label 1) to terminate
`.failed (.ext .cancelEx)` and guarantee `listenerCalls = []` (the finished listener is NEVER
invoked on cancellation). -/
theorem sizeAnimationModifierNode_animateTo_2_1_coro_cancellationSafety
    (specId lisId : UInt32) (startSz tgtSz : UInt64) (hasLis : Bool) :
    let sInit := sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz hasLis
    let cancelTreeSched : List (Jvm.Coroutines.ScheduleAction SizeAnimExt) := [
      .stepTask 1,
      .cancelTree 0,
      .stepTask 1
    ]
    let directFailSched : List (Jvm.Coroutines.ScheduleAction SizeAnimExt) := [
      .stepTask 1,
      .deliverResume 1 (.failure (.ext .cancelEx)),
      .stepTask 1
    ]
    (∃ sEnd,
      Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg cancelTreeSched sInit = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      sEnd.heap.listenerCalls = []) ∧
    (∃ sEnd,
      Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg directFailSched sInit = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      sEnd.heap.listenerCalls = []) := by
  dsimp only
  let projTree := fun sEnd : Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap =>
    ((sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status),
     sEnd.heap.listenerCalls)
  let projFail := fun sEnd : Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap =>
    ((sEnd.findTask? 1).map (fun t => t.status),
     sEnd.heap.listenerCalls)
  cases hasLis
  · refine ⟨?_, ?_⟩
    · have ⟨sEnd, hrun, hp⟩ :=
        sizeAnimCoro_exists_of_map
          (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
            [.stepTask 1, .cancelTree 0, .stepTask 1]
            (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz false))
          projTree (some true, some (.failed (.ext .cancelEx)), []) (by jvm_rfl)
      rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, h3⟩
      exact ⟨sEnd, hrun, h1, h2, h3⟩
    · have ⟨sEnd, hrun, hp⟩ :=
        sizeAnimCoro_exists_of_map
          (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
            [.stepTask 1, .deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1]
            (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz false))
          projFail (some (.failed (.ext .cancelEx)), []) (by jvm_rfl)
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact ⟨sEnd, hrun, h1, h2⟩
  · refine ⟨?_, ?_⟩
    · have ⟨sEnd, hrun, hp⟩ :=
        sizeAnimCoro_exists_of_map
          (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
            [.stepTask 1, .cancelTree 0, .stepTask 1]
            (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz true))
          projTree (some true, some (.failed (.ext .cancelEx)), []) (by jvm_rfl)
      rcases Prod.mk.inj hp with ⟨h1, hp⟩; rcases Prod.mk.inj hp with ⟨h2, h3⟩
      exact ⟨sEnd, hrun, h1, h2, h3⟩
    · have ⟨sEnd, hrun, hp⟩ :=
        sizeAnimCoro_exists_of_map
          (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg
            [.stepTask 1, .deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1]
            (sizeAnimCoroInitAnimateTo21 specId lisId startSz tgtSz true))
          projFail (some (.failed (.ext .cancelEx)), []) (by jvm_rfl)
      rcases Prod.mk.inj hp with ⟨h1, h2⟩
      exact ⟨sEnd, hrun, h1, h2⟩

/-- Cooperative suspend, normal completion, and structured `cancelTree 0` cancellation for
`SizeAnimationModifierNode$animateTo$1.invokeSuspend` (`oldData?.anim?.stop()`). -/
theorem sizeAnimationModifierNode_animateTo_1_coro_completionAndCancel (cancelled : Bool) :
    let sInit : Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap := {
      tasks := [
        { id := 1, parent? := some 0, contRef := 0, programKey := "animateTo_1",
          status := .ready, pendingResume := .ok (.ext .unitObj) },
        { id := 0, parent? := none, contRef := 99, programKey := "parentUiJob",
          status := .suspended }
      ]
      jvmHeap := {
        objects := #[
          .instance sizeAnimClsAnimateTo1 [("$oldData", .heapRef 1), ("label", .i32 0)],
          .instance sizeAnimClsAnimData [("anim", .heapRef 2)],
          .instance sizeAnimClsAnimatable [("isRunning", .i32 1)]]
      }
      heap := { stopSuspends := true }
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
    let resumeSched : List (Jvm.Coroutines.ScheduleAction SizeAnimExt) :=
      if cancelled then [.cancelTree 0, .stepTask 1]
      else [.deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1]
    let expStatus : Jvm.Coroutines.CoroutineStatus SizeAnimExt :=
      if cancelled then .failed (.ext .cancelEx) else .completed (.ext .unitObj)
    ∃ sSusp sEnd,
      Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.stepTask 1] sInit = some sSusp ∧
      Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg resumeSched sSusp = some sEnd ∧
      (sSusp.findTask? 1).map (fun t => t.status) = some .suspended ∧
      sSusp.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      sSusp.jvmHeap.readField? (.heapRef 2) "isRunning" = some (.i32 0) ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some cancelled ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some expStatus := by
  dsimp only
  let sInit : Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap := {
    tasks := [
      { id := 1, parent? := some 0, contRef := 0, programKey := "animateTo_1",
        status := .ready, pendingResume := .ok (.ext .unitObj) },
      { id := 0, parent? := none, contRef := 99, programKey := "parentUiJob",
        status := .suspended }
    ]
    jvmHeap := {
      objects := #[
        .instance sizeAnimClsAnimateTo1 [("$oldData", .heapRef 1), ("label", .i32 0)],
        .instance sizeAnimClsAnimData [("anim", .heapRef 2)],
        .instance sizeAnimClsAnimatable [("isRunning", .i32 1)]]
    }
    heap := { stopSuspends := true }
    suspendedSentinel := .ext .coroutineSuspended
    cancelExVal := .ext .cancelEx
  }
  let proj := fun (sSusp sEnd : Jvm.Coroutines.SchedulerState SizeAnimExt SizeAnimHeap) =>
    ((sSusp.findTask? 1).map (fun t => t.status),
     sSusp.jvmHeap.readField? (.heapRef 0) "label",
     sSusp.jvmHeap.readField? (.heapRef 2) "isRunning",
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  cases cancelled
  · have ⟨sSusp, sEnd, h1, h2, hp⟩ :=
      sizeAnimCoro_exists_start_and_run
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.stepTask 1] sInit)
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1])
        proj (some .suspended, some (.i32 1), some (.i32 0), some false, some (.completed (.ext .unitObj)))
        (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨p1, hp⟩; rcases Prod.mk.inj hp with ⟨p2, hp⟩
    rcases Prod.mk.inj hp with ⟨p3, hp⟩; rcases Prod.mk.inj hp with ⟨p4, p5⟩
    exact ⟨sSusp, sEnd, h1, h2, p1, p2, p3, p4, p5⟩
  · have ⟨sSusp, sEnd, h1, h2, hp⟩ :=
      sizeAnimCoro_exists_start_and_run
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.stepTask 1] sInit)
        (Jvm.Coroutines.runSchedule sizeAnimCoroSchedCfg [.cancelTree 0, .stepTask 1])
        proj (some .suspended, some (.i32 1), some (.i32 0), some true, some (.failed (.ext .cancelEx)))
        (by jvm_rfl)
    rcases Prod.mk.inj hp with ⟨p1, hp⟩; rcases Prod.mk.inj hp with ⟨p2, hp⟩
    rcases Prod.mk.inj hp with ⟨p3, hp⟩; rcases Prod.mk.inj hp with ⟨p4, p5⟩
    exact ⟨sSusp, sEnd, h1, h2, p1, p2, p3, p4, p5⟩

end UiCommon.KotlinJvmVerification
