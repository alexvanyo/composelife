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
    Wave 9F — `InlineSpeedPaneKt` Verification (all 28 progs)
      1. `InlineSpeedPane` + recomposition lambda `lambda$1` (2 progs)
      2. `TargetStepsPerSecondControl` + all 13 lambdas (14 progs)
      3. `GenerationsPerStepControl` + all 11 lambdas (12 progs)
    ============================================================================ -/

/-- Pure representation of a Compose `Modifier` chain built inside `InlineSpeedPane.kt`. -/
inductive W9FModExpr where
  | nullMod
  | companion
  | custom (id : Nat)
  | verticalScroll (inner : W9FModExpr) (scrollId : Nat) (reverseScrolling : Bool)
  | padding (inner : W9FModExpr) (horizontal vertical : Float32)
  | fillMaxSize (inner : W9FModExpr) (fraction : Float32)
  deriving DecidableEq, Repr, Inhabited

/-- Slider bijection singleton kind used in `InlineSpeedPane.kt`. -/
inductive W9FSliderBijectionKind where
  | targetStepsPerSecond
  | generationsPerStep
  deriving DecidableEq, Repr, Inhabited

/-- `InputTransformation` kind passed to `EditableSlider`. -/
inductive W9FInputTransformKind where
  | companion
  | nonNegativeDouble
  | nonNegativeLong
  deriving DecidableEq, Repr, Inhabited

/-- `KSerializer` kind resolved via `Reflection.typeOf` / `SerializersKt.serializer`. -/
inductive W9FSerializerKind where
  | doubleSerializer
  | intSerializer
  | uuidSerializer
  deriving DecidableEq, Repr, Inhabited

/-- Structured `ParameterizedString` descriptor produced by `Strings_nonAndroidKt`. -/
inductive W9FParameterizedStr where
  | targetStepsLabel
  | targetStepsLabelAndValue (v : Float)
  | targetStepsValue (v : Float)
  | generationsLabel
  | generationsLabelAndValue (v : UInt32)
  | generationsValue (v : UInt32)
  deriving Repr, Inhabited

/-- Record of a `DrawScope.drawLine` call emitted by `TargetStepsPerSecondControl`'s `Canvas`. -/
structure W9FDrawLineCall where
  color : UInt64
  startOffset : UInt64
  endOffset : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Record of a `Canvas(modifier, onDraw)` call made by `TargetStepsPerSecondControl$lambda$11`. -/
structure W9FCanvasCall where
  modifier : W9FModExpr
  minPow : UInt32
  maxPow : UInt32
  tickColor : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Record of a `TargetStepsPerSecondControl` call emitted by `InlineSpeedPane`. -/
structure W9FTargetControlCall where
  targetStepsPerSecond : Float
  setterId : Nat
  modifier : W9FModExpr
  minPow : UInt32
  maxPow : UInt32
  defMask : UInt32
  deriving Repr, Inhabited

/-- Record of a `GenerationsPerStepControl` call emitted by `InlineSpeedPane`. -/
structure W9FGenControlCall where
  generationsPerStep : UInt32
  setterId : Nat
  modifier : W9FModExpr
  minPow : UInt32
  maxPow : UInt32
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Record of an `EditableSlider` invocation from `TargetStepsPerSecondControl` or `GenerationsPerStepControl`. -/
structure W9FEditableSliderCall where
  labelText : String
  sessionId : Nat
  valueId : Nat
  valueDouble : Option Float
  valueInt : Option UInt32
  rangeStart : Float32
  rangeEnd : Float32
  bijection : W9FSliderBijectionKind
  serializer : W9FSerializerKind
  modifier : W9FModExpr
  enabled : Bool
  steps : UInt32
  overlayKey : UInt32
  inputTransform : W9FInputTransformKind
  deriving Repr, Inhabited

/-- Record of a recomposition scope lambda registered via `ScopeUpdateScope.updateScope`. -/
inductive W9FScopeLambda where
  | inlineSpeedPane (target : Float) (setTargetId : Nat) (gen : UInt32) (setGenId : Nat)
      (modifier : W9FModExpr) (scrollId : Nat) (changed defMask : UInt32)
  | targetStepsControl (target : Float) (setTargetId : Nat) (modifier : W9FModExpr)
      (minPow maxPow changed defMask : UInt32)
  | generationsControl (gen : UInt32) (setGenId : Nat) (modifier : W9FModExpr)
      (minPow maxPow changed defMask : UInt32)
  deriving Repr, Inhabited

/-- Pure IEEE-754 tick offset formula from `InlineSpeedPane.kt:129-132`:
    `(2f.pow(i) - 2f.pow(minPow)) / (2f.pow(maxPow) - 2f.pow(minPow))`. -/
def w9fTickOffset (powF64 : Float → Float → Float) (minPow maxPow i : UInt32) : Float32 :=
  let twoD : Float := (Float32.ofBits 1073741824).toFloat
  let pI : Float32 := (powF64 twoD (Jvm.i32ToFloat i)).toFloat32
  let pMin : Float32 := (powF64 twoD (Jvm.i32ToFloat minPow)).toFloat32
  let pMax : Float32 := (powF64 twoD (Jvm.i32ToFloat maxPow)).toFloat32
  (pI - pMin) / (pMax - pMin)

/-- Pure packed `Offset` matching `androidx.compose.ui.geometry.Offset(x, y)`. -/
def w9fPackOffset (x y : Float32) : UInt64 :=
  let lx : UInt64 := UInt64.ofBitVec (x.toBits.toBitVec.signExtend 64)
  let ly : UInt64 := UInt64.ofBitVec (y.toBits.toBitVec.signExtend 64)
  (lx <<< 32) ||| (ly &&& 4294967295)

/-- Pure expected `DrawScope.drawLine` call for tick `i` on a canvas of packed size `sizeBits`. -/
def w9fTickLine (powF64 : Float → Float → Float) (tickColor sizeBits : UInt64)
    (minPow maxPow i : UInt32) : W9FDrawLineCall :=
  let wBits : UInt32 := (UInt64.ofBitVec (sizeBits.toBitVec.sshiftRight 32)).toUInt32
  let hBits : UInt32 := (sizeBits &&& 4294967295).toUInt32
  let w : Float32 := Float32.ofBits wBits
  let h : Float32 := Float32.ofBits hBits
  let x : Float32 := w * w9fTickOffset powF64 minPow maxPow i
  { color := tickColor
    startOffset := w9fPackOffset x (Float32.ofBits 0)
    endOffset := w9fPackOffset x h }

private inductive W9FSpeedExt where
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compositionLocalMap
  | arrangementInstance
  | arrangementTop
  | alignmentCompanion
  | alignmentStart
  | measurePolicy
  | composeUiNodeCompanion
  | uiNodeCtor
  | uiNodeSetter (tag : Nat)
  | columnScopeInstance
  | modifier (expr : W9FModExpr)
  | scrollState (id : Nat)
  | setterFn (kind : Nat) (id : Nat)
  | resolverFn (id : Nat)
  | stringsInstance
  | paramStr (ps : W9FParameterizedStr)
  | uuidCompanion
  | uuid (id : Nat)
  | mutableState (slot : Nat)
  | savedStateConfigDefault
  | serializersModule
  | bijection (kind : W9FSliderBijectionKind)
  | floatRange (lo hi : Float32)
  | valueRange (kind : W9FSliderBijectionKind) (lo hi : Float32)
  | boxedDouble (v : Float)
  | boxedFloat (v : Float32)
  | inputTransform (kind : W9FInputTransformKind)
  | sliderDefaultsInstance
  | sliderColors
  | materialThemeInstance
  | colorScheme (onSurfaceVariant : UInt64)
  | inlinedOverlayInstance
  | kClass (isDouble : Bool)
  | kType (isDouble : Bool)
  | kSerializer (kind : W9FSerializerKind)
  | fn0InitUuidState
  | fn3LabelAndValue
  | fn1ValueText (resolverId : Nat)
  | fn1TextToValue
  | fn2OnSessionValueChange (setterKind setterId sessSlot valSlot : Nat)
  | fn2SliderOverlay (minPow maxPow : UInt32)
  | composableLam (key : UInt32)
  | fn1CanvasDraw (minPow maxPow : UInt32) (tickColor : UInt64)
  | scopeLam (lam : W9FScopeLambda)
  | drawScope (sizeBits : UInt64)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9FSpeedVal := Jvm.JvmVal W9FSpeedExt

private structure W9FSpeedHeap where
  paramChanged : Bool := true
  inserting : Bool := false
  defaultsInvalid : Bool := false
  returnNullScope : Bool := false
  rememberedCache : Option W9FSpeedExt := none
  defaultScrollId : Nat := 999
  onSurfaceVariantColor : UInt64 := 0
  nextUuid : Nat := 100
  stateSlots : List Nat := []
  startedGroups : List UInt32 := []
  endedReplaceGroups : Nat := 0
  skippedGroups : Nat := 0
  createdNodes : Nat := 0
  usedNodes : Nat := 0
  endedNodes : Nat := 0
  updatedRemembered : Nat := 0
  rememberScrollInitials : List UInt32 := []
  columnModifier : Option W9FModExpr := none
  targetControlCalls : List W9FTargetControlCall := []
  genControlCalls : List W9FGenControlCall := []
  editableSliderCalls : List W9FEditableSliderCall := []
  renderedParamStrs : List W9FParameterizedStr := []
  resolverCalls : List (Nat × W9FParameterizedStr) := []
  setTargetCalls : List (Nat × Float) := []
  setGenCalls : List (Nat × UInt32) := []
  canvasCalls : List W9FCanvasCall := []
  drawLineCalls : List W9FDrawLineCall := []
  updatedScopes : List W9FScopeLambda := []
  deriving Repr, Inhabited

private abbrev W9FSpeedState := Jvm.JvmState W9FSpeedExt W9FSpeedHeap

private def w9fInitState (slots : List (Nat × W9FSpeedVal))
    (hp : W9FSpeedHeap := {}) (jh : Jvm.JvmHeap W9FSpeedExt := {}) : W9FSpeedState :=
  Jvm.initJvmState slots .null hp jh

private def w9fGetSlot : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => w9fGetSlot xs n

private def w9fSetSlot : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: w9fSetSlot xs n v

private def w9fRenderParamStr : W9FParameterizedStr → String
  | .targetStepsLabel => "targetStepsLabel"
  | .targetStepsLabelAndValue _ => "targetStepsLabelAndValue"
  | .targetStepsValue _ => "targetStepsValue"
  | .generationsLabel => "generationsLabel"
  | .generationsLabelAndValue _ => "generationsLabelAndValue"
  | .generationsValue _ => "generationsValue"

private def w9fToModExpr : W9FSpeedVal → W9FModExpr
  | .ext (.modifier m) => m
  | _ => .nullMod

private def w9fToScrollId : W9FSpeedVal → Nat
  | .ext (.scrollState id) => id
  | _ => 0

private def w9fToSetterId : W9FSpeedVal → Nat
  | .ext (.setterFn _ id) => id
  | _ => 0

private def w9fBeqRefExt : W9FSpeedExt → W9FSpeedExt → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, .fn1CanvasDraw _ _ _ => some false
  | .fn1CanvasDraw _ _ _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9fIsSubtypeOf (a b : String) : Bool :=
  a == b || b == "java/lang/Object" ||
  (a == "kotlin/ranges/IntRange" && b == "java/lang/Iterable") ||
  (a == "java/util/ArrayList" &&
    (b == "java/util/Collection" || b == "java/util/List" || b == "java/lang/Iterable")) ||
  (a == "kotlin/collections/IntIterator" && b == "java/util/Iterator")

private def w9fCheckCast (cls : String) (v : W9FSpeedVal) : Option W9FSpeedVal :=
  match cls, v with
  | "java/lang/String", .str _ => some v
  | "androidx/compose/ui/Modifier", .ext (.modifier _) => some v
  | "androidx/compose/foundation/layout/ColumnScope", .ext .columnScopeInstance => some v
  | "androidx/compose/foundation/text/input/InputTransformation", .ext (.inputTransform _) => some v
  | "androidx/compose/runtime/State", .ext (.mutableState _) => some v
  | "com/alexvanyo/composelife/ui/mobile/component/SliderBijection", .ext (.bijection _) => some v
  | "java/lang/Number", .ext (.boxedFloat _) => some v
  | "java/lang/Number", .ext (.boxedDouble _) => some v
  | "java/lang/Number", .boxedInt _ => some v
  | "kotlin/jvm/functions/Function0", .ext .fn0InitUuidState => some v
  | "kotlin/jvm/functions/Function1", .ext (.fn1ValueText _) => some v
  | "kotlin/jvm/functions/Function1", .ext .fn1TextToValue => some v
  | "kotlin/jvm/functions/Function1", .ext (.fn1CanvasDraw _ _ _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.setterFn _ _) => some v
  | "kotlin/jvm/functions/Function1", .ext (.resolverFn _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.fn2OnSessionValueChange _ _ _ _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.fn2SliderOverlay _ _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.composableLam _) => some v
  | "kotlin/jvm/functions/Function2", .ext (.scopeLam _) => some v
  | "kotlin/uuid/Uuid", .ext (.uuid _) => some v
  | _, _ => none

private def w9fCheckInstanceOf (cls : String) (v : W9FSpeedVal) : Bool :=
  match cls, v with
  | "androidx/compose/runtime/Applier", .ext .applier => true
  | _, _ => false

private def w9fResolveStatic (st : W9FSpeedState) (cls field _desc : String) : Option W9FSpeedVal :=
  match cls with
  | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
  | "androidx/compose/ui/Modifier" =>
    if field == "Companion" then some (.ext (.modifier .companion)) else none
  | "androidx/compose/runtime/Composer" =>
    if field == "Companion" then some (.ext .composerCompanion) else none
  | "androidx/compose/foundation/layout/Arrangement" =>
    if field == "INSTANCE" then some (.ext .arrangementInstance) else none
  | "androidx/compose/foundation/layout/ColumnScopeInstance" =>
    if field == "INSTANCE" then some (.ext .columnScopeInstance) else none
  | "androidx/compose/ui/Alignment" =>
    if field == "Companion" then some (.ext .alignmentCompanion) else none
  | "androidx/compose/ui/node/ComposeUiNode" =>
    if field == "Companion" then some (.ext .composeUiNodeCompanion) else none
  | "androidx/compose/foundation/text/input/InputTransformation" =>
    if field == "Companion" then some (.ext (.inputTransform .companion)) else none
  | "androidx/compose/material3/MaterialTheme" =>
    if field == "INSTANCE" then some (.ext .materialThemeInstance) else none
  | "androidx/compose/material3/SliderDefaults" =>
    if field == "INSTANCE" then some (.ext .sliderDefaultsInstance) else none
  | "androidx/savedstate/serialization/SavedStateConfiguration" =>
    if field == "DEFAULT" then some (.ext .savedStateConfigDefault) else none
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString" =>
    if field == "$stable" then some (.i32 0) else none
  | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
    if field == "$stable" then some (.i32 0) else none
  | "com/alexvanyo/composelife/ui/app/action/TargetStepsPerSecondSliderBijection" =>
    if field == "INSTANCE" then some (.ext (.bijection .targetStepsPerSecond)) else none
  | "com/alexvanyo/composelife/ui/app/action/GenerationsPerStepSliderBijection" =>
    if field == "INSTANCE" then some (.ext (.bijection .generationsPerStep)) else none
  | "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt$GenerationsPerStepControl$$inlined$EditableSlider$1" =>
    if field == "INSTANCE" then some (.ext .inlinedOverlayInstance) else none
  | "com/alexvanyo/composelife/ui/app/resources/Strings" =>
    if field == "INSTANCE" then some (.ext .stringsInstance) else none
  | "java/lang/Double" => if field == "TYPE" then some (.ext (.kClass true)) else none
  | "java/lang/Integer" => if field == "TYPE" then some (.ext (.kClass false)) else none
  | "kotlin/uuid/Uuid" => if field == "Companion" then some (.ext .uuidCompanion) else none
  | "kotlinx/serialization/internal/UuidSerializer" =>
    if field == "INSTANCE" then some (.ext (.kSerializer .uuidSerializer)) else none
  | _ => st.jvmHeap.getStatic? cls field

private def w9fStepNewClass (st : W9FSpeedState) (cls : String) :
    Option W9FSpeedState ⊕ Option W9FSpeedVal :=
  if cls == "java/util/ArrayList" then
    .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  else
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })

private def w9fStepInvokeSpecial (st : W9FSpeedState) (cls method _desc : String) :
    Option W9FSpeedState ⊕ Option W9FSpeedVal :=
  if method != "<init>" then .inr none
  else
    match cls, st.stack with
    | "com/alexvanyo/composelife/sessionvalue/SessionValue",
      valObj :: valId :: sessId :: .heapRef addr :: rest =>
      let jh1 := st.jvmHeap.writeField addr "sessionId" sessId
      let jh2 := jh1.writeField addr "valueId" valId
      let jh3 := jh2.writeField addr "value" valObj
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh3 })
    | "kotlin/ranges/IntRange", .i32 hi :: .i32 lo :: .heapRef addr :: rest =>
      let jh1 := st.jvmHeap.writeField addr "first" (.i32 lo)
      let jh2 := jh1.writeField addr "last" (.i32 hi)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
    | _, _ => .inr none

private def w9fStepInvokeVirtual (st : W9FSpeedState) (cls method _desc : String) :
    Option W9FSpeedState ⊕ Option W9FSpeedVal :=
  match cls with
  | "androidx/compose/runtime/Composer$Companion" =>
    match method, st.stack with
    | "getEmpty", .ext .composerCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
    | _, _ => .inr none
  | "androidx/compose/foundation/layout/Arrangement" =>
    match method, st.stack with
    | "getTop", .ext .arrangementInstance :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .arrangementTop :: rest })
    | _, _ => .inr none
  | "androidx/compose/ui/Alignment$Companion" =>
    match method, st.stack with
    | "getStart", .ext .alignmentCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .alignmentStart :: rest })
    | _, _ => .inr none
  | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
    match method, st.stack with
    | "getConstructor", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .uiNodeCtor :: rest })
    | "getSetMeasurePolicy", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeSetter 1) :: rest })
    | "getSetResolvedCompositionLocals", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeSetter 2) :: rest })
    | "getSetCompositeKeyHash", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeSetter 3) :: rest })
    | "getApplyOnDeactivatedNodeAssertion", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeSetter 4) :: rest })
    | "getSetModifier", .ext .composeUiNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeSetter 5) :: rest })
    | _, _ => .inr none
  | "androidx/savedstate/serialization/SavedStateConfiguration" =>
    match method, st.stack with
    | "getSerializersModule", .ext .savedStateConfigDefault :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .serializersModule :: rest })
    | _, _ => .inr none
  | "androidx/compose/material3/SliderDefaults" =>
    match method, st.stack with
    | "colors", .i32 _ :: .ext .composer :: .ext .sliderDefaultsInstance :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .sliderColors :: rest })
    | _, _ => .inr none
  | "androidx/compose/material3/MaterialTheme" =>
    match method, st.stack with
    | "getColorScheme", .i32 _ :: .ext .composer :: .ext .materialThemeInstance :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .ext (.colorScheme st.heap.onSurfaceVariantColor) :: rest })
    | _, _ => .inr none
  | "androidx/compose/material3/ColorScheme" =>
    match method, st.stack with
    | "getOnSurfaceVariant-0d7_KjU", .ext (.colorScheme c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
    match method, st.stack with
    | "getSessionId", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "sessionId" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getValueId", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "valueId" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getValue", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _ => .inr none
  | "kotlin/uuid/Uuid$Companion" =>
    match method, st.stack with
    | "random", .ext .uuidCompanion :: rest =>
      let u := st.heap.nextUuid
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid u) :: rest,
                           heap := { st.heap with nextUuid := u + 1 } })
    | _, _ => .inr none
  | "java/lang/Number" =>
    match method, st.stack with
    | "floatValue", .ext (.boxedFloat f) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
    | _, _ => .inr none
  | "kotlin/collections/IntIterator" =>
    match method, st.stack with
    | "nextInt", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "cur",
            st.jvmHeap.readField? (.heapRef addr) "last" with
      | some (.i32 cur), some (.i32 last) =>
        let more : UInt32 := if cur == last then 0 else 1
        let jh1 := st.jvmHeap.writeField addr "cur" (.i32 (cur + 1))
        let jh2 := jh1.writeField addr "hasNext" (.i32 more)
        .inl (some { st with pc := st.pc + 1, stack := .i32 cur :: rest, jvmHeap := jh2 })
      | _, _ => .inr none
    | _, _ => .inr none
  | _ => .inr none

private def w9fStepInvokeInterface (st : W9FSpeedState) (cls method _desc : String) :
    Option W9FSpeedState ⊕ Option W9FSpeedVal :=
  match cls with
  | "androidx/compose/runtime/Composer" =>
    match method, st.stack with
    | "startRestartGroup", .i32 key :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest,
                           heap := { st.heap with startedGroups := st.heap.startedGroups ++ [key] } })
    | "startReplaceGroup", .i32 key :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with startedGroups := st.heap.startedGroups ++ [key] } })
    | "endReplaceGroup", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with endedReplaceGroups := st.heap.endedReplaceGroups + 1 } })
    | "changed", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
    | "changedInstance", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
    | "shouldExecute", .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
      let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
    | "skipToGroupEnd", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
    | "endRestartGroup", .ext .composer :: rest =>
      let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
    | "startDefaults", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "endDefaults", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "getDefaultsInvalid", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .i32 (if st.heap.defaultsInvalid then 1 else 0) :: rest })
    | "getApplier", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
    | "getCurrentCompositionLocalMap", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .compositionLocalMap :: rest })
    | "startReusableNode", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "getInserting", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
    | "createNode", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with createdNodes := st.heap.createdNodes + 1 } })
    | "useNode", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with usedNodes := st.heap.usedNodes + 1 } })
    | "endNode", .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with endedNodes := st.heap.endedNodes + 1 } })
    | "rememberedValue", .ext .composer :: rest =>
      let rv := match st.heap.rememberedCache with
        | some e => .ext e
        | none => .ext .composerEmpty
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "updateRememberedValue", _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with updatedRemembered := st.heap.updatedRemembered + 1 } })
    | _, _ => .inr none
  | "androidx/compose/runtime/ScopeUpdateScope" =>
    match method, st.stack with
    | "updateScope", .ext (.scopeLam lam) :: .ext .scopeUpdateScope :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with updatedScopes := st.heap.updatedScopes ++ [lam] } })
    | _, _ => .inr none
  | "androidx/compose/runtime/State" =>
    match method, st.stack with
    | "getValue", .ext (.mutableState slot) :: rest =>
      let u := w9fGetSlot st.heap.stateSlots slot
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid u) :: rest })
    | _, _ => .inr none
  | "androidx/compose/runtime/MutableState" =>
    match method, st.stack with
    | "setValue", .ext (.uuid u) :: .ext (.mutableState slot) :: rest =>
      let slots' := w9fSetSlot st.heap.stateSlots slot u
      .inl (some { st with pc := st.pc + 1, stack := rest,
                           heap := { st.heap with stateSlots := slots' } })
    | _, _ => .inr none
  | "androidx/compose/ui/graphics/drawscope/DrawScope" =>
    match method, st.stack with
    | "getSize-NH-jbRc", .ext (.drawScope sz) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
    | _, _ => .inr none
  | "java/lang/Iterable" =>
    match method, st.stack with
    | "iterator", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/ranges/IntRange" _) =>
        match st.jvmHeap.readField? (.heapRef addr) "first",
              st.jvmHeap.readField? (.heapRef addr) "last" with
        | some (.i32 lo), some (.i32 hi) =>
          let more : UInt32 := if lo.toBitVec.sle hi.toBitVec then 1 else 0
          let (iAddr, jh') := st.jvmHeap.allocFast
            (.instance "kotlin/collections/IntIterator"
              [("cur", .i32 lo), ("last", .i32 hi), ("hasNext", .i32 more)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef iAddr :: rest, jvmHeap := jh' })
        | _, _ => .inr none
      | _ => .inr none
    | _, _ => .inr none
  | "java/util/Iterator" =>
    match method, st.stack with
    | "hasNext", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/collections/IntIterator" _) =>
        match st.jvmHeap.readField? (.heapRef addr) "hasNext" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _ => .inr none
  | "kotlin/jvm/functions/Function1" =>
    match method, st.stack with
    | "invoke", .ext (.paramStr ps) :: .ext (.resolverFn rId) :: rest =>
      .inl (some { st with pc := st.pc + 1,
                           stack := .str ("resolved:" ++ w9fRenderParamStr ps) :: rest,
                           heap := { st.heap with resolverCalls := st.heap.resolverCalls ++ [(rId, ps)] } })
    | "invoke", .ext (.boxedDouble d) :: .ext (.setterFn 1 fnId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                           heap := { st.heap with setTargetCalls := st.heap.setTargetCalls ++ [(fnId, d)] } })
    | "invoke", .boxedInt n :: .ext (.setterFn 2 fnId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest,
                           heap := { st.heap with setGenCalls := st.heap.setGenCalls ++ [(fnId, n)] } })
    | _, _ => .inr none
  | _ => .inr none

private def w9fStepInvokeDynamic (st : W9FSpeedState) (_bsmKind _bsmArg desc : String) :
    Option W9FSpeedState ⊕ Option W9FSpeedVal :=
  match st.stack with
  -- InlineSpeedPane$lambda$1 (8 captured args above ScopeUpdateScope)
  | .i32 defMask :: .i32 changed :: scrollVal :: modVal :: setGenVal :: .i32 gen ::
    setTgtVal :: .f64 tgt :: .ext .scopeUpdateScope :: rest =>
    let lam : W9FScopeLambda :=
      .inlineSpeedPane tgt (w9fToSetterId setTgtVal) gen (w9fToSetterId setGenVal)
        (w9fToModExpr modVal) (w9fToScrollId scrollVal) changed defMask
    .inl (some { st with pc := st.pc + 1, stack := .ext (.scopeLam lam) :: .ext .scopeUpdateScope :: rest })
  -- TargetStepsPerSecondControl$lambda$12 (7 captured args above ScopeUpdateScope)
  | .i32 defMask :: .i32 changed :: .i32 maxP :: .i32 minP :: modVal :: setTgtVal :: .f64 tgt ::
    .ext .scopeUpdateScope :: rest =>
    let lam : W9FScopeLambda :=
      .targetStepsControl tgt (w9fToSetterId setTgtVal) (w9fToModExpr modVal) minP maxP changed defMask
    .inl (some { st with pc := st.pc + 1, stack := .ext (.scopeLam lam) :: .ext .scopeUpdateScope :: rest })
  -- GenerationsPerStepControl$lambda$11 (7 captured args above ScopeUpdateScope)
  | .i32 defMask :: .i32 changed :: .i32 maxP :: .i32 minP :: modVal :: setGenVal :: .i32 gen ::
    .ext .scopeUpdateScope :: rest =>
    let lam : W9FScopeLambda :=
      .generationsControl gen (w9fToSetterId setGenVal) (w9fToModExpr modVal) minP maxP changed defMask
    .inl (some { st with pc := st.pc + 1, stack := .ext (.scopeLam lam) :: .ext .scopeUpdateScope :: rest })
  -- TargetStepsPerSecondControl$lambda$11 (2 captured args above ComposableLambda key)
  | .i32 maxP :: .i32 minP :: .i32 1 :: .i32 2623319194 :: rest =>
    .inl (some { st with pc := st.pc + 1,
                         stack := .ext (.fn2SliderOverlay minP maxP) :: .i32 1 :: .i32 2623319194 :: rest })
  -- TargetStepsPerSecondControl$lambda$11$0$0 (3 captured args: minPow, maxPow, tickColor)
  | .i64 tickColor :: .i32 maxP :: .i32 minP :: rest =>
    .inl (some { st with pc := st.pc + 1,
                         stack := .ext (.fn1CanvasDraw minP maxP tickColor) :: rest })
  -- TargetStepsPerSecondControl$lambda$10$0 / GenerationsPerStepControl$lambda$10$0 (3 captured args)
  | .ext (.mutableState valSlot) :: .ext (.mutableState sessSlot) :: .ext (.setterFn sk sid) :: rest =>
    .inl (some { st with pc := st.pc + 1,
                         stack := .ext (.fn2OnSessionValueChange sk sid sessSlot valSlot) :: rest })
  -- TargetStepsPerSecondControl$lambda$8$0 / GenerationsPerStepControl$lambda$8$0 (1 captured arg)
  | .ext (.resolverFn rId) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn1ValueText rId) :: rest })
  -- Zero-capture lambdas: lambda$1$0 / lambda$4$0, lambda$7, lambda$9$0
  | _ =>
    match desc with
    | "()Lkotlin/jvm/functions/Function0;" =>
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext .fn0InitUuidState)
    | "()Lkotlin/jvm/functions/Function3;" =>
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext .fn3LabelAndValue)
    | "()Lkotlin/jvm/functions/Function1;" =>
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext .fn1TextToValue)
    | _ => .inr none

private def w9fReadSessionFieldUuid (jh : Jvm.JvmHeap W9FSpeedExt) (addr : Nat) (f : String) : Nat :=
  match jh.readField? (.heapRef addr) f with
  | some (.ext (.uuid u)) => u
  | _ => 0

private def w9fBaseStepInvokeStatic
    (powF64 : Float → Float → Float)
    (parseDouble : String → Option Float)
    (parseInt : String → Option UInt32)
    (st : W9FSpeedState) (cls method _desc : String) :
    Option W9FSpeedState ⊕ Option W9FSpeedVal :=
  -- Short-circuit Updater.set-impl for Column's setModifier before composeStdStaticStep
  match method, st.stack with
  | "set-impl", .ext (.uiNodeSetter 5) :: .ext (.modifier m) :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest,
                         heap := { st.heap with columnModifier := some m } })
  | _, _ =>
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/foundation/CanvasKt" =>
        match method, st.stack with
        | "Canvas", .i32 _ :: .ext .composer :: .ext (.fn1CanvasDraw minP maxP col) ::
          .ext (.modifier m) :: rest =>
          let call : W9FCanvasCall := { modifier := m, minPow := minP, maxPow := maxP, tickColor := col }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with canvasCalls := st.heap.canvasCalls ++ [call] } })
        | _, _ => .inr none
      | "androidx/compose/foundation/ScrollKt" =>
        match method, st.stack with
        | "rememberScrollState", .i32 _ :: .i32 _ :: .ext .composer :: .i32 initVal :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.scrollState st.heap.defaultScrollId) :: rest,
                               heap := { st.heap with
                                 rememberScrollInitials := st.heap.rememberScrollInitials ++ [initVal] } })
        | "verticalScroll$default",
          _ :: .i32 _ :: .i32 rev :: _ :: .i32 _ :: .ext (.scrollState sid) :: .ext (.modifier m) :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.modifier (.verticalScroll m sid (rev != 0))) :: rest })
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/ColumnKt" =>
        match method, st.stack with
        | "columnMeasurePolicy",
          .i32 _ :: .ext .composer :: .ext .alignmentStart :: .ext .arrangementTop :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .measurePolicy :: rest })
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/PaddingKt" =>
        match method, st.stack with
        | "padding-VpY3zN4$default",
          _ :: .i32 _ :: .f32 vert :: .f32 horiz :: .ext (.modifier m) :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.modifier (.padding m horiz vert)) :: rest })
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/SizeKt" =>
        match method, st.stack with
        | "fillMaxSize$default", _ :: .i32 _ :: .f32 frac :: .ext (.modifier m) :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.modifier (.fillMaxSize m frac)) :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/SnapshotStateKt" =>
        match method, st.stack with
        | "mutableStateOf$default", _ :: .i32 _ :: _ :: .ext (.uuid u) :: rest =>
          let slot := st.heap.stateSlots.length
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState slot) :: rest,
                               heap := { st.heap with stateSlots := st.heap.stateSlots ++ [u] } })
        | _, _ => .inr none
      | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
        match method, st.stack with
        | "rememberComposableLambda",
          .i32 _ :: .ext .composer :: _ :: .i32 _ :: .i32 key :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
        | _, _ => .inr none
      | "androidx/compose/runtime/saveable/RememberSerializableKt" =>
        match method, st.stack with
        | "rememberSerializableNullable",
          .i32 _ :: .i32 _ :: .ext .composer :: _ :: _ :: _ :: _ :: rest =>
          let u := st.heap.nextUuid
          let slot := st.heap.stateSlots.length
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState slot) :: rest,
                               heap := { st.heap with
                                 nextUuid := u + 1,
                                 stateSlots := st.heap.stateSlots ++ [u] } })
        | _, _ => .inr none
      | "androidx/compose/ui/graphics/drawscope/DrawScope" =>
        match method, st.stack with
        | "drawLine-NGM6Ib0$default",
          _ :: .i32 _ :: .i32 _ :: _ :: .f32 _ :: _ :: .i32 _ :: .f32 _ ::
          .i64 endOff :: .i64 startOff :: .i64 color :: .ext (.drawScope _) :: rest =>
          let call : W9FDrawLineCall := { color := color, startOffset := startOff, endOffset := endOff }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with drawLineCalls := st.heap.drawLineCalls ++ [call] } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
        match method, st.stack with
        | "parameterizedStringResolver", .i32 _ :: .ext .composer :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.resolverFn 1) :: rest })
        | "parameterizedStringResource", .i32 _ :: .ext .composer :: .ext (.paramStr ps) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str (w9fRenderParamStr ps) :: rest,
                               heap := { st.heap with
                                 renderedParamStrs := st.heap.renderedParamStrs ++ [ps] } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/resources/Strings_nonAndroidKt" =>
        match method, st.stack with
        | "getTargetStepsPerSecondLabel", .ext .stringsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .targetStepsLabel) :: rest })
        | "TargetStepsPerSecondLabelAndValue", .f64 v :: .ext .stringsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.paramStr (.targetStepsLabelAndValue v)) :: rest })
        | "TargetStepsPerSecondValue", .f64 v :: .ext .stringsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.paramStr (.targetStepsValue v)) :: rest })
        | "getGenerationsPerStepLabel", .ext .stringsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr .generationsLabel) :: rest })
        | "GenerationsPerStepLabelAndValue", .i32 v :: .ext .stringsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.paramStr (.generationsLabelAndValue v)) :: rest })
        | "GenerationsPerStepValue", .i32 v :: .ext .stringsInstance :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.paramStr (.generationsValue v)) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt" =>
        match method, st.stack with
        | "EditableSlider",
          .i32 _ :: .i32 _ :: .i32 _ :: .ext .composer :: .ext (.inputTransform itKind) ::
          _ :: _ :: _ :: .ext (.composableLam ovKey) :: _ :: _ :: .i32 steps :: .i32 en ::
          .ext (.modifier m) :: .ext (.kSerializer ser) :: .ext (.bijection bij) ::
          .ext (.valueRange _ lo hi) :: _ :: .heapRef svAddr :: _ :: .str lbl :: _ :: _ :: rest =>
          let sId := w9fReadSessionFieldUuid st.jvmHeap svAddr "sessionId"
          let vId := w9fReadSessionFieldUuid st.jvmHeap svAddr "valueId"
          let (vDbl, vInt) :=
            match st.jvmHeap.readField? (.heapRef svAddr) "value" with
            | some (.ext (.boxedDouble d)) => (some d, none)
            | some (.boxedInt n) => (none, some n)
            | _ => (none, none)
          let call : W9FEditableSliderCall := {
            labelText := lbl, sessionId := sId, valueId := vId,
            valueDouble := vDbl, valueInt := vInt,
            rangeStart := lo, rangeEnd := hi,
            bijection := bij, serializer := ser, modifier := m,
            enabled := en != 0, steps := steps, overlayKey := ovKey,
            inputTransform := itKind
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with
                                 editableSliderCalls := st.heap.editableSliderCalls ++ [call] } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" =>
        match method, st.stack with
        | "toValue", .ext (.floatRange lo hi) :: .ext (.bijection bij) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.valueRange bij lo hi) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt" =>
        match method, st.stack with
        | "nonNegativeDouble", .ext (.inputTransform .companion) :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.inputTransform .nonNegativeDouble) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/NonNegativeLongKt" =>
        match method, st.stack with
        | "nonNegativeLong", .ext (.inputTransform .companion) :: rest =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.inputTransform .nonNegativeLong) :: rest })
        | _, _ => .inr none
      | "java/lang/Double" =>
        match method, st.stack with
        | "valueOf", .f64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDouble v) :: rest })
        | _, _ => .inr none
      | "java/lang/Float" =>
        match method, st.stack with
        | "valueOf", .f32 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat v) :: rest })
        | _, _ => .inr none
      | "java/lang/Math" =>
        match method, st.stack with
        | "pow", .f64 exp :: .f64 base :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .f64 (powF64 base exp) :: rest })
        | _, _ => .inr none
      | "kotlin/collections/CollectionsKt" =>
        match method, st.stack with
        | "collectionSizeOrDefault", .i32 defSz :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 defSz :: rest })
        | _, _ => .inr none
      | "kotlin/jvm/internal/Reflection" =>
        match method, st.stack with
        | "typeOf", .ext (.kClass isDouble) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kType isDouble) :: rest })
        | _, _ => .inr none
      | "kotlin/ranges/RangesKt" =>
        match method, st.stack with
        | "rangeTo", .f32 hi :: .f32 lo :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.floatRange lo hi) :: rest })
        | _, _ => .inr none
      | "kotlin/text/StringsKt" =>
        match method, st.stack with
        | "toDoubleOrNull", .str s :: rest =>
          let v := match parseDouble s with
            | some d => .ext (.boxedDouble d)
            | none => .null
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | "toIntOrNull", .str s :: rest =>
          let v := match parseInt s with
            | some n => .boxedInt n
            | none => .null
          .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | _, _ => .inr none
      | "kotlinx/serialization/SerializersKt" =>
        match method, st.stack with
        | "serializer", .ext (.kType isDouble) :: rest =>
          let k := if isDouble then W9FSerializerKind.doubleSerializer else .intSerializer
          .inl (some { st with pc := st.pc + 1, stack := .ext (.kSerializer k) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt" =>
        match method, st.stack with
        | "TargetStepsPerSecondControl",
          .i32 defMask :: .i32 _ :: .ext .composer :: .i32 maxP :: .i32 minP ::
          .ext (.modifier m) :: setTgt :: .f64 tgt :: rest =>
          let call : W9FTargetControlCall := {
            targetStepsPerSecond := tgt, setterId := w9fToSetterId setTgt,
            modifier := m, minPow := minP, maxPow := maxP, defMask := defMask
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with
                                 targetControlCalls := st.heap.targetControlCalls ++ [call] } })
        | "GenerationsPerStepControl",
          .i32 defMask :: .i32 _ :: .ext .composer :: .i32 maxP :: .i32 minP ::
          .ext (.modifier m) :: setGen :: .i32 gen :: rest =>
          let call : W9FGenControlCall := {
            generationsPerStep := gen, setterId := w9fToSetterId setGen,
            modifier := m, minPow := minP, maxPow := maxP, defMask := defMask
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with
                                 genControlCalls := st.heap.genControlCalls ++ [call] } })
        | "TargetStepsPerSecondControl$lambda$2", .ext (.mutableState slot) :: rest
        | "TargetStepsPerSecondControl$lambda$5", .ext (.mutableState slot) :: rest
        | "GenerationsPerStepControl$lambda$2", .ext (.mutableState slot) :: rest
        | "GenerationsPerStepControl$lambda$5", .ext (.mutableState slot) :: rest =>
          let u := w9fGetSlot st.heap.stateSlots slot
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid u) :: rest })
        | "TargetStepsPerSecondControl$lambda$3", .ext (.uuid u) :: .ext (.mutableState slot) :: rest
        | "TargetStepsPerSecondControl$lambda$6", .ext (.uuid u) :: .ext (.mutableState slot) :: rest
        | "GenerationsPerStepControl$lambda$3", .ext (.uuid u) :: .ext (.mutableState slot) :: rest
        | "GenerationsPerStepControl$lambda$6", .ext (.uuid u) :: .ext (.mutableState slot) :: rest =>
          let slots' := w9fSetSlot st.heap.stateSlots slot u
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with stateSlots := slots' } })
        | _, _ => .inr none
      | _ => .inr none

private def w9fHooksWith
    (powF64 : Float → Float → Float := fun _ _ => Float.ofBits 0)
    (parseDouble : String → Option Float := fun _ => none)
    (parseInt : String → Option UInt32 := fun _ => none) :
    Jvm.JvmHooks W9FSpeedExt W9FSpeedHeap where
  isSubtypeOf := w9fIsSubtypeOf
  beqRefExt := w9fBeqRefExt
  extDisjointFromHeap := fun _ => true
  checkCast := w9fCheckCast
  checkInstanceOf := w9fCheckInstanceOf
  resolveStatic := w9fResolveStatic
  stepNewClass := w9fStepNewClass
  stepInvokeSpecial := w9fStepInvokeSpecial
  stepInvokeVirtual := w9fStepInvokeVirtual
  stepInvokeInterface := w9fStepInvokeInterface
  stepInvokeStatic := w9fBaseStepInvokeStatic powF64 parseDouble parseInt
  stepInvokeDynamic := w9fStepInvokeDynamic

private def w9fHooks0 : Jvm.JvmHooks W9FSpeedExt W9FSpeedHeap := w9fHooksWith

private def w9fRunVoidSub (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × W9FSpeedVal)) (st : W9FSpeedState) (rest : List W9FSpeedVal) :
    Option W9FSpeedState ⊕ Option W9FSpeedVal :=
  match Jvm.runJvmResFast w9fHooks0 fuel prog 0 prog (w9fInitState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Level-1 hooks: dispatch `InlineSpeedPaneKt` internal calls (`InlineSpeedPane`,
    `TargetStepsPerSecondControl`, `GenerationsPerStepControl`, and state-delegate setters
    `lambda$3`/`lambda$6`) directly to their real lifted bytecode progs. -/
private def w9fHooks1 : Jvm.JvmHooks W9FSpeedExt W9FSpeedHeap :=
  { w9fHooks0 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/InlineSpeedPaneKt" =>
        match method, st.stack with
        | "InlineSpeedPane",
          defMask :: ch :: comp :: scroll :: modVal :: setGen :: gen :: setTgt :: tgt :: rest =>
          w9fRunVoidSub 600 InlineSpeedPaneKt_InlineSpeedPane_prog
            [(0, tgt), (2, setTgt), (3, gen), (4, setGen), (5, modVal), (6, scroll),
             (7, comp), (8, ch), (9, defMask)] st rest
        | "TargetStepsPerSecondControl",
          defMask :: ch :: comp :: maxP :: minP :: modVal :: setTgt :: tgt :: rest =>
          w9fRunVoidSub 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog
            [(0, tgt), (2, setTgt), (3, modVal), (4, minP), (5, maxP),
             (6, comp), (7, ch), (8, defMask)] st rest
        | "GenerationsPerStepControl",
          defMask :: ch :: comp :: maxP :: minP :: modVal :: setGen :: gen :: rest =>
          w9fRunVoidSub 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog
            [(0, gen), (1, setGen), (2, modVal), (3, minP), (4, maxP),
             (5, comp), (6, ch), (7, defMask)] st rest
        | "TargetStepsPerSecondControl$lambda$3", u :: ms :: rest =>
          w9fRunVoidSub 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_3_prog
            [(0, ms), (1, u)] st rest
        | "TargetStepsPerSecondControl$lambda$6", u :: ms :: rest =>
          w9fRunVoidSub 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_6_prog
            [(0, ms), (1, u)] st rest
        | "GenerationsPerStepControl$lambda$3", u :: ms :: rest =>
          w9fRunVoidSub 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_3_prog
            [(0, ms), (1, u)] st rest
        | "GenerationsPerStepControl$lambda$6", u :: ms :: rest =>
          w9fRunVoidSub 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_6_prog
            [(0, ms), (1, u)] st rest
        | _, _ => w9fHooks0.stepInvokeStatic st cls method desc
      | _ => w9fHooks0.stepInvokeStatic st cls method desc }

/-! ### 1. `InlineSpeedPane` + recomposition lambda `lambda$1` (2 progs) -/

theorem inlineSpeedPane_active_and_skipped_equiv
    (target : Float) (gen : UInt32) (setTgtId setGenId modId scrollId : Nat)
    (paramChanged inserting returnNullScope : Bool) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := paramChanged, inserting := inserting, returnNullScope := returnNullScope }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .f64 target), (2, .ext (.setterFn 1 setTgtId)), (3, .i32 gen),
       (4, .ext (.setterFn 2 setGenId)), (5, .ext (.modifier (.custom modId))),
       (6, .ext (.scrollState scrollId)), (7, .ext .composer), (8, .i32 0), (9, .i32 0)]
    let expectedColMod : W9FModExpr :=
      .padding (.verticalScroll (.custom modId) scrollId true) (Float32.ofBits 0) (Jvm.i32ToFloat32 8)
    let expectedChildMod : W9FModExpr :=
      .padding .companion (Jvm.i32ToFloat32 16) (Float32.ofBits 0)
    let active : Bool := paramChanged || inserting
    ∃ endSt,
      Jvm.runJvmRes w9fHooks0 600 InlineSpeedPaneKt_InlineSpeedPane_prog
        (w9fInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3366083984] ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.createdNodes = (if active && inserting then 1 else 0) ∧
      endSt.heap.usedNodes = (if active && !inserting then 1 else 0) ∧
      endSt.heap.endedNodes = (if active then 1 else 0) ∧
      endSt.heap.columnModifier = (if active then some expectedColMod else none) ∧
      endSt.heap.targetControlCalls =
        (if active then
          [{ targetStepsPerSecond := target, setterId := setTgtId,
             modifier := expectedChildMod, minPow := 0, maxPow := 0, defMask := 24 }]
         else []) ∧
      endSt.heap.genControlCalls =
        (if active then
          [{ generationsPerStep := gen, setterId := setGenId,
             modifier := expectedChildMod, minPow := 0, maxPow := 0, defMask := 24 }]
         else []) ∧
      endSt.heap.updatedScopes =
        (if returnNullScope then []
         else [.inlineSpeedPane target setTgtId gen setGenId (.custom modId) scrollId 0 0]) := by
  cases paramChanged <;> cases inserting <;> cases returnNullScope <;> jvm_prove

theorem inlineSpeedPane_defaults_equiv
    (target : Float) (gen : UInt32) (setTgtId setGenId defScrollId : Nat) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := true, inserting := true, returnNullScope := false,
        defaultScrollId := defScrollId }
    -- defMask = 48 (0b110000): default Modifier (bit 4) and default rememberScrollState(Int.MAX_VALUE) (bit 5)
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .f64 target), (2, .ext (.setterFn 1 setTgtId)), (3, .i32 gen),
       (4, .ext (.setterFn 2 setGenId)), (5, .null), (6, .null),
       (7, .ext .composer), (8, .i32 0), (9, .i32 48)]
    let expectedColMod : W9FModExpr :=
      .padding (.verticalScroll .companion defScrollId true) (Float32.ofBits 0) (Jvm.i32ToFloat32 8)
    ∃ endSt,
      Jvm.runJvmRes w9fHooks0 600 InlineSpeedPaneKt_InlineSpeedPane_prog
        (w9fInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.rememberScrollInitials = [2147483647] ∧
      endSt.heap.columnModifier = some expectedColMod ∧
      endSt.heap.updatedScopes =
        [.inlineSpeedPane target setTgtId gen setGenId .companion defScrollId 0 48] := by
  jvm_prove

theorem inlineSpeedPane_recompose_lambda_equiv
    (target : Float) (gen : UInt32) (setTgtId setGenId modId scrollId : Nat) :
    let hp0 : W9FSpeedHeap := { paramChanged := false, inserting := false, returnNullScope := true }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .f64 target), (2, .ext (.setterFn 1 setTgtId)), (3, .i32 gen),
       (4, .ext (.setterFn 2 setGenId)), (5, .ext (.modifier (.custom modId))),
       (6, .ext (.scrollState scrollId)), (7, .i32 0), (8, .i32 0),
       (9, .ext .composer), (10, .i32 0)]
    let expectedChildMod : W9FModExpr :=
      .padding .companion (Jvm.i32ToFloat32 16) (Float32.ofBits 0)
    ∃ endSt,
      Jvm.runJvmRes w9fHooks1 30 InlineSpeedPaneKt_InlineSpeedPane_lambda_1_prog
        (w9fInitState s0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3366083984] ∧
      endSt.heap.targetControlCalls =
        [{ targetStepsPerSecond := target, setterId := setTgtId,
           modifier := expectedChildMod, minPow := 0, maxPow := 0, defMask := 24 }] ∧
      endSt.heap.genControlCalls =
        [{ generationsPerStep := gen, setterId := setGenId,
           modifier := expectedChildMod, minPow := 0, maxPow := 0, defMask := 24 }] := by
  jvm_prove

/-! ### 2. `TargetStepsPerSecondControl` + all 13 lambdas (14 progs) -/

theorem targetStepsPerSecondControl_active_and_skipped_equiv
    (target : Float) (setTgtId modId : Nat) (minPow maxPow : UInt32)
    (paramChanged returnNullScope : Bool) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope,
        nextUuid := 100 }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .f64 target), (2, .ext (.setterFn 1 setTgtId)), (3, .ext (.modifier (.custom modId))),
       (4, .i32 minPow), (5, .i32 maxPow), (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks0 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog
        (w9fInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3268293222] ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.editableSliderCalls =
        (if paramChanged then
          [{ labelText := "targetStepsLabel", sessionId := 100, valueId := 101,
             valueDouble := some target, valueInt := none,
             rangeStart := Jvm.i32ToFloat32 minPow, rangeEnd := Jvm.i32ToFloat32 maxPow,
             bijection := .targetStepsPerSecond, serializer := .doubleSerializer,
             modifier := .custom modId, enabled := true, steps := 0,
             overlayKey := 2623319194, inputTransform := .nonNegativeDouble }]
         else []) ∧
      endSt.heap.updatedScopes =
        (if returnNullScope then []
         else [.targetStepsControl target setTgtId (.custom modId) minPow maxPow 0 0]) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem targetStepsPerSecondControl_defaults_equiv
    (target : Float) (setTgtId : Nat) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := true, inserting := false, returnNullScope := false, nextUuid := 50 }
    -- defMask = 28 (0b11100): default modifier (bit 2), minPow=0 (bit 3), maxPow=8 (bit 4)
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .f64 target), (2, .ext (.setterFn 1 setTgtId)), (3, .null),
       (4, .i32 99), (5, .i32 99), (6, .ext .composer), (7, .i32 0), (8, .i32 28)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks0 850 InlineSpeedPaneKt_TargetStepsPerSecondControl_prog
        (w9fInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.editableSliderCalls =
        [{ labelText := "targetStepsLabel", sessionId := 50, valueId := 51,
           valueDouble := some target, valueInt := none,
           rangeStart := Jvm.i32ToFloat32 0, rangeEnd := Jvm.i32ToFloat32 8,
           bijection := .targetStepsPerSecond, serializer := .doubleSerializer,
           modifier := .companion, enabled := true, steps := 0,
           overlayKey := 2623319194, inputTransform := .nonNegativeDouble }] ∧
      endSt.heap.updatedScopes =
        [.targetStepsControl target setTgtId .companion 0 8 0 28] := by
  jvm_prove

theorem targetStepsPerSecondControl_uuid_state_init_lambdas_equiv (u0 : Nat) :
    let hp0 : W9FSpeedHeap := { nextUuid := u0 }
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_1_0_prog
        (w9fInitState [] hp0) = some (.ext (.mutableState 0), endSt) ∧
      endSt.heap.stateSlots = [u0] ∧
      endSt.heap.nextUuid = u0 + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_4_0_prog
        (w9fInitState [] hp0) = some (.ext (.mutableState 0), endSt) ∧
      endSt.heap.stateSlots = [u0] ∧
      endSt.heap.nextUuid = u0 + 1) := by
  jvm_prove

theorem targetStepsPerSecondControl_state_delegates_equiv (uSess uVal uNewSess uNewVal : Nat) :
    let hp0 : W9FSpeedHeap := { stateSlots := [uSess, uVal] }
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_2_prog
        (w9fInitState [(0, .ext (.mutableState 0))] hp0) = some (.ext (.uuid uSess), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_3_prog
        (w9fInitState [(0, .ext (.mutableState 0)), (1, .ext (.uuid uNewSess))] hp0) =
        some (.unit, endSt) ∧
      endSt.heap.stateSlots = [uNewSess, uVal]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_5_prog
        (w9fInitState [(0, .ext (.mutableState 1))] hp0) = some (.ext (.uuid uVal), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_6_prog
        (w9fInitState [(0, .ext (.mutableState 1)), (1, .ext (.uuid uNewVal))] hp0) =
        some (.unit, endSt) ∧
      endSt.heap.stateSlots = [uSess, uNewVal]) := by
  jvm_prove

theorem targetStepsPerSecondControl_text_and_parse_lambdas_equiv
    (v : Float) (resolverId : Nat) (parseDouble : String → Option Float) (input : String) :
    let hooks := w9fHooksWith (parseDouble := parseDouble)
    (∃ endSt,
      Jvm.runJvmRes hooks 60 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_7_prog
        (w9fInitState [(0, .f64 v), (2, .ext .composer), (3, .i32 0)]) =
        some (.str "targetStepsLabelAndValue", endSt) ∧
      endSt.heap.startedGroups = [1434563448] ∧
      endSt.heap.endedReplaceGroups = 1 ∧
      endSt.heap.renderedParamStrs = [.targetStepsLabelAndValue v]) ∧
    (∃ endSt,
      Jvm.runJvmRes hooks 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_8_0_prog
        (w9fInitState [(0, .ext (.resolverFn resolverId)), (1, .f64 v)]) =
        some (.str "resolved:targetStepsValue", endSt) ∧
      endSt.heap.resolverCalls = [(resolverId, .targetStepsValue v)]) ∧
    (∃ endSt,
      Jvm.runJvmRes hooks 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_9_0_prog
        (w9fInitState [(0, .str input)]) =
        some (match parseDouble input with | some d => .ext (.boxedDouble d) | none => .null, endSt)) := by
  jvm_prove

theorem targetStepsPerSecondControl_onSessionValueChange_equiv
    (fnId oldSess oldVal newSess newVal : Nat) (newTarget : Float) :
    let hp0 : W9FSpeedHeap := { stateSlots := [oldSess, oldVal] }
    let jh0 : Jvm.JvmHeap W9FSpeedExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("sessionId", .ext (.uuid oldSess)), ("valueId", .ext (.uuid oldVal)),
             ("value", .ext (.boxedDouble newTarget))],
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("sessionId", .ext (.uuid newSess)), ("valueId", .ext (.uuid newVal)),
             ("value", .ext (.boxedDouble newTarget))]] }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .ext (.setterFn 1 fnId)), (1, .ext (.mutableState 0)), (2, .ext (.mutableState 1)),
       (3, .heapRef 0), (4, .heapRef 1)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks1 60 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_10_0_prog
        (w9fInitState s0 hp0 jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.stateSlots = [newSess, newVal] ∧
      endSt.heap.setTargetCalls = [(fnId, newTarget)] := by
  jvm_prove

theorem targetStepsPerSecondControl_sliderOverlay_equiv
    (minPow maxPow : UInt32) (tickColor : UInt64)
    (active useCache : Bool) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := !useCache,
        inserting := false,
        onSurfaceVariantColor := tickColor,
        rememberedCache := if useCache then some (.fn1CanvasDraw minPow maxPow tickColor) else none }
    -- changed = 0 => shouldExecute true; changed = 2 => shouldExecute false (skip)
    let changed : UInt32 := if active then 0 else 2
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .i32 minPow), (1, .i32 maxPow), (2, .ext .composer), (3, .i32 changed)]
    let expectedMod : W9FModExpr := .fillMaxSize .companion (Float32.ofBits 0)
    ∃ endSt,
      Jvm.runJvmRes w9fHooks0 150 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_prog
        (w9fInitState s0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.skippedGroups = (if active then 0 else 1) ∧
      endSt.heap.updatedRemembered = (if active && !useCache then 1 else 0) ∧
      endSt.heap.canvasCalls =
        (if active then
          [{ modifier := expectedMod, minPow := minPow, maxPow := maxPow, tickColor := tickColor }]
         else []) := by
  cases active <;> cases useCache <;> jvm_prove

theorem targetStepsPerSecondControl_canvasDrawTicks_equiv
    (powF64 : Float → Float → Float) (tickColor sizeBits : UInt64) :
    let hooks := w9fHooksWith (powF64 := powF64)
    -- Empty range (1..0): draws 0 tick lines
    (∃ endSt,
      Jvm.runJvmRes hooks 200 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_0_0_prog
        (w9fInitState [(0, .i32 1), (1, .i32 0), (2, .i64 tickColor),
                       (4, .ext (.drawScope sizeBits))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawLineCalls = []) ∧
    -- Two-tick range (0..1): draws exact vertical tick lines for i = 0, 1
    (∃ endSt,
      Jvm.runJvmRes hooks 700 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_0_0_prog
        (w9fInitState [(0, .i32 0), (1, .i32 1), (2, .i64 tickColor),
                       (4, .ext (.drawScope sizeBits))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawLineCalls =
        [w9fTickLine powF64 tickColor sizeBits 0 1 0,
         w9fTickLine powF64 tickColor sizeBits 0 1 1]) ∧
    -- Three-tick range (0..2): draws exact vertical tick lines for i = 0, 1, 2
    (∃ endSt,
      Jvm.runJvmRes hooks 1000 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_11_0_0_prog
        (w9fInitState [(0, .i32 0), (1, .i32 2), (2, .i64 tickColor),
                       (4, .ext (.drawScope sizeBits))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.drawLineCalls =
        [w9fTickLine powF64 tickColor sizeBits 0 2 0,
         w9fTickLine powF64 tickColor sizeBits 0 2 1,
         w9fTickLine powF64 tickColor sizeBits 0 2 2]) := by
  jvm_prove

theorem targetStepsPerSecondControl_recompose_lambda_equiv
    (target : Float) (setTgtId modId : Nat) (minPow maxPow : UInt32) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := false, inserting := false, returnNullScope := true, nextUuid := 200 }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .f64 target), (2, .ext (.setterFn 1 setTgtId)), (3, .ext (.modifier (.custom modId))),
       (4, .i32 minPow), (5, .i32 maxPow), (6, .i32 0), (7, .i32 0),
       (8, .ext .composer), (9, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks1 30 InlineSpeedPaneKt_TargetStepsPerSecondControl_lambda_12_prog
        (w9fInitState s0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3268293222] ∧
      endSt.heap.editableSliderCalls =
        [{ labelText := "targetStepsLabel", sessionId := 200, valueId := 201,
           valueDouble := some target, valueInt := none,
           rangeStart := Jvm.i32ToFloat32 minPow, rangeEnd := Jvm.i32ToFloat32 maxPow,
           bijection := .targetStepsPerSecond, serializer := .doubleSerializer,
           modifier := .custom modId, enabled := true, steps := 0,
           overlayKey := 2623319194, inputTransform := .nonNegativeDouble }] := by
  jvm_prove

/-! ### 3. `GenerationsPerStepControl` + all 11 lambdas (12 progs) -/

theorem generationsPerStepControl_active_and_skipped_equiv
    (gen minPow maxPow : UInt32) (setGenId modId : Nat)
    (paramChanged returnNullScope : Bool) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope,
        nextUuid := 300 }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .i32 gen), (1, .ext (.setterFn 2 setGenId)), (2, .ext (.modifier (.custom modId))),
       (3, .i32 minPow), (4, .i32 maxPow), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks0 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog
        (w9fInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.startedGroups = [3528448073] ∧
      endSt.heap.skippedGroups = (if paramChanged then 0 else 1) ∧
      endSt.heap.editableSliderCalls =
        (if paramChanged then
          [{ labelText := "generationsLabel", sessionId := 300, valueId := 301,
             valueDouble := none, valueInt := some gen,
             rangeStart := Jvm.i32ToFloat32 minPow, rangeEnd := Jvm.i32ToFloat32 maxPow,
             bijection := .generationsPerStep, serializer := .intSerializer,
             modifier := .custom modId, enabled := true, steps := maxPow - minPow - 1,
             overlayKey := 3589267603, inputTransform := .nonNegativeLong }]
         else []) ∧
      endSt.heap.updatedScopes =
        (if returnNullScope then []
         else [.generationsControl gen setGenId (.custom modId) minPow maxPow 0 0]) := by
  cases paramChanged <;> cases returnNullScope <;> jvm_prove

theorem generationsPerStepControl_defaults_equiv
    (gen : UInt32) (setGenId : Nat) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := true, inserting := false, returnNullScope := false, nextUuid := 70 }
    -- defMask = 28 (0b11100): default modifier (bit 2), minPow=0 (bit 3), maxPow=8 (bit 4) => steps = 7
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .i32 gen), (1, .ext (.setterFn 2 setGenId)), (2, .null),
       (3, .i32 99), (4, .i32 99), (5, .ext .composer), (6, .i32 0), (7, .i32 28)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks0 850 InlineSpeedPaneKt_GenerationsPerStepControl_prog
        (w9fInitState s0 hp0) = some (.unit, endSt) ∧
      endSt.heap.editableSliderCalls =
        [{ labelText := "generationsLabel", sessionId := 70, valueId := 71,
           valueDouble := none, valueInt := some gen,
           rangeStart := Jvm.i32ToFloat32 0, rangeEnd := Jvm.i32ToFloat32 8,
           bijection := .generationsPerStep, serializer := .intSerializer,
           modifier := .companion, enabled := true, steps := 7,
           overlayKey := 3589267603, inputTransform := .nonNegativeLong }] ∧
      endSt.heap.updatedScopes =
        [.generationsControl gen setGenId .companion 0 8 0 28] := by
  jvm_prove

theorem generationsPerStepControl_uuid_state_init_lambdas_equiv (u0 : Nat) :
    let hp0 : W9FSpeedHeap := { nextUuid := u0 }
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_1_0_prog
        (w9fInitState [] hp0) = some (.ext (.mutableState 0), endSt) ∧
      endSt.heap.stateSlots = [u0] ∧
      endSt.heap.nextUuid = u0 + 1) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_4_0_prog
        (w9fInitState [] hp0) = some (.ext (.mutableState 0), endSt) ∧
      endSt.heap.stateSlots = [u0] ∧
      endSt.heap.nextUuid = u0 + 1) := by
  jvm_prove

theorem generationsPerStepControl_state_delegates_equiv (uSess uVal uNewSess uNewVal : Nat) :
    let hp0 : W9FSpeedHeap := { stateSlots := [uSess, uVal] }
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_2_prog
        (w9fInitState [(0, .ext (.mutableState 0))] hp0) = some (.ext (.uuid uSess), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_3_prog
        (w9fInitState [(0, .ext (.mutableState 0)), (1, .ext (.uuid uNewSess))] hp0) =
        some (.unit, endSt) ∧
      endSt.heap.stateSlots = [uNewSess, uVal]) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_5_prog
        (w9fInitState [(0, .ext (.mutableState 1))] hp0) = some (.ext (.uuid uVal), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fHooks0 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_6_prog
        (w9fInitState [(0, .ext (.mutableState 1)), (1, .ext (.uuid uNewVal))] hp0) =
        some (.unit, endSt) ∧
      endSt.heap.stateSlots = [uSess, uNewVal]) := by
  jvm_prove

theorem generationsPerStepControl_text_and_parse_lambdas_equiv
    (v : UInt32) (resolverId : Nat) (parseInt : String → Option UInt32) (input : String) :
    let hooks := w9fHooksWith (parseInt := parseInt)
    (∃ endSt,
      Jvm.runJvmRes hooks 60 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_7_prog
        (w9fInitState [(0, .i32 v), (1, .ext .composer), (2, .i32 0)]) =
        some (.str "generationsLabelAndValue", endSt) ∧
      endSt.heap.startedGroups = [2655432175] ∧
      endSt.heap.endedReplaceGroups = 1 ∧
      endSt.heap.renderedParamStrs = [.generationsLabelAndValue v]) ∧
    (∃ endSt,
      Jvm.runJvmRes hooks 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_8_0_prog
        (w9fInitState [(0, .ext (.resolverFn resolverId)), (1, .i32 v)]) =
        some (.str "resolved:generationsValue", endSt) ∧
      endSt.heap.resolverCalls = [(resolverId, .generationsValue v)]) ∧
    (∃ endSt,
      Jvm.runJvmRes hooks 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_9_0_prog
        (w9fInitState [(0, .str input)]) =
        some (match parseInt input with | some n => .boxedInt n | none => .null, endSt)) := by
  jvm_prove

theorem generationsPerStepControl_onSessionValueChange_equiv
    (fnId oldSess oldVal newSess newVal : Nat) (newGen : UInt32) :
    let hp0 : W9FSpeedHeap := { stateSlots := [oldSess, oldVal] }
    let jh0 : Jvm.JvmHeap W9FSpeedExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("sessionId", .ext (.uuid oldSess)), ("valueId", .ext (.uuid oldVal)),
             ("value", .boxedInt newGen)],
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValue"
            [("sessionId", .ext (.uuid newSess)), ("valueId", .ext (.uuid newVal)),
             ("value", .boxedInt newGen)]] }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .ext (.setterFn 2 fnId)), (1, .ext (.mutableState 0)), (2, .ext (.mutableState 1)),
       (3, .heapRef 0), (4, .heapRef 1)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks1 60 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_10_0_prog
        (w9fInitState s0 hp0 jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.stateSlots = [newSess, newVal] ∧
      endSt.heap.setGenCalls = [(fnId, newGen)] := by
  jvm_prove

theorem generationsPerStepControl_recompose_lambda_equiv
    (gen minPow maxPow : UInt32) (setGenId modId : Nat) :
    let hp0 : W9FSpeedHeap :=
      { paramChanged := false, inserting := false, returnNullScope := true, nextUuid := 400 }
    let s0 : List (Nat × W9FSpeedVal) :=
      [(0, .i32 gen), (1, .ext (.setterFn 2 setGenId)), (2, .ext (.modifier (.custom modId))),
       (3, .i32 minPow), (4, .i32 maxPow), (5, .i32 0), (6, .i32 0),
       (7, .ext .composer), (8, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9fHooks1 30 InlineSpeedPaneKt_GenerationsPerStepControl_lambda_11_prog
        (w9fInitState s0 hp0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [3528448073] ∧
      endSt.heap.editableSliderCalls =
        [{ labelText := "generationsLabel", sessionId := 400, valueId := 401,
           valueDouble := none, valueInt := some gen,
           rangeStart := Jvm.i32ToFloat32 minPow, rangeEnd := Jvm.i32ToFloat32 maxPow,
           bijection := .generationsPerStep, serializer := .intSerializer,
           modifier := .custom modId, enabled := true, steps := maxPow - minPow - 1,
           overlayKey := 3589267603, inputTransform := .nonNegativeLong }] := by
  jvm_prove

end UiApp.KotlinJvmVerification
