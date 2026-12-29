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
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Wave 9F Part 3: `CellShapeConfigUiKt` & `CellShapeConfigUiStateKt` (76 lifted methods)
    Covers all `CellShapeConfigUi` composables, `rememberCellShapeConfigUiState` overloads,
    the `CellShapeConfigUiState` & `CurrentShapeConfigUiState$RoundRectangleConfigUi` concrete
    implementations, `EditableSlider` wrappers, `$2$1$1` / `$2$5$1` / `$2$9$1` / `$1$1` method
    references, `setCurrentShapeType$1` coroutine bridge, and all state delegate accessors. -/

/-- Domain extension values for Wave 9F Part 3 (`CellShapeConfigUi` & `CellShapeConfigUiState`). -/
inductive W9fCsExt where
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | applier
  | compLocalMap
  | unitObj
  | modifier (tags : List String)
  | alignment (name : String)
  | arrangement (name : String)
  | uiNodeCompanion
  | uiNodeProp (name : String)
  | measurePolicy (name : String)
  | colScope
  | stringsSingleton
  | paramStr (key : String)
  | resolver
  | prefsHolder
  | prefsObj
  | composeLifePrefs
  | cellShapeCtx
  | currentShapeTypeRR
  | shapeOptionCompanion
  | shapeOptionRR
  | shapeOptionList
  | shapeOptionImmList
  | roundRectCompanion
  | roundRectVal (sizeBits : UInt32) (cornerBits : UInt32)
  | sessionValue (sid : String) (vid : String) (payload : String) (fBits : UInt32)
  | sessionValueHolder
  | localSessionInfo (sid : String)
  | uuidCompanion
  | uuid (id : String)
  | uuidSerializer
  | savedStateConfigDefault
  | serializersModule
  | serializer (tag : String)
  | ktype (tag : String)
  | mutableFloatState (slot : Nat)
  | mutableUuidState (slot : Nat)
  | floatCompanion
  | bijection
  | closedRange
  | sliderDefaults
  | sliderColors
  | inputTransCompanion
  | inputTrans
  | boxedFloat (bits : UInt32)
  | boxedInt (v : UInt32)
  | emptyCoroutineContext
  | coroutineScope
  | coroutineSuspended
  | continuation
  | jobObj
  | uiStateMock
  | rrConfigUiMock
  | lam (tag : String)
  | composableLam (key : UInt32)
  deriving Repr, Inhabited

abbrev W9fCsVal := Jvm.JvmVal W9fCsExt

/-- Verification heap for Wave 9F Part 3. -/
structure W9fCsHeap where
  allChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  suspendSetter : Bool := false
  sizeFracBits : UInt32 := 1061997773    -- 0.8f
  cornerFracBits : UInt32 := 1050253722  -- 0.3f
  sizeSid : String := "s-sid"
  sizeVid : String := "s-vid"
  cornerSid : String := "c-sid"
  cornerVid : String := "c-vid"
  nextUuidIdx : Nat := 0
  nextFloatSlot : Nat := 0
  nextUuidSlot : Nat := 0
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  emittedDropdown : Option String := none
  emittedSliders : List String := []
  recomposedCalls : List String := []
  setShapeTypeCalls : Nat := 0
  setShapeTypeMockCalls : Nat := 0
  setSizeMockCalls : Nat := 0
  setCornerMockCalls : Nat := 0
  setRRConfigCalls : Nat := 0
  holderSetValueCalls : Nat := 0
  launchedCount : Nat := 0
  deriving Inhabited

abbrev W9fCsState := Jvm.JvmState W9fCsExt W9fCsHeap

private def w9fCsBeqRefExt : W9fCsExt → W9fCsExt → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .shapeOptionRR, .shapeOptionRR => some true
  | .currentShapeTypeRR, .currentShapeTypeRR => some true
  | .uuid a, .uuid b => some (a == b)
  | _, _ => none

private def w9fCsInitState (slots : List (Nat × W9fCsVal))
    (hp : W9fCsHeap := {}) (jh : Jvm.JvmHeap W9fCsExt := {}) : W9fCsState :=
  Jvm.initJvmState slots .null hp jh

private def w9fCsBuildSlots : Nat → List W9fCsVal → List (Nat × W9fCsVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: w9fCsBuildSlots (idx + 1) vs

private def w9fCsPopArgs : Nat → List W9fCsVal → List W9fCsVal → Option (List W9fCsVal × List W9fCsVal)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => w9fCsPopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def w9fCsInvoke (hooks : Jvm.JvmHooks W9fCsExt W9fCsHeap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (args : List W9fCsVal)
    (st : W9fCsState) (rest : List W9fCsVal) (pushRet : Bool := true) :
    Option W9fCsState ⊕ Option W9fCsVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9fCsInitState (w9fCsBuildSlots 0 args) st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    let stk' := if pushRet then ret :: rest else rest
    .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def w9fCsReadFloatSlot (hp : W9fCsHeap) (slot : Nat) : UInt32 :=
  if slot == 0 then hp.sizeFracBits else hp.cornerFracBits

private def w9fCsWriteFloatSlot (hp : W9fCsHeap) (slot : Nat) (bits : UInt32) : W9fCsHeap :=
  if slot == 0 then { hp with sizeFracBits := bits } else { hp with cornerFracBits := bits }

private def w9fCsReadUuidSlot (hp : W9fCsHeap) (slot : Nat) : String :=
  match slot with
  | 0 => hp.sizeSid
  | 1 => hp.sizeVid
  | 2 => hp.cornerSid
  | _ => hp.cornerVid

private def w9fCsWriteUuidSlot (hp : W9fCsHeap) (slot : Nat) (id : String) : W9fCsHeap :=
  match slot with
  | 0 => { hp with sizeSid := id }
  | 1 => { hp with sizeVid := id }
  | 2 => { hp with cornerSid := id }
  | _ => { hp with cornerVid := id }

/-- Level 0 hooks for `CellShapeConfigUi` & `CellShapeConfigUiState`. -/
def w9fCsHooks0 : Jvm.JvmHooks W9fCsExt W9fCsHeap where
  beqRefExt := w9fCsBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function1") &&
      a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$1$1") ||
    ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function2") &&
      (a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$5$1" ||
       a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$9$1")) ||
    ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function3") &&
      a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$roundRectangleSessionValueHolder$1$1") ||
    (b == "kotlin/jvm/functions/Function2" &&
      (a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$1" ||
       a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$2")) ||
    ((b == "kotlin/jvm/functions/Function2" || b == "kotlin/coroutines/Continuation") &&
      a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1$setCurrentShapeType$1") ||
    (b == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState" &&
      a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1") ||
    ((b == "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState" ||
      b == "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi") &&
      a == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$currentShapeConfigUiState$1")
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  checkInstanceOf := Jvm.defaultCheckInstanceOf fun cls e =>
    match cls, e with
    | "androidx/compose/runtime/Applier", .applier => true
    | "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle", .currentShapeTypeRR => true
    | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi", .rrConfigUiMock => true
    | _, _ => false
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier _ => some (.ext e)
    | "androidx/compose/foundation/layout/ColumnScope", .colScope => some (.ext e)
    | "androidx/compose/foundation/text/input/InputTransformation", .inputTrans => some (.ext e)
    | "androidx/compose/foundation/text/input/InputTransformation", .inputTransCompanion => some (.ext e)
    | "androidx/compose/runtime/Composer", .composer => some (.ext e)
    | "androidx/compose/runtime/FloatState", .mutableFloatState _ => some (.ext e)
    | "androidx/compose/runtime/MutableFloatState", .mutableFloatState _ => some (.ext e)
    | "androidx/compose/runtime/State", .mutableUuidState _ => some (.ext e)
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .composeLifePrefs => some (.ext e)
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", .roundRectVal _ _ => some (.ext e)
    | "com/alexvanyo/composelife/preferences/CurrentShapeType", .currentShapeTypeRR => some (.ext e)
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .sessionValue _ _ _ _ => some (.ext e)
    | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", .shapeOptionRR => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState", .uiStateMock => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState", .rrConfigUiMock => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi", .rrConfigUiMock => some (.ext e)
    | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption", .shapeOptionRR => some (.ext e)
    | "java/lang/Iterable", .shapeOptionList => some (.ext e)
    | "java/lang/Number", .boxedFloat _ => some (.ext e)
    | "java/lang/Number", .boxedInt _ => some (.ext e)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext e)
    | "kotlin/coroutines/CoroutineContext", .emptyCoroutineContext => some (.ext e)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope => some (.ext e)
    | "kotlin/jvm/functions/Function0", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function1", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .composableLam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .lam _ => some (.ext e)
    | "kotlin/ranges/ClosedRange", .closedRange => some (.ext e)
    | "kotlin/reflect/KFunction", .lam _ => some (.ext e)
    | "kotlin/uuid/Uuid", .uuid _ => some (.ext e)
    | _, _ => none
  resolveStatic := fun st cls field _desc =>
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none =>
      match cls with
      | "androidx/compose/ui/Modifier" => if field == "Companion" then some (.ext (.modifier [])) else none
      | "androidx/compose/ui/Alignment" => if field == "Companion" then some (.ext (.alignment "Companion")) else none
      | "androidx/compose/foundation/layout/Arrangement" => if field == "INSTANCE" then some (.ext (.arrangement "INSTANCE")) else none
      | "androidx/compose/foundation/layout/ColumnScopeInstance" => if field == "INSTANCE" then some (.ext .colScope) else none
      | "androidx/compose/ui/node/ComposeUiNode" => if field == "Companion" then some (.ext .uiNodeCompanion) else none
      | "androidx/compose/runtime/Composer" => if field == "Companion" then some (.ext .composerCompanion) else none
      | "androidx/compose/material3/SliderDefaults" => if field == "INSTANCE" then some (.ext .sliderDefaults) else none
      | "androidx/compose/foundation/text/input/InputTransformation" => if field == "Companion" then some (.ext .inputTransCompanion) else none
      | "androidx/savedstate/serialization/SavedStateConfiguration" => if field == "DEFAULT" then some (.ext .savedStateConfigDefault) else none
      | "kotlin/Unit" => if field == "INSTANCE" then some (.ext .unitObj) else none
      | "kotlin/coroutines/EmptyCoroutineContext" => if field == "INSTANCE" then some (.ext .emptyCoroutineContext) else none
      | "kotlin/jvm/internal/FloatCompanionObject" => if field == "INSTANCE" then some (.ext .floatCompanion) else none
      | "kotlin/uuid/Uuid" => if field == "Companion" then some (.ext .uuidCompanion) else none
      | "kotlinx/serialization/internal/UuidSerializer" => if field == "INSTANCE" then some (.ext .uuidSerializer) else none
      | "java/lang/Float" => if field == "TYPE" then some (.ext (.ktype "Float")) else none
      | "com/alexvanyo/composelife/ui/settings/resources/Strings" => if field == "INSTANCE" then some (.ext .stringsSingleton) else none
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" => if field == "$stable" then some (.i32 0) else none
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" =>
        if field == "$stable" then some (.i32 0)
        else if field == "Companion" then some (.ext .roundRectCompanion)
        else none
      | "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle" =>
        if field == "INSTANCE" then some (.ext .currentShapeTypeRR) else none
      | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption" =>
        if field == "Companion" then some (.ext .shapeOptionCompanion) else none
      | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption$RoundRectangle" =>
        if field == "INSTANCE" then some (.ext .shapeOptionRR) else none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$1"
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$2" =>
        if field == "INSTANCE" then some (.ext (.lam cls)) else none
      | _ => none
  stepInvokeSpecial := fun st cls method _desc =>
    if method == "<init>" then
      match cls with
      | "java/lang/Object" | "kotlin/KotlinNothingValueException" =>
        match st.stack with
        | .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "java/lang/IllegalStateException" =>
        match st.stack with
        | .str msg :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "message" (.str msg)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match st.stack with
        | _ :: .i32 _ :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match st.stack with
        | .i32 _ :: .str _ :: .str _ :: _ :: recv :: .i32 _ :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "receiver" recv
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" =>
        match st.stack with
        | .f32 cf :: .f32 sf :: .heapRef addr :: rest =>
          let jh' := (st.jvmHeap.writeField addr "sizeFraction" (.f32 sf)).writeField addr "cornerFraction" (.f32 cf)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
        match st.stack with
        | valObj :: vid :: sid :: .heapRef addr :: rest =>
          let jh' := ((st.jvmHeap.writeField addr "sessionId" sid).writeField addr "valueId" vid).writeField addr "value" valObj
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | _ => .inr none
    else .inr none
  stepInvokeInterface := fun st cls method _desc =>
    if method == "startRestartGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest })
      | _ => .inr none
    else if method == "changed" || method == "changedInstance" then
      match st.stack with
      | _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.allChanged then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "shouldExecute" then
      match st.stack with
      | .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "skipToGroupEnd" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | _ => .inr none
    else if method == "endRestartGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _ => .inr none
    else if method == "updateScope" then
      match st.stack with
      | _ :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes + 1 } })
      | _ => .inr none
    else if method == "startReplaceGroup" then
      match st.stack with
      | .i32 _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "startMovableGroup" then
      match st.stack with
      | _ :: .i32 _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "endReplaceGroup" || method == "endMovableGroup" || method == "startReusableNode" || method == "useNode" || method == "endNode" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "createNode" || method == "updateRememberedValue" then
      match st.stack with
      | _ :: .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "rememberedValue" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    else if method == "getInserting" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.inserting then 1 else 0) :: rest })
      | _ => .inr none
    else if method == "getApplier" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .applier :: rest })
      | _ => .inr none
    else if method == "getCurrentCompositionLocalMap" then
      match st.stack with
      | .ext .composer :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .compLocalMap :: rest })
      | _ => .inr none
    else
      match cls with
      | "androidx/compose/runtime/FloatState" =>
        if method == "getFloatValue" then
          match st.stack with
          | .ext (.mutableFloatState sl) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits (w9fCsReadFloatSlot st.heap sl)) :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/MutableFloatState" =>
        if method == "setFloatValue" then
          match st.stack with
          | .f32 f :: .ext (.mutableFloatState sl) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := w9fCsWriteFloatSlot st.heap sl f.toBits })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/State" =>
        if method == "getValue" then
          match st.stack with
          | .ext (.mutableUuidState sl) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid (w9fCsReadUuidSlot st.heap sl)) :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/MutableState" =>
        if method == "setValue" then
          match st.stack with
          | .ext (.uuid u) :: .ext (.mutableUuidState sl) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := w9fCsWriteUuidSlot st.heap sl u })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
        if method == "getPreferences" then
          match st.stack with
          | .ext .prefsHolder :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .prefsObj :: rest })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" =>
        match method, st.stack with
        | "getInfo", .ext .sessionValueHolder :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.localSessionInfo "loc-sid") :: rest })
        | "getSessionValue", .ext .sessionValueHolder :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue "loc-sid" "loc-vid" "rr" 0) :: rest })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiState" =>
        match method, st.stack with
        | "getCurrentShapeDropdownOption", .ext .uiStateMock :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .shapeOptionRR :: rest })
        | "getCurrentShapeConfigUiState", .ext .uiStateMock :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .rrConfigUiMock :: rest })
        | "setCurrentShapeType", .ext .shapeOptionRR :: .ext .uiStateMock :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with setShapeTypeMockCalls := st.heap.setShapeTypeMockCalls + 1 } })
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CurrentShapeConfigUiState$RoundRectangleConfigUi" =>
        match method, st.stack with
        | "getSizeFractionSessionValue", .ext .rrConfigUiMock :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue "s-sid" "s-vid" "f" st.heap.sizeFracBits) :: rest })
        | "getCornerFractionSessionValue", .ext .rrConfigUiMock :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue "c-sid" "c-vid" "f" st.heap.cornerFracBits) :: rest })
        | "onSizeFractionSessionValueChange", _ :: _ :: .ext .rrConfigUiMock :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with setSizeMockCalls := st.heap.setSizeMockCalls + 1 } })
        | "onCornerFractionSessionValueChange", _ :: _ :: .ext .rrConfigUiMock :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with setCornerMockCalls := st.heap.setCornerMockCalls + 1 } })
        | _, _ => .inr none
      | "kotlin/jvm/functions/Function1" =>
        if method == "invoke" then
          match st.stack with
          | .ext (.paramStr k) :: .ext .resolver :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .str ("resolved:" ++ k) :: rest })
          | _ => .inr none
        else .inr none
      | _ => .inr none
  stepInvokeVirtual := fun st cls method _desc =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      if method == "getEmpty" then
        match st.stack with
        | .ext .composerCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
      match st.stack with
      | .ext .uiNodeCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.uiNodeProp method) :: rest })
      | _ => .inr none
    | "androidx/compose/ui/Alignment$Companion" =>
      match st.stack with
      | .ext (.alignment "Companion") :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.alignment method) :: rest })
      | _ => .inr none
    | "androidx/compose/foundation/layout/Arrangement" =>
      match st.stack with
      | .ext (.arrangement "INSTANCE") :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.arrangement method) :: rest })
      | _ => .inr none
    | "androidx/compose/material3/SliderDefaults" =>
      if method == "colors" then
        match st.stack with
        | .i32 _ :: .ext .composer :: .ext .sliderDefaults :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .sliderColors :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/savedstate/serialization/SavedStateConfiguration" =>
      if method == "getSerializersModule" then
        match st.stack with
        | .ext .savedStateConfigDefault :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .serializersModule :: rest })
        | _ => .inr none
      else .inr none
    | "kotlin/uuid/Uuid$Companion" =>
      if method == "random" then
        match st.stack with
        | .ext .uuidCompanion :: rest =>
          let n := st.heap.nextUuidIdx
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid (s!"u{n}")) :: rest,
                               heap := { st.heap with nextUuidIdx := n + 1 } })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle$Companion" =>
      if method == "serializer" then
        match st.stack with
        | .ext .roundRectCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer "RoundRectangle") :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle" =>
      match method, st.stack with
      | "getSizeFraction", .ext (.roundRectVal sf _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits sf) :: rest })
      | "getCornerFraction", .ext (.roundRectVal _ cf) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits cf) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
      match method, st.stack with
      | "getCurrentShapeType", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .currentShapeTypeRR :: rest })
      | "getRoundRectangleSessionValue", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue "rr-sid" "rr-vid" "rr" 0) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match method, st.stack with
      | "getSessionId", .ext (.sessionValue sid _ _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sid) :: rest })
      | "getValueId", .ext (.sessionValue _ vid _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid vid) :: rest })
      | "getValue", .ext (.sessionValue _ _ payload bits) :: rest =>
        let ret := if payload == "rr" then .ext (.roundRectVal st.heap.sizeFracBits st.heap.cornerFracBits) else .ext (.boxedFloat bits)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiCtx" =>
      match method, st.stack with
      | "getComposeLifePreferences$ComposeLife_ui_settings", .ext .cellShapeCtx :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composeLifePrefs :: rest })
      | "getPreferencesHolder$ComposeLife_ui_settings", .ext .cellShapeCtx :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .prefsHolder :: rest })
      | _, _ => .inr none
    | "java/lang/Number" =>
      match method, st.stack with
      | "floatValue", .ext (.boxedFloat bits) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits bits) :: rest })
      | "intValue", .ext (.boxedInt v) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method _desc =>
    if method == "checkNotNullParameter" || method == "checkNotNull" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "areEqual" then
      match st.stack with
      | b :: a :: rest =>
        let eq :=
          match a, b with
          | .ext (.uuid x), .ext (.uuid y) => x == y
          | .ext .shapeOptionRR, .ext .shapeOptionRR => true
          | .null, .null => true
          | _, _ => false
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
        | some r => r
        | none =>
          match cls with
          | "java/lang/Long" =>
            if method == "hashCode" then
              match st.stack with
              | .i64 _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
              | _ => .inr none
            else .inr none
          | "java/lang/Integer" =>
            if method == "valueOf" then
              match st.stack with
              | .i32 i :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedInt i) :: rest })
              | _ => .inr none
            else .inr none
          | "java/lang/Float" =>
            if method == "valueOf" then
              match st.stack with
              | .f32 f :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f.toBits) :: rest })
              | _ => .inr none
            else .inr none
          | "java/util/Arrays" =>
            if method == "copyOf" then
              match st.stack with
              | .i32 _ :: arr :: rest => .inl (some { st with pc := st.pc + 1, stack := arr :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/ui/unit/Dp" =>
            if method == "constructor-impl" then
              match st.stack with
              | .f32 v :: rest => .inl (some { st with pc := st.pc + 1, stack := .f32 v :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/SizeKt" =>
            if method == "height-3ABfNKs" then
              match st.stack with
              | .f32 _ :: .ext (.modifier ts) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (ts ++ ["height"])) :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/SpacerKt" =>
            if method == "Spacer" then
              match st.stack with
              | .i32 _ :: .ext .composer :: _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/foundation/layout/ColumnKt" =>
            if method == "columnMeasurePolicy" then
              match st.stack with
              | .i32 _ :: .ext .composer :: _ :: _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.measurePolicy "Column") :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/runtime/EffectsKt" =>
            if method == "createCompositionCoroutineScope" then
              match st.stack with
              | .ext .composer :: .ext .emptyCoroutineContext :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest })
              | _ => .inr none
            else .inr none
          | "androidx/compose/runtime/PrimitiveSnapshotStateKt" =>
            if method == "mutableFloatStateOf" then
              match st.stack with
              | .f32 f :: rest =>
                let sl := st.heap.nextFloatSlot
                let hp' := w9fCsWriteFloatSlot { st.heap with nextFloatSlot := sl + 1 } sl f.toBits
                .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableFloatState sl) :: rest, heap := hp' })
              | _ => .inr none
            else .inr none
          | "androidx/compose/runtime/SnapshotStateKt" =>
            if method == "mutableStateOf$default" then
              match st.stack with
              | _ :: .i32 _ :: _ :: .ext (.uuid u) :: rest =>
                let sl := st.heap.nextUuidSlot
                let hp' := w9fCsWriteUuidSlot { st.heap with nextUuidSlot := sl + 1 } sl u
                .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableUuidState sl) :: rest, heap := hp' })
              | _ => .inr none
            else .inr none
          | "androidx/compose/runtime/saveable/RememberSerializableKt" =>
            if method == "rememberSerializableNullable" then
              match w9fCsPopArgs 7 [] st.stack with
              | some (_, rest) =>
                let sl := st.heap.nextUuidSlot
                .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableUuidState sl) :: rest,
                                     heap := { st.heap with nextUuidSlot := sl + 1 } })
              | none => .inr none
            else .inr none
          | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
            if method == "rememberComposableLambda" then
              match st.stack with
              | .i32 _ :: .ext .composer :: _ :: .i32 _ :: .i32 key :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
            match method, st.stack with
            | "parameterizedStringResolver", .i32 _ :: .ext .composer :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .resolver :: rest })
            | "parameterizedStringResource", .i32 _ :: .ext .composer :: .ext (.paramStr k) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" =>
            match st.stack with
            | .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest })
            | .f32 _ :: .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest })
            | _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption_desktopKt" =>
            if method == "get_values" then
              match st.stack with
              | .ext .shapeOptionCompanion :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .shapeOptionList :: rest })
              | _ => .inr none
            else .inr none
          | "kotlinx/collections/immutable/ExtensionsKt" =>
            if method == "toImmutableList" then
              match st.stack with
              | .ext .shapeOptionList :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .shapeOptionImmList :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt" =>
            if method == "TextFieldDropdown" then
              match w9fCsPopArgs 8 [] st.stack with
              | some ((args : List W9fCsVal), rest) =>
                let lbl := match args[0]? with | some (Jvm.JvmVal.str s) => s | _ => ""
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedDropdown := some lbl } })
              | none => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt" =>
            if method == "EditableSlider" then
              match w9fCsPopArgs 23 [] st.stack with
              | some ((args : List W9fCsVal), rest) =>
                let lbl := match args[2]? with | some (Jvm.JvmVal.str s) => s | _ => ""
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedSliders := st.heap.emittedSliders ++ [lbl] } })
              | none => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/LabeledSliderKt" =>
            if method == "getIdentitySliderBijection" then
              match st.stack with
              | .ext .floatCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .bijection :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt" =>
            if method == "nonNegativeDouble" then
              match st.stack with
              | .ext .inputTransCompanion :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .inputTrans :: rest })
              | _ => .inr none
            else .inr none
          | "kotlin/ranges/RangesKt" =>
            if method == "rangeTo" then
              match st.stack with
              | .f32 _ :: .f32 _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext .closedRange :: rest })
              | _ => .inr none
            else .inr none
          | "kotlin/jvm/internal/Reflection" =>
            if method == "typeOf" then
              match st.stack with
              | .ext (.ktype t) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.ktype t) :: rest })
              | _ => .inr none
            else .inr none
          | "kotlinx/serialization/SerializersKt" =>
            if method == "serializer" then
              match st.stack with
              | .ext (.ktype t) :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer t) :: rest })
              | _ => .inr none
            else .inr none
          | "kotlin/text/StringsKt" =>
            if method == "toFloatOrNull" then
              match st.stack with
              | .str s :: rest =>
                let ret := if s == "0.5" then .ext (.boxedFloat 1056964608) else .null
                .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" =>
            if method == "rememberAsyncSessionValueHolder" then
              match st.stack with
              | .i32 _ :: .ext .composer :: .ext (.serializer _) :: _ :: .ext (.sessionValue _ _ _ _) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .sessionValueHolder :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/sessionvalue/SessionValueLeanKt" =>
            if method == "getLocalSessionId" then
              match st.stack with
              | .ext (.localSessionInfo sid) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sid) :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" =>
            if method == "setValue$default" then
              match w9fCsPopArgs 5 [] st.stack with
              | some (_, rest) =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with holderSetValueCalls := st.heap.holderSetValueCalls + 1 } })
              | none => .inr none
            else .inr none
          | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
            match method, st.stack with
            | "setCurrentShapeType", _ :: .ext .currentShapeTypeRR :: .ext .composeLifePrefs :: rest =>
              let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := { st.heap with setShapeTypeCalls := st.heap.setShapeTypeCalls + 1 } })
            | "setRoundRectangleConfig", _ :: _ :: _ :: .ext .composeLifePrefs :: rest =>
              let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := { st.heap with setRRConfigCalls := st.heap.setRRConfigCalls + 1 } })
            | _, _ => .inr none
          | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
            if method == "wrapContinuation" then
              match st.stack with
              | cont :: _ :: .i32 _ :: .str _ :: .str _ :: .str _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
              | _ => .inr none
            else .inr none
          | "kotlinx/coroutines/BuildersKt" =>
            if method == "launch$default" then
              match st.stack with
              | _ :: .i32 _ :: _ :: _ :: _ :: .ext .coroutineScope :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .jobObj :: rest,
                                     heap := { st.heap with launchedCount := st.heap.launchedCount + 1 } })
              | _ => .inr none
            else .inr none
          | "kotlin/internal/ThrowNoWhenBranchMatchedExceptionKt" =>
            if method == "throwNoWhenBranchMatchedException" then
              match st.stack with
              | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt" =>
            if method == "CellShapeConfigUi" then
              match st.stack with
              | .i32 _ :: .i32 _ :: .ext .composer :: _ :: .ext .uiStateMock :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["CellShapeConfigUi"] } })
              | .i32 _ :: .i32 _ :: .ext .composer :: _ :: .ext .composeLifePrefs :: .ext .prefsHolder :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["CellShapeConfigUiCtx"] } })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt" =>
            if method == "rememberCellShapeConfigUiState" then
              match st.stack with
              | .i32 _ :: .ext .composer :: _ :: _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .uiStateMock :: rest })
              | _ => .inr none
            else .inr none
          | _ => .inr none
  stepInvokeDynamic := fun st method _bsmArg desc =>
    if method == "LambdaMetafactory" then
      if desc.startsWith "()" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "lam0") :: st.stack })
      else
        match st.stack with
        | .ext .resolver :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "lam1") :: rest })
        | .i32 _ :: .i32 _ :: _ :: .ext .composeLifePrefs :: .ext .prefsHolder :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "recomposeCtx") :: rest })
        | .i32 _ :: .i32 _ :: _ :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.lam "recomposeState") :: rest })
        | _ => .inr none
    else .inr none

/-- Level 1 hooks: dispatches leaf `<init>`, delegate `lambda$*`, `EditableSlider.invoke`,
    method-ref `invoke`, and `setCurrentShapeType$1.invokeSuspend` onto level 0. -/
def w9fCsHooks1 : Jvm.JvmHooks W9fCsExt W9fCsHeap :=
  { w9fCsHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls with
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$1$1" =>
          match st.stack with
          | recv :: r@(.heapRef _) :: rest => w9fCsInvoke w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_2_1_1_init_prog [r, recv] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$5$1" =>
          match st.stack with
          | recv :: r@(.heapRef _) :: rest => w9fCsInvoke w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_2_5_1_init_prog [r, recv] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$9$1" =>
          match st.stack with
          | recv :: r@(.heapRef _) :: rest => w9fCsInvoke w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_2_9_1_init_prog [r, recv] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$1" =>
          match st.stack with
          | r@(.heapRef _) :: rest => w9fCsInvoke w9fCsHooks0 10 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_1_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$2" =>
          match st.stack with
          | r@(.heapRef _) :: rest => w9fCsInvoke w9fCsHooks0 10 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_2_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$roundRectangleSessionValueHolder$1$1" =>
          match st.stack with
          | recv :: r@(.heapRef _) :: rest =>
            w9fCsInvoke w9fCsHooks0 20 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_roundRectangleSessionValueHolder_1_1_init_prog [r, recv] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1$setCurrentShapeType$1" =>
          match st.stack with
          | cont :: opt :: prefs :: r@(.heapRef _) :: rest =>
            w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_init_prog [r, prefs, opt, cont] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1" =>
          match st.stack with
          | prefs :: scope :: cur :: cst :: r@(.heapRef _) :: rest =>
            w9fCsInvoke w9fCsHooks0 30 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_init_prog [r, cst, cur, scope, prefs] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$currentShapeConfigUiState$1" =>
          match w9fCsPopArgs 8 [] st.stack with
          | some (args, rest) =>
            w9fCsInvoke w9fCsHooks0 40 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_init_prog args st rest false
          | none => .inr none
        | _ => w9fCsHooks0.stepInvokeSpecial st cls method desc
      else w9fCsHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$1$1" =>
        match method, st.stack with
        | "invoke", opt :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_2_1_1_invoke_prog [r, opt] st rest false
        | _, _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$5$1" =>
        match method, st.stack with
        | "invoke", p1 :: p0 :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiKt_CellShapeConfigUi_2_5_1_invoke_prog [r, p0, p1] st rest false
        | _, _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$9$1" =>
        match method, st.stack with
        | "invoke", p1 :: p0 :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiKt_CellShapeConfigUi_2_9_1_invoke_prog [r, p0, p1] st rest false
        | _, _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$1" =>
        match method, st.stack with
        | "invoke", fl :: comp :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks0 50 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_1_invoke_prog [r, comp, fl] st rest false
        | _, _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$2" =>
        match method, st.stack with
        | "invoke", fl :: comp :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks0 50 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_2_invoke_prog [r, comp, fl] st rest false
        | _, _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$roundRectangleSessionValueHolder$1$1" =>
        match method, st.stack with
        | "invoke", cont :: nv :: ev :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks0 65 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_roundRectangleSessionValueHolder_1_1_invoke_prog [r, ev, nv, cont] st rest
        | _, _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1$setCurrentShapeType$1" =>
        match method, st.stack with
        | "invokeSuspend", arg :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks0 70 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_invokeSuspend_prog [r, arg] st rest
        | _, _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
      | _ => w9fCsHooks0.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt" then
        match method, st.stack with
        | "rememberCellShapeConfigUiState$lambda$4", s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_4_prog [s] st rest
        | "rememberCellShapeConfigUiState$lambda$5", f :: s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_5_prog [s, f] st rest false
        | "rememberCellShapeConfigUiState$lambda$7", s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_7_prog [s] st rest
        | "rememberCellShapeConfigUiState$lambda$8", f :: s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_8_prog [s, f] st rest false
        | "rememberCellShapeConfigUiState$lambda$10", s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_10_prog [s] st rest
        | "rememberCellShapeConfigUiState$lambda$11", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_11_prog [s, v] st rest false
        | "rememberCellShapeConfigUiState$lambda$13", s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_13_prog [s] st rest
        | "rememberCellShapeConfigUiState$lambda$14", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_14_prog [s, v] st rest false
        | "rememberCellShapeConfigUiState$lambda$16", s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_16_prog [s] st rest
        | "rememberCellShapeConfigUiState$lambda$17", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_17_prog [s, v] st rest false
        | "rememberCellShapeConfigUiState$lambda$19", s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_19_prog [s] st rest
        | "rememberCellShapeConfigUiState$lambda$20", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_20_prog [s, v] st rest false
        | _, _ => w9fCsHooks0.stepInvokeStatic st cls method desc
      else w9fCsHooks0.stepInvokeStatic st cls method desc }

/-- Level 2 hooks: dispatches `access$rememberCellShapeConfigUiState$lambda$*`, `create`, and
    `updateRoundRectangleConfig` onto level 1. -/
def w9fCsHooks2 : Jvm.JvmHooks W9fCsExt W9fCsHeap :=
  { w9fCsHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1$setCurrentShapeType$1", "create" =>
        match st.stack with
        | cont :: obj :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks1 35 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_create_prog [r, obj, cont] st rest
        | _ => .inr none
      | _, _ => w9fCsHooks1.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if cls == "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt" then
        match method, st.stack with
        | "access$rememberCellShapeConfigUiState$lambda$4", s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_4_prog [s] st rest
        | "access$rememberCellShapeConfigUiState$lambda$5", f :: s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_5_prog [s, f] st rest false
        | "access$rememberCellShapeConfigUiState$lambda$7", s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_7_prog [s] st rest
        | "access$rememberCellShapeConfigUiState$lambda$8", f :: s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_8_prog [s, f] st rest false
        | "access$rememberCellShapeConfigUiState$lambda$10", s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_10_prog [s] st rest
        | "access$rememberCellShapeConfigUiState$lambda$11", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_11_prog [s, v] st rest false
        | "access$rememberCellShapeConfigUiState$lambda$13", s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_13_prog [s] st rest
        | "access$rememberCellShapeConfigUiState$lambda$14", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_14_prog [s, v] st rest false
        | "access$rememberCellShapeConfigUiState$lambda$16", s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_16_prog [s] st rest
        | "access$rememberCellShapeConfigUiState$lambda$17", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_17_prog [s, v] st rest false
        | "access$rememberCellShapeConfigUiState$lambda$19", s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_19_prog [s] st rest
        | "access$rememberCellShapeConfigUiState$lambda$20", v :: s :: rest =>
          w9fCsInvoke w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_20_prog [s, v] st rest false
        | _, _ => w9fCsHooks1.stepInvokeStatic st cls method desc
      else w9fCsHooks1.stepInvokeStatic st cls method desc }

/-- Level 3 hooks: dispatches `updateRoundRectangleConfig` and `setCurrentShapeType$1.invoke` onto level 2. -/
def w9fCsHooks3 : Jvm.JvmHooks W9fCsExt W9fCsHeap :=
  { w9fCsHooks2 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, st.stack with
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$currentShapeConfigUiState$1",
          "updateRoundRectangleConfig", r@(.heapRef _) :: rest =>
        w9fCsInvoke w9fCsHooks2 50
          CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_updateRoundRectangleConfig_prog
          [r] st rest false
      | _, _, _ => w9fCsHooks2.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1$setCurrentShapeType$1", "invoke" =>
        match st.stack with
        | cont :: scope :: r@(.heapRef _) :: rest =>
          w9fCsInvoke w9fCsHooks2 120 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_invoke_prog [r, scope, cont] st rest
        | _ => .inr none
      | _, _ => w9fCsHooks2.stepInvokeVirtual st cls method desc }

/-! #### Section 1: `CellShapeConfigUiKt` (27 methods) -/

theorem cellShapeConfigUi_outer_and_lambdas_equiv :
    (∃ st, Jvm.runJvmRes w9fCsHooks0 200 CellShapeConfigUiKt_CellShapeConfigUi_prog
        (w9fCsInitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 1)]) =
      some (.unit, st) ∧ st.heap.recomposedCalls = ["CellShapeConfigUi"] ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 30 CellShapeConfigUiKt_CellShapeConfigUi_lambda_0_prog
        (w9fCsInitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .ext (.modifier [])), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["CellShapeConfigUiCtx"]) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 45 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_1_prog
        (w9fCsInitState [(0, .f32 (Float32.ofBits 1061997773)), (1, .ext .composer), (2, .i32 0)]) =
      some (.str "SizeFractionLabelAndValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_2_0_prog
        (w9fCsInitState [(0, .ext .resolver), (1, .f32 (Float32.ofBits 1061997773))]) =
      some (.str "resolved:SizeFractionValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_3_0_prog
        (w9fCsInitState [(0, .str "0.5")]) = some (.ext (.boxedFloat 1056964608), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 45 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_5_prog
        (w9fCsInitState [(0, .f32 (Float32.ofBits 1050253722)), (1, .ext .composer), (2, .i32 0)]) =
      some (.str "CornerFractionLabelAndValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_6_0_prog
        (w9fCsInitState [(0, .ext .resolver), (1, .f32 (Float32.ofBits 1050253722))]) =
      some (.str "resolved:CornerFractionValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1_7_0_prog
        (w9fCsInitState [(0, .str "0.5")]) = some (.ext (.boxedFloat 1056964608), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 30 CellShapeConfigUiKt_CellShapeConfigUi_lambda_2_prog
        (w9fCsInitState [(0, .ext .uiStateMock), (1, .ext (.modifier [])), (2, .i32 0), (3, .i32 0), (4, .ext .composer), (5, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["CellShapeConfigUi"]) := by
  jvm_prove

theorem cellShapeConfigUi_body_execute_equiv :
    ∃ st, Jvm.runJvmRes w9fCsHooks1 1300 CellShapeConfigUiKt_CellShapeConfigUi_1_prog
        (w9fCsInitState [(0, .ext .uiStateMock), (1, .null), (2, .ext .composer), (3, .i32 0), (4, .i32 2)]) =
      some (.unit, st) ∧
      st.heap.emittedDropdown = some "getShape" ∧
      st.heap.emittedSliders = ["getSizeFractionLabel", "getCornerFractionLabel"] ∧
      st.heap.updatedScopes = 1 := by
  jvm_prove

theorem cellShapeConfigUi_body_skip_equiv :
    ∃ st, Jvm.runJvmRes w9fCsHooks1 200 CellShapeConfigUiKt_CellShapeConfigUi_1_prog
        (w9fCsInitState [(0, .ext .uiStateMock), (1, .ext (.modifier [])), (2, .ext .composer), (3, .i32 0), (4, .i32 0)]
          { allChanged := false }) =
      some (.unit, st) ∧ st.heap.skippedGroups = 1 ∧ st.heap.emittedSliders = [] := by
  jvm_prove

theorem cellShapeConfigUi_inner_refs_and_sliders_equiv :
    let c211 := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$1$1"
    let c251 := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$5$1"
    let c291 := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$2$9$1"
    let cEd1 := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$1"
    let cEd2 := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt$CellShapeConfigUi$lambda$1$$inlined$EditableSlider$2"
    let jh211 : Jvm.JvmHeap W9fCsExt := { objects := #[.instance c211 [("receiver", .ext .uiStateMock)]] }
    let jh251 : Jvm.JvmHeap W9fCsExt := { objects := #[.instance c251 [("receiver", .ext .rrConfigUiMock)]] }
    let jh291 : Jvm.JvmHeap W9fCsExt := { objects := #[.instance c291 [("receiver", .ext .rrConfigUiMock)]] }
    let jhEd1 : Jvm.JvmHeap W9fCsExt := { objects := #[.instance cEd1 []] }
    let jhEd2 : Jvm.JvmHeap W9fCsExt := { objects := #[.instance cEd2 []] }
    let sv : W9fCsVal := .ext (.sessionValue "s" "v" "f" 1056964608)
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_2_1_1_init_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .uiStateMock)] {} { objects := #[.instance c211 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiKt_CellShapeConfigUi_2_1_1_invoke_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .shapeOptionRR)] {} jh211) = some (.unit, st) ∧ st.heap.setShapeTypeMockCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 35 CellShapeConfigUiKt_CellShapeConfigUi_2_1_1_invoke_1_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .shapeOptionRR)] {} jh211) = some (.ext .unitObj, st) ∧ st.heap.setShapeTypeMockCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_2_5_1_init_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .rrConfigUiMock)] {} { objects := #[.instance c251 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 30 CellShapeConfigUiKt_CellShapeConfigUi_2_5_1_invoke_prog
        (w9fCsInitState [(0, .heapRef 0), (1, sv), (2, sv)] {} jh251) = some (.unit, st) ∧ st.heap.setSizeMockCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 40 CellShapeConfigUiKt_CellShapeConfigUi_2_5_1_invoke_1_prog
        (w9fCsInitState [(0, .heapRef 0), (1, sv), (2, sv)] {} jh251) = some (.ext .unitObj, st) ∧ st.heap.setSizeMockCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiKt_CellShapeConfigUi_2_9_1_init_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .rrConfigUiMock)] {} { objects := #[.instance c291 []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 30 CellShapeConfigUiKt_CellShapeConfigUi_2_9_1_invoke_prog
        (w9fCsInitState [(0, .heapRef 0), (1, sv), (2, sv)] {} jh291) = some (.unit, st) ∧ st.heap.setCornerMockCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 40 CellShapeConfigUiKt_CellShapeConfigUi_2_9_1_invoke_1_prog
        (w9fCsInitState [(0, .heapRef 0), (1, sv), (2, sv)] {} jh291) = some (.ext .unitObj, st) ∧ st.heap.setCornerMockCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 15 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_1_init_prog
        (w9fCsInitState [(0, .heapRef 0)] {} jhEd1) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 45 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_1_invoke_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] {} jhEd1) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 60 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_1_invoke_1_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .composer), (2, .ext (.boxedInt 0))] {} jhEd1) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 20 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_1_clinit_prog
        (w9fCsInitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? cEd1 "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 15 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_2_init_prog
        (w9fCsInitState [(0, .heapRef 0)] {} jhEd2) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 45 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_2_invoke_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] {} jhEd2) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 60 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_2_invoke_1_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .composer), (2, .ext (.boxedInt 0))] {} jhEd2) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 20 CellShapeConfigUiKt_CellShapeConfigUi_lambda_1__inlined_EditableSlider_2_clinit_prog
        (w9fCsInitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? cEd2 "INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

/-! #### Section 2: `CellShapeConfigUiStateKt` (49 methods) -/

theorem rememberCellShapeConfigUiState_overloads_equiv :
    (∃ st, Jvm.runJvmRes w9fCsHooks0 50 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_prog
        (w9fCsInitState [(0, .ext .cellShapeCtx), (1, .ext .composer), (2, .i32 0)]) =
      some (.ext .uiStateMock, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 50 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_prog
        (w9fCsInitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .ext .composer), (3, .i32 0)]) =
      some (.ext .uiStateMock, st)) := by
  jvm_prove

theorem rememberCellShapeConfigUiState_main_equiv :
    ∃ st, Jvm.runJvmRes w9fCsHooks1 950 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_2_prog
        (w9fCsInitState [(0, .ext .composeLifePrefs), (1, .ext .prefsObj), (2, .ext .composer), (3, .i32 0)]) =
      some (.heapRef 10, st) := by
  jvm_prove

theorem rememberCellShapeConfigUiState_delegates_and_accessors_equiv :
    let f0 : W9fCsVal := .ext (.mutableFloatState 0)
    let f1 : W9fCsVal := .ext (.mutableFloatState 1)
    let u0 : W9fCsVal := .ext (.mutableUuidState 0)
    let u1 : W9fCsVal := .ext (.mutableUuidState 1)
    let u2 : W9fCsVal := .ext (.mutableUuidState 2)
    let u3 : W9fCsVal := .ext (.mutableUuidState 3)
    let nv := Float32.ofBits 1056964608
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_4_prog (w9fCsInitState [(0, f0)]) = some (.f32 (Float32.ofBits 1061997773), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_5_prog (w9fCsInitState [(0, f0), (1, .f32 nv)]) = some (.unit, st) ∧ st.heap.sizeFracBits = 1056964608) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_7_prog (w9fCsInitState [(0, f1)]) = some (.f32 (Float32.ofBits 1050253722), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_8_prog (w9fCsInitState [(0, f1), (1, .f32 nv)]) = some (.unit, st) ∧ st.heap.cornerFracBits = 1056964608) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_10_prog (w9fCsInitState [(0, u0)]) = some (.ext (.uuid "s-sid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_11_prog (w9fCsInitState [(0, u0), (1, .ext (.uuid "ns"))]) = some (.unit, st) ∧ st.heap.sizeSid = "ns") ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_13_prog (w9fCsInitState [(0, u1)]) = some (.ext (.uuid "s-vid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_14_prog (w9fCsInitState [(0, u1), (1, .ext (.uuid "nv"))]) = some (.unit, st) ∧ st.heap.sizeVid = "nv") ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_16_prog (w9fCsInitState [(0, u2)]) = some (.ext (.uuid "c-sid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_17_prog (w9fCsInitState [(0, u2), (1, .ext (.uuid "cs"))]) = some (.unit, st) ∧ st.heap.cornerSid = "cs") ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_19_prog (w9fCsInitState [(0, u3)]) = some (.ext (.uuid "c-vid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_20_prog (w9fCsInitState [(0, u3), (1, .ext (.uuid "cv"))]) = some (.unit, st) ∧ st.heap.cornerVid = "cv") ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_9_0_prog (w9fCsInitState []) = some (.ext (.mutableUuidState 0), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_12_0_prog (w9fCsInitState []) = some (.ext (.mutableUuidState 0), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_15_0_prog (w9fCsInitState []) = some (.ext (.mutableUuidState 0), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_lambda_18_0_prog (w9fCsInitState []) = some (.ext (.mutableUuidState 0), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_4_prog (w9fCsInitState [(0, f0)]) = some (.f32 (Float32.ofBits 1061997773), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_5_prog (w9fCsInitState [(0, f0), (1, .f32 nv)]) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_7_prog (w9fCsInitState [(0, f1)]) = some (.f32 (Float32.ofBits 1050253722), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_8_prog (w9fCsInitState [(0, f1), (1, .f32 nv)]) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_10_prog (w9fCsInitState [(0, u0)]) = some (.ext (.uuid "s-sid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_11_prog (w9fCsInitState [(0, u0), (1, .ext (.uuid "ns"))]) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_13_prog (w9fCsInitState [(0, u1)]) = some (.ext (.uuid "s-vid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_14_prog (w9fCsInitState [(0, u1), (1, .ext (.uuid "nv"))]) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_16_prog (w9fCsInitState [(0, u2)]) = some (.ext (.uuid "c-sid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_17_prog (w9fCsInitState [(0, u2), (1, .ext (.uuid "cs"))]) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_19_prog (w9fCsInitState [(0, u3)]) = some (.ext (.uuid "c-vid"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 30 CellShapeConfigUiStateKt_access_rememberCellShapeConfigUiState_lambda_20_prog (w9fCsInitState [(0, u3), (1, .ext (.uuid "cv"))]) = some (.unit, st)) := by
  jvm_prove

theorem rememberCellShapeConfigUiState_impl_classes_equiv :
    let cState := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1"
    let cCoro := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$1$setCurrentShapeType$1"
    let cCurr := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$currentShapeConfigUiState$1"
    let cHold := "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiStateKt$rememberCellShapeConfigUiState$roundRectangleSessionValueHolder$1$1"
    let jhState : Jvm.JvmHeap W9fCsExt :=
      { objects := #[.instance cCurr [],
          .instance cState [("$currentShapeType", .ext .currentShapeTypeRR),
            ("$currentShapeConfigUiState", .heapRef 0),
            ("$coroutineScope", .ext .coroutineScope),
            ("$composeLifePreferences", .ext .composeLifePrefs)]] }
    let jhCoro : Jvm.JvmHeap W9fCsExt :=
      { objects := #[.instance cCoro [("$composeLifePreferences", .ext .composeLifePrefs),
          ("$option", .ext .shapeOptionRR), ("label", .i32 0)]] }
    let jhCurr : Jvm.JvmHeap W9fCsExt :=
      { objects := #[.instance cCurr [
          ("$sizeFractionSessionId$delegate", .ext (.mutableUuidState 0)),
          ("$sizeFractionValueId$delegate", .ext (.mutableUuidState 1)),
          ("$sizeFraction$delegate", .ext (.mutableFloatState 0)),
          ("$cornerFractionSessionId$delegate", .ext (.mutableUuidState 2)),
          ("$cornerFractionValueId$delegate", .ext (.mutableUuidState 3)),
          ("$cornerFraction$delegate", .ext (.mutableFloatState 1)),
          ("$roundRectangleSessionValueHolder", .ext .sessionValueHolder)]] }
    let jhHold : Jvm.JvmHeap W9fCsExt := { objects := #[.instance cHold [("receiver", .ext .composeLifePrefs)]] }
    let svMatchS : W9fCsVal := .ext (.sessionValue "s-sid" "s-vid" "f" 1061997773)
    let svNewS : W9fCsVal := .ext (.sessionValue "s-sid2" "s-vid2" "f" 1056964608)
    let svMatchC : W9fCsVal := .ext (.sessionValue "c-sid" "c-vid" "f" 1050253722)
    let svNewC : W9fCsVal := .ext (.sessionValue "c-sid2" "c-vid2" "f" 1045220557)
    let svRR : W9fCsVal := .ext (.sessionValue "rr-sid" "rr-vid" "rr" 0)
    (∃ st, Jvm.runJvmRes w9fCsHooks0 30 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_init_prog
        (w9fCsInitState [(0, .heapRef 1), (1, .ext .currentShapeTypeRR), (2, .heapRef 0), (3, .ext .coroutineScope), (4, .ext .composeLifePrefs)] {} jhState) =
      some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 40 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_getCurrentShapeDropdownOption_prog
        (w9fCsInitState [(0, .heapRef 1)] {} jhState) = some (.ext .shapeOptionRR, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 20 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_getCurrentShapeConfigUiState_prog
        (w9fCsInitState [(0, .heapRef 1)] {} jhState) = some (.heapRef 0, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 50 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_prog
        (w9fCsInitState [(0, .heapRef 1), (1, .ext .shapeOptionRR)] {} jhState) = some (.unit, st) ∧ st.heap.launchedCount = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 30 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_init_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .composeLifePrefs), (2, .ext .shapeOptionRR), (3, .null)] {} { objects := #[.instance cCoro []] }) =
      some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 70 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_invokeSuspend_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .unitObj)] {} jhCoro) = some (.ext .unitObj, st) ∧ st.heap.setShapeTypeCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 35 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_create_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhCoro) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks2 120 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_invoke_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhCoro) = some (.ext .unitObj, st) ∧ st.heap.setShapeTypeCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks3 140 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_1_setCurrentShapeType_1_invoke_1_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .ext .continuation)] {} jhCoro) = some (.ext .unitObj, st) ∧ st.heap.setShapeTypeCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 40 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_init_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext (.mutableUuidState 0)), (2, .ext (.mutableUuidState 1)), (3, .ext (.mutableFloatState 0)),
                         (4, .ext (.mutableUuidState 2)), (5, .ext (.mutableUuidState 3)), (6, .ext (.mutableFloatState 1)), (7, .ext .sessionValueHolder)]
          {} { objects := #[.instance cCurr []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks2 50 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_getSizeFractionSessionValue_prog
        (w9fCsInitState [(0, .heapRef 0)] {} jhCurr) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks2 50 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_getCornerFractionSessionValue_prog
        (w9fCsInitState [(0, .heapRef 0)] {} jhCurr) = some (.heapRef 1, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks2 50 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_updateRoundRectangleConfig_prog
        (w9fCsInitState [(0, .heapRef 0)] {} jhCurr) = some (.unit, st) ∧ st.heap.holderSetValueCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks3 100 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_onSizeFractionSessionValueChange_prog
        (w9fCsInitState [(0, .heapRef 0), (1, svMatchS), (2, svNewS)] {} jhCurr) =
      some (.unit, st) ∧ st.heap.sizeFracBits = 1056964608 ∧ st.heap.holderSetValueCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks3 100 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_currentShapeConfigUiState_1_onCornerFractionSessionValueChange_prog
        (w9fCsInitState [(0, .heapRef 0), (1, svMatchC), (2, svNewC)] {} jhCurr) =
      some (.unit, st) ∧ st.heap.cornerFracBits = 1045220557 ∧ st.heap.holderSetValueCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 25 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_roundRectangleSessionValueHolder_1_1_init_prog
        (w9fCsInitState [(0, .heapRef 0), (1, .ext .composeLifePrefs)] {} { objects := #[.instance cHold []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks0 70 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_roundRectangleSessionValueHolder_1_1_invoke_prog
        (w9fCsInitState [(0, .heapRef 0), (1, svRR), (2, svRR), (3, .ext .continuation)] {} jhHold) =
      some (.ext .unitObj, st) ∧ st.heap.setRRConfigCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fCsHooks1 80 CellShapeConfigUiStateKt_rememberCellShapeConfigUiState_roundRectangleSessionValueHolder_1_1_invoke_1_prog
        (w9fCsInitState [(0, .heapRef 0), (1, svRR), (2, svRR), (3, .ext .continuation)] {} jhHold) =
      some (.ext .unitObj, st) ∧ st.heap.setRRConfigCalls = 1) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
