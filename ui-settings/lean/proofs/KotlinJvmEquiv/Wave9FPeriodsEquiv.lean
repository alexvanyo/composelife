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

/-! ### Wave 9F Part 2: `CellStatePruningPeriodUiKt`, `PatternCollectionsSynchronizationPeriodUiKt`,
    and their `ComposableSingletons` + `EditableSlider` + `$1$1` inner classes (44 lifted methods) -/

/-- Domain extension values for Wave 9F Part 2 (period slider UIs). -/
inductive W9fP2Ext where
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | unitObj
  | modifier (isDefault : Bool)
  | stringsSingleton
  | paramStr (key : String)
  | prefsHolder
  | prefsObj
  | composeLifePrefs
  | dateTimePeriod (tag : String)
  | sessionValue (tag : String) (valBits : UInt64) (valId : String)
  | sessionValueHolder (tag : String)
  | localSessionInfo (sessionId : String)
  | uuid (id : String)
  | mutableState (id : Nat)
  | serializer (tag : String)
  | ktype (tag : String)
  | durationCompanion
  | durationUnit (name : String)
  | dateTimePeriodCompanion
  | sliderDefaults
  | sliderColors
  | inputTransCompanion
  | inputTrans (name : String)
  | bijection (name : String)
  | closedRange
  | resolver
  | boxedDouble (bits : UInt64)
  | boxedInt (v : UInt32)
  | continuation
  | coroutineSuspended
  | lam (bsm : String)
  | composableLam (key : UInt32)
  | fn3 (name : String)
  deriving Repr, Inhabited

abbrev W9fP2Val := Jvm.JvmVal W9fP2Ext

/-- Verification heap for Wave 9F Part 2. -/
structure W9fP2Heap where
  allChanged : Bool := true
  inserting : Bool := false
  returnNullScope : Bool := false
  suspendSetter : Bool := false
  stateVal : W9fP2Val := .ext (.sessionValue "init" 0 "v0")
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  emittedText : Option String := none
  emittedSlider : Option (String × String) := none
  recomposedCalls : List String := []
  setHolderCalls : List (String × String) := []
  setPruningCalls : Nat := 0
  setSyncPeriodCalls : Nat := 0
  deriving Inhabited

abbrev W9fP2State := Jvm.JvmState W9fP2Ext W9fP2Heap

private def w9fP2BeqRefExt : W9fP2Ext → W9fP2Ext → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | _, _ => none

private def w9fP2InitState (slots : List (Nat × W9fP2Val))
    (hp : W9fP2Heap := {}) (jh : Jvm.JvmHeap W9fP2Ext := {}) : W9fP2State :=
  Jvm.initJvmState slots .null hp jh

private def w9fP2BuildSlots : Nat → List W9fP2Val → List (Nat × W9fP2Val)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: w9fP2BuildSlots (idx + 1) vs

private def w9fP2PopArgs : Nat → List W9fP2Val → List W9fP2Val → Option (List W9fP2Val × List W9fP2Val)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => w9fP2PopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def w9fP2Invoke (hooks : Jvm.JvmHooks W9fP2Ext W9fP2Heap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (args : List W9fP2Val)
    (st : W9fP2State) (rest : List W9fP2Val) (pushRet : Bool := true) :
    Option W9fP2State ⊕ Option W9fP2Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9fP2InitState (w9fP2BuildSlots 0 args) st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    let stk' := if pushRet then ret :: rest else rest
    .inl (some { st with pc := st.pc + 1, stack := stk', jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level 0 hooks for both period slider UIs and their singletons. -/
def w9fP2Hooks0 : Jvm.JvmHooks W9fP2Ext W9fP2Heap where
  beqRefExt := w9fP2BeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function3") &&
      (a == "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$1$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$1$1")) ||
    (b == "kotlin/jvm/functions/Function2" &&
      (a == "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$$inlined$EditableSlider$1" ||
       a == "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$$inlined$EditableSlider$1"))
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier _ => some (.ext e)
    | "androidx/compose/runtime/Composer", .composer => some (.ext e)
    | "androidx/compose/runtime/MutableState", .mutableState _ => some (.ext e)
    | "androidx/compose/runtime/State", .mutableState _ => some (.ext e)
    | "androidx/compose/foundation/text/input/InputTransformation", .inputTrans _ => some (.ext e)
    | "androidx/compose/foundation/text/input/InputTransformation", .inputTransCompanion => some (.ext e)
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .composeLifePrefs => some (.ext e)
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", .sessionValue _ _ _ => some (.ext e)
    | "com/alexvanyo/composelife/ui/mobile/component/SliderBijection", .bijection _ => some (.ext e)
    | "java/lang/Number", .boxedDouble _ => some (.ext e)
    | "java/lang/Number", .boxedInt _ => some (.ext e)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext e)
    | "kotlin/ranges/ClosedRange", .closedRange => some (.ext e)
    | "kotlin/jvm/functions/Function1", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function2", .composableLam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .lam _ => some (.ext e)
    | "kotlin/jvm/functions/Function3", .fn3 _ => some (.ext e)
    | "kotlin/reflect/KFunction", .fn3 _ => some (.ext e)
    | _, _ => none
  resolveStatic := fun st cls field _desc =>
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none =>
      match cls with
      | "androidx/compose/ui/Modifier" =>
        if field == "Companion" then some (.ext (.modifier true)) else none
      | "androidx/compose/runtime/Composer" =>
        if field == "Companion" then some (.ext .composerCompanion) else none
      | "androidx/compose/material3/SliderDefaults" =>
        if field == "INSTANCE" then some (.ext .sliderDefaults) else none
      | "androidx/compose/foundation/text/input/InputTransformation" =>
        if field == "Companion" then some (.ext .inputTransCompanion) else none
      | "kotlin/Unit" =>
        if field == "INSTANCE" then some (.ext .unitObj) else none
      | "kotlin/time/Duration" =>
        if field == "Companion" then some (.ext .durationCompanion) else none
      | "kotlin/time/DurationUnit" => some (.ext (.durationUnit field))
      | "kotlinx/datetime/DateTimePeriod" =>
        if field == "Companion" then some (.ext .dateTimePeriodCompanion) else none
      | "java/lang/Double" =>
        if field == "TYPE" then some (.ext (.ktype "Double")) else none
      | "com/alexvanyo/composelife/ui/settings/resources/Strings" =>
        if field == "INSTANCE" then some (.ext .stringsSingleton) else none
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"
      | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
        if field == "$stable" then some (.i32 0) else none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection" =>
        if field == "INSTANCE" then some (.ext (.bijection "PruningBijection")) else none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection" =>
        if field == "INSTANCE" then some (.ext (.bijection "SyncPeriodBijection")) else none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$$inlined$EditableSlider$1"
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$$inlined$EditableSlider$1" =>
        if field == "INSTANCE" then some (.ext (.lam cls)) else none
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$CellStatePruningPeriodUiKt" =>
        if field == "INSTANCE" then some (.ext (.lam "CS_Pruning"))
        else if field == "lambda$368011037" then some .null
        else none
      | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsSynchronizationPeriodUiKt" =>
        if field == "INSTANCE" then some (.ext (.lam "CS_SyncPeriod"))
        else if field == "lambda$-1394510025" then some .null
        else none
      | _ => none
  stepInvokeSpecial := fun st cls method _desc =>
    if method == "<init>" then
      match cls with
      | "java/lang/Object" =>
        match st.stack with
        | .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match st.stack with
        | .i32 _ :: .str _ :: .str _ :: _ :: recv :: .i32 _ :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "receiver" recv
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
      | .i32 _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "endReplaceGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else if method == "rememberedValue" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _ => .inr none
    else if method == "updateRememberedValue" then
      match st.stack with
      | _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match cls with
      | "androidx/compose/runtime/State" =>
        if method == "getValue" then
          match st.stack with
          | .ext (.mutableState _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := st.heap.stateVal :: rest })
          | _ => .inr none
        else .inr none
      | "androidx/compose/runtime/MutableState" =>
        if method == "setValue" then
          match st.stack with
          | v :: .ext (.mutableState _) :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with stateVal := v } })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
        if method == "getPreferences" then
          match st.stack with
          | .ext .prefsHolder :: rest =>
            .inl (some { st with pc := st.pc + 1, stack := .ext .prefsObj :: rest })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder" =>
        match method, st.stack with
        | "getInfo", .ext (.sessionValueHolder tag) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.localSessionInfo tag) :: rest })
        | "getSessionValue", .ext (.sessionValueHolder tag) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue tag 0 "v1") :: rest })
        | "setValue", .ext (.uuid vid) :: .ext (.dateTimePeriod dtp) :: .ext (.sessionValueHolder _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with setHolderCalls := st.heap.setHolderCalls ++ [(dtp, vid)] } })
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
        | .ext .composerCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
        | _ => .inr none
      else .inr none
    | "androidx/compose/material3/SliderDefaults" =>
      if method == "colors" then
        match st.stack with
        | .i32 _ :: .ext .composer :: .ext .sliderDefaults :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .sliderColors :: rest })
        | _ => .inr none
      else .inr none
    | "kotlinx/datetime/DateTimePeriod$Companion" =>
      if method == "serializer" then
        match st.stack with
        | .ext .dateTimePeriodCompanion :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer "DateTimePeriod") :: rest })
        | _ => .inr none
      else .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
      match method, st.stack with
      | "getCellStatePruningPeriodSessionValue", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue "pruning" 0 "v0") :: rest })
      | "getPatternCollectionsSynchronizationPeriodSessionValue", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue "syncPeriod" 0 "v0") :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/sessionvalue/SessionValue" =>
      match method, st.stack with
      | "map", _ :: .ext (.sessionValue tag bits vid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue (tag ++ ".mapped") bits vid) :: rest })
      | "getValue", .ext (.sessionValue _ bits _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDouble bits) :: rest })
      | "getValueId", .ext (.sessionValue _ _ vid) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid vid) :: rest })
      | _, _ => .inr none
    | "java/lang/Number" =>
      match method, st.stack with
      | "doubleValue", .ext (.boxedDouble bits) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.ofBits bits) :: rest })
      | "intValue", .ext (.boxedInt v) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$CellStatePruningPeriodUiKt" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 368011037) :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsSynchronizationPeriodUiKt" =>
      match st.stack with
      | _ :: rest => .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam 2900457271) :: rest })
      | _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method _desc =>
    if method == "checkNotNullParameter" || method == "checkNotNull" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
        | some r => r
        | none =>
          match cls with
          | "androidx/compose/runtime/SnapshotStateKt" =>
            if method == "mutableStateOf$default" then
              match st.stack with
              | _ :: .i32 _ :: _ :: initVal :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.mutableState 0) :: rest,
                                     heap := { st.heap with stateVal := initVal } })
              | _ => .inr none
            else .inr none
          | "androidx/compose/runtime/internal/ComposableLambdaKt" =>
            match method, st.stack with
            | "composableLambdaInstance", _ :: .i32 _ :: .i32 key :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
            | "rememberComposableLambda", .i32 _ :: .ext .composer :: _ :: .i32 _ :: .i32 key :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.composableLam key) :: rest })
            | _, _ => .inr none
          | "androidx/compose/material3/TextKt" =>
            if method == "Text-Nvy7gAk" then
              match w9fP2PopArgs 22 [] st.stack with
              | some (.str txt :: _, rest) =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedText := some txt } })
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
            | .f64 _ :: .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr method) :: rest })
            | _ => .inr none
          | "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" =>
            if method == "rememberAsyncSessionValueHolder" then
              match st.stack with
              | .i32 _ :: .ext .composer :: .ext (.serializer _) :: _ :: .ext (.sessionValue tag _ _) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValueHolder tag) :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/sessionvalue/SessionValueLeanKt" =>
            if method == "getLocalSessionId" then
              match st.stack with
              | .ext (.localSessionInfo sid) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sid) :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/timeutil/PeriodUntilKt" =>
            match method, st.stack with
            | "getApproximateDurationInMinutes", .ext (.dateTimePeriod _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .f64 (Float.ofBits 4633641066610819072) :: rest })
            | "getApproximateDuration", .ext (.dateTimePeriod _) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 3600000000000 :: rest })
            | _, _ => .inr none
          | "kotlin/time/Duration" =>
            match method, st.stack with
            | "getInWholeMinutes-impl", .i64 d :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 d :: rest })
            | "getInWholeNanoseconds-impl", .i64 d :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 d :: rest })
            | _, _ => .inr none
          | "kotlin/time/DurationKt" =>
            match method, st.stack with
            | "toDuration", .ext (.durationUnit "DAYS") :: .i32 d :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 (d.toUInt64 * 1440) :: rest })
            | "toDuration", .ext (.durationUnit "MINUTES") :: .i32 m :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 (m.toUInt64 * 60000000000) :: rest })
            | "toDuration", .ext (.durationUnit "MINUTES") :: .f64 _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .i64 60000000000 :: rest })
            | _, _ => .inr none
          | "kotlinx/datetime/DateTimePeriodKt" =>
            if method == "toDateTimePeriod-LRDsOJo" then
              match st.stack with
              | .i64 _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.dateTimePeriod "fromDuration") :: rest })
              | _ => .inr none
            else .inr none
          | "kotlin/ranges/RangesKt" =>
            if method == "rangeTo" then
              match st.stack with
              | .f64 _ :: .f64 _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext .closedRange :: rest })
              | _ => .inr none
            else .inr none
          | "kotlin/jvm/internal/Reflection" =>
            if method == "typeOf" then
              match st.stack with
              | .ext (.ktype t) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.ktype t) :: rest })
              | _ => .inr none
            else .inr none
          | "kotlinx/serialization/SerializersKt" =>
            if method == "serializer" then
              match st.stack with
              | .ext (.ktype t) :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.serializer t) :: rest })
              | _ => .inr none
            else .inr none
          | "kotlin/text/StringsKt" =>
            if method == "toDoubleOrNull" then
              match st.stack with
              | .str s :: rest =>
                let ret := if s == "60.0" then .ext (.boxedDouble 4633641066610819072) else .null
                .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/util/NonNegativeDoubleKt" =>
            if method == "nonNegativeDouble" then
              match st.stack with
              | .ext .inputTransCompanion :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := .ext (.inputTrans "nonNegativeDouble") :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt" =>
            if method == "EditableSlider" then
              match w9fP2PopArgs 23 [] st.stack with
              | some ((args : List W9fP2Val), rest) =>
                let lbl := match args[2]? with | some (Jvm.JvmVal.str s) => s | _ => ""
                let bij := match args[7]? with | some (Jvm.JvmVal.ext (W9fP2Ext.bijection b)) => b | _ => ""
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with emittedSlider := some (lbl, bij) } })
              | none => .inr none
            else .inr none
          | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
            match method, st.stack with
            | "setCellStatePruningPeriod", _ :: _ :: _ :: .ext .composeLifePrefs :: rest =>
              let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := { st.heap with setPruningCalls := st.heap.setPruningCalls + 1 } })
            | "setPatternCollectionsSynchronizationPeriod", _ :: _ :: _ :: .ext .composeLifePrefs :: rest =>
              let ret := if st.heap.suspendSetter then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := { st.heap with setSyncPeriodCalls := st.heap.setSyncPeriodCalls + 1 } })
            | _, _ => .inr none
          | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
            if method == "wrapContinuation" then
              match st.stack with
              | cont :: _ :: .i32 _ :: .str _ :: .str _ :: .str _ :: rest =>
                .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
              | _ => .inr none
            else .inr none
          | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt" =>
            match method with
            | "CellStatePruningPeriodUi" =>
              match w9fP2PopArgs 6 [] st.stack with
              | some (_, rest) =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["PruningPeriodUi"] } })
              | none => .inr none
            | _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt" =>
            match method with
            | "PatternCollectionsSynchronizationPeriodUi" =>
              match w9fP2PopArgs 6 [] st.stack with
              | some (_, rest) =>
                .inl (some { st with pc := st.pc + 1, stack := rest,
                                     heap := { st.heap with recomposedCalls := st.heap.recomposedCalls ++ ["SyncPeriodUi"] } })
              | none => .inr none
            | _ => .inr none
          | _ => .inr none
  stepInvokeDynamic := fun st method bsmArg desc =>
    if method == "LambdaMetafactory" then
      match desc.utf8ByteSize with
      | 34 => Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lam bsmArg))
      | 66 => Jvm.stepInvokeDynamicPopN st 1 (fun _ => .ext (.lam bsmArg))
      | 132 => Jvm.stepInvokeDynamicPopN st 2 (fun _ => .ext (.lam bsmArg))
      | 151 | 202 => Jvm.stepInvokeDynamicPopN st 5 (fun _ => .ext (.lam bsmArg))
      | _ => .inr none
    else .inr none

/-- Level 1 hooks: dispatches lifted `<init>`, `lambda$3`, `lambda$4`, `EditableSlider$1.invoke`,
    and `$1$1.invoke` onto level 0. -/
def w9fP2Hooks1 : Jvm.JvmHooks W9fP2Ext W9fP2Heap :=
  { w9fP2Hooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" then
        match cls with
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$$inlined$EditableSlider$1" =>
          match st.stack with
          | r@(.heapRef _) :: rest =>
            w9fP2Invoke w9fP2Hooks0 10 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi__inlined_EditableSlider_1_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$1$1" =>
          match st.stack with
          | recv :: r@(.heapRef _) :: rest =>
            w9fP2Invoke w9fP2Hooks0 20 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_1_init_prog [r, recv] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$CellStatePruningPeriodUiKt" =>
          match st.stack with
          | r@(.heapRef _) :: rest =>
            w9fP2Invoke w9fP2Hooks0 10 ComposableSingletons_CellStatePruningPeriodUiKt_init_prog [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$$inlined$EditableSlider$1" =>
          match st.stack with
          | r@(.heapRef _) :: rest =>
            w9fP2Invoke w9fP2Hooks0 10
              PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi__inlined_EditableSlider_1_init_prog
              [r] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$1$1" =>
          match st.stack with
          | recv :: r@(.heapRef _) :: rest =>
            w9fP2Invoke w9fP2Hooks0 20
              PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_1_init_prog
              [r, recv] st rest false
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsSynchronizationPeriodUiKt" =>
          match st.stack with
          | r@(.heapRef _) :: rest =>
            w9fP2Invoke w9fP2Hooks0 10 ComposableSingletons_PatternCollectionsSynchronizationPeriodUiKt_init_prog [r] st rest false
          | _ => .inr none
        | _ => w9fP2Hooks0.stepInvokeSpecial st cls method desc
      else w9fP2Hooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$$inlined$EditableSlider$1" =>
        match method, st.stack with
        | "invoke", fl :: comp :: r@(.heapRef _) :: rest =>
          w9fP2Invoke w9fP2Hooks0 50 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi__inlined_EditableSlider_1_invoke_prog [r, comp, fl] st rest false
        | _, _ => w9fP2Hooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$1$1" =>
        match method, st.stack with
        | "invoke", cont :: nv :: ev :: r@(.heapRef _) :: rest =>
          w9fP2Invoke w9fP2Hooks0 60 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_1_invoke_prog [r, ev, nv, cont] st rest
        | _, _ => w9fP2Hooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$$inlined$EditableSlider$1" =>
        match method, st.stack with
        | "invoke", fl :: comp :: r@(.heapRef _) :: rest =>
          w9fP2Invoke w9fP2Hooks0 50
            PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi__inlined_EditableSlider_1_invoke_prog
            [r, comp, fl] st rest false
        | _, _ => w9fP2Hooks0.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$1$1" =>
        match method, st.stack with
        | "invoke", cont :: nv :: ev :: r@(.heapRef _) :: rest =>
          w9fP2Invoke w9fP2Hooks0 60
            PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_1_invoke_prog
            [r, ev, nv, cont] st rest
        | _, _ => w9fP2Hooks0.stepInvokeVirtual st cls method desc
      | _ => w9fP2Hooks0.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt", "CellStatePruningPeriodUi$lambda$3" =>
        match st.stack with
        | ms :: rest =>
          w9fP2Invoke w9fP2Hooks0 25 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_3_prog [ms] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt", "CellStatePruningPeriodUi$lambda$4" =>
        match st.stack with
        | v :: ms :: rest =>
          w9fP2Invoke w9fP2Hooks0 25 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_4_prog [ms, v] st rest false
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt", "PatternCollectionsSynchronizationPeriodUi$lambda$3" =>
        match st.stack with
        | ms :: rest =>
          w9fP2Invoke w9fP2Hooks0 25
            PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_3_prog [ms] st rest
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt", "PatternCollectionsSynchronizationPeriodUi$lambda$4" =>
        match st.stack with
        | v :: ms :: rest =>
          w9fP2Invoke w9fP2Hooks0 25
            PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_4_prog [ms, v] st rest false
        | _ => .inr none
      | _, _ => w9fP2Hooks0.stepInvokeStatic st cls method desc }

/-! #### Section 1: `CellStatePruningPeriodUiKt` + `ComposableSingletons` (22 methods) -/

theorem cellStatePruningPeriodUi_compose_and_lambdas_equiv :
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 250 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_prog
        (w9fP2InitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 1)]) =
      some (.unit, st) ∧ st.heap.recomposedCalls = ["PruningPeriodUi"] ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 700 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_prog
        (w9fP2InitState [(0, .ext (.sessionValue "pruning" 0 "v0")), (1, .ext (.fn3 "setPruning")), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 4)]) =
      some (.unit, st) ∧ st.heap.emittedSlider = some ("getCellStatePruningPeriod", "PruningBijection") ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 120 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_prog
        (w9fP2InitState [(0, .ext (.sessionValue "pruning" 0 "v0")), (1, .ext (.fn3 "setPruning")), (2, .ext (.modifier false)), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { allChanged := false }) =
      some (.unit, st) ∧ st.heap.skippedGroups = 1 ∧ st.heap.emittedSlider = none) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_3_prog
        (w9fP2InitState [(0, .ext (.mutableState 0))]) =
      some (.ext (.sessionValue "init" 0 "v0"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_4_prog
        (w9fP2InitState [(0, .ext (.mutableState 0)), (1, .ext (.sessionValue "updated" 4633641066610819072 "v2"))]) =
      some (.unit, st) ∧ st.heap.stateVal = .ext (.sessionValue "updated" 4633641066610819072 "v2")) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 30 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_1_prog
        (w9fP2InitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .ext (.modifier true)), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["PruningPeriodUi"]) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 20 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_2_0_prog
        (w9fP2InitState [(0, .ext (.dateTimePeriod "1h"))]) =
      some (.f64 (Float.ofBits 4633641066610819072), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 45 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_5_prog
        (w9fP2InitState [(0, .f64 (Float.ofBits 4633641066610819072)), (2, .ext .composer), (3, .i32 0)]) =
      some (.str "CellStatePruningPeriodLabelAndValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_6_0_prog
        (w9fP2InitState [(0, .ext .resolver), (1, .f64 (Float.ofBits 4633641066610819072))]) =
      some (.str "resolved:CellStatePruningPeriodValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 20 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_7_0_prog
        (w9fP2InitState [(0, .str "60.0")]) =
      some (.ext (.boxedDouble 4633641066610819072), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 60 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_8_0_prog
        (w9fP2InitState [(0, .ext (.sessionValueHolder "pruning")), (1, .ext (.mutableState 0)),
                         (2, .ext (.sessionValue "old" 0 "v1")), (3, .ext (.sessionValue "new" 4633641066610819072 "v2"))]) =
      some (.ext .unitObj, st) ∧ st.heap.setHolderCalls = [("fromDuration", "v2")]) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 30 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_lambda_9_prog
        (w9fP2InitState [(0, .ext (.sessionValue "pruning" 0 "v0")), (1, .ext (.fn3 "setPruning")), (2, .ext (.modifier true)), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["PruningPeriodUi"]) := by
  jvm_prove

theorem cellStatePruningPeriodUi_inner_and_singletons_equiv :
    let clsEd := "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$$inlined$EditableSlider$1"
    let cls11 := "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUiKt$CellStatePruningPeriodUi$1$1"
    let clsCs := "com/alexvanyo/composelife/ui/settings/ComposableSingletons$CellStatePruningPeriodUiKt"
    let jhEd : Jvm.JvmHeap W9fP2Ext := { objects := #[.instance clsEd []] }
    let jh11 : Jvm.JvmHeap W9fP2Ext := { objects := #[.instance cls11 [("receiver", .ext .composeLifePrefs)]] }
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 15 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi__inlined_EditableSlider_1_init_prog
        (w9fP2InitState [(0, .heapRef 0)] {} jhEd) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 45 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi__inlined_EditableSlider_1_invoke_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] {} jhEd) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 60 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi__inlined_EditableSlider_1_invoke_1_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext .composer), (2, .ext (.boxedInt 0))] {} jhEd) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 20 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi__inlined_EditableSlider_1_clinit_prog
        (w9fP2InitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? clsEd "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_1_init_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext .composeLifePrefs)] {} { objects := #[.instance cls11 []] }) =
      some (.unit, st) ∧ st.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .composeLifePrefs)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 70 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_1_invoke_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext (.sessionValue "e" 0 "v0")), (2, .ext (.sessionValue "n" 0 "v1")), (3, .ext .continuation)] {} jh11) =
      some (.ext .unitObj, st) ∧ st.heap.setPruningCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 80 CellStatePruningPeriodUiKt_CellStatePruningPeriodUi_1_1_invoke_1_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext (.sessionValue "e" 0 "v0")), (2, .ext (.sessionValue "n" 0 "v1")), (3, .ext .continuation)] {} jh11) =
      some (.ext .unitObj, st) ∧ st.heap.setPruningCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 15 ComposableSingletons_CellStatePruningPeriodUiKt_init_prog
        (w9fP2InitState [(0, .heapRef 0)] {} { objects := #[.instance clsCs []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 ComposableSingletons_CellStatePruningPeriodUiKt_getLambda_368011037_ComposeLife_ui_settings_prog
        (w9fP2InitState [(0, .heapRef 0)]) = some (.ext (.composableLam 368011037), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 90 ComposableSingletons_CellStatePruningPeriodUiKt__get_lambda_368011037__lambda_0_prog
        (w9fP2InitState [(0, .ext .composer), (1, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedText = some "getCellStatePruningPeriodSuffix") ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 20 ComposableSingletons_CellStatePruningPeriodUiKt_clinit_prog
        (w9fP2InitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? clsCs "INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

/-! #### Section 2: `PatternCollectionsSynchronizationPeriodUiKt` + `ComposableSingletons` (22 methods) -/

theorem syncPeriodUi_compose_and_lambdas_equiv :
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 250 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_prog
        (w9fP2InitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 1)]) =
      some (.unit, st) ∧ st.heap.recomposedCalls = ["SyncPeriodUi"] ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 700 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_prog
        (w9fP2InitState [(0, .ext (.sessionValue "syncPeriod" 0 "v0")), (1, .ext (.fn3 "setSyncPeriod")), (2, .null), (3, .ext .composer), (4, .i32 0), (5, .i32 4)]) =
      some (.unit, st) ∧ st.heap.emittedSlider = some ("getPatternCollectionsSynchronizationPeriod", "SyncPeriodBijection") ∧ st.heap.updatedScopes = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 120 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_prog
        (w9fP2InitState [(0, .ext (.sessionValue "syncPeriod" 0 "v0")), (1, .ext (.fn3 "setSyncPeriod")), (2, .ext (.modifier false)), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
          { allChanged := false }) =
      some (.unit, st) ∧ st.heap.skippedGroups = 1 ∧ st.heap.emittedSlider = none) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_3_prog
        (w9fP2InitState [(0, .ext (.mutableState 0))]) =
      some (.ext (.sessionValue "init" 0 "v0"), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_4_prog
        (w9fP2InitState [(0, .ext (.mutableState 0)), (1, .ext (.sessionValue "updated" 4633641066610819072 "v2"))]) =
      some (.unit, st) ∧ st.heap.stateVal = .ext (.sessionValue "updated" 4633641066610819072 "v2")) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 30 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_1_prog
        (w9fP2InitState [(0, .ext .prefsHolder), (1, .ext .composeLifePrefs), (2, .ext (.modifier true)), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["SyncPeriodUi"]) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 35 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_2_0_prog
        (w9fP2InitState [(0, .ext (.dateTimePeriod "1h"))]) =
      some (.f64 (Jvm.i64ToFloat 3600000000000 / Jvm.i64ToFloat 60000000000), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 45 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_5_prog
        (w9fP2InitState [(0, .f64 (Float.ofBits 4633641066610819072)), (2, .ext .composer), (3, .i32 0)]) =
      some (.str "PatternCollectionsSynchronizationPeriodLabelAndValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_6_0_prog
        (w9fP2InitState [(0, .ext .resolver), (1, .f64 (Float.ofBits 4633641066610819072))]) =
      some (.str "resolved:PatternCollectionsSynchronizationPeriodValue", st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 20 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_7_0_prog
        (w9fP2InitState [(0, .str "60.0")]) =
      some (.ext (.boxedDouble 4633641066610819072), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 60 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_8_0_prog
        (w9fP2InitState [(0, .ext (.sessionValueHolder "syncPeriod")), (1, .ext (.mutableState 0)),
                         (2, .ext (.sessionValue "old" 0 "v1")), (3, .ext (.sessionValue "new" 4633641066610819072 "v2"))]) =
      some (.ext .unitObj, st) ∧ st.heap.setHolderCalls = [("fromDuration", "v2")]) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 30 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_lambda_9_prog
        (w9fP2InitState [(0, .ext (.sessionValue "syncPeriod" 0 "v0")), (1, .ext (.fn3 "setSyncPeriod")), (2, .ext (.modifier true)), (3, .i32 0), (4, .i32 0), (5, .ext .composer), (6, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.recomposedCalls = ["SyncPeriodUi"]) := by
  jvm_prove

theorem syncPeriodUi_inner_and_singletons_equiv :
    let clsEd := "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$$inlined$EditableSlider$1"
    let cls11 := "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUiKt$PatternCollectionsSynchronizationPeriodUi$1$1"
    let clsCs := "com/alexvanyo/composelife/ui/settings/ComposableSingletons$PatternCollectionsSynchronizationPeriodUiKt"
    let jhEd : Jvm.JvmHeap W9fP2Ext := { objects := #[.instance clsEd []] }
    let jh11 : Jvm.JvmHeap W9fP2Ext := { objects := #[.instance cls11 [("receiver", .ext .composeLifePrefs)]] }
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 15 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi__inlined_EditableSlider_1_init_prog
        (w9fP2InitState [(0, .heapRef 0)] {} jhEd) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 45 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi__inlined_EditableSlider_1_invoke_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext .composer), (2, .i32 0)] {} jhEd) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 60 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi__inlined_EditableSlider_1_invoke_1_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext .composer), (2, .ext (.boxedInt 0))] {} jhEd) = some (.ext .unitObj, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 20 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi__inlined_EditableSlider_1_clinit_prog
        (w9fP2InitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? clsEd "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_1_init_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext .composeLifePrefs)] {} { objects := #[.instance cls11 []] }) =
      some (.unit, st) ∧ st.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .composeLifePrefs)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 70 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_1_invoke_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext (.sessionValue "e" 0 "v0")), (2, .ext (.sessionValue "n" 0 "v1")), (3, .ext .continuation)] {} jh11) =
      some (.ext .unitObj, st) ∧ st.heap.setSyncPeriodCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 80 PatternCollectionsSynchronizationPeriodUiKt_PatternCollectionsSynchronizationPeriodUi_1_1_invoke_1_prog
        (w9fP2InitState [(0, .heapRef 0), (1, .ext (.sessionValue "e" 0 "v0")), (2, .ext (.sessionValue "n" 0 "v1")), (3, .ext .continuation)] {} jh11) =
      some (.ext .unitObj, st) ∧ st.heap.setSyncPeriodCalls = 1) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 15 ComposableSingletons_PatternCollectionsSynchronizationPeriodUiKt_init_prog
        (w9fP2InitState [(0, .heapRef 0)] {} { objects := #[.instance clsCs []] }) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 25 ComposableSingletons_PatternCollectionsSynchronizationPeriodUiKt_getLambda__1394510025_ComposeLife_ui_settings_prog
        (w9fP2InitState [(0, .heapRef 0)]) = some (.ext (.composableLam 2900457271), st)) ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks0 90 ComposableSingletons_PatternCollectionsSynchronizationPeriodUiKt__get_lambda__1394510025__lambda_0_prog
        (w9fP2InitState [(0, .ext .composer), (1, .i32 0)]) =
      some (.ext .unitObj, st) ∧ st.heap.emittedText = some "getPatternCollectionsSynchronizationPeriodSuffix") ∧
    (∃ st, Jvm.runJvmRes w9fP2Hooks1 20 ComposableSingletons_PatternCollectionsSynchronizationPeriodUiKt_clinit_prog
        (w9fP2InitState []) = some (.unit, st) ∧ st.jvmHeap.getStatic? clsCs "INSTANCE" = some (.heapRef 0)) := by
  jvm_prove

end UiSettings.KotlinJvmVerification
