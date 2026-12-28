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

/-! ### End-to-End Settings Round-Trip Behavioral Verification

Proves the complete end-to-end settings toggle round-trip over **real lifted JVM bytecode**
across all 6 compiled layers for all 5 boolean settings (`DisableAGSLUi`, `DisableOpenGLUi`,
`DoNotKeepProcessUi`, `EnableWindowShapeClippingUi`, `ClipboardWatchingOnboardingCompletedUi`):

1. **Metro DI Factory**: `<Setting>$MetroFactory.create` → `<Setting>$MetroFactory.invoke`
   instantiates the live `<Setting>` wrapper holding `preferencesHolder` & `composeLifePreferences`.
2. **Initial Composition**: `__GENERATED__CALLABLES__Kt.<Setting>` → `<Setting>.invoke` →
   `<Setting>Kt.<Setting>` → `<Setting>Kt.<Setting>_1` reads `LoadedComposeLifePreferences.<getter>`
   and emits `LabeledSwitch(label, checked = b₀, onCheckedChange = cb)` capturing the real `$1$1`
   setter reference on the JVM heap.
3. **User Toggle Event**: invoking the emitted `onCheckedChange` callback (`<Setting>$lambda$2$0`)
   with `!b₀` allocates `$3$1$1`, launches it via `BuildersKt.launch$default`, runs lifted
   `$3$1$1.invoke_1` → `$3$1$1.invoke` → `$3$1$1.create` + `$3$1$1.invokeSuspend` →
   `$1$1.invoke_1` → `$1$1.invoke` → `ComposeLifePreferencesKt.<setter>(!b₀)`, mutating the live
   `LoadedComposeLifePreferences` state from `b₀` to `!b₀` while preserving all other 4 settings.
4. **Post-Toggle Recomposition**: re-running `__GENERATED__CALLABLES__Kt.<Setting>` observes the
   updated preference `!b₀` and emits `LabeledSwitch(label, checked = !b₀)`.
5. **Unchanged Recomposition Skip**: re-running `__GENERATED__CALLABLES__Kt.<Setting>` when inputs
   are unchanged hits `skipToGroupEnd` cleanly without invoking inner composables, emitting switches,
   or mutating preferences. -/

/-- Live `LoadedComposeLifePreferences` boolean projection for the 5 toggle settings. -/
structure LiveBoolPrefs where
  disableAGSL : Bool := false
  disableOpenGL : Bool := false
  doNotKeepProcess : Bool := false
  enableWindowShapeClipping : Bool := false
  completedClipboardWatchingOnboarding : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- The 5 boolean toggle settings verified end-to-end. -/
inductive BoolSettingKind where
  | disableAGSL
  | disableOpenGL
  | doNotKeepProcess
  | enableWindowShapeClipping
  | clipboardOnboarding
  deriving DecidableEq, Repr, Inhabited

def BoolSettingKind.get (k : BoolSettingKind) (p : LiveBoolPrefs) : Bool :=
  match k with
  | .disableAGSL => p.disableAGSL
  | .disableOpenGL => p.disableOpenGL
  | .doNotKeepProcess => p.doNotKeepProcess
  | .enableWindowShapeClipping => p.enableWindowShapeClipping
  | .clipboardOnboarding => p.completedClipboardWatchingOnboarding

def BoolSettingKind.set (k : BoolSettingKind) (p : LiveBoolPrefs) (v : Bool) : LiveBoolPrefs :=
  match k with
  | .disableAGSL => { p with disableAGSL := v }
  | .disableOpenGL => { p with disableOpenGL := v }
  | .doNotKeepProcess => { p with doNotKeepProcess := v }
  | .enableWindowShapeClipping => { p with enableWindowShapeClipping := v }
  | .clipboardOnboarding => { p with completedClipboardWatchingOnboarding := v }

def BoolSettingKind.label : BoolSettingKind → String
  | .disableAGSL => "DisableAGSL"
  | .disableOpenGL => "DisableOpenGL"
  | .doNotKeepProcess => "DoNotKeepProcess"
  | .enableWindowShapeClipping => "EnableWindowShapeClipping"
  | .clipboardOnboarding => "ClipboardWatchingOnboardingCompleted"

/-- Pure specification: toggling setting `k` flips `k` and leaves every other setting unchanged,
    and toggling twice restores the exact original `LiveBoolPrefs`. -/
theorem liveBoolPrefs_toggle_spec (p : LiveBoolPrefs) (k k' : BoolSettingKind) :
    k.get (k.set p (!k.get p)) = !k.get p ∧
    (k' ≠ k → k'.get (k.set p (!k.get p)) = k'.get p) ∧
    k.set (k.set p (!k.get p)) (!(k.get (k.set p (!k.get p)))) = p := by
  cases p <;> cases k <;> cases k' <;> simp [BoolSettingKind.get, BoolSettingKind.set]

/-- Domain extension values for end-to-end settings round-trip JVM execution. -/
inductive RtExt where
  | composer
  | composerCompanion
  | composerEmpty
  | scopeUpdateScope
  | unitObj
  | modifier (isDefault : Bool)
  | providerPrefsHolder
  | providerComposeLifePrefs
  | prefsHolder
  | prefsObj
  | composeLifePrefs
  | stringsSingleton
  | paramStr (key : String)
  | emptyCoroutineContext
  | coroutineScope
  | coroutineSuspended
  | continuation
  | jobObj
  | boxedBool (v : Bool)
  | onCheckedLam (setterAddr : Nat)
  | recomposeLam
  deriving Repr, Inhabited

abbrev RtVal := Jvm.JvmVal RtExt

/-- Live state threaded across factory creation, composition, toggle, and recomposition. -/
structure RtHeap where
  prefs : LiveBoolPrefs := {}
  allChanged : Bool := true
  inserting : Bool := false
  renderedSwitches : List (String × Bool) := []
  lastCapturedSetter : Option Nat := none
  skippedGroups : Nat := 0
  updatedScopes : Nat := 0
  deriving Repr, Inhabited

abbrev RtState := Jvm.JvmState RtExt RtHeap

private def rtBeqRefExt : RtExt → RtExt → Option Bool
  | .composer, .composer => some true
  | .composerEmpty, .composerEmpty => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unitObj => some false
  | .unitObj, .coroutineSuspended => some false
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | _, _ => none

private def rtInitState (slots : List (Nat × RtVal))
    (hp : RtHeap := {}) (jh : Jvm.JvmHeap RtExt := {}) : RtState :=
  Jvm.initJvmState slots .null hp jh

private def rtPopArgs : Nat → List RtVal → List RtVal → Option (List RtVal × List RtVal)
  | 0, acc, st => some (acc, st)
  | n + 1, acc, v :: rest => rtPopArgs n (v :: acc) rest
  | _ + 1, _, [] => none

private def rtPopUntilScope : List RtVal → Option (List RtVal × List RtVal)
  | .ext .scopeUpdateScope :: rest => some ([], .ext .scopeUpdateScope :: rest)
  | v :: rest =>
    match rtPopUntilScope rest with
    | some (caps, tail) => some (v :: caps, tail)
    | none => none
  | [] => none

private def rtBuildSlots : Nat → List RtVal → List (Nat × RtVal)
  | _, [] => []
  | idx, v :: vs => (idx, v) :: rtBuildSlots (idx + 1) vs

private def rtCallVoid (hooks : Jvm.JvmHooks RtExt RtHeap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (arity : Nat)
    (st : RtState) : Sum (Option RtState) (Option RtVal) :=
  match rtPopArgs arity [] st.stack with
  | some (args, rest) =>
    match Jvm.runJvmResFast hooks fuel prog 0 prog (rtInitState (rtBuildSlots 0 args) st.heap st.jvmHeap) with
    | some (_, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | none => .inr none
  | none => .inr none

private def rtCallRet (hooks : Jvm.JvmHooks RtExt RtHeap) (fuel : Nat)
    (prog : List UiSettings.JvmVerification.JvmInstr) (arity : Nat)
    (st : RtState) : Sum (Option RtState) (Option RtVal) :=
  match rtPopArgs arity [] st.stack with
  | some (args, rest) =>
    match Jvm.runJvmResFast hooks fuel prog 0 prog (rtInitState (rtBuildSlots 0 args) st.heap st.jvmHeap) with
    | some (ret, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | none => .inr none
  | none => .inr none

private def rtIsSubtypeOf (a b : String) : Bool :=
  a == b || b == "java/lang/Object" ||
  ((b == "kotlin/reflect/KFunction" || b == "kotlin/jvm/functions/Function2") &&
    (a == "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1")) ||
  (b == "kotlin/coroutines/Continuation" &&
    (a == "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" ||
     a == "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1"))

/-- Level 0 hooks: live `LoadedComposeLifePreferences` getters/setters, `LabeledSwitch` recorder,
    `Provider.invoke`, Compose runtime, and Kotlin coroutine/function-reference runtime helpers. -/
def rtHooks0 : Jvm.JvmHooks RtExt RtHeap where
  beqRefExt := rtBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := rtIsSubtypeOf
  stepNewClass := fun st cls =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier _ => some (.ext e)
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", .prefsHolder => some (.ext e)
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .composeLifePrefs => some (.ext e)
    | "kotlin/coroutines/CoroutineContext", .emptyCoroutineContext => some (.ext e)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope => some (.ext e)
    | "kotlin/coroutines/Continuation", .continuation => some (.ext e)
    | "java/lang/Boolean", .boxedBool _ => some (.ext e)
    | "kotlin/jvm/functions/Function1", .onCheckedLam _ => some (.ext e)
    | _, _ => none
  resolveStatic := fun _st cls field _desc =>
    match cls with
    | "androidx/compose/ui/Modifier" =>
      match field with | "Companion" => some (.ext (.modifier true)) | _ => none
    | "androidx/compose/runtime/Composer" =>
      match field with | "Companion" => some (.ext .composerCompanion) | _ => none
    | "kotlin/Unit" =>
      match field with | "INSTANCE" => some (.ext .unitObj) | _ => none
    | "kotlin/coroutines/EmptyCoroutineContext" =>
      match field with | "INSTANCE" => some (.ext .emptyCoroutineContext) | _ => none
    | "com/alexvanyo/composelife/ui/settings/resources/Strings" =>
      match field with | "INSTANCE" => some (.ext .stringsSingleton) | _ => none
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString" =>
      match field with | "$stable" => some (.i32 0) | _ => none
    | _ => none
  stepInvokeSpecial := fun st cls method desc =>
    if method == "<init>" && cls == "java/lang/Object" then
      match desc, st.stack with
      | "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    else
      match cls with
      | "kotlin/jvm/internal/FunctionReferenceImpl" =>
        match method, st.stack with
        | "<init>", _ :: _ :: _ :: _ :: recvVal :: _ :: .heapRef a :: rest =>
          let h' := st.jvmHeap.writeField a "receiver" recvVal
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
        match method, st.stack with
        | "<init>", _ :: .i32 _ :: .heapRef a :: rest =>
          let h' := st.jvmHeap.writeField a "label" (.i32 0)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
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
        let hp' := { st.heap with skippedGroups := st.heap.skippedGroups + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _ => .inr none
    else if method == "endRestartGroup" then
      match st.stack with
      | .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .scopeUpdateScope :: rest })
      | _ => .inr none
    else if method == "updateScope" then
      match st.stack with
      | .ext .recomposeLam :: .ext .scopeUpdateScope :: rest =>
        let hp' := { st.heap with updatedScopes := st.heap.updatedScopes + 1 }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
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
      | "dev/zacsweers/metro/Provider" =>
        match method, desc, st.stack with
        | "invoke", "()Ljava/lang/Object;", .ext .providerPrefsHolder :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .prefsHolder :: rest })
        | "invoke", "()Ljava/lang/Object;", .ext .providerComposeLifePrefs :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composeLifePrefs :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
        match method, desc, st.stack with
        | "getPreferences", "()Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferences;",
            .ext .prefsHolder :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .prefsObj :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, desc, st.stack with
      | "getEmpty", "()Ljava/lang/Object;", .ext .composerCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _, _ => .inr none
    | "java/lang/Boolean" =>
      match method, desc, st.stack with
      | "booleanValue", "()Z", .ext (.boxedBool b) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
      | _, _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
      match method, desc, st.stack with
      | "getDisableAGSL", "()Z", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.prefs.disableAGSL then 1 else 0) :: rest })
      | "getDisableOpenGL", "()Z", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.prefs.disableOpenGL then 1 else 0) :: rest })
      | "getDoNotKeepProcess", "()Z", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.prefs.doNotKeepProcess then 1 else 0) :: rest })
      | "getEnableWindowShapeClipping", "()Z", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.prefs.enableWindowShapeClipping then 1 else 0) :: rest })
      | "getCompletedClipboardWatchingOnboarding", "()Z", .ext .prefsObj :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.prefs.completedClipboardWatchingOnboarding then 1 else 0) :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    if method == "checkNotNullParameter" then
      match st.stack with
      | .str _ :: v :: rest =>
        if v.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    else
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
        | some r => r
        | none =>
          match cls with
          | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
            match method, st.stack with
            | "wrapContinuation", cont :: _ :: _ :: _ :: _ :: _ :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
            | _, _ => .inr none
          | "kotlin/coroutines/jvm/internal/Boxing" =>
            match method, desc, st.stack with
            | "boxBoolean", "(Z)Ljava/lang/Boolean;", .i32 b :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedBool (b != 0)) :: rest })
            | _, _, _ => .inr none
          | "androidx/compose/runtime/EffectsKt" =>
            match method, st.stack with
            | "createCompositionCoroutineScope", .ext .composer :: .ext .emptyCoroutineContext :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineScope :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt" =>
            match method, st.stack with
            | "getDisableAGSL", .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "DisableAGSL") :: rest })
            | "getDisableOpenGL", .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "DisableOpenGL") :: rest })
            | "getDoNotKeepProcess", .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "DoNotKeepProcess") :: rest })
            | "getEnableWindowShapeClipping", .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "EnableWindowShapeClipping") :: rest })
            | "getClipboardWatchingOnboardingCompleted", .ext .stringsSingleton :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "ClipboardWatchingOnboardingCompleted") :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt" =>
            match method, st.stack with
            | "parameterizedStringResource", .i32 _ :: .ext .composer :: .ext (.paramStr k) :: rest =>
              .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt" =>
            match method, st.stack with
            | "LabeledSwitch",
                .i32 _ :: .i32 _ :: .ext .composer :: _ :: _ :: _ :: .ext (.onCheckedLam setterRef) ::
                .i32 chk :: .str lbl :: rest =>
              let hp' := { st.heap with
                renderedSwitches := st.heap.renderedSwitches ++ [(lbl, chk != 0)]
                lastCapturedSetter := some setterRef }
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
            match method, st.stack with
            | "setDisabledAGSL", _ :: .i32 b :: .ext .composeLifePrefs :: rest =>
              let hp' := { st.heap with prefs := { st.heap.prefs with disableAGSL := b != 0 } }
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
            | "setDisableOpenGL", _ :: .i32 b :: .ext .composeLifePrefs :: rest =>
              let hp' := { st.heap with prefs := { st.heap.prefs with disableOpenGL := b != 0 } }
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
            | "setDoNotKeepProcess", _ :: .i32 b :: .ext .composeLifePrefs :: rest =>
              let hp' := { st.heap with prefs := { st.heap.prefs with doNotKeepProcess := b != 0 } }
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
            | "setEnableWindowShapeClipping", _ :: .i32 b :: .ext .composeLifePrefs :: rest =>
              let hp' := { st.heap with prefs := { st.heap.prefs with enableWindowShapeClipping := b != 0 } }
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
            | "setCompletedClipboardWatchingOnboarding", _ :: .i32 b :: .ext .composeLifePrefs :: rest =>
              let hp' := { st.heap with prefs := { st.heap.prefs with completedClipboardWatchingOnboarding := b != 0 } }
              .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
            | _, _ => .inr none
          | _ => .inr none
  stepInvokeDynamic := fun st bsmKind _bsmArg _desc =>
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .heapRef setterAddr :: .ext .coroutineScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.onCheckedLam setterAddr) :: rest })
      | _ =>
        match rtPopUntilScope st.stack with
        | some (_, rest) =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .recomposeLam :: rest })
        | none => .inr none
    else .inr none

/-- Level 1 hooks: dispatch all 5 `$1$1` setter references (`<init>`, `invoke`, bridge `invoke_1`),
    `$3$1$1` coroutine `<init>`, and wrapper/factory primary `<init>` directly to lifted bytecode. -/
def rtHooks1 : Jvm.JvmHooks RtExt RtHeap :=
  { rtHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" && cls == "java/lang/Object" then
        rtHooks0.stepInvokeSpecial st cls method desc
      else
        match cls with
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 DisableAGSLUiKt_DisableAGSLUi_1_1_init_prog 2 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 DisableOpenGLUiKt_DisableOpenGLUi_1_1_init_prog 2 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_init_prog 2 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_init_prog 2 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_init_prog 2 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 DisableAGSLUiKt_DisableAGSLUi_3_1_1_init_prog 4 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_init_prog 4 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_init_prog 4 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_init_prog 4 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" =>
          match method with
          | "<init>" => rtCallVoid rtHooks0 30 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_init_prog 4 st
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 DisableAGSLUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 DisableOpenGLUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 DoNotKeepProcessUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 EnableWindowShapeClippingUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 ClipboardWatchingOnboardingCompletedUi_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 DisableAGSLUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 DisableOpenGLUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 DoNotKeepProcessUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 EnableWindowShapeClippingUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V" =>
            rtCallVoid rtHooks0 30 ClipboardWatchingOnboardingCompletedUi_MetroFactory_init_prog 3 st
          | _, _ => .inr none
        | _ => rtHooks0.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1" =>
        match method, desc with
        | "invoke", "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks0 60 DisableAGSLUiKt_DisableAGSLUi_1_1_invoke_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1" =>
        match method, desc with
        | "invoke", "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks0 60 DisableOpenGLUiKt_DisableOpenGLUi_1_1_invoke_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1" =>
        match method, desc with
        | "invoke", "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks0 60 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_invoke_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1" =>
        match method, desc with
        | "invoke", "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks0 60 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_invoke_prog 3 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1" =>
        match method, desc with
        | "invoke", "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks0 60 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_invoke_prog 3 st
        | _, _ => .inr none
      | _ => rtHooks0.stepInvokeVirtual st cls method desc }

/-- Level 2 hooks: dispatch `Function2.invoke` on `$1$1`, synthetic `<init>_1` constructors,
    and `$3$1$1.create` / `.invokeSuspend` directly to lifted bytecode. -/
def rtHooks2 : Jvm.JvmHooks RtExt RtHeap :=
  { rtHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      if method == "<init>" && cls == "java/lang/Object" then
        rtHooks0.stepInvokeSpecial st cls method desc
      else
        match cls with
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 DisableAGSLUi_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 DisableOpenGLUi_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 DoNotKeepProcessUi_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 EnableWindowShapeClippingUi_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 ClipboardWatchingOnboardingCompletedUi_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 DisableAGSLUi_MetroFactory_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 DisableOpenGLUi_MetroFactory_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 DoNotKeepProcessUi_MetroFactory_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 EnableWindowShapeClippingUi_MetroFactory_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" =>
          match method, desc with
          | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =>
            rtCallVoid rtHooks1 40 ClipboardWatchingOnboardingCompletedUi_MetroFactory_init_1_prog 4 st
          | _, _ => rtHooks1.stepInvokeSpecial st cls method desc
        | _ => rtHooks1.stepInvokeSpecial st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      if method == "invoke" && cls == "kotlin/jvm/functions/Function2" then
        match st.stack with
        | _ :: _ :: .heapRef addr :: _ =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$1$1" _) =>
            rtCallRet rtHooks1 80 DisableAGSLUiKt_DisableAGSLUi_1_1_invoke_1_prog 3 st
          | some (.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$1$1" _) =>
            rtCallRet rtHooks1 80 DisableOpenGLUiKt_DisableOpenGLUi_1_1_invoke_1_prog 3 st
          | some (.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$1$1" _) =>
            rtCallRet rtHooks1 80 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_1_invoke_1_prog 3 st
          | some (.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$1$1" _) =>
            rtCallRet rtHooks1 80 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_1_invoke_1_prog 3 st
          | some (.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$1$1" _) =>
            rtCallRet rtHooks1 80 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_1_invoke_1_prog 3 st
          | _ => .inr none
        | _ => .inr none
      else rtHooks1.stepInvokeInterface st cls method desc }

/-- Level 3 hooks: dispatch `$3$1$1.create`, `$3$1$1.invokeSuspend`, `$MetroFactory$Companion.create`/`.newInstance`,
    and stateless `<Setting>Kt.<Setting>_1_prog` directly to lifted bytecode. -/
def rtHooks3 : Jvm.JvmHooks RtExt RtHeap :=
  { rtHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" =>
        match method with
        | "create" => rtCallRet rtHooks1 40 DisableAGSLUiKt_DisableAGSLUi_3_1_1_create_prog 3 st
        | "invokeSuspend" => rtCallRet rtHooks2 80 DisableAGSLUiKt_DisableAGSLUi_3_1_1_invokeSuspend_prog 2 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" =>
        match method with
        | "create" => rtCallRet rtHooks1 40 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_create_prog 3 st
        | "invokeSuspend" => rtCallRet rtHooks2 80 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invokeSuspend_prog 2 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" =>
        match method with
        | "create" => rtCallRet rtHooks1 40 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_create_prog 3 st
        | "invokeSuspend" => rtCallRet rtHooks2 80 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invokeSuspend_prog 2 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" =>
        match method with
        | "create" => rtCallRet rtHooks1 40 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_create_prog 3 st
        | "invokeSuspend" => rtCallRet rtHooks2 80 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invokeSuspend_prog 2 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" =>
        match method with
        | "create" => rtCallRet rtHooks1 40 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_create_prog 3 st
        | "invokeSuspend" => rtCallRet rtHooks2 80 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invokeSuspend_prog 2 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion" =>
        match method with
        | "create" => rtCallRet rtHooks2 60 DisableAGSLUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance" => rtCallRet rtHooks2 60 DisableAGSLUi_MetroFactory_Companion_newInstance_prog 3 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion" =>
        match method with
        | "create" => rtCallRet rtHooks2 60 DisableOpenGLUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance" => rtCallRet rtHooks2 60 DisableOpenGLUi_MetroFactory_Companion_newInstance_prog 3 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion" =>
        match method with
        | "create" => rtCallRet rtHooks2 60 DoNotKeepProcessUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance" => rtCallRet rtHooks2 60 DoNotKeepProcessUi_MetroFactory_Companion_newInstance_prog 3 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion" =>
        match method with
        | "create" => rtCallRet rtHooks2 60 EnableWindowShapeClippingUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance" => rtCallRet rtHooks2 60 EnableWindowShapeClippingUi_MetroFactory_Companion_newInstance_prog 3 st
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion" =>
        match method with
        | "create" => rtCallRet rtHooks2 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_create_prog 3 st
        | "newInstance" => rtCallRet rtHooks2 60 ClipboardWatchingOnboardingCompletedUi_MetroFactory_Companion_newInstance_prog 3 st
        | _ => .inr none
      | _ => rtHooks2.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if method == "checkNotNullParameter" then
        rtHooks0.stepInvokeStatic st cls method desc
      else
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match cls with
          | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt" =>
            match method, desc with
            | "DisableAGSLUi", "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks1 320 DisableAGSLUiKt_DisableAGSLUi_1_prog 6 st
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt" =>
            match method, desc with
            | "DisableOpenGLUi", "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks1 320 DisableOpenGLUiKt_DisableOpenGLUi_1_prog 6 st
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt" =>
            match method, desc with
            | "DoNotKeepProcessUi", "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks1 320 DoNotKeepProcessUiKt_DoNotKeepProcessUi_1_prog 6 st
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt" =>
            match method, desc with
            | "EnableWindowShapeClippingUi", "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks1 320 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_1_prog 6 st
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt" =>
            match method, desc with
            | "ClipboardWatchingOnboardingCompletedUi", "(ZLkotlin/jvm/functions/Function2;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks1 320 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_1_prog 6 st
            | _, _ => .inr none
          | _ => rtHooks2.stepInvokeStatic st cls method desc }

/-- Level 4 hooks: dispatch `$3$1$1.invoke` (from `invoke_1`), stateful `<Setting>Kt.<Setting>_prog`
    (from `<Setting>.invoke`), and `BuildersKt.launch$default` (executing lifted `$3$1$1.invoke_1`!). -/
def rtHooks4 : Jvm.JvmHooks RtExt RtHeap :=
  { rtHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" =>
        match method, desc with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks3 40 DisableAGSLUiKt_DisableAGSLUi_3_1_1_invoke_prog 3 st
        | _, _ => rtHooks3.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" =>
        match method, desc with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks3 40 DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invoke_prog 3 st
        | _, _ => rtHooks3.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" =>
        match method, desc with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks3 40 DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invoke_prog 3 st
        | _, _ => rtHooks3.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" =>
        match method, desc with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks3 40 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invoke_prog 3 st
        | _, _ => rtHooks3.stepInvokeVirtual st cls method desc
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" =>
        match method, desc with
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
          rtCallRet rtHooks3 40 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invoke_prog 3 st
        | _, _ => rtHooks3.stepInvokeVirtual st cls method desc
      | _ => rtHooks3.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if method == "checkNotNullParameter" then
        rtHooks0.stepInvokeStatic st cls method desc
      else
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match cls with
          | "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt" =>
            match method, desc with
            | "DisableAGSLUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks3 240 DisableAGSLUiKt_DisableAGSLUi_prog 6 st
            | _, _ => rtHooks3.stepInvokeStatic st cls method desc
          | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt" =>
            match method, desc with
            | "DisableOpenGLUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks3 240 DisableOpenGLUiKt_DisableOpenGLUi_prog 6 st
            | _, _ => rtHooks3.stepInvokeStatic st cls method desc
          | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt" =>
            match method, desc with
            | "DoNotKeepProcessUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks3 240 DoNotKeepProcessUiKt_DoNotKeepProcessUi_prog 6 st
            | _, _ => rtHooks3.stepInvokeStatic st cls method desc
          | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt" =>
            match method, desc with
            | "EnableWindowShapeClippingUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks3 240 EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_prog 6 st
            | _, _ => rtHooks3.stepInvokeStatic st cls method desc
          | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt" =>
            match method, desc with
            | "ClipboardWatchingOnboardingCompletedUi", "(Lcom/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder;Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
              rtCallVoid rtHooks3 240 ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_prog 6 st
            | _, _ => rtHooks3.stepInvokeStatic st cls method desc
          | _ => rtHooks3.stepInvokeStatic st cls method desc }

/-- Level 5 hooks: top-level end-to-end hooks dispatching `<Setting>.invoke` (from
    `__GENERATED__CALLABLES__Kt`) AND `BuildersKt.launch$default` (executing the real lifted
    `$3$1$1.invoke_1` coroutine body synchronously against live `LoadedComposeLifePreferences`). -/
def rtHooksTop : Jvm.JvmHooks RtExt RtHeap :=
  { rtHooks4 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
          rtCallVoid rtHooks4 180 DisableAGSLUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
          rtCallVoid rtHooks4 180 DisableOpenGLUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
          rtCallVoid rtHooks4 180 DoNotKeepProcessUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
          rtCallVoid rtHooks4 180 EnableWindowShapeClippingUi_invoke_prog 5 st
        | _, _ => .inr none
      | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi" =>
        match method, desc with
        | "invoke", "(Landroidx/compose/ui/Modifier;Landroidx/compose/runtime/Composer;II)V" =>
          rtCallVoid rtHooks4 180 ClipboardWatchingOnboardingCompletedUi_invoke_prog 5 st
        | _, _ => .inr none
      | _ => rtHooks4.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      if method == "checkNotNullParameter" then
        rtHooks0.stepInvokeStatic st cls method desc
      else
        match Jvm.composeStdStaticStep st method with
        | some r => r
        | none =>
          match cls with
          | "kotlinx/coroutines/BuildersKt" =>
            match method, st.stack with
            | "launch$default",
                .null :: .i32 3 :: .heapRef coroAddr :: _ :: _ :: .ext .coroutineScope :: rest =>
              let prog? : Option (List UiSettings.JvmVerification.JvmInstr) :=
                match st.jvmHeap.get? coroAddr with
                | some (.instance "com/alexvanyo/composelife/ui/settings/DisableAGSLUiKt$DisableAGSLUi$3$1$1" _) =>
                  some DisableAGSLUiKt_DisableAGSLUi_3_1_1_invoke_1_prog
                | some (.instance "com/alexvanyo/composelife/ui/settings/DisableOpenGLUiKt$DisableOpenGLUi$3$1$1" _) =>
                  some DisableOpenGLUiKt_DisableOpenGLUi_3_1_1_invoke_1_prog
                | some (.instance "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUiKt$DoNotKeepProcessUi$3$1$1" _) =>
                  some DoNotKeepProcessUiKt_DoNotKeepProcessUi_3_1_1_invoke_1_prog
                | some (.instance "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUiKt$EnableWindowShapeClippingUi$3$1$1" _) =>
                  some EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_3_1_1_invoke_1_prog
                | some (.instance "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUiKt$ClipboardWatchingOnboardingCompletedUi$3$1$1" _) =>
                  some ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_3_1_1_invoke_1_prog
                | _ => none
              match prog? with
              | some prog =>
                match Jvm.runJvmResFast rtHooks4 40 prog 0 prog
                    (rtInitState [(0, .heapRef coroAddr), (1, .ext .coroutineScope), (2, .ext .continuation)]
                      st.heap st.jvmHeap) with
                | some (_, endSt) =>
                  .inl (some { st with
                    pc := st.pc + 1, stack := .ext .jobObj :: rest,
                    jvmHeap := endSt.jvmHeap, heap := endSt.heap })
                | none => .inr none
              | none => .inr none
            | _, _ => .inr none
          | _ => rtHooks4.stepInvokeStatic st cls method desc }

/-- Executes the full 5-phase end-to-end settings round-trip over real lifted bytecode:
    1. Instantiate `<Setting>` via `<Setting>$MetroFactory.create` + `.invoke`.
    2. Compose via `__GENERATED__CALLABLES__Kt.<Setting>` → observe initial `LabeledSwitch(checked = b₀)`.
    3. Toggle via the emitted `onCheckedChange` callback (`<Setting>$lambda$2$0(!b₀)`) →
       executes coroutine + setter → updates `LoadedComposeLifePreferences` to `!b₀`.
    4. Recompose via `__GENERATED__CALLABLES__Kt.<Setting>` → observe updated `LabeledSwitch(checked = !b₀)`.
    5. Recompose unchanged (`allChanged := false`) → skips cleanly (`skipToGroupEnd`, 0 new switches,
       unchanged `LoadedComposeLifePreferences`). -/
def runSettingsRoundTrip
    (mfCls compCls : String)
    (mfCreateProg mfInvokeProg genCallProg toggleLamProg : List UiSettings.JvmVerification.JvmInstr)
    (initPrefs : LiveBoolPrefs) (toggledVal : Bool) :
    Option (List (String × Bool) × LiveBoolPrefs × Nat) :=
  let jh0 : Jvm.JvmHeap RtExt :=
    { objects := #[.instance compCls []],
      statics := [(mfCls, "Companion", .heapRef 0)] }
  -- Phase 1a: MetroFactory.create(providerPrefsHolder, providerComposeLifePrefs)
  match Jvm.runJvmResFast rtHooks3 80 mfCreateProg 0 mfCreateProg
      (rtInitState [(0, .ext .providerPrefsHolder), (1, .ext .providerComposeLifePrefs)]
        { prefs := initPrefs } jh0) with
  | none => none
  | some (factoryRef, st1) =>
    -- Phase 1b: MetroFactory.invoke() -> live <Setting> wrapper
    match Jvm.runJvmResFast rtHooks3 80 mfInvokeProg 0 mfInvokeProg
        (rtInitState [(0, factoryRef)] st1.heap st1.jvmHeap) with
    | none => none
    | some (wrapperRef, st2) =>
      -- Phase 2: Initial composition via __GENERATED__CALLABLES__Kt.<Setting>
      match Jvm.runJvmResFast rtHooksTop 150 genCallProg 0 genCallProg
          (rtInitState [(0, wrapperRef), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0)]
            st2.heap st2.jvmHeap) with
      | none => none
      | some (_, st3) =>
        match st3.heap.lastCapturedSetter with
        | none => none
        | some setterAddr =>
          -- Phase 3: Toggle via emitted onCheckedChange callback (<Setting>$lambda$2$0)
          match Jvm.runJvmResFast rtHooksTop 80 toggleLamProg 0 toggleLamProg
              (rtInitState [(0, .ext .coroutineScope), (1, .heapRef setterAddr),
                (2, .i32 (if toggledVal then 1 else 0))] st3.heap st3.jvmHeap) with
          | none => none
          | some (_, st4) =>
            -- Phase 4: Recompose after state change via __GENERATED__CALLABLES__Kt.<Setting>
            match Jvm.runJvmResFast rtHooksTop 150 genCallProg 0 genCallProg
                (rtInitState [(0, wrapperRef), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0)]
                  st4.heap st4.jvmHeap) with
            | none => none
            | some (_, st5) =>
              -- Phase 5: Recompose unchanged (allChanged := false) -> clean skip
              let hpSkip := { st5.heap with allChanged := false }
              match Jvm.runJvmResFast rtHooksTop 150 genCallProg 0 genCallProg
                  (rtInitState [(0, wrapperRef), (1, .ext (.modifier false)), (2, .ext .composer), (3, .i32 0)]
                    hpSkip st5.jvmHeap) with
              | none => none
              | some (_, st6) =>
                some (st6.heap.renderedSwitches, st6.heap.prefs, st6.heap.skippedGroups)

/-- End-to-End Settings Round-Trip Behavioral Theorem (`DisableAGSLUi`):
    for every initial value `b₀ : Bool`, instantiating `DisableAGSLUi` via its `MetroFactory`,
    composing via `__GENERATED__CALLABLES__Kt.DisableAGSLUi`, toggling via the emitted
    `LabeledSwitch` callback, recomposing, and recomposing unchanged:
    - initially renders `LabeledSwitch("DisableAGSL", b₀)`,
    - updates `LoadedComposeLifePreferences.disableAGSL` to `!b₀` (preserving all other 4 settings),
    - renders `LabeledSwitch("DisableAGSL", !b₀)` on recomposition, and
    - skips cleanly (`skippedGroups = 1`) without re-rendering or mutating state when unchanged. -/
theorem disableAGSL_end_to_end_roundTrip (b₀ : Bool) :
    let initPrefs : LiveBoolPrefs := { disableAGSL := b₀, disableOpenGL := true, doNotKeepProcess := false }
    runSettingsRoundTrip
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory"
      "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory$Companion"
      DisableAGSLUi_MetroFactory_create_prog
      DisableAGSLUi_MetroFactory_invoke_prog
      __GENERATED__CALLABLES__Kt_DisableAGSLUi_prog
      DisableAGSLUiKt_DisableAGSLUi_lambda_2_0_prog
      initPrefs (!b₀) =
    some ([("DisableAGSL", b₀), ("DisableAGSL", !b₀)],
      BoolSettingKind.disableAGSL.set initPrefs (!b₀), 1) := by
  cases b₀ <;> dsimp only <;> jvm_rfl

/-- End-to-End Settings Round-Trip Behavioral Theorem (`DisableOpenGLUi`). -/
theorem disableOpenGL_end_to_end_roundTrip (b₀ : Bool) :
    let initPrefs : LiveBoolPrefs := { disableAGSL := true, disableOpenGL := b₀, doNotKeepProcess := false }
    runSettingsRoundTrip
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory"
      "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory$Companion"
      DisableOpenGLUi_MetroFactory_create_prog
      DisableOpenGLUi_MetroFactory_invoke_prog
      __GENERATED__CALLABLES__Kt_DisableOpenGLUi_prog
      DisableOpenGLUiKt_DisableOpenGLUi_lambda_2_0_prog
      initPrefs (!b₀) =
    some ([("DisableOpenGL", b₀), ("DisableOpenGL", !b₀)],
      BoolSettingKind.disableOpenGL.set initPrefs (!b₀), 1) := by
  cases b₀ <;> dsimp only <;> jvm_rfl

/-- End-to-End Settings Round-Trip Behavioral Theorem (`DoNotKeepProcessUi`). -/
theorem doNotKeepProcess_end_to_end_roundTrip (b₀ : Bool) :
    let initPrefs : LiveBoolPrefs := { doNotKeepProcess := b₀, enableWindowShapeClipping := true }
    runSettingsRoundTrip
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory"
      "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory$Companion"
      DoNotKeepProcessUi_MetroFactory_create_prog
      DoNotKeepProcessUi_MetroFactory_invoke_prog
      __GENERATED__CALLABLES__Kt_DoNotKeepProcessUi_prog
      DoNotKeepProcessUiKt_DoNotKeepProcessUi_lambda_2_0_prog
      initPrefs (!b₀) =
    some ([("DoNotKeepProcess", b₀), ("DoNotKeepProcess", !b₀)],
      BoolSettingKind.doNotKeepProcess.set initPrefs (!b₀), 1) := by
  cases b₀ <;> dsimp only <;> jvm_rfl

/-- End-to-End Settings Round-Trip Behavioral Theorem (`EnableWindowShapeClippingUi`). -/
theorem enableWindowShapeClipping_end_to_end_roundTrip (b₀ : Bool) :
    let initPrefs : LiveBoolPrefs := { enableWindowShapeClipping := b₀, completedClipboardWatchingOnboarding := true }
    runSettingsRoundTrip
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory"
      "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory$Companion"
      EnableWindowShapeClippingUi_MetroFactory_create_prog
      EnableWindowShapeClippingUi_MetroFactory_invoke_prog
      __GENERATED__CALLABLES__Kt_EnableWindowShapeClippingUi_prog
      EnableWindowShapeClippingUiKt_EnableWindowShapeClippingUi_lambda_2_0_prog
      initPrefs (!b₀) =
    some ([("EnableWindowShapeClipping", b₀), ("EnableWindowShapeClipping", !b₀)],
      BoolSettingKind.enableWindowShapeClipping.set initPrefs (!b₀), 1) := by
  cases b₀ <;> dsimp only <;> jvm_rfl

/-- End-to-End Settings Round-Trip Behavioral Theorem (`ClipboardWatchingOnboardingCompletedUi`). -/
theorem clipboardOnboarding_end_to_end_roundTrip (b₀ : Bool) :
    let initPrefs : LiveBoolPrefs := { disableAGSL := true, completedClipboardWatchingOnboarding := b₀ }
    runSettingsRoundTrip
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory"
      "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory$Companion"
      ClipboardWatchingOnboardingCompletedUi_MetroFactory_create_prog
      ClipboardWatchingOnboardingCompletedUi_MetroFactory_invoke_prog
      __GENERATED__CALLABLES__Kt_ClipboardWatchingOnboardingCompletedUi_prog
      ClipboardWatchingOnboardingCompletedUiKt_ClipboardWatchingOnboardingCompletedUi_lambda_2_0_prog
      initPrefs (!b₀) =
    some ([("ClipboardWatchingOnboardingCompleted", b₀), ("ClipboardWatchingOnboardingCompleted", !b₀)],
      BoolSettingKind.clipboardOnboarding.set initPrefs (!b₀), 1) := by
  cases b₀ <;> dsimp only <;> jvm_rfl

end UiSettings.KotlinJvmVerification
