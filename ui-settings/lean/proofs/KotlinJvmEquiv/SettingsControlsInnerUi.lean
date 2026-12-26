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

import proofs.KotlinJvmEquiv.SettingsControlsUi

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode
open UiSettings.SettingsControlsUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Hooks executing the lifted `$3$1$1` / `$3$1$1$1` `invokeSuspend` (including reverse `when (option)`
    mapping) -> `$1$1.invoke(Object, Object)` -> `$1$1.invoke(typed, Continuation)` -> `ComposeLifePreferencesKt.set*`,
    parameterized by `suspendResult` (`false` = synchronous fast path, `true` = `COROUTINE_SUSPENDED`). -/
def settingsCtrlInnerHooksWith (suspendResult : Bool := false) : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  let base := settingsCtrlHooksWith (suspendResult := suspendResult)
  let stepVirt (st : Jvm.JvmState SettingsCtrlExt SettingsCtrlHeap) (cls method desc : String) :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1", "invoke",
        "(Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: argVal :: recv :: rest =>
      match Jvm.runJvmRes base 60 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, argVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1", "invoke",
        "(Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: argVal :: recv :: rest =>
      match Jvm.runJvmRes base 60 DarkThemeConfigUiKt_DarkThemeConfigUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, argVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1", "invoke",
        "(ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: argVal :: recv :: rest =>
      match Jvm.runJvmRes base 60 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_1_invoke_prog
          (initComposeState [(0, recv), (1, argVal), (2, cont)] st.heap st.jvmHeap) with
      | some (ret, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | _, _, _, _ => base.stepInvokeVirtual st cls method desc
  let midHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
    { base with stepInvokeVirtual := stepVirt }
  { midHooks with
    stepInvokeInterface := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/functions/Function2", "invoke",
          "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
          cont :: arg1 :: .heapRef fnAddr :: rest =>
        let prog? : Option (List Jvm.JvmInstr) :=
          match st.jvmHeap.get? fnAddr with
          | some (.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1" _) =>
            some AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_1_invoke_1_prog
          | some (.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1" _) =>
            some DarkThemeConfigUiKt_DarkThemeConfigUi_1_1_invoke_1_prog
          | some (.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1" _) =>
            some EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_1_invoke_1_prog
          | _ => none
        match prog? with
        | some prog =>
          match Jvm.runJvmRes midHooks 30 prog
              (initComposeState [(0, .heapRef fnAddr), (1, arg1), (2, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | none => base.stepInvokeInterface st cls method desc
      | _, _, _, _ => base.stepInvokeInterface st cls method desc }

def settingsCtrlInnerHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  settingsCtrlInnerHooksWith false

def mkSettingsCtrlInnerHeap (fnCls suspCls : String) (initLabel : UInt32 := 0) : Jvm.JvmHeap SettingsCtrlExt :=
  { objects := #[
      .instance fnCls [("receiver", .ext (.user .composeLifePrefs))],
      .instance suspCls [("label", .i32 initLabel)]
    ] }

/-- Inner class bytecode verification for `AlgorithmImplementationUi`:
    verifies the reverse `when (option)` mapping in `$3$1$1.invokeSuspend` and the `setAlgorithmChoice` target in `$1$1.invoke`. -/
theorem algorithmImplementationUi_inner_setter_equiv (choice : AlgorithmChoice) :
    let jh0 := mkSettingsCtrlInnerHeap
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1"
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes settingsCtrlInnerHooks 30
        AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.user (.algOption choice))), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes settingsCtrlInnerHooks 80
        AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setAlgorithmChoice" ∧
      st2.heap.user.appliedArg = some choice.optionName := by
  cases choice <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- Inner class bytecode verification for `DarkThemeConfigUi`:
    verifies the reverse `when (option)` mapping in `$3$1$1$1.invokeSuspend` and the `setDarkThemeConfig` target in `$1$1.invoke`. -/
theorem darkThemeConfigUi_inner_setter_equiv (choice : DarkThemeChoice) :
    let jh0 := mkSettingsCtrlInnerHeap
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes settingsCtrlInnerHooks 30
        DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.user (.darkOption choice))), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes settingsCtrlInnerHooks 80
        DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setDarkThemeConfig" ∧
      st2.heap.user.appliedArg = some choice.optionName := by
  cases choice <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- Inner class bytecode verification for `EnableClipboardWatchingUi`:
    verifies `$3$1$1.invokeSuspend` forwards un-inverted `enabled` to `setEnableClipboardWatching` via `$1$1.invoke`. -/
theorem enableClipboardWatchingUi_inner_setter_equiv (enabled : Bool) :
    let jh0 := mkSettingsCtrlInnerHeap
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1"
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1"
    ∃ st1 st2,
      Jvm.runJvmRes settingsCtrlInnerHooks 30
        EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_init_prog
        (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 (if enabled then 1 else 0)), (3, .null)] default jh0) =
        some (.unit, st1) ∧
      Jvm.runJvmRes settingsCtrlInnerHooks 60
        EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invokeSuspend_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
        some (.ext .unitObj, st2) ∧
      st2.heap.user.appliedSetter = some "setEnableClipboardWatching" ∧
      st2.heap.user.appliedArg = some (if enabled then "true" else "false") := by
  cases enabled <;> exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- End-to-end coroutine dispatch hooks covering `$3$1$1`/`$3$1$1$1` `create`, `invoke`, and `invoke(Object, Object)`. -/
def settingsCtrlCoroutineHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  let inner := settingsCtrlInnerHooks
  let initProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1" =>
      some AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_init_prog
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1" =>
      some DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_init_prog
    | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1" =>
      some EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_init_prog
    | _ => none
  let createProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1" =>
      some AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_create_prog
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1" =>
      some DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_create_prog
    | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1" =>
      some EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_create_prog
    | _ => none
  let suspendProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1" =>
      some AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invokeSuspend_prog
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1" =>
      some DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invokeSuspend_prog
    | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1" =>
      some EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invokeSuspend_prog
    | _ => none
  let invokeProg? (cls : String) : Option (List Jvm.JvmInstr) :=
    match cls with
    | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1" =>
      some AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invoke_prog
    | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1" =>
      some DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invoke_prog
    | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1" =>
      some EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invoke_prog
    | _ => none
  let createHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
    { inner with
      stepNewClass := fun st cls =>
        if (initProg? cls).isSome then
          let (addr, jh') := st.jvmHeap.alloc (.instance cls [("label", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
        else inner.stepNewClass st cls
      stepInvokeSpecial := fun st cls method desc =>
        match method, initProg? cls, st.stack with
        | "<init>", some prog, cont :: argVal :: setVal :: recv :: rest =>
          match Jvm.runJvmRes inner 30 prog
              (initComposeState [(0, recv), (1, setVal), (2, argVal), (3, cont)] st.heap st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | _, _, _ => inner.stepInvokeSpecial st cls method desc }
  let invokeHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
    { createHooks with
      stepInvokeVirtual := fun st cls method desc =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            cont :: arg0 :: recv :: rest =>
          match createProg? cls with
          | some prog =>
            match Jvm.runJvmRes createHooks 30 prog
                (initComposeState [(0, recv), (1, arg0), (2, cont)] st.heap st.jvmHeap) with
            | some (ret, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | none => createHooks.stepInvokeVirtual st cls method desc
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg0 :: recv :: rest =>
          match suspendProg? cls with
          | some prog =>
            match Jvm.runJvmRes inner 80 prog
                (initComposeState [(0, recv), (1, arg0)] st.heap st.jvmHeap) with
            | some (ret, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
            | none => .inr none
          | none => createHooks.stepInvokeVirtual st cls method desc
        | _, _, _ => createHooks.stepInvokeVirtual st cls method desc }
  { invokeHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match method, desc, st.stack with
      | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        match invokeProg? cls with
        | some prog =>
          match Jvm.runJvmRes invokeHooks 80 prog
              (initComposeState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | none => .inr none
        | none => invokeHooks.stepInvokeVirtual st cls method desc
      | _, _, _ => invokeHooks.stepInvokeVirtual st cls method desc }

/-- Direct coverage of `$1$1.invoke`, `$1$1.invoke(Object, Object)`, `$3$1$1.create`, `$3$1$1.invoke`,
    and `$3$1$1.invoke(Object, Object)` for `AlgorithmImplementationUi`. -/
theorem algorithmImplementationUi_inner_bridges_equiv (choice : AlgorithmChoice) :
    let jh0 := mkSettingsCtrlInnerHeap
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1"
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1"
    let jh1 : Jvm.JvmHeap SettingsCtrlExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1"
            [("$setAlgorithmChoice", .heapRef 0), ("$option", .ext (.user (.algOption choice))), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 60 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .ext (.user (.algType choice))), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setAlgorithmChoice" ∧
        st.heap.user.appliedArg = some choice.optionName) ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 30 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .ext (.user (.algType choice))), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setAlgorithmChoice") ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 30 AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 80 AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setAlgorithmChoice") ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 80 AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setAlgorithmChoice" ∧
        st.heap.user.appliedArg = some choice.optionName) := by
  cases choice <;> exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Direct coverage of `$1$1.invoke`, `$1$1.invoke(Object, Object)`, `$3$1$1$1.create`, `$3$1$1$1.invoke`,
    and `$3$1$1$1.invoke(Object, Object)` for `DarkThemeConfigUi`. -/
theorem darkThemeConfigUi_inner_bridges_equiv (choice : DarkThemeChoice) :
    let jh0 := mkSettingsCtrlInnerHeap
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1"
    let jh1 : Jvm.JvmHeap SettingsCtrlExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1"
            [("$setDarkThemeConfig", .heapRef 0), ("$option", .ext (.user (.darkOption choice))), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 60 DarkThemeConfigUiKt_DarkThemeConfigUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .ext (.user (.darkType choice))), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDarkThemeConfig" ∧
        st.heap.user.appliedArg = some choice.optionName) ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 30 DarkThemeConfigUiKt_DarkThemeConfigUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .ext (.user (.darkType choice))), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDarkThemeConfig") ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 30 DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 80 DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDarkThemeConfig") ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 80 DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setDarkThemeConfig" ∧
        st.heap.user.appliedArg = some choice.optionName) := by
  cases choice <;> exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Direct coverage of `$1$1.invoke`, `$1$1.invoke(Object, Object)`, `$3$1$1.create`, `$3$1$1.invoke`,
    and `$3$1$1.invoke(Object, Object)` for `EnableClipboardWatchingUi`. -/
theorem enableClipboardWatchingUi_inner_bridges_equiv (enabled : Bool) :
    let jh0 := mkSettingsCtrlInnerHeap
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1"
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1"
    let jh1 : Jvm.JvmHeap SettingsCtrlExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1"
            [("receiver", .ext (.user .composeLifePrefs))],
          .instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1"
            [("$setEnableClipboardWatching", .heapRef 0), ("$disabled", .i32 (if enabled then 1 else 0)), ("label", .i32 0)]
        ] }
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 60 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_1_invoke_prog
        (initComposeState [(0, .heapRef 0), (1, .i32 (if enabled then 1 else 0)), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableClipboardWatching") ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 30 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 0), (1, .boxedBool enabled), (2, .ext (.user .continuation))] default jh0) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableClipboardWatching") ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 30 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_create_prog
        (initComposeState [(0, .heapRef 1), (1, .null), (2, .ext (.user .continuation))] default jh1) =
        some (.heapRef 2, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 60 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invoke_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableClipboardWatching") ∧
    (∃ st, Jvm.runJvmRes settingsCtrlCoroutineHooks 60 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invoke_1_prog
        (initComposeState [(0, .heapRef 1), (1, .ext .coroutineScope), (2, .ext (.user .continuation))] default jh1) =
        some (.ext .unitObj, st) ∧ st.heap.user.appliedSetter = some "setEnableClipboardWatching" ∧
        st.heap.user.appliedArg = some (if enabled then "true" else "false")) := by
  cases enabled <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Verifies the complete coroutine state machine (suspension returning `COROUTINE_SUSPENDED` and
    advancing `label := 1`, resumption at `label = 1` returning `Unit`, `ResultKt.throwOnFailure`
    error propagation at `label = 0` and `label = 1`, and invalid-label `IllegalStateException` trap)
    for `AlgorithmImplementationUi`, `DarkThemeConfigUi`, and `EnableClipboardWatchingUi`. -/
private abbrev settingsCtrlSuspendMachineSpec (fnCls suspCls setterName expectedArg : String)
    (initProg invokeSuspendProg : List Jvm.JvmInstr) (argVal : SettingsCtrlVal) : Prop :=
  let jh0 := mkSettingsCtrlInnerHeap fnCls suspCls 0
  let jhBad := mkSettingsCtrlInnerHeap fnCls suspCls 2
  (∃ st1 stSusp stResumed,
    Jvm.runJvmRes (settingsCtrlInnerHooksWith true) 30 initProg
      (initComposeState [(0, .heapRef 1), (1, .heapRef 0), (2, argVal), (3, .null)] default jh0) =
      some (.unit, st1) ∧
    Jvm.runJvmRes (settingsCtrlInnerHooksWith true) 80 invokeSuspendProg
      (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
      some (.ext (.user .coroutineSuspended), stSusp) ∧
    stSusp.heap.user.appliedSetter = some setterName ∧
    stSusp.heap.user.appliedArg = some expectedArg ∧
    Jvm.runJvmRes (settingsCtrlInnerHooksWith true) 80 invokeSuspendProg
      (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] stSusp.heap stSusp.jvmHeap) =
      some (.ext .unitObj, stResumed) ∧
    Jvm.runJvm (settingsCtrlInnerHooksWith true) 80 invokeSuspendProg
      (initComposeState [(0, .heapRef 1), (1, .ext (.user .resultFailure))] stSusp.heap stSusp.jvmHeap) = none) ∧
  (Jvm.runJvm (settingsCtrlInnerHooksWith false) 80 invokeSuspendProg
    (initComposeState [(0, .heapRef 1), (1, .ext (.user .resultFailure))] default jh0) = none) ∧
  (Jvm.runJvm (settingsCtrlInnerHooksWith false) 80 invokeSuspendProg
    (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] default jhBad) = none)

theorem settingsControls_invokeSuspend_state_machines_equiv
    (alg : AlgorithmChoice) (darkChoice : DarkThemeChoice) (clip : Bool) :
    settingsCtrlSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1"
      "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$3$1$1"
      "setAlgorithmChoice" alg.optionName
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_init_prog
      AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invokeSuspend_prog
      (.ext (.user (.algOption alg))) ∧
    settingsCtrlSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1"
      "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$3$1$1$1"
      "setDarkThemeConfig" darkChoice.optionName
      DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_init_prog
      DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invokeSuspend_prog
      (.ext (.user (.darkOption darkChoice))) ∧
    settingsCtrlSuspendMachineSpec
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1"
      "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$3$1$1"
      "setEnableClipboardWatching" (if clip then "true" else "false")
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_init_prog
      EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invokeSuspend_prog
      (.i32 (if clip then 1 else 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases alg <;> exact ⟨⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · cases darkChoice <;> exact ⟨⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · cases clip <;> exact ⟨⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private def ctrlFnRefInitHooks : Jvm.JvmHooks SettingsCtrlExt SettingsCtrlHeap :=
  { stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
          "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
          _flags :: _sig :: _name :: _owner :: recv :: _arity :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance c fs) =>
          let jh' := st.jvmHeap.set addr (.instance c (("receiver", recv) :: fs))
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      | _, _, _, _ => .inr none }

/-- Bound `FunctionReferenceImpl` constructors for `AlgorithmImplementationUi`, `DarkThemeConfigUi`,
    and `EnableClipboardWatchingUi` bind `ComposeLifePreferences` as `receiver`. -/
theorem settingsControls_fnRef_init_equiv :
    let recv : SettingsCtrlVal := .ext (.user .composeLifePrefs)
    let mkH (cls : String) := (({} : Jvm.JvmHeap SettingsCtrlExt).alloc (.instance cls [])).2
    (∃ st, Jvm.runJvmRes ctrlFnRefInitHooks 20 AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt$AlgorithmImplementationUi$1$1" [("receiver", recv)])) ∧
    (∃ st, Jvm.runJvmRes ctrlFnRefInitHooks 20 DarkThemeConfigUiKt_DarkThemeConfigUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt$DarkThemeConfigUi$1$1" [("receiver", recv)])) ∧
    (∃ st, Jvm.runJvmRes ctrlFnRefInitHooks 20 EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_1_init_prog
        (initComposeState [(0, .heapRef 0), (1, recv)] default
          (mkH "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1")) = some (.unit, st) ∧
      st.jvmHeap.get? 0 = some (.instance "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt$EnableClipboardWatchingUi$1$1" [("receiver", recv)])) :=
  ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

end UiSettings.KotlinJvmVerification
