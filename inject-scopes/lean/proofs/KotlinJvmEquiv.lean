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

import Jvm.Audit
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import ComposeLife.InjectScopes.Contract

namespace InjectScopes.KotlinJvmVerification
open InjectScopes.JvmVerification
open InjectScopes.KotlinJvmBytecode
open InjectScopes.Model
open ComposeLife.InjectScopes.Contract

set_option maxRecDepth 4000

/-! ### Layered Intra-Module Dispatch Hooks (Executing Real Lifted `:inject-scopes` Bytecode) -/

/-- Layer 1 hooks: dispatches leaf constructors and `DesktopUiBindings$Companion` binding methods
to their lifted JVM programs. -/
def scopesHooks1 : Jvm.JvmHooks InjectScopesExt Unit :=
  { injectScopesBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes injectScopesBaseHooks 10 DesktopUiBindings_Companion_init_prog
              (initInjectScopesJvmState [(0, self)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", prov :: self :: rest =>
          match Jvm.runJvmRes injectScopesBaseHooks 10
              DesktopUiBindings_Companion_BindClipboardMetroFactory_init_prog
              (initInjectScopesJvmState [(0, self), (1, prov)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes injectScopesBaseHooks 10
              DesktopUiBindings_Companion_BindClipboardMetroFactory_Companion_init_prog
              (initInjectScopesJvmState [(0, self)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;)V", prov :: self :: rest =>
          match Jvm.runJvmRes injectScopesBaseHooks 10
              DesktopUiBindings_Companion_BindWindowStateMetroFactory_init_prog
              (initInjectScopesJvmState [(0, self), (1, prov)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes injectScopesBaseHooks 10
              DesktopUiBindings_Companion_BindWindowStateMetroFactory_Companion_init_prog
              (initInjectScopesJvmState [(0, self)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => injectScopesBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion" =>
        match method, desc, st.stack with
        | "bindClipboard",
            "(Lcom/alexvanyo/composelife/scopes/UiGraphArguments;)Landroidx/compose/ui/platform/Clipboard;",
            argsVal :: self :: rest =>
          match Jvm.runJvmRes injectScopesBaseHooks 10
              DesktopUiBindings_Companion_bindClipboard_prog
              (initInjectScopesJvmState [(0, self), (1, argsVal)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "bindWindowState",
            "(Lcom/alexvanyo/composelife/scopes/UiGraphArguments;)Landroidx/compose/ui/window/WindowState;",
            argsVal :: self :: rest =>
          match Jvm.runJvmRes injectScopesBaseHooks 10
              DesktopUiBindings_Companion_bindWindowState_prog
              (initInjectScopesJvmState [(0, self), (1, argsVal)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => injectScopesBaseHooks.stepInvokeVirtual st cls method desc }

/-- Layer 2 hooks: dispatches synthetic `<init>(Provider, DefaultConstructorMarker)` constructors
and Metro factory `Companion.create` / `Companion.bind*` methods to their lifted JVM programs. -/
def scopesHooks2 : Jvm.JvmHooks InjectScopesExt Unit :=
  { scopesHooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            mk :: prov :: self :: rest =>
          match Jvm.runJvmRes scopesHooks1 10
              DesktopUiBindings_Companion_BindClipboardMetroFactory_init_1_prog
              (initInjectScopesJvmState [(0, self), (1, prov), (2, mk)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => scopesHooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory" =>
        match method, desc, st.stack with
        | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            mk :: prov :: self :: rest =>
          match Jvm.runJvmRes scopesHooks1 10
              DesktopUiBindings_Companion_BindWindowStateMetroFactory_init_1_prog
              (initInjectScopesJvmState [(0, self), (1, prov), (2, mk)] st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => scopesHooks1.stepInvokeSpecial st cls method desc
      | _ => scopesHooks1.stepInvokeSpecial st cls method desc }

/-- Layer 3 hooks: dispatches Metro factory `Companion` virtual methods and `invoke()` delegates
to their lifted JVM programs. -/
def scopesHooks3 : Jvm.JvmHooks InjectScopesExt Unit :=
  { scopesHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create",
            "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory;",
            prov :: self :: rest =>
          match Jvm.runJvmRes scopesHooks2 15
              DesktopUiBindings_Companion_BindClipboardMetroFactory_Companion_create_prog
              (initInjectScopesJvmState [(0, self), (1, prov)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "bindClipboard",
            "(Lcom/alexvanyo/composelife/scopes/UiGraphArguments;)Landroidx/compose/ui/platform/Clipboard;",
            argsVal :: self :: rest =>
          match Jvm.runJvmRes scopesHooks1 15
              DesktopUiBindings_Companion_BindClipboardMetroFactory_Companion_bindClipboard_prog
              (initInjectScopesJvmState [(0, self), (1, argsVal)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create",
            "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory;",
            prov :: self :: rest =>
          match Jvm.runJvmRes scopesHooks2 15
              DesktopUiBindings_Companion_BindWindowStateMetroFactory_Companion_create_prog
              (initInjectScopesJvmState [(0, self), (1, prov)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | "bindWindowState",
            "(Lcom/alexvanyo/composelife/scopes/UiGraphArguments;)Landroidx/compose/ui/window/WindowState;",
            argsVal :: self :: rest =>
          match Jvm.runJvmRes scopesHooks1 15
              DesktopUiBindings_Companion_BindWindowStateMetroFactory_Companion_bindWindowState_prog
              (initInjectScopesJvmState [(0, self), (1, argsVal)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => scopesHooks2.stepInvokeVirtual st cls method desc }

/-- Layer 4 hooks: dispatches `Bind*MetroFactory.invoke()` for bridge `invoke()Ljava/lang/Object;`. -/
def scopesHooks4 : Jvm.JvmHooks InjectScopesExt Unit :=
  { scopesHooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Landroidx/compose/ui/platform/Clipboard;", self :: rest =>
          match Jvm.runJvmRes scopesHooks3 15
              DesktopUiBindings_Companion_BindClipboardMetroFactory_invoke_prog
              (initInjectScopesJvmState [(0, self)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory" =>
        match method, desc, st.stack with
        | "invoke", "()Landroidx/compose/ui/window/WindowState;", self :: rest =>
          match Jvm.runJvmRes scopesHooks3 15
              DesktopUiBindings_Companion_BindWindowStateMetroFactory_invoke_prog
              (initInjectScopesJvmState [(0, self)] st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => scopesHooks3.stepInvokeVirtual st cls method desc }

local instance : Jvm.HasDefaultIsZero injectScopesBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero scopesHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero scopesHooks2 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero scopesHooks3 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero scopesHooks4 := ⟨rfl⟩

/-- Canonical initialized static heap with all `DesktopUiBindings` and Metro factory `Companion`
singletons installed. -/
def scopesInitializedHeap : Jvm.JvmHeap InjectScopesExt :=
  { objects := #[
      .instance clsDesktopUiBindingsCompanion [],
      .instance clsBindClipboardFactoryCompanion [],
      .instance clsBindWindowStateFactoryCompanion []
    ]
    statics := [
      (clsDesktopUiBindingsCompanion, "$$INSTANCE", .heapRef 0),
      (clsDesktopUiBindings, "Companion", .heapRef 0),
      (clsBindClipboardFactory, "Companion", .heapRef 1),
      (clsBindWindowStateFactory, "Companion", .heapRef 2)
    ] }

/-! ### 1. `UiScope` and Metro Hint (2 methods) -/

theorem uiScope_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast (.instance clsUiScope [])).2
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10 UiScope_init_prog
        (initInjectScopesJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem metroHint_desktopUiBindings_throws_neverCalled (tag : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers injectScopesBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeScopesDesktopUiBindingsCom_alexvanyo_composelife_scopes_UiScopeKt_com_alexvanyo_composelife_scopes_UiScope_prog
        (initInjectScopesJvmState [(0, .ext (.anyRef tag))] {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initInjectScopesJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 2. `DesktopUiBindings` and `DesktopUiBindings$Companion` (5 methods) -/

theorem desktopUiBindings_companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast
      (.instance clsDesktopUiBindingsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10 DesktopUiBindings_Companion_init_prog
        (initInjectScopesJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem desktopUiBindings_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks1 15 DesktopUiBindings_Companion_clinit_prog
        (initInjectScopesJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDesktopUiBindingsCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem desktopUiBindings_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10 DesktopUiBindings_clinit_prog
        (initInjectScopesJvmState [] scopesInitializedHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDesktopUiBindings "Companion" = some (.heapRef 0) := by
  jvm_prove

theorem desktopUiBindings_companion_bindWindowState_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10 DesktopUiBindings_Companion_bindWindowState_prog
        (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.uiGraphArgs args))]
          scopesInitializedHeap) =
        some (encodeWindowState (bindWindowState args), endSt) := by
  jvm_prove

theorem desktopUiBindings_companion_bindClipboard_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10 DesktopUiBindings_Companion_bindClipboard_prog
        (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.uiGraphArgs args))]
          scopesInitializedHeap) =
        some (encodeClipboard (bindClipboard args), endSt) := by
  jvm_prove

/-! ### 3. `BindClipboardMetroFactory` & `Companion` (10 methods) -/

theorem bindClipboardFactory_companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast
      (.instance clsBindClipboardFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10
        DesktopUiBindings_Companion_BindClipboardMetroFactory_Companion_init_prog
        (initInjectScopesJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem bindClipboardFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks1 15
        DesktopUiBindings_Companion_BindClipboardMetroFactory_clinit_prog
        (initInjectScopesJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBindClipboardFactory "Companion" = some (.heapRef 0) := by
  jvm_prove

theorem bindClipboardFactory_init_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast
      (.instance clsBindClipboardFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10
        DesktopUiBindings_Companion_BindClipboardMetroFactory_init_prog
        (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.provider args))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindClipboardFactory_init_1_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast
      (.instance clsBindClipboardFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes scopesHooks1 10
        DesktopUiBindings_Companion_BindClipboardMetroFactory_init_1_prog
        (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.provider args)), (2, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindClipboardFactory_companion_create_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks2 15
        DesktopUiBindings_Companion_BindClipboardMetroFactory_Companion_create_prog
        (initInjectScopesJvmState [(0, .heapRef 1), (1, .ext (.provider args))]
          scopesInitializedHeap) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindClipboardFactory_create_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks3 15
        DesktopUiBindings_Companion_BindClipboardMetroFactory_create_prog
        (initInjectScopesJvmState [(0, .ext (.provider args))] scopesInitializedHeap) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindClipboardFactory_companion_bindClipboard_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks1 15
        DesktopUiBindings_Companion_BindClipboardMetroFactory_Companion_bindClipboard_prog
        (initInjectScopesJvmState [(0, .heapRef 1), (1, .ext (.uiGraphArgs args))]
          scopesInitializedHeap) =
        some (encodeClipboard (bindClipboard args), endSt) := by
  jvm_prove

theorem bindClipboardFactory_bindClipboard_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks3 15
        DesktopUiBindings_Companion_BindClipboardMetroFactory_bindClipboard_prog
        (initInjectScopesJvmState [(0, .ext (.uiGraphArgs args))] scopesInitializedHeap) =
        some (encodeClipboard (bindClipboard args), endSt) := by
  jvm_prove

theorem bindClipboardFactory_invoke_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (scopesInitializedHeap.allocFast
      (.instance clsBindClipboardFactory [("uiGraphArguments", .ext (.provider args))])).2
    ∃ endSt,
      Jvm.runJvmRes scopesHooks3 15
        DesktopUiBindings_Companion_BindClipboardMetroFactory_invoke_prog
        (initInjectScopesJvmState [(0, .heapRef 3)] jh0) =
        some (encodeClipboard (invokeBindClipboardFactory
          (createBindClipboardFactory { get := args })), endSt) := by
  jvm_prove

theorem bindClipboardFactory_invoke_1_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (scopesInitializedHeap.allocFast
      (.instance clsBindClipboardFactory [("uiGraphArguments", .ext (.provider args))])).2
    ∃ endSt,
      Jvm.runJvmRes scopesHooks4 15
        DesktopUiBindings_Companion_BindClipboardMetroFactory_invoke_1_prog
        (initInjectScopesJvmState [(0, .heapRef 3)] jh0) =
        some (encodeClipboard (invokeBindClipboardFactory
          (createBindClipboardFactory { get := args })), endSt) := by
  jvm_prove

/-! ### 4. `BindWindowStateMetroFactory` & `Companion` (10 methods) -/

theorem bindWindowStateFactory_companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast
      (.instance clsBindWindowStateFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_Companion_init_prog
        (initInjectScopesJvmState [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem bindWindowStateFactory_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks1 15
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_clinit_prog
        (initInjectScopesJvmState [] {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsBindWindowStateFactory "Companion" = some (.heapRef 0) := by
  jvm_prove

theorem bindWindowStateFactory_init_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast
      (.instance clsBindWindowStateFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes injectScopesBaseHooks 10
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_init_prog
        (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.provider args))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindWindowStateFactory_init_1_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (({} : Jvm.JvmHeap InjectScopesExt).allocFast
      (.instance clsBindWindowStateFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes scopesHooks1 10
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_init_1_prog
        (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.provider args)), (2, .null)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindWindowStateFactory_companion_create_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks2 15
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_Companion_create_prog
        (initInjectScopesJvmState [(0, .heapRef 2), (1, .ext (.provider args))]
          scopesInitializedHeap) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindWindowStateFactory_create_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks3 15
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_create_prog
        (initInjectScopesJvmState [(0, .ext (.provider args))] scopesInitializedHeap) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "uiGraphArguments" = some (.ext (.provider args)) := by
  jvm_prove

theorem bindWindowStateFactory_companion_bindWindowState_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks1 15
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_Companion_bindWindowState_prog
        (initInjectScopesJvmState [(0, .heapRef 2), (1, .ext (.uiGraphArgs args))]
          scopesInitializedHeap) =
        some (encodeWindowState (bindWindowState args), endSt) := by
  jvm_prove

theorem bindWindowStateFactory_bindWindowState_equiv (args : UiGraphArgumentsModel) :
    ∃ endSt,
      Jvm.runJvmRes scopesHooks3 15
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_bindWindowState_prog
        (initInjectScopesJvmState [(0, .ext (.uiGraphArgs args))] scopesInitializedHeap) =
        some (encodeWindowState (bindWindowState args), endSt) := by
  jvm_prove

theorem bindWindowStateFactory_invoke_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (scopesInitializedHeap.allocFast
      (.instance clsBindWindowStateFactory [("uiGraphArguments", .ext (.provider args))])).2
    ∃ endSt,
      Jvm.runJvmRes scopesHooks3 15
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_invoke_prog
        (initInjectScopesJvmState [(0, .heapRef 3)] jh0) =
        some (encodeWindowState (invokeBindWindowStateFactory
          (createBindWindowStateFactory { get := args })), endSt) := by
  jvm_prove

theorem bindWindowStateFactory_invoke_1_equiv (args : UiGraphArgumentsModel) :
    let jh0 := (scopesInitializedHeap.allocFast
      (.instance clsBindWindowStateFactory [("uiGraphArguments", .ext (.provider args))])).2
    ∃ endSt,
      Jvm.runJvmRes scopesHooks4 15
        DesktopUiBindings_Companion_BindWindowStateMetroFactory_invoke_1_prog
        (initInjectScopesJvmState [(0, .heapRef 3)] jh0) =
        some (encodeWindowState (invokeBindWindowStateFactory
          (createBindWindowStateFactory { get := args })), endSt) := by
  jvm_prove

/-! ### 5. Cross-Module Contract Discharge -/

theorem injectScopes_contract_discharged :
    InjectScopesCalleeContract
      encodeWindowState
      encodeClipboard
      (fun args =>
        (Jvm.runJvmRes injectScopesBaseHooks 10 DesktopUiBindings_Companion_bindWindowState_prog
          (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.uiGraphArgs args))]
            scopesInitializedHeap)).map Prod.fst)
      (fun args =>
        (Jvm.runJvmRes injectScopesBaseHooks 10 DesktopUiBindings_Companion_bindClipboard_prog
          (initInjectScopesJvmState [(0, .heapRef 0), (1, .ext (.uiGraphArgs args))]
            scopesInitializedHeap)).map Prod.fst)
      (fun args =>
        let jh0 := (scopesInitializedHeap.allocFast
          (.instance clsBindWindowStateFactory [("uiGraphArguments", .ext (.provider args))])).2
        (Jvm.runJvmRes scopesHooks3 15
          DesktopUiBindings_Companion_BindWindowStateMetroFactory_invoke_prog
          (initInjectScopesJvmState [(0, .heapRef 3)] jh0)).map Prod.fst)
      (fun args =>
        let jh0 := (scopesInitializedHeap.allocFast
          (.instance clsBindClipboardFactory [("uiGraphArguments", .ext (.provider args))])).2
        (Jvm.runJvmRes scopesHooks3 15
          DesktopUiBindings_Companion_BindClipboardMetroFactory_invoke_prog
          (initInjectScopesJvmState [(0, .heapRef 3)] jh0)).map Prod.fst) where
  bindWindowStateProjects args := by
    obtain ⟨endSt, h⟩ := desktopUiBindings_companion_bindWindowState_equiv args
    simp [h, bindWindowState]
  bindClipboardProjects args := by
    obtain ⟨endSt, h⟩ := desktopUiBindings_companion_bindClipboard_equiv args
    simp [h, bindClipboard]
  windowStateFactorySound args := by
    obtain ⟨endSt, h⟩ := bindWindowStateFactory_invoke_equiv args
    simp [h, invokeBindWindowStateFactory, createBindWindowStateFactory, bindWindowState]
  clipboardFactorySound args := by
    obtain ⟨endSt, h⟩ := bindClipboardFactory_invoke_equiv args
    simp [h, invokeBindClipboardFactory, createBindClipboardFactory, bindClipboard]

end InjectScopes.KotlinJvmVerification

#audit_jvm_equiv_axioms InjectScopes.KotlinJvmVerification InjectScopes.KotlinJvmBytecode
