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
import models.InjectScopesModel

namespace InjectScopes.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:inject-scopes`. -/
inductive InjectScopesExt where
  | uiGraphArgs (args : InjectScopes.Model.UiGraphArgumentsModel)
  | windowState (id : Nat)
  | clipboard (id : Nat)
  | provider (args : InjectScopes.Model.UiGraphArgumentsModel)
  | anyRef (tag : Nat)
  deriving Repr, Inhabited

abbrev InjectScopesVal := Jvm.JvmVal InjectScopesExt
abbrev InjectScopesState := Jvm.JvmState InjectScopesExt Unit

def clsUiScope : String := "com/alexvanyo/composelife/scopes/UiScope"
def clsUiGraphArguments : String := "com/alexvanyo/composelife/scopes/UiGraphArguments"
def clsDesktopUiBindings : String := "com/alexvanyo/composelife/scopes/DesktopUiBindings"
def clsDesktopUiBindingsCompanion : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion"
def clsBindClipboardFactory : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory"
def clsBindClipboardFactoryCompanion : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory$Companion"
def clsBindWindowStateFactory : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory"
def clsBindWindowStateFactoryCompanion : String :=
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory$Companion"

def initInjectScopesJvmState (slots : List (Nat × InjectScopesVal))
    (jh : Jvm.JvmHeap InjectScopesExt := {}) : InjectScopesState :=
  Jvm.initJvmState slots (.i32 0) () jh

def encodeWindowState : Option Nat → InjectScopesVal
  | none => .null
  | some id => .ext (.windowState id)

def encodeClipboard (id : Nat) : InjectScopesVal :=
  .ext (.clipboard id)

def injectScopesIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def injectScopesCheckInstanceOf (cls : String) (v : InjectScopesVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/scopes/UiGraphArguments", .uiGraphArgs _ => true
    | "androidx/compose/ui/window/WindowState", .windowState _ => true
    | "androidx/compose/ui/platform/Clipboard", .clipboard _ => true
    | "dev/zacsweers/metro/Provider", .provider _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def injectScopesCheckCast (cls : String) (v : InjectScopesVal) : Option InjectScopesVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/scopes/UiGraphArguments", .uiGraphArgs _ => some (.ext ext)
    | "androidx/compose/ui/window/WindowState", .windowState _ => some (.ext ext)
    | "androidx/compose/ui/platform/Clipboard", .clipboard _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .provider _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- 2-level `invokespecial` dispatcher for `:inject-scopes` base hooks. -/
def injectScopesStepInvokeSpecial (st : InjectScopesState) (cls method desc : String) :
    Sum (Option InjectScopesState) (Option InjectScopesVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:inject-scopes` base hooks. -/
def injectScopesStepInvokeStatic (st : InjectScopesState) (cls method desc : String) :
    Sum (Option InjectScopesState) (Option InjectScopesVal) :=
  match cls with
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V",
        .str _ :: .null :: _ => .inl none
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V",
        .str _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:inject-scopes` base hooks. -/
def injectScopesStepInvokeVirtual (st : InjectScopesState) (cls method desc : String) :
    Sum (Option InjectScopesState) (Option InjectScopesVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:inject-scopes` base hooks. -/
def injectScopesStepInvokeInterface (st : InjectScopesState) (cls method desc : String) :
    Sum (Option InjectScopesState) (Option InjectScopesVal) :=
  match cls with
  | "com/alexvanyo/composelife/scopes/UiGraphArguments" =>
    match method, desc, st.stack with
    | "getWindowState", "()Landroidx/compose/ui/window/WindowState;",
        .ext (.uiGraphArgs args) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := encodeWindowState args.windowState :: rest })
    | "getClipboard", "()Landroidx/compose/ui/platform/Clipboard;",
        .ext (.uiGraphArgs args) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := encodeClipboard args.clipboard :: rest })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/Provider" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.provider args) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uiGraphArgs args) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:inject-scopes` leaf operations. -/
def injectScopesBaseHooks : Jvm.JvmHooks InjectScopesExt Unit where
  isSubtypeOf := injectScopesIsSubtypeOf
  checkInstanceOf := injectScopesCheckInstanceOf
  checkCast := injectScopesCheckCast
  resolveStatic st cls field _desc := st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := injectScopesStepInvokeSpecial
  stepInvokeStatic := injectScopesStepInvokeStatic
  stepInvokeVirtual := injectScopesStepInvokeVirtual
  stepInvokeInterface := injectScopesStepInvokeInterface

end InjectScopes.JvmVerification
