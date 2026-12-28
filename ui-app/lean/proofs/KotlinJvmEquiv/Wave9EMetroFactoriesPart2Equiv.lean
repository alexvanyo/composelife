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
    Wave 9E — Part 2: Action MetroFactory (+ Companion + Wrapper) Verification (48 progs)
      1. `CellUniverseActionCard` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs)
      2. `ClipboardCellStatePreview` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs)
      3. `InlineEditPane` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs)
    ============================================================================ -/

private def w9em2ClsCard : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard"

private def w9em2ClsCardMf : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory"

private def w9em2ClsCardMfComp : String :=
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory$Companion"

private def w9em2ClsPreview : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview"

private def w9em2ClsPreviewMf : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory"

private def w9em2ClsPreviewMfComp : String :=
  "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory$Companion"

private def w9em2ClsEdit : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPane"

private def w9em2ClsEditMf : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory"

private def w9em2ClsEditMfComp : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory$Companion"

private inductive W9EMf2Ext where
  | provider (tag : Nat) (id : Nat)
  | provided (tag : Nat) (id : Nat)
  | arg (tag : Nat) (id : Nat)
  | modCompanion
  | rememberedScroll (init : UInt32)
  | composer
  | scopeUpdateScope
  | recomposeLam (kind : Nat) (recvAddr : Nat) (changed defMask : UInt32)
  | unitObj
  deriving Repr, Inhabited

private abbrev W9EMf2Val := Jvm.JvmVal W9EMf2Ext

private structure W9EMf2CardCall where
  editPaneId : Nat
  settingsPaneId : Nat
  modIsCompanion : Bool
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9EMf2PreviewCall where
  thumbId : Nat
  isPinned : Bool
  modIsCompanion : Bool
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9EMf2EditCall where
  prefsHolderId : Nat
  prefsId : Nat
  previewId : Nat
  parserId : Nat
  readerId : Nat
  modIsCompanion : Bool
  scrollIsRemembered : Bool
  defMask : UInt32
  deriving DecidableEq, Repr, Inhabited

private structure W9EMf2Heap where
  paramChanged : Bool := true
  inserting : Bool := false
  defaultsInvalid : Bool := true
  returnNullScope : Bool := false
  startedGroups : List UInt32 := []
  defaultsBlocks : Nat := 0
  skippedGroups : Nat := 0
  rememberScrollCalls : Nat := 0
  cardCalls : List W9EMf2CardCall := []
  previewCalls : List W9EMf2PreviewCall := []
  editCalls : List W9EMf2EditCall := []
  updatedScopes : List (Nat × Nat × UInt32 × UInt32) := []
  deriving Repr, Inhabited

private abbrev W9EMf2State := Jvm.JvmState W9EMf2Ext W9EMf2Heap

private def w9em2InitState (slots : List (Nat × W9EMf2Val))
    (hp : W9EMf2Heap := {}) (jh : Jvm.JvmHeap W9EMf2Ext := {}) : W9EMf2State :=
  Jvm.initJvmState slots .null hp jh

private def w9em2BeqRefExt : W9EMf2Ext → W9EMf2Ext → Option Bool
  | .composer, .composer => some true
  | .scopeUpdateScope, .scopeUpdateScope => some true
  | .modCompanion, .modCompanion => some true
  | .unitObj, .unitObj => some true
  | _, _ => none

private def w9em2ProvidedId : W9EMf2Val → Nat
  | .ext (.provided _ id) => id
  | _ => 0

private def w9em2IsModComp : W9EMf2Val → Bool
  | .ext .modCompanion => true
  | _ => false

private def w9em2IsRemScroll : W9EMf2Val → Bool
  | .ext (.rememberedScroll _) => true
  | _ => false

private def w9em2Heap1 (cls : String) : Jvm.JvmHeap W9EMf2Ext :=
  { objects := #[.instance cls []] }

private def w9em2Field (jh : Jvm.JvmHeap W9EMf2Ext) (addr : Nat) (f : String) : Option W9EMf2Val :=
  jh.readField? (.heapRef addr) f

private def w9em2Hooks0 : Jvm.JvmHooks W9EMf2Ext W9EMf2Heap where
  beqRefExt := w9em2BeqRefExt
  extDisjointFromHeap := fun _ => true
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/Modifier", .ext .modCompanion => some v
    | "com/alexvanyo/composelife/ui/app/action/InlineEditPane", .ext (.provided 1 _) => some v
    | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane", .ext (.provided 2 _) => some v
    | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow", .ext (.provided 1 _) => some v
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder", .ext (.provided 1 _) => some v
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .ext (.provided 2 _) => some v
    | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview", .ext (.provided 3 _) => some v
    | "com/alexvanyo/composelife/model/CellStateParser", .ext (.provided 4 _) => some v
    | "com/alexvanyo/composelife/ui/util/ClipboardReader", .ext (.provided 5 _) => some v
    | _, _ => none
  resolveStatic st cls field _desc :=
    match cls, field with
    | "androidx/compose/ui/Modifier", "Companion" => some (.ext .modCompanion)
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "com/alexvanyo/composelife/ui/app/action/InlineEditPane", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/model/CellStateParser", "$stable" => some (.i32 0)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepInvokeStatic st cls method desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/foundation/ScrollKt" =>
        match method, desc, st.stack with
        | "rememberScrollState", _, .i32 _dm :: .i32 _ch :: .ext .composer :: .i32 init :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.rememberedScroll init) :: rest,
                               heap := { st.heap with rememberScrollCalls := st.heap.rememberScrollCalls + 1 } })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCardKt" =>
        match method, desc, st.stack with
        | "CellUniverseActionCard", _,
          .i32 defMask :: .i32 _ch :: .ext .composer :: modVal :: _cardState ::
          _onView :: _onSee :: _onOpen :: _temp :: settingsVal :: editVal :: rest =>
          let call : W9EMf2CardCall := {
            editPaneId := w9em2ProvidedId editVal
            settingsPaneId := w9em2ProvidedId settingsVal
            modIsCompanion := w9em2IsModComp modVal
            defMask := defMask
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with cardCalls := st.heap.cardCalls ++ [call] } })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreviewKt" =>
        match method, desc, st.stack with
        | "ClipboardCellStatePreview", _,
          .i32 defMask :: .i32 _ch :: .ext .composer :: modVal ::
          _onView :: _onPin :: _onPaste :: .i32 pinned :: _res :: thumbVal :: rest =>
          let call : W9EMf2PreviewCall := {
            thumbId := w9em2ProvidedId thumbVal
            isPinned := pinned != 0
            modIsCompanion := w9em2IsModComp modVal
            defMask := defMask
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with previewCalls := st.heap.previewCalls ++ [call] } })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneKt" =>
        match method, desc, st.stack with
        | "InlineEditPane", _,
          .i32 defMask :: .i32 _ch :: .ext .composer :: scrollVal :: modVal ::
          _onView :: _setSel :: readerVal :: parserVal :: previewVal :: prefsVal :: holderVal :: rest =>
          let call : W9EMf2EditCall := {
            prefsHolderId := w9em2ProvidedId holderVal
            prefsId := w9em2ProvidedId prefsVal
            previewId := w9em2ProvidedId previewVal
            parserId := w9em2ProvidedId parserVal
            readerId := w9em2ProvidedId readerVal
            modIsCompanion := w9em2IsModComp modVal
            scrollIsRemembered := w9em2IsRemScroll scrollVal
            defMask := defMask
          }
          .inl (some { st with pc := st.pc + 1, stack := rest,
                               heap := { st.heap with editCalls := st.heap.editCalls ++ [call] } })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, desc, st.stack with
      | "startRestartGroup", _, .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composer :: rest,
                             heap := { st.heap with startedGroups := st.heap.startedGroups ++ [key] } })
      | "changed", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "changedInstance", _, _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "shouldExecute", _, .i32 flags :: .i32 paramsChanged :: .ext .composer :: rest =>
        let exec := (paramsChanged != 0) || (flags != 0) || st.heap.inserting
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if exec then 1 else 0) :: rest })
      | "startDefaults", _, .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with defaultsBlocks := st.heap.defaultsBlocks + 1 } })
      | "getDefaultsInvalid", _, .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.defaultsInvalid then 1 else 0) :: rest })
      | "endDefaults", _, .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "skipToGroupEnd", _, .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with skippedGroups := st.heap.skippedGroups + 1 } })
      | "endRestartGroup", _, .ext .composer :: rest =>
        let ret := if st.heap.returnNullScope then .null else .ext .scopeUpdateScope
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
      | _, _, _ => .inr none
    | "androidx/compose/runtime/ScopeUpdateScope" =>
      match method, desc, st.stack with
      | "updateScope", _, .ext (.recomposeLam k r ch dm) :: .ext .scopeUpdateScope :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedScopes := st.heap.updatedScopes ++ [(k, r, ch, dm)] } })
      | _, _, _ => .inr none
    | "dev/zacsweers/metro/Provider" =>
      match method, desc, st.stack with
      | "invoke", _, .ext (.provider tag id) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.provided tag id) :: rest })
      | _, _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .i32 dm :: .i32 ch :: _ :: _ :: _ :: _ :: .i32 _ :: _ :: .heapRef r :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 2 r ch dm) :: rest })
      | .i32 dm :: .i32 ch :: _ :: _ :: _ :: _ :: _ :: _ :: .heapRef r :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 1 r ch dm) :: rest })
      | .i32 dm :: .i32 ch :: _ :: _ :: _ :: _ :: .heapRef r :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recomposeLam 3 r ch dm) :: rest })
      | _ => .inr none
    else .inr none

private def w9em2RunInit (hooks : Jvm.JvmHooks W9EMf2Ext W9EMf2Heap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × W9EMf2Val)) (st : W9EMf2State) (rest : List W9EMf2Val) :
    Option W9EMf2State ⊕ Option W9EMf2Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9em2InitState slots st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

private def w9em2RunRet (hooks : Jvm.JvmHooks W9EMf2Ext W9EMf2Heap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × W9EMf2Val)) (st : W9EMf2State) (rest : List W9EMf2Val) :
    Option W9EMf2State ⊕ Option W9EMf2Val :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog (w9em2InitState slots st.heap st.jvmHeap) with
  | some (ret, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
  | none => .inr none

/-- Level-1 hooks: dispatch leaf `<init>` constructors and `Wrapper.invoke` directly to lifted bytecode. -/
private def w9em2Hooks1 : Jvm.JvmHooks W9EMf2Ext W9EMf2Heap :=
  { w9em2Hooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard" =>
        match method, desc, st.stack with
        | "<init>", _, p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks0 25 CellUniverseActionCard_init_prog
            [(0, obj), (1, p1), (2, p2)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks0 25 CellUniverseActionCard_MetroFactory_init_prog
            [(0, obj), (1, p1), (2, p2)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, obj :: rest =>
          w9em2RunInit w9em2Hooks0 15 CellUniverseActionCard_MetroFactory_Companion_init_prog
            [(0, obj)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview" =>
        match method, desc, st.stack with
        | "<init>", _, p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks0 20 ClipboardCellStatePreview_init_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks0 20 ClipboardCellStatePreview_MetroFactory_init_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, obj :: rest =>
          w9em2RunInit w9em2Hooks0 15 ClipboardCellStatePreview_MetroFactory_Companion_init_prog
            [(0, obj)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane" =>
        match method, desc, st.stack with
        | "<init>", _, p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks0 40 InlineEditPane_init_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks0 40 InlineEditPane_MetroFactory_init_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, obj :: rest =>
          w9em2RunInit w9em2Hooks0 15 InlineEditPane_MetroFactory_Companion_init_prog
            [(0, obj)] st rest
        | _, _, _ => .inr none
      | _ => .inr none
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard" =>
        match method, desc, st.stack with
        | "invoke", _, dm :: ch :: comp :: mod :: state :: onView :: onSee :: onOpen :: temp :: recv :: rest =>
          w9em2RunInit w9em2Hooks0 300 CellUniverseActionCard_invoke_prog
            [(0, recv), (1, temp), (2, onOpen), (3, onSee), (4, onView), (5, state),
             (6, mod), (7, comp), (8, ch), (9, dm)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview" =>
        match method, desc, st.stack with
        | "invoke", _, dm :: ch :: comp :: mod :: onView :: onPin :: onPaste :: pinned :: res :: recv :: rest =>
          w9em2RunInit w9em2Hooks0 300 ClipboardCellStatePreview_invoke_prog
            [(0, recv), (1, res), (2, pinned), (3, onPaste), (4, onPin), (5, onView),
             (6, mod), (7, comp), (8, ch), (9, dm)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane" =>
        match method, desc, st.stack with
        | "invoke", _, dm :: ch :: comp :: scroll :: mod :: onView :: setSel :: recv :: rest =>
          w9em2RunInit w9em2Hooks0 300 InlineEditPane_invoke_prog
            [(0, recv), (1, setSel), (2, onView), (3, mod), (4, scroll),
             (5, comp), (6, ch), (7, dm)] st rest
        | _, _, _ => .inr none
      | _ => .inr none }

/-- Level-2 hooks: dispatch synthetic `DefaultConstructorMarker` `<init>` bridges to lifted `*_init_1_prog`. -/
private def w9em2Hooks2 : Jvm.JvmHooks W9EMf2Ext W9EMf2Heap :=
  { w9em2Hooks1 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 25 CellUniverseActionCard_init_1_prog
            [(0, obj), (1, p1), (2, p2)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 25 CellUniverseActionCard_MetroFactory_init_1_prog
            [(0, obj), (1, p1), (2, p2)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 20 CellUniverseActionCard_MetroFactory_Companion_init_1_prog
            [(0, obj)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 20 ClipboardCellStatePreview_init_1_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 20 ClipboardCellStatePreview_MetroFactory_init_1_prog
            [(0, obj), (1, p1)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 20 ClipboardCellStatePreview_MetroFactory_Companion_init_1_prog
            [(0, obj)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 25 InlineEditPane_init_1_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: p5 :: p4 :: p3 :: p2 :: p1 :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 25 InlineEditPane_MetroFactory_init_1_prog
            [(0, obj), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "<init>", _, _marker :: obj :: rest =>
          w9em2RunInit w9em2Hooks1 20 InlineEditPane_MetroFactory_Companion_init_1_prog
            [(0, obj)] st rest
        | _, _, _ => w9em2Hooks1.stepInvokeSpecial st cls method desc
      | _ => w9em2Hooks1.stepInvokeSpecial st cls method desc }

/-- Level-3 hooks: dispatch `Companion.create` / `Companion.newInstance` directly to lifted bytecode. -/
private def w9em2Hooks3 : Jvm.JvmHooks W9EMf2Ext W9EMf2Heap :=
  { w9em2Hooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create", _, p2 :: p1 :: comp :: rest =>
          w9em2RunRet w9em2Hooks2 40 CellUniverseActionCard_MetroFactory_Companion_create_prog
            [(0, comp), (1, p1), (2, p2)] st rest
        | "newInstance", _, p2 :: p1 :: comp :: rest =>
          w9em2RunRet w9em2Hooks2 40 CellUniverseActionCard_MetroFactory_Companion_newInstance_prog
            [(0, comp), (1, p1), (2, p2)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create", _, p1 :: comp :: rest =>
          w9em2RunRet w9em2Hooks2 40 ClipboardCellStatePreview_MetroFactory_Companion_create_prog
            [(0, comp), (1, p1)] st rest
        | "newInstance", _, p1 :: comp :: rest =>
          w9em2RunRet w9em2Hooks2 40 ClipboardCellStatePreview_MetroFactory_Companion_newInstance_prog
            [(0, comp), (1, p1)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory$Companion" =>
        match method, desc, st.stack with
        | "create", _, p5 :: p4 :: p3 :: p2 :: p1 :: comp :: rest =>
          w9em2RunRet w9em2Hooks2 60 InlineEditPane_MetroFactory_Companion_create_prog
            [(0, comp), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | "newInstance", _, p5 :: p4 :: p3 :: p2 :: p1 :: comp :: rest =>
          w9em2RunRet w9em2Hooks2 60 InlineEditPane_MetroFactory_Companion_newInstance_prog
            [(0, comp), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)] st rest
        | _, _, _ => .inr none
      | _ => w9em2Hooks2.stepInvokeVirtual st cls method desc }

/-- Level-4 hooks: dispatch `MetroFactory.invoke` directly from bridge `MetroFactory.invoke()Object`. -/
private def w9em2Hooks4 : Jvm.JvmHooks W9EMf2Ext W9EMf2Heap :=
  { w9em2Hooks3 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", _, mf :: rest =>
          w9em2RunRet w9em2Hooks3 30 CellUniverseActionCard_MetroFactory_invoke_prog [(0, mf)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", _, mf :: rest =>
          w9em2RunRet w9em2Hooks3 30 ClipboardCellStatePreview_MetroFactory_invoke_prog [(0, mf)] st rest
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory" =>
        match method, desc, st.stack with
        | "invoke", _, mf :: rest =>
          w9em2RunRet w9em2Hooks3 40 InlineEditPane_MetroFactory_invoke_prog [(0, mf)] st rest
        | _, _, _ => .inr none
      | _ => w9em2Hooks3.stepInvokeVirtual st cls method desc }

/-! ### Group 1: `CellUniverseActionCard` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs) -/

theorem cellUniverseActionCard_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 10 CellUniverseActionCard_clinit_prog (w9em2InitState []) =
        some (.unit, endSt) ∧
      endSt.pc = 0 := by
  jvm_prove

theorem cellUniverseActionCard_init_and_bridge_equiv (p1 p2 : Nat) :
    let jh0 := w9em2Heap1 w9em2ClsCard
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2))]
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 25 CellUniverseActionCard_init_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_InlineEditPane" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 0 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 20 CellUniverseActionCard_init_1_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_InlineEditPane" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 0 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) := by
  jvm_prove

theorem cellUniverseActionCard_metroFactory_companion_and_clinit_equiv :
    let jh0 := w9em2Heap1 w9em2ClsCardMfComp
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 10 CellUniverseActionCard_MetroFactory_Companion_init_prog
        (w9em2InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 15 CellUniverseActionCard_MetroFactory_Companion_init_1_prog
        (w9em2InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 20 CellUniverseActionCard_MetroFactory_clinit_prog (w9em2InitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9em2ClsCardMf "Companion" = some (.heapRef 0)) := by
  jvm_prove

theorem cellUniverseActionCard_metroFactory_init_and_bridge_equiv (p1 p2 : Nat) :
    let jh0 := w9em2Heap1 w9em2ClsCardMf
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2))]
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 25 CellUniverseActionCard_MetroFactory_init_prog
        (w9em2InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_InlineEditPane" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 0 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 20 CellUniverseActionCard_MetroFactory_init_1_prog
        (w9em2InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) := by
  jvm_prove

theorem cellUniverseActionCard_metroFactory_create_newInstance_invoke_equiv (p1 p2 : Nat) :
    let jh1 := (w9em2Heap1 w9em2ClsCardMfComp).setStatic w9em2ClsCardMf "Companion" (.heapRef 0)
    let args : List (Nat × W9EMf2Val) := [(0, .ext (.provider 1 p1)), (1, .ext (.provider 2 p2))]
    let compArgs : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2))]
    let jh3 : Jvm.JvmHeap W9EMf2Ext :=
      ({ objects := #[.instance w9em2ClsCardMfComp [], .instance w9em2ClsCardMf []]
         statics := [(w9em2ClsCardMf, "Companion", .heapRef 0)] } : Jvm.JvmHeap W9EMf2Ext)
      |>.writeField 1 "$context_InlineEditPane" (.ext (.provider 1 p1))
      |>.writeField 1 "$context_InlineSettingsPane" (.ext (.provider 2 p2))
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 40 CellUniverseActionCard_MetroFactory_Companion_create_prog
        (w9em2InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_InlineEditPane" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 1 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 40 CellUniverseActionCard_MetroFactory_Companion_newInstance_prog
        (w9em2InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_InlineEditPane" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 1 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 CellUniverseActionCard_MetroFactory_create_prog
        (w9em2InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_InlineEditPane" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 CellUniverseActionCard_MetroFactory_newInstance_prog
        (w9em2InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 CellUniverseActionCard_MetroFactory_invoke_prog
        (w9em2InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em2Field endSt.jvmHeap 2 "$context_InlineEditPane" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 2 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks4 20 CellUniverseActionCard_MetroFactory_invoke_1_prog
        (w9em2InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em2Field endSt.jvmHeap 2 "$context_InlineEditPane" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 2 "$context_InlineSettingsPane" = some (.ext (.provider 2 p2))) := by
  jvm_prove

theorem cellUniverseActionCard_invoke_equiv
    (p1 p2 : Nat) (paramChanged defMod returnNullScope : Bool) :
    let jh1 := (w9em2Heap1 w9em2ClsCard)
      |>.writeField 0 "$context_InlineEditPane" (.ext (.provider 1 p1))
      |>.writeField 0 "$context_InlineSettingsPane" (.ext (.provider 2 p2))
    let dm : UInt32 := if defMod then 32 else 0
    let hp0 : W9EMf2Heap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .ext .composer), (8, .i32 0), (9, .i32 dm)]
    let shouldExec := paramChanged
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 300 CellUniverseActionCard_invoke_prog (w9em2InitState slots hp0 jh1) =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = [2414512762] ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.cardCalls =
        (if shouldExec then [{ editPaneId := p1, settingsPaneId := p2, modIsCompanion := defMod, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(1, 0, 0, dm)]) := by
  cases paramChanged <;> cases defMod <;> cases returnNullScope <;> jvm_prove

theorem cellUniverseActionCard_invoke_lambda0_equiv (p1 p2 : Nat) :
    let jh1 := (w9em2Heap1 w9em2ClsCard)
      |>.writeField 0 "$context_InlineEditPane" (.ext (.provider 1 p1))
      |>.writeField 0 "$context_InlineSettingsPane" (.ext (.provider 2 p2))
    let hp0 : W9EMf2Heap := { paramChanged := false, inserting := false, returnNullScope := true }
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)), (3, .ext (.arg 3 30)),
       (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .i32 0), (8, .i32 0), (9, .ext .composer), (10, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 40 CellUniverseActionCard_invoke_lambda_0_prog (w9em2InitState slots hp0 jh1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [2414512762] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.cardCalls.length = 1 := by
  jvm_prove

/-! ### Group 2: `ClipboardCellStatePreview` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs) -/

theorem clipboardCellStatePreview_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 10 ClipboardCellStatePreview_clinit_prog (w9em2InitState []) =
        some (.unit, endSt) ∧
      endSt.pc = 0 := by
  jvm_prove

theorem clipboardCellStatePreview_init_and_bridge_equiv (p1 : Nat) :
    let jh0 := w9em2Heap1 w9em2ClsPreview
    let slots : List (Nat × W9EMf2Val) := [(0, .heapRef 0), (1, .ext (.provider 1 p1))]
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 20 ClipboardCellStatePreview_init_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 20 ClipboardCellStatePreview_init_1_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) := by
  jvm_prove

theorem clipboardCellStatePreview_metroFactory_companion_and_clinit_equiv :
    let jh0 := w9em2Heap1 w9em2ClsPreviewMfComp
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 10 ClipboardCellStatePreview_MetroFactory_Companion_init_prog
        (w9em2InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 15 ClipboardCellStatePreview_MetroFactory_Companion_init_1_prog
        (w9em2InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 20 ClipboardCellStatePreview_MetroFactory_clinit_prog (w9em2InitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9em2ClsPreviewMf "Companion" = some (.heapRef 0)) := by
  jvm_prove

theorem clipboardCellStatePreview_metroFactory_init_and_bridge_equiv (p1 : Nat) :
    let jh0 := w9em2Heap1 w9em2ClsPreviewMf
    let slots : List (Nat × W9EMf2Val) := [(0, .heapRef 0), (1, .ext (.provider 1 p1))]
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 20 ClipboardCellStatePreview_MetroFactory_init_prog
        (w9em2InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 20 ClipboardCellStatePreview_MetroFactory_init_1_prog
        (w9em2InitState slots {} jh0) = some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) := by
  jvm_prove

theorem clipboardCellStatePreview_metroFactory_create_newInstance_invoke_equiv (p1 : Nat) :
    let jh1 := (w9em2Heap1 w9em2ClsPreviewMfComp).setStatic w9em2ClsPreviewMf "Companion" (.heapRef 0)
    let args : List (Nat × W9EMf2Val) := [(0, .ext (.provider 1 p1))]
    let compArgs : List (Nat × W9EMf2Val) := [(0, .heapRef 0), (1, .ext (.provider 1 p1))]
    let jh3 : Jvm.JvmHeap W9EMf2Ext :=
      ({ objects := #[.instance w9em2ClsPreviewMfComp [], .instance w9em2ClsPreviewMf []]
         statics := [(w9em2ClsPreviewMf, "Companion", .heapRef 0)] } : Jvm.JvmHeap W9EMf2Ext)
      |>.writeField 1 "$context_ThumbnailImmutableCellWindow" (.ext (.provider 1 p1))
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 40 ClipboardCellStatePreview_MetroFactory_Companion_create_prog
        (w9em2InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 40 ClipboardCellStatePreview_MetroFactory_Companion_newInstance_prog
        (w9em2InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 ClipboardCellStatePreview_MetroFactory_create_prog
        (w9em2InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 ClipboardCellStatePreview_MetroFactory_newInstance_prog
        (w9em2InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 ClipboardCellStatePreview_MetroFactory_invoke_prog
        (w9em2InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em2Field endSt.jvmHeap 2 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks4 20 ClipboardCellStatePreview_MetroFactory_invoke_1_prog
        (w9em2InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em2Field endSt.jvmHeap 2 "$context_ThumbnailImmutableCellWindow" = some (.ext (.provider 1 p1))) := by
  jvm_prove

theorem clipboardCellStatePreview_invoke_equiv
    (p1 : Nat) (isPinned paramChanged defMod returnNullScope : Bool) :
    let jh1 := (w9em2Heap1 w9em2ClsPreview).writeField 0 "$context_ThumbnailImmutableCellWindow" (.ext (.provider 1 p1))
    let dm : UInt32 := if defMod then 32 else 0
    let hp0 : W9EMf2Heap :=
      { paramChanged := paramChanged, inserting := false, returnNullScope := returnNullScope }
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .i32 (if isPinned then 1 else 0)),
       (3, .ext (.arg 3 30)), (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .ext .composer), (8, .i32 0), (9, .i32 dm)]
    let shouldExec := paramChanged
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 300 ClipboardCellStatePreview_invoke_prog (w9em2InitState slots hp0 jh1) =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1091937686] ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.previewCalls =
        (if shouldExec then [{ thumbId := p1, isPinned := isPinned, modIsCompanion := defMod, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(2, 0, 0, dm)]) := by
  cases isPinned <;> cases paramChanged <;> cases defMod <;> cases returnNullScope <;> jvm_prove

theorem clipboardCellStatePreview_invoke_lambda0_equiv (p1 : Nat) (isPinned : Bool) :
    let jh1 := (w9em2Heap1 w9em2ClsPreview).writeField 0 "$context_ThumbnailImmutableCellWindow" (.ext (.provider 1 p1))
    let hp0 : W9EMf2Heap := { paramChanged := false, inserting := false, returnNullScope := true }
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .i32 (if isPinned then 1 else 0)),
       (3, .ext (.arg 3 30)), (4, .ext (.arg 4 40)), (5, .ext (.arg 5 50)), (6, .ext (.arg 6 60)),
       (7, .i32 0), (8, .i32 0), (9, .ext .composer), (10, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 40 ClipboardCellStatePreview_invoke_lambda_0_prog
        (w9em2InitState slots hp0 jh1) = some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1091937686] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.previewCalls = [{ thumbId := p1, isPinned := isPinned, modIsCompanion := false, defMask := 0 }] := by
  cases isPinned <;> jvm_prove

/-! ### Group 3: `InlineEditPane` + `$MetroFactory` + `$MetroFactory$Companion` (16 progs) -/

theorem inlineEditPane_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 10 InlineEditPane_clinit_prog (w9em2InitState []) =
        some (.unit, endSt) ∧
      endSt.pc = 0 := by
  jvm_prove

theorem inlineEditPane_init_and_bridge_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh0 := w9em2Heap1 w9em2ClsEdit
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 30 InlineEditPane_init_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "preferencesHolder" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 0 "composeLifePreferences" = some (.ext (.provider 2 p2)) ∧
      w9em2Field endSt.jvmHeap 0 "$context_ClipboardCellStatePreview" = some (.ext (.provider 3 p3)) ∧
      w9em2Field endSt.jvmHeap 0 "cellStateParser" = some (.ext (.provider 4 p4)) ∧
      w9em2Field endSt.jvmHeap 0 "clipboardReader" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 20 InlineEditPane_init_1_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "preferencesHolder" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 0 "clipboardReader" = some (.ext (.provider 5 p5))) := by
  jvm_prove

theorem inlineEditPane_metroFactory_companion_and_clinit_equiv :
    let jh0 := w9em2Heap1 w9em2ClsEditMfComp
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 10 InlineEditPane_MetroFactory_Companion_init_prog
        (w9em2InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 15 InlineEditPane_MetroFactory_Companion_init_1_prog
        (w9em2InitState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 20 InlineEditPane_MetroFactory_clinit_prog (w9em2InitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? w9em2ClsEditMf "Companion" = some (.heapRef 0)) := by
  jvm_prove

theorem inlineEditPane_metroFactory_init_and_bridge_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh0 := w9em2Heap1 w9em2ClsEditMf
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 30 InlineEditPane_MetroFactory_init_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "preferencesHolder" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 0 "clipboardReader" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 20 InlineEditPane_MetroFactory_init_1_prog (w9em2InitState slots {} jh0) =
        some (.unit, endSt) ∧
      w9em2Field endSt.jvmHeap 0 "$context_ClipboardCellStatePreview" = some (.ext (.provider 3 p3))) := by
  jvm_prove

theorem inlineEditPane_metroFactory_create_newInstance_invoke_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh1 := (w9em2Heap1 w9em2ClsEditMfComp).setStatic w9em2ClsEditMf "Companion" (.heapRef 0)
    let args : List (Nat × W9EMf2Val) :=
      [(0, .ext (.provider 1 p1)), (1, .ext (.provider 2 p2)), (2, .ext (.provider 3 p3)),
       (3, .ext (.provider 4 p4)), (4, .ext (.provider 5 p5))]
    let compArgs : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.provider 1 p1)), (2, .ext (.provider 2 p2)),
       (3, .ext (.provider 3 p3)), (4, .ext (.provider 4 p4)), (5, .ext (.provider 5 p5))]
    let jh3 : Jvm.JvmHeap W9EMf2Ext :=
      ({ objects := #[.instance w9em2ClsEditMfComp [], .instance w9em2ClsEditMf []]
         statics := [(w9em2ClsEditMf, "Companion", .heapRef 0)] } : Jvm.JvmHeap W9EMf2Ext)
      |>.writeField 1 "preferencesHolder" (.ext (.provider 1 p1))
      |>.writeField 1 "composeLifePreferences" (.ext (.provider 2 p2))
      |>.writeField 1 "$context_ClipboardCellStatePreview" (.ext (.provider 3 p3))
      |>.writeField 1 "cellStateParser" (.ext (.provider 4 p4))
      |>.writeField 1 "clipboardReader" (.ext (.provider 5 p5))
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 60 InlineEditPane_MetroFactory_Companion_create_prog
        (w9em2InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "preferencesHolder" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 1 "clipboardReader" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks2 60 InlineEditPane_MetroFactory_Companion_newInstance_prog
        (w9em2InitState compArgs {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "composeLifePreferences" = some (.ext (.provider 2 p2)) ∧
      w9em2Field endSt.jvmHeap 1 "cellStateParser" = some (.ext (.provider 4 p4))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 InlineEditPane_MetroFactory_create_prog
        (w9em2InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "$context_ClipboardCellStatePreview" = some (.ext (.provider 3 p3))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 30 InlineEditPane_MetroFactory_newInstance_prog
        (w9em2InitState args {} jh1) = some (.heapRef 1, endSt) ∧
      w9em2Field endSt.jvmHeap 1 "preferencesHolder" = some (.ext (.provider 1 p1))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks3 40 InlineEditPane_MetroFactory_invoke_prog
        (w9em2InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em2Field endSt.jvmHeap 2 "preferencesHolder" = some (.ext (.provider 1 p1)) ∧
      w9em2Field endSt.jvmHeap 2 "clipboardReader" = some (.ext (.provider 5 p5))) ∧
    (∃ endSt,
      Jvm.runJvmRes w9em2Hooks4 20 InlineEditPane_MetroFactory_invoke_1_prog
        (w9em2InitState [(0, .heapRef 1)] {} jh3) = some (.heapRef 2, endSt) ∧
      w9em2Field endSt.jvmHeap 2 "composeLifePreferences" = some (.ext (.provider 2 p2)) ∧
      w9em2Field endSt.jvmHeap 2 "cellStateParser" = some (.ext (.provider 4 p4))) := by
  jvm_prove

theorem inlineEditPane_invoke_equiv
    (p1 p2 p3 p4 p5 : Nat) (paramChanged defMod defScroll returnNullScope : Bool) :
    let jh1 := (w9em2Heap1 w9em2ClsEdit)
      |>.writeField 0 "preferencesHolder" (.ext (.provider 1 p1))
      |>.writeField 0 "composeLifePreferences" (.ext (.provider 2 p2))
      |>.writeField 0 "$context_ClipboardCellStatePreview" (.ext (.provider 3 p3))
      |>.writeField 0 "cellStateParser" (.ext (.provider 4 p4))
      |>.writeField 0 "clipboardReader" (.ext (.provider 5 p5))
    let dm : UInt32 := (if defMod then 4 else 0) ||| (if defScroll then 8 else 0)
    let hp0 : W9EMf2Heap :=
      { paramChanged := paramChanged, inserting := false, defaultsInvalid := true,
        returnNullScope := returnNullScope }
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 3 30)), (4, .ext (.arg 4 40)),
       (5, .ext .composer), (6, .i32 0), (7, .i32 dm)]
    let shouldExec := paramChanged
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 300 InlineEditPane_invoke_prog (w9em2InitState slots hp0 jh1) =
        some (.unit, endSt) ∧
      endSt.heap.startedGroups = [1860177860] ∧
      endSt.heap.defaultsBlocks = (if shouldExec then 1 else 0) ∧
      endSt.heap.skippedGroups = (if shouldExec then 0 else 1) ∧
      endSt.heap.rememberScrollCalls = (if shouldExec && defScroll then 1 else 0) ∧
      endSt.heap.editCalls =
        (if shouldExec then
          [{ prefsHolderId := p1, prefsId := p2, previewId := p3, parserId := p4, readerId := p5,
             modIsCompanion := defMod, scrollIsRemembered := defScroll, defMask := 0 }]
         else []) ∧
      endSt.heap.updatedScopes = (if returnNullScope then [] else [(3, 0, 0, dm)]) := by
  cases paramChanged <;> cases defMod <;> cases defScroll <;> cases returnNullScope <;> jvm_prove

theorem inlineEditPane_invoke_defaultsValidSkip_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh1 := (w9em2Heap1 w9em2ClsEdit)
      |>.writeField 0 "preferencesHolder" (.ext (.provider 1 p1))
      |>.writeField 0 "composeLifePreferences" (.ext (.provider 2 p2))
      |>.writeField 0 "$context_ClipboardCellStatePreview" (.ext (.provider 3 p3))
      |>.writeField 0 "cellStateParser" (.ext (.provider 4 p4))
      |>.writeField 0 "clipboardReader" (.ext (.provider 5 p5))
    let hp0 : W9EMf2Heap :=
      { paramChanged := false, inserting := false, defaultsInvalid := false, returnNullScope := true }
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 3 30)), (4, .ext (.arg 4 40)),
       (5, .ext .composer), (6, .i32 1), (7, .i32 12)]
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks0 300 InlineEditPane_invoke_prog (w9em2InitState slots hp0 jh1) =
        some (.unit, endSt) ∧
      endSt.heap.defaultsBlocks = 1 ∧
      endSt.heap.skippedGroups = 1 ∧
      endSt.heap.rememberScrollCalls = 0 ∧
      endSt.heap.editCalls =
        [{ prefsHolderId := p1, prefsId := p2, previewId := p3, parserId := p4, readerId := p5,
           modIsCompanion := false, scrollIsRemembered := false, defMask := 0 }] := by
  jvm_prove

theorem inlineEditPane_invoke_lambda0_equiv (p1 p2 p3 p4 p5 : Nat) :
    let jh1 := (w9em2Heap1 w9em2ClsEdit)
      |>.writeField 0 "preferencesHolder" (.ext (.provider 1 p1))
      |>.writeField 0 "composeLifePreferences" (.ext (.provider 2 p2))
      |>.writeField 0 "$context_ClipboardCellStatePreview" (.ext (.provider 3 p3))
      |>.writeField 0 "cellStateParser" (.ext (.provider 4 p4))
      |>.writeField 0 "clipboardReader" (.ext (.provider 5 p5))
    let hp0 : W9EMf2Heap :=
      { paramChanged := false, inserting := false, defaultsInvalid := true, returnNullScope := true }
    let slots : List (Nat × W9EMf2Val) :=
      [(0, .heapRef 0), (1, .ext (.arg 1 10)), (2, .ext (.arg 2 20)),
       (3, .ext (.arg 3 30)), (4, .ext (.arg 4 40)),
       (5, .i32 0), (6, .i32 0), (7, .ext .composer), (8, .i32 0)]
    ∃ endSt,
      Jvm.runJvmRes w9em2Hooks1 40 InlineEditPane_invoke_lambda_0_prog (w9em2InitState slots hp0 jh1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.startedGroups = [1860177860] ∧
      endSt.heap.skippedGroups = 0 ∧
      endSt.heap.editCalls.length = 1 := by
  jvm_prove

end UiApp.KotlinJvmVerification
