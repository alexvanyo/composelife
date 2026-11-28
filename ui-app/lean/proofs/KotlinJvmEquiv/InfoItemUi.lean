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

import Jvm.Proofs
import ComposeJvmSemantics
import KotlinJvmBytecode
import models.InfoItemUiModel
import theorems.InfoItemUiModelTheorems

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode
open UiApp.InfoItemUiModel
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-- Domain extension for `CellUniverseInfoItemKt` Compose UI bytecode verification. -/
inductive InfoUserExt where
  | contentObj
  | targetState (current : Bool)
  | singletonsObj
  | textFn
  | semanticsReceiver
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `CellUniverseInfoItemKt`: tracks mutable `isChecked` state & label text. -/
structure InfoUserHeap where
  isChecked : Bool := false
  labelText : String := "Generation: 0"
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev InfoExt := ComposeExt InfoUserExt
abbrev InfoHeap := ComposeHeap InfoUserExt InfoUserHeap
abbrev InfoVal := Jvm.JvmVal InfoExt

private def infoLam0Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0:(Lcom/alexvanyo/composelife/ui/util/TargetState;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def infoLam000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$0$0:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;)Lkotlin/Unit;"

private def infoLam010Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$1$0:(Landroidx/compose/ui/semantics/SemanticsPropertyReceiver;)Lkotlin/Unit;"

private def infoLam021Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$2$1:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def infoLam1Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$1:(Landroidx/compose/foundation/layout/ColumnScope;Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;Lcom/alexvanyo/composelife/ui/util/TargetState;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def infoSingletonLamSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt.lambda_1574566822$lambda$0:(ZLandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def infoUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "isChecked" => some 0
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "setChecked" => some 1
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "getText" => some 0
  | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt",
      "getLambda$1574566822$ComposeLife_ui_app" => some 0
  | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt", "<init>" => some 0
  | "java/lang/Boolean", "booleanValue" => some 0
  | "com/alexvanyo/composelife/ui/util/TargetState", "getCurrent" => some 0
  | "com/alexvanyo/composelife/ui/util/TargetStateKt", "or" => some 2
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent" => some 13
  | "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt", "AnimatedVisibility" => some 9
  | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt", "InfoItem" => some 7
  | "LambdaMetafactory", m =>
    if m == infoLam010Sig || m == infoSingletonLamSig then some 0
    else if m == infoLam000Sig || m == infoLam021Sig then some 1
    else if m == infoLam0Sig then some 2
    else if m == infoLam1Sig then some 6
    else none
  | _, _ => none

/-- Compositional hooks for `CellUniverseInfoItemKt` and `ComposableSingletons$CellUniverseInfoItemKt`:
    `runAnimContent` executes `AnimatedContent` child lambdas; `runAnimVis` executes `AnimatedVisibility` child lambdas. -/
def infoHooks
    (runAnimContent : String → Bool → List UiNode)
    (runAnimVis : String → List InfoVal → List UiNode) : Jvm.JvmHooks InfoExt InfoHeap :=
  mkComposeHooks
    (userArity := infoUserArity)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt", "INSTANCE" =>
        some (.ext (.user .singletonsObj))
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeSpecial := fun st cls method _ _ =>
      match cls, method with
      | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt", "<init>" =>
        some (none, st.jvmHeap, st.heap)
      | _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "isChecked", _ =>
        some (some (.i32 (if st.heap.user.isChecked then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "setChecked", [_, b] =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with isChecked := extractBool b } })
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent", "getText", _ =>
        some (some (.ext (.user .textFn)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/info/ComposableSingletons$CellUniverseInfoItemKt",
          "getLambda$1574566822$ComposeLife_ui_app", _ =>
        some (some (.ext (.composableLambda 1574566822 infoSingletonLamSig 0)), st.jvmHeap, st.heap)
      | "java/lang/Boolean", "booleanValue", [.boxedBool b] =>
        some (some (.i32 (if b then 1 else 0)), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/TargetState", "getCurrent", [.ext (.user (.targetState cur))] =>
        some (some (.boxedBool cur), st.jvmHeap, st.heap)
      | "kotlin/jvm/functions/Function3", "invoke", [.ext (.user .textFn), _, _, _] =>
        some (some (.str st.heap.user.labelText), st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "com/alexvanyo/composelife/ui/util/TargetStateKt", "or", [.ext (.user (.targetState cur)), b] =>
        some (some (.ext (.user (.targetState (cur || extractBool b)))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt", "InfoItem", _ =>
        some (none, st.jvmHeap, { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt", "AnimatedContent",
          [.ext (.user (.targetState cur)), modVal, _, _, _, _, _, _, _, lamVal, _, _, _] =>
        let children : List UiNode :=
          match lamVal with
          | .ext (.composableLambda _ t _) | .ext (.lambda t _) => runAnimContent t cur
          | _ => []
        let node := UiNode.animatedContent (if cur then "true" else "false") (extractMods modVal) children
        some (none, st.jvmHeap, emitNode st.heap node)
      | "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt", "AnimatedVisibility",
          [_, .ext (.user (.targetState vis)), modVal, _, _, lamVal, _, _, _] =>
        let children : List UiNode :=
          match lamVal with
          | .ext (.composableLambda _ t capId) =>
            let caps := match getLambda? st.heap capId with | some (_, cs) => cs | none => []
            runAnimVis t caps
          | _ => []
        let node := UiNode.animatedVisibility vis (extractMods modVal) children
        some (none, st.jvmHeap, emitNode st.heap node)
      | _, _, _ => none)

/-- Base (non-recursive) hooks for innermost lambdas (`lambda$0$0$0`, `lambda$0$1$0`, `lambda$0$2$1`, `lambda$1`, and singletons). -/
def infoBaseHooks : Jvm.JvmHooks InfoExt InfoHeap :=
  infoHooks (fun _ _ => []) (fun _ _ => [])

/-- Real lifted execution of both `AnimatedContent` lambdas (`InfoItem$lambda$0$2$1` and `ComposableSingletons` `lambda$1574566822`). -/
def infoExecLeaf (isChecked : Bool) (target : String) (isEditing : Bool) : List UiNode :=
  if target == infoLam021Sig then
    match Jvm.runJvmRes infoBaseHooks 120 CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog
        (initComposeState
          [(0, .ext (.user .contentObj)), (1, .i32 (if isEditing then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { isChecked := isChecked } }) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else if target == infoSingletonLamSig then
    match Jvm.runJvmRes infoBaseHooks 120
        ComposableSingletons_CellUniverseInfoItemKt_lambda_1574566822_lambda_0_prog
        (initComposeState [(0, .i32 (if isEditing then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) with
    | some (_, endSt) => endSt.heap.rootNodes
    | none => []
  else []

/-- Real lifted execution of `InfoItem$lambda$0` (Box + Row + Text + AnimatedContent). -/
def infoExecMid (isChecked : Bool) (labelText : String) (target : String) (caps : List InfoVal) : List UiNode :=
  if target == infoLam0Sig then
    match caps with
    | [tsArg, contentArg] =>
      match Jvm.runJvmRes (infoHooks (infoExecLeaf isChecked) (fun _ _ => [])) 700
          CellUniverseInfoItemKt_InfoItem_lambda_0_prog
          (initComposeState [(0, tsArg), (1, contentArg), (2, .ext .composer), (3, .i32 0)]
            { user := { isChecked := isChecked, labelText := labelText } }) with
      | some (_, endSt) => endSt.heap.rootNodes
      | none => []
    | _ => []
  else []

theorem info_singleton_spacer_equiv (isEditing : Bool) :
    ∃ endSt,
      Jvm.runJvmRes infoBaseHooks 120
        ComposableSingletons_CellUniverseInfoItemKt_lambda_1574566822_lambda_0_prog
        (initComposeState [(0, .i32 (if isEditing then 1 else 0)), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = (if isEditing then [.spacer [.sizeDp (Jvm.i32ToFloat32 48).toBits]] else []) := by
  cases isEditing <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem info_lam021_equiv (isEditing isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes infoBaseHooks 120 CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog
        (initComposeState
          [(0, .ext (.user .contentObj)), (1, .i32 (if isEditing then 1 else 0)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { isChecked := isChecked } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = infoItemTrailingUi isEditing isChecked := by
  cases isEditing <;> cases isChecked <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

theorem info_lam0_outer (runAC : String → Bool → List UiNode) (isEditing isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks runAC (fun _ _ => [])) 700 CellUniverseInfoItemKt_InfoItem_lambda_0_prog
        (initComposeState
          [(0, .ext (.user (.targetState isEditing))), (1, .ext (.user .contentObj)),
           (2, .ext .composer), (3, .i32 0)]
          { user := { isChecked := isChecked, labelText := "Generation: 0" } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.layout "Box"
          ((if isEditing then
              [.triStateToggleable (if isChecked then "On" else "Off") true (some "Checkbox") infoLam000Sig]
            else []) ++
           [.semantics true, .paddingHorizontalDp (Jvm.i32ToFloat32 8).toBits])
          [.layout "Row" []
            [.text "Generation: 0" [.weight (Float32.ofBits 0x3f800000).toBits],
             .animatedContent (if isEditing then "true" else "false") []
               (runAC infoSingletonLamSig isEditing)],
           .animatedContent (if isEditing then "true" else "false") [.align "CenterEnd"]
             (runAC infoLam021Sig isEditing)]] := by
  cases isEditing <;> cases isChecked <;> exact runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl

private theorem info_outer_equiv (runAV : String → List InfoVal → List UiNode) (isEditing isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks (fun _ _ => []) runAV) 300 CellUniverseInfoItemKt_InfoItem_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user .contentObj)),
           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { user := { isChecked := isChecked, labelText := "Generation: 0" } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [.animatedVisibility (isEditing || isChecked) []
          (runAV infoLam0Sig [.ext (.user (.targetState isEditing)), .ext (.user .contentObj)])] := by
  cases isEditing <;> cases isChecked <;> exact runComposeUi_ui (sk := false) (hasUpd := true) rfl rfl

private theorem infoExecLeaf_eq (isEditing isChecked : Bool) :
    infoExecLeaf isChecked infoLam021Sig isEditing = infoItemTrailingUi isEditing isChecked := by
  have ⟨leafSt, hleaf, hleafNodes⟩ := info_lam021_equiv isEditing isChecked
  unfold infoExecLeaf
  simp only [beq_self_eq_true, ↓reduceIte, hleaf, hleafNodes]

private theorem infoExecLeaf_singleton_eq (isEditing isChecked : Bool) :
    infoExecLeaf isChecked infoSingletonLamSig isEditing =
      (if isEditing then [.spacer [.sizeDp (Jvm.i32ToFloat32 48).toBits]] else []) := by
  have ⟨leafSt, hleaf, hleafNodes⟩ := info_singleton_spacer_equiv isEditing
  have hne : (infoSingletonLamSig == infoLam021Sig) = false := rfl
  unfold infoExecLeaf
  simp only [hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hleaf, hleafNodes]

private theorem infoExecMid_eq (isEditing isChecked : Bool) :
    infoExecMid isChecked "Generation: 0" infoLam0Sig
      [.ext (.user (.targetState isEditing)), .ext (.user .contentObj)] =
    infoItemBoxUi isEditing isChecked "Generation: 0" := by
  have ⟨midSt, hmid, hmidNodes⟩ := info_lam0_outer (infoExecLeaf isChecked) isEditing isChecked
  unfold infoExecMid
  simp only [beq_self_eq_true, ↓reduceIte, hmid, hmidNodes, infoExecLeaf_eq, infoExecLeaf_singleton_eq,
    infoItemBoxUi, infoLam000Sig]

/-- UI Theorem 1: End-to-end `InfoItem` bytecode composes all lifted child lambdas and emits
    the exact `infoItemUi` tree for all `(isEditing, isChecked)` states. -/
theorem infoItem_ui_tree_equiv (isEditing isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks (fun _ _ => []) (infoExecMid isChecked "Generation: 0")) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user .contentObj)),
           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { user := { isChecked := isChecked, labelText := "Generation: 0" } }) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes = infoItemUi isEditing isChecked "Generation: 0" := by
  have ⟨endSt, hrun, htree⟩ := info_outer_equiv (infoExecMid isChecked "Generation: 0") isEditing isChecked
  refine ⟨endSt, hrun, ?_⟩
  rw [htree, infoExecMid_eq]
  rfl

/-- UI Theorem 2: High-level UI properties directly on the bytecode-emitted tree:
    - Visibility target equals `isEditing || isChecked`
    - `Box` carries `triStateToggleable(ToggleableState(isChecked), Role.Checkbox)` iff `isEditing = true`
    - `Box` always carries `semantics(mergeDescendants = true)`
    - Trailing slot emits `Checkbox(checked = isChecked, onCheckedChange = null)` iff `isEditing = true`. -/
theorem infoItem_ui_properties (isEditing isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes (infoHooks (fun _ _ => []) (infoExecMid isChecked "Generation: 0")) 300
        CellUniverseInfoItemKt_InfoItem_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user .contentObj)),
           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
          { user := { isChecked := isChecked, labelText := "Generation: 0" } }) =
        some (.unit, endSt) ∧
      UiNode.existsNode (fun | .animatedVisibility v _ _ => v == (isEditing || isChecked) | _ => false)
        endSt.heap.rootNodes = true ∧
      UiNode.existsNode
        (fun
          | .layout "Box" mods _ =>
            mods.any (fun | .triStateToggleable st true (some "Checkbox") _ => st == (if isChecked then "On" else "Off") | _ => false)
          | _ => false)
        endSt.heap.rootNodes = isEditing ∧
      UiNode.existsNode
        (fun | .layout "Box" mods _ => mods.contains (.semantics true) | _ => false)
        endSt.heap.rootNodes = true ∧
      UiNode.existsNode
        (fun | .checkbox ch none _ => ch == isChecked | _ => false)
        endSt.heap.rootNodes = isEditing := by
  have ⟨endSt, hrun, htree⟩ := infoItem_ui_tree_equiv isEditing isChecked
  refine ⟨endSt, hrun, ?_, ?_, ?_, ?_⟩
  · rw [htree]; exact infoItem_visible_iff_editing_or_checked isEditing isChecked "Generation: 0"
  · rw [htree]; cases isEditing <;> cases isChecked <;> rfl
  · rw [htree]; cases isEditing <;> cases isChecked <;> rfl
  · rw [htree]; cases isEditing <;> cases isChecked <;> rfl

/-- UI Theorem 3: End-to-end click interaction proof — invoking the lifted `InfoItem$lambda$0$0$0`
    attached to `triStateToggleable`'s `onClick` flips `cellUniverseInfoItemContent.isChecked`. -/
theorem infoItem_onClick_toggles_isChecked (isChecked : Bool) :
    ∃ endSt,
      Jvm.runJvmRes infoBaseHooks 20 CellUniverseInfoItemKt_InfoItem_lambda_0_0_0_prog
        (initComposeState [(0, .ext (.user .contentObj))]
          { user := { isChecked := isChecked } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.isChecked = !isChecked := by
  cases isChecked <;> exact ⟨_, rfl, rfl⟩

/-- UI Theorem 4: Empty semantics lambda (`lambda$0$1$0`), `updateScope` recomposition lambda (`lambda$1`),
    and `ComposableSingletons$CellUniverseInfoItemKt` `<init>`, `<clinit>`, and getter. -/
theorem infoItem_semantics_and_updateScope_lambdas_equiv :
    Jvm.runJvm infoBaseHooks 15 CellUniverseInfoItemKt_InfoItem_lambda_0_1_0_prog
      (initComposeState [(0, .ext (.user .semanticsReceiver))]) = some (.ext .unitObj) ∧
    (∃ endSt,
      Jvm.runJvmRes infoBaseHooks 30 CellUniverseInfoItemKt_InfoItem_lambda_1_prog
        (initComposeState
          [(0, .ext .columnScope), (1, .ext (.user .contentObj)),
           (2, .ext (.user (.targetState true))), (3, .ext (.modifier [])),
           (4, .i32 0), (5, .i32 0), (6, .ext .composer)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1) ∧
    Jvm.runJvm infoBaseHooks 10 ComposableSingletons_CellUniverseInfoItemKt_init_prog
      (initComposeState [(0, .ext (.user .singletonsObj))]) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes infoBaseHooks 30 ComposableSingletons_CellUniverseInfoItemKt_clinit_prog
        (initComposeState []) = some (.unit, endSt) ∧
      Jvm.runJvm infoBaseHooks 10
        ComposableSingletons_CellUniverseInfoItemKt_getLambda_1574566822_ComposeLife_ui_app_prog
        (initComposeState [(0, .ext (.user .singletonsObj))] default endSt.jvmHeap) =
        some (.ext (.composableLambda 1574566822 infoSingletonLamSig 0))) :=
  ⟨rfl, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩⟩

end UiApp.KotlinJvmVerification
