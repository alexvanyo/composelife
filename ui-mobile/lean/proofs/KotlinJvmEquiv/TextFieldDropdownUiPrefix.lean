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
import ControlsJvmSemantics
import KotlinJvmBytecode
import models.ControlsUiModel
import proofs.KotlinJvmEquiv.TextFieldDropdownHelpers

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open UiMobile.ControlsUiModel
open UiMobile.ControlsJvmSemantics
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

def textFieldDropdownInitState
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    ControlsState :=
  initComposeState
    [(0, .str label), (1, .ext (.user (.dropdownOption currentValue))),
     (2, .ext (.user (.dropdownOptionList allValues))),
     (3, .ext (.user .setValueFn)), (4, .ext (.modifier [])),
     (5, .ext .composer), (6, .i32 0), (7, .i32 0)]

def tfdBoxMods : List ModAttr :=
  [.custom "paddingTopDp" [Nat.repr (Jvm.i32ToFloat32 8).toBits.toNat],
   .clickable true none tfdOpenClickSig]

def tfdHeapAt546
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    ControlsHeap :=
  let grpKey : Int32 := -1782374350
  let lam0 : ControlsVal := .ext (.lambda tfdOpenClickSig 0 0)
  let lam1 : ControlsVal := .ext (.composableLambda 432928894 tfdLabelSig 1 3)
  let lam2 : ControlsVal := .ext (.composableLambda 1242390306 tfdTrailingIconSig 2 2)
  let lam3 : ControlsVal := .ext (.composableLambda 2880562550 tfdContainerSig 3 2)
  let slots : List ControlsVal :=
    [.str label, .ext (.user (.dropdownOption currentValue)),
     .ext (.user (.dropdownOptionList allValues)),
     .ext (.user .setValueFn), .ext (.modifier []),
     .ext (.stateRef 0), lam0, .ext (.interactionSource 1),
     .str currentValue.displayText, .ext (.user (.textFieldState currentValue.displayText)),
     lam1, lam2, lam3]
  let comp : Compose.ComposerModel ControlsVal :=
    { inserting := true
      groups := [{ path := [(0, grpKey)], key := grpKey, slots := slots }]
      groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                       cursor := 13, nextChildOrdinal := 0, savedCursor := 0,
                       savedNextChildOrdinal := 0, lastReadIdx? := none,
                       inDefaults := false, skipped := false, prevInserting := true }]
      topChildOrdinal := 1
      stateCells := [(0, .boxedBool false)]
      nextStateId := 1 }
  { composer := comp
    frameStack := [{ kind := "Box", mods := tfdBoxMods, children := [], reused := false }]
    rootNodes := []
    lambdas :=
      [(3, (tfdContainerSig,
          [.ext (.interactionSource 1), .ext (.stateRef 0),
           .ext (.user (.dropdownOptionList allValues)), .ext (.user .setValueFn)])),
       (2, (tfdTrailingIconSig, [.ext (.stateRef 0)])),
       (1, (tfdLabelSig, [.str label])),
       (0, (tfdOpenClickSig, [.ext (.stateRef 0)]))]
    nextLambdaId := 4
    nextInteractionSourceId := 2
    user := default }

def tfdLeadingIconVal (opt : DropdownOptionModel) : ControlsVal :=
  match opt.leadingIconTag with
  | some tag => .ext (.lambda tag 0 2)
  | none => .null

def tfdStackAt546 (currentValue : DropdownOptionModel) : List ControlsVal :=
  [.i32 64672, .i32 14155776, .i32 806907312, .ext .composer,
   .ext (.composableLambda 2880562550 tfdContainerSig 3 2),
   .null, .null, .i32 0, .null, .null, .null,
   .ext (.composableLambda 1242390306 tfdTrailingIconSig 2 2),
   tfdLeadingIconVal currentValue, .null,
   .ext (.composableLambda 432928894 tfdLabelSig 1 3),
   .null, .ext (.interactionSource 1), .null,
   .ext (.user .textFieldLineLimitsSingleLine), .i32 1,
   .ext (.user (.textFieldState currentValue.displayText)),
   .ext (.user .outlinedTextFieldDefaults)]

def tfdLocsAt547
    (rest : Nat → ControlsVal) (label : String)
    (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) (k : Nat) :
    ControlsVal :=
  match k with
  | 0 => .str label
  | 1 => .ext (.user (.dropdownOption currentValue))
  | 2 => .ext (.user (.dropdownOptionList allValues))
  | 3 => .ext (.user .setValueFn)
  | 4 => .ext (.modifier [])
  | 5 | 13 | 19 | 26 | 32 | 35 => .ext .composer
  | 6 | 7 => .i32 0
  | 44 => .str currentValue.displayText
  | _ => rest k

private theorem eq_tfdLocsAt547 (locs : Nat → ControlsVal)
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel)
    (h0 : locs 0 = .str label)
    (h1 : locs 1 = .ext (.user (.dropdownOption currentValue)))
    (h2 : locs 2 = .ext (.user (.dropdownOptionList allValues)))
    (h3 : locs 3 = .ext (.user .setValueFn))
    (h4 : locs 4 = .ext (.modifier []))
    (h5 : locs 5 = .ext .composer)
    (h6 : locs 6 = .i32 0)
    (h7 : locs 7 = .i32 0)
    (h13 : locs 13 = .ext .composer)
    (h19 : locs 19 = .ext .composer)
    (h26 : locs 26 = .ext .composer)
    (h32 : locs 32 = .ext .composer)
    (h35 : locs 35 = .ext .composer)
    (h44 : locs 44 = .str currentValue.displayText) :
    locs = tfdLocsAt547 locs label currentValue allValues := by
  funext k
  unfold tfdLocsAt547
  split <;>
    (first
      | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
      | exact h7 | exact h13 | exact h19 | exact h26 | exact h32 | exact h35 | exact h44 | rfl)

theorem tfd_0_to_546
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    ∃ locs,
      stepControlsUntil tfdFullHooks 546 1000 TextFieldDropdownKt_TextFieldDropdown_prog 0
        TextFieldDropdownKt_TextFieldDropdown_prog
        (textFieldDropdownInitState label currentValue allValues) =
      some (490, TextFieldDropdownKt_TextFieldDropdown_prog.drop 546,
        ⟨546, tfdStackAt546 currentValue, locs, {}, tfdHeapAt546 label currentValue allValues⟩) ∧
      locs = tfdLocsAt547 locs label currentValue allValues := by
  have hProj :
      (stepControlsUntil tfdFullHooks 546 1000 TextFieldDropdownKt_TextFieldDropdown_prog 0
          TextFieldDropdownKt_TextFieldDropdown_prog
          (textFieldDropdownInitState label currentValue allValues)).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          p.2.2.locals 0, p.2.2.locals 1, p.2.2.locals 2, p.2.2.locals 3, p.2.2.locals 4,
          p.2.2.locals 5, p.2.2.locals 6, p.2.2.locals 7, p.2.2.locals 13, p.2.2.locals 19,
          p.2.2.locals 26, p.2.2.locals 32, p.2.2.locals 35, p.2.2.locals 44)) =
      some (490, TextFieldDropdownKt_TextFieldDropdown_prog.drop 546,
        546, tfdStackAt546 currentValue, {}, tfdHeapAt546 label currentValue allValues,
        .str label, .ext (.user (.dropdownOption currentValue)),
        .ext (.user (.dropdownOptionList allValues)), .ext (.user .setValueFn),
        .ext (.modifier []), .ext .composer, .i32 0, .i32 0, .ext .composer, .ext .composer,
        .ext .composer, .ext .composer, .ext .composer, .str currentValue.displayText) := by
    cases currentValue with
    | mk d l => cases l <;> rfl
  cases hs : stepControlsUntil tfdFullHooks 546 1000 TextFieldDropdownKt_TextFieldDropdown_prog 0
      TextFieldDropdownKt_TextFieldDropdown_prog
      (textFieldDropdownInitState label currentValue allValues) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        h0, h1, h2, h3, h4, h5, h6, h7, h13, h19, h26, h32, h35, h44⟩
      exact ⟨locs, rfl, eq_tfdLocsAt547 locs label currentValue allValues
        h0 h1 h2 h3 h4 h5 h6 h7 h13 h19 h26 h32 h35 h44⟩

def tfdHeapAfterTrailing
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    ControlsHeap :=
  let hp0 := tfdHeapAt546 label currentValue allValues
  let grpKey : Int32 := -1782374350
  { hp0 with
    composer :=
      { hp0.composer with
        groups := [{ path := [(0, grpKey)], key := grpKey,
                     slots := (hp0.composer.groups.head?.map (·.slots)).getD [], reads := [0] }] } }

def tfdChildContainerHeapAt257
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    ControlsHeap :=
  let hp0 := tfdHeapAt546 label currentValue allValues
  let grpKey : Int32 := -1782374350
  let lam4 : ControlsVal := .ext (.lambda tfdDismissSig 4 0)
  let lam5 : ControlsVal := .ext (.composableLambda 1272336299 tfdMenuContentSig 5 3)
  let baseSlots : List ControlsVal :=
    [.str label, .ext (.user (.dropdownOption currentValue)),
     .ext (.user (.dropdownOptionList allValues)),
     .ext (.user .setValueFn), .ext (.modifier []),
     .ext (.stateRef 0), .ext (.lambda tfdOpenClickSig 0 0), .ext (.interactionSource 1),
     .str currentValue.displayText, .ext (.user (.textFieldState currentValue.displayText)),
     .ext (.composableLambda 432928894 tfdLabelSig 1 3),
     .ext (.composableLambda 1242390306 tfdTrailingIconSig 2 2),
     .ext (.composableLambda 2880562550 tfdContainerSig 3 2),
     lam4, lam5]
  let comp : Compose.ComposerModel ControlsVal :=
    { inserting := true
      groups := [{ path := [(0, grpKey)], key := grpKey, slots := baseSlots, reads := [0] }]
      groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                       cursor := 15, nextChildOrdinal := 0, savedCursor := 0,
                       savedNextChildOrdinal := 0, lastReadIdx? := none,
                       inDefaults := false, skipped := false, prevInserting := true }]
      topChildOrdinal := 1
      stateCells := [(0, .boxedBool false)]
      nextStateId := 1 }
  { composer := comp
    frameStack :=
      [{ kind := "Box", mods := [],
         children := [.custom "OutlinedTextFieldDefaults.Container"
           [("enabled", "true"), ("isError", "false")] [] []],
         reused := false }]
    rootNodes := []
    lambdas :=
      (5, (tfdMenuContentSig,
        [.ext (.user (.dropdownOptionList allValues)),
         .ext (.user .setValueFn), .ext (.stateRef 0)])) ::
      (4, (tfdDismissSig, [.ext (.stateRef 0)])) :: hp0.lambdas
    nextLambdaId := 6
    nextInteractionSourceId := 2
    user := default }

def tfdChildContainerStackAt257 : List ControlsVal :=
  [.i32 2044, .i32 48, .i32 48, .ext .composer,
   .ext (.composableLambda 1272336299 tfdMenuContentSig 5 3),
   .null, .f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0), .i64 0,
   .null, .null, .null, .i64 0, .null,
   .ext (.lambda tfdDismissSig 4 0),
   .i32 0]

def tfdChildLocs258 (rest : Nat → ControlsVal) (k : Nat) : ControlsVal :=
  if k == 9 || k == 15 || k == 22 || k == 28 || k == 31 then .ext .composer else rest k

private theorem eq_tfdChildLocs258 (locs : Nat → ControlsVal)
    (hl9 : locs 9 = .ext .composer) (hl15 : locs 15 = .ext .composer)
    (hl22 : locs 22 = .ext .composer) (hl28 : locs 28 = .ext .composer)
    (hl31 : locs 31 = .ext .composer) :
    locs = tfdChildLocs258 locs := by
  funext k
  unfold tfdChildLocs258
  split
  · rename_i h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((rfl | rfl) | rfl) | rfl) | rfl <;> assumption
  · rfl

theorem tfd_childContainer_0_to_257
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    let hpStart := { tfdHeapAfterTrailing label currentValue allValues with frameStack := [], rootNodes := [] }
    ∃ locs,
      stepControlsUntil tfdContainerHooks 257 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (Jvm.initJvmState
          [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
           (2, .ext (.user (.dropdownOptionList allValues))), (3, .ext (.user .setValueFn)),
           (4, .ext .composer), (5, .i32 0)]
          (.i32 0) hpStart {}) =
        some (253, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257,
          ⟨257, tfdChildContainerStackAt257, locs, {},
            tfdChildContainerHeapAt257 label currentValue allValues⟩) ∧
      locs = tfdChildLocs258 locs := by
  let hpStart := { tfdHeapAfterTrailing label currentValue allValues with frameStack := [], rootNodes := [] }
  have hProj :
      (stepControlsUntil tfdContainerHooks 257 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
          TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
          (Jvm.initJvmState
            [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
             (2, .ext (.user (.dropdownOptionList allValues))), (3, .ext (.user .setValueFn)),
             (4, .ext .composer), (5, .i32 0)]
            (.i32 0) hpStart {})).map
        (fun p => (p.1, p.2.1, p.2.2.pc, p.2.2.stack, p.2.2.jvmHeap, p.2.2.heap,
          p.2.2.locals 9, p.2.2.locals 15, p.2.2.locals 22, p.2.2.locals 28, p.2.2.locals 31)) =
      some (253, TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257,
        257, tfdChildContainerStackAt257, {},
        tfdChildContainerHeapAt257 label currentValue allValues,
        .ext .composer, .ext .composer, .ext .composer, .ext .composer, .ext .composer) := rfl
  cases hs : stepControlsUntil tfdContainerHooks 257 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 0
      TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
      (Jvm.initJvmState
        [(0, .ext (.interactionSource 1)), (1, .ext (.stateRef 0)),
         (2, .ext (.user (.dropdownOptionList allValues))), (3, .ext (.user .setValueFn)),
         (4, .ext .composer), (5, .i32 0)]
        (.i32 0) hpStart {}) with
  | none => simp [hs] at hProj
  | some p =>
    rcases p with ⟨rem, ins, st⟩
    cases st with
    | mk pc stk locs jh hp =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hProj
      rcases hProj with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hl9, hl15, hl22, hl28, hl31⟩
      exact ⟨locs, hs, eq_tfdChildLocs258 locs hl9 hl15 hl22 hl28 hl31⟩

def tfdSlotsAfterMenu2
    (label : String) (currentValue o1 o2 : DropdownOptionModel) : List ControlsVal :=
  [.str label, .ext (.user (.dropdownOption currentValue)),
   .ext (.user (.dropdownOptionList [o1, o2])),
   .ext (.user .setValueFn), .ext (.modifier []),
   .ext (.stateRef 0), .ext (.lambda tfdOpenClickSig 0 0), .ext (.interactionSource 1),
   .str currentValue.displayText, .ext (.user (.textFieldState currentValue.displayText)),
   .ext (.composableLambda 432928894 tfdLabelSig 1 3),
   .ext (.composableLambda 1242390306 tfdTrailingIconSig 2 2),
   .ext (.composableLambda 2880562550 tfdContainerSig 3 2),
   .ext (.lambda tfdDismissSig 4 0),
   .ext (.composableLambda 1272336299 tfdMenuContentSig 5 3),
   .ext (.composableLambda 3399250712 tfdItemTextSig 6 2),
   .ext (.user .setValueFn), .ext (.user (.dropdownOption o1)),
   .ext (.lambda tfdItemClickSig 7 0),
   .ext (.composableLambda 3399250712 tfdItemTextSig 8 2),
   .ext (.user .setValueFn), .ext (.user (.dropdownOption o2)),
   .ext (.lambda tfdItemClickSig 9 0)]

def tfdComposerAfterMenu2
    (label : String) (currentValue o1 o2 : DropdownOptionModel) :
    Compose.ComposerModel ControlsVal :=
  let grpKey : Int32 := -1782374350
  { inserting := true
    groups := [{ path := [(0, grpKey)], key := grpKey,
                 slots := tfdSlotsAfterMenu2 label currentValue o1 o2, reads := [0] }]
    groupStack := [{ path := [(0, grpKey)], key := grpKey, kind := .restart,
                     cursor := 23, nextChildOrdinal := 0, savedCursor := 0,
                     savedNextChildOrdinal := 0, lastReadIdx? := none,
                     inDefaults := false, skipped := false, prevInserting := true }]
    topChildOrdinal := 1
    stateCells := [(0, .boxedBool false)]
    nextStateId := 1 }

theorem tfd_childMenuContent_run
    (label : String) (currentValue o1 o2 : DropdownOptionModel) :
    let hp257 := tfdChildContainerHeapAt257 label currentValue [o1, o2]
    let childHp : ControlsHeap := { hp257 with frameStack := [], rootNodes := [] }
    ∃ endSt,
      Jvm.runJvmResFast tfdMenuContentHooks 600
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog 0
        TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (Jvm.initJvmState
          [(0, .ext (.user (.dropdownOptionList [o1, o2]))), (1, .ext (.user .setValueFn)),
           (2, .ext (.stateRef 0)), (3, .ext .columnScope), (4, .ext .composer), (5, .i32 0)]
          (.i32 0) childHp {}) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = textFieldDropdownMenuContentUi [o1, o2] tfdItemClickSig ∧
      endSt.heap.composer = tfdComposerAfterMenu2 label currentValue o1 o2 ∧
      endSt.heap.nextLambdaId = 10 ∧
      endSt.heap.nextInteractionSourceId = 2 ∧
      endSt.heap.user = default ∧
      endSt.jvmHeap.statics = [] := by
  cases o1 with
  | mk d1 l1 =>
    cases o2 with
    | mk d2 l2 =>
      cases l1 <;> cases l2 <;>
        exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tfd_childContainer_258_to_end
    (rest : Nat → ControlsVal) (jh : Jvm.JvmHeap ControlsExt) (hp : ControlsHeap)
    (hStatics : jh.statics = [])
    (hTrace : hp.composer.traceEnabled = false)
    (children : List UiNode)
    (hFrame : hp.frameStack = [{ kind := "Box", mods := [], children := children, reused := false }])
    (hRoots : hp.rootNodes = []) :
    (Jvm.runJvmResFast tfdContainerHooks 252 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog 258
        (TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 258)
        ⟨258, [], tfdChildLocs258 rest, jh, hp⟩).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.composer, p.2.heap.lambdas,
        p.2.heap.nextLambdaId, p.2.heap.nextInteractionSourceId, p.2.heap.user, p.2.jvmHeap)) =
      some (.ext .unitObj, [.layout "Box" [] children],
        hp.composer, hp.lambdas, hp.nextLambdaId, hp.nextInteractionSourceId, hp.user, jh) := by
  cases jh with
  | mk objs stats =>
    cases hp with
    | mk comp fs rn lams nextL nextIS sk upd rc ra cd ts usr =>
      cases comp with
      | mk ins grps gs top cells nextS tr =>
        simp only at hStatics hTrace hFrame hRoots
        subst hStatics; subst hTrace; subst hFrame; subst hRoots
        rfl

theorem tfd_547_to_end
    (rest : Nat → ControlsVal) (label : String)
    (currentValue o1 o2 : DropdownOptionModel)
    (jh : Jvm.JvmHeap ControlsExt) (lams : List (Nat × String × List ControlsVal))
    (decProps : List (String × String)) (decChildren : List UiNode)
    (hStatics : jh.statics = []) :
    let hp : ControlsHeap :=
      { composer := tfdComposerAfterMenu2 label currentValue o1 o2
        frameStack := [{ kind := "Box", mods := tfdBoxMods, children := [], reused := false }]
        rootNodes := []
        lambdas := lams
        nextLambdaId := 10
        nextInteractionSourceId := 2
        user := { decorators := [(1, decProps, decChildren)], nextDecoratorId := 2 } }
    (Jvm.runJvmResFast tfdFullHooks 489 TextFieldDropdownKt_TextFieldDropdown_prog 547
        (TextFieldDropdownKt_TextFieldDropdown_prog.drop 547)
        ⟨547, [.ext (.user (.textFieldDecorator 1))],
          tfdLocsAt547 rest label currentValue [o1, o2], jh, hp⟩).map
      (fun p => (p.1, p.2.heap.rootNodes, p.2.heap.updateScopeLambda.isSome)) =
      some (.unit,
        [.layout "Box" tfdBoxMods
          [.custom "OutlinedTextFieldDefaults.Decoration" decProps []
            (decChildren ++ [.custom "InnerTextField" [] [] [.text currentValue.displayText [.fillMaxWidth none]]])]],
        true) := by
  cases jh with
  | mk objs stats =>
    simp only at hStatics
    subst hStatics
    rfl

theorem tfd_lblLam_run
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    runControlsChildLambda tfdFullDisp (.ext (.composableLambda 432928894 tfdLabelSig 1 3))
      [.ext (.user .textFieldLabelScope), .ext .composer, .i32 0] {}
      (tfdHeapAt546 label currentValue allValues) =
    some ([.text label []], {}, tfdHeapAt546 label currentValue allValues) := rfl

theorem tfd_trLam_run
    (label : String) (currentValue : DropdownOptionModel) (allValues : List DropdownOptionModel) :
    runControlsChildLambda tfdFullDisp (.ext (.composableLambda 1242390306 tfdTrailingIconSig 2 2))
      [.ext .composer, .i32 0] {} (tfdHeapAt546 label currentValue allValues) =
    some ([.icon (textFieldDropdownTrailingIcon false) none []], {},
      tfdHeapAfterTrailing label currentValue allValues) := rfl

def tfdDropdownMenuDesc : String :=
  "(ZLkotlin/jvm/functions/Function0;Landroidx/compose/ui/Modifier;JLandroidx/compose/foundation/ScrollState;Landroidx/compose/ui/window/PopupProperties;Landroidx/compose/ui/graphics/Shape;JFFLandroidx/compose/foundation/BorderStroke;Lkotlin/jvm/functions/Function3;Landroidx/compose/runtime/Composer;III)V"

def tfdDecoratorDesc : String :=
  "(Landroidx/compose/foundation/text/input/TextFieldState;ZLandroidx/compose/foundation/text/input/TextFieldLineLimits;Landroidx/compose/foundation/text/input/OutputTransformation;Landroidx/compose/foundation/interaction/InteractionSource;Landroidx/compose/material3/TextFieldLabelPosition;Lkotlin/jvm/functions/Function3;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;Lkotlin/jvm/functions/Function2;ZLandroidx/compose/material3/TextFieldColors;Landroidx/compose/foundation/layout/PaddingValues;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;III)Landroidx/compose/foundation/text/input/TextFieldDecorator;"

theorem tfdDropC257 : TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 257 =
    .invokestatic "androidx/compose/material3/SkikoMenu_skikoKt" "DropdownMenu-IlH_yew"
      tfdDropdownMenuDesc ::
    TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog.drop 258 := rfl

theorem tfdDrop546 : TextFieldDropdownKt_TextFieldDropdown_prog.drop 546 =
    .invokevirtual "androidx/compose/material3/OutlinedTextFieldDefaults" "decorator"
      tfdDecoratorDesc ::
    TextFieldDropdownKt_TextFieldDropdown_prog.drop 547 := rfl

end UiMobile.KotlinJvmVerification
