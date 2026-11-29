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

namespace UiMobile.KotlinJvmVerification
open UiMobile.KotlinJvmBytecode
open ComposeJvm

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- Domain extension for `TextFieldDropdownKt`. -/
inductive DropdownUserExt where
  | option (name : String) (hasLeadingIcon : Bool)
  | optionList (opts : List (String × Bool))
  | optionIter (opts : List (String × Bool))
  | paramStr (s : String)
  | leadingIconLam (name : String)
  | setValueFn (id : Nat)
  | interactionSource
  | textFieldState (text : String)
  | singleLine
  | decorator (labelSig trailingSig containerSig : String) (leadingIcon : Option String)
  | defaultsObj
  | labelScope
  | columnScope
  | mutBoolState
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap for `TextFieldDropdownKt`. -/
structure DropdownUserHeap where
  lastSetValueOption : Option String := none
  lastShowingSet : Option Bool := none
  showingValue : Bool := false
  iterIdx : Nat := 0
  recomposeCalls : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev DropdownExt := ComposeExt DropdownUserExt
abbrev DropdownHeap := ComposeHeap DropdownUserExt DropdownUserHeap

private def ddLam30Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$3$0:(Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"
private def ddLam42Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$2:(Ljava/lang/String;Landroidx/compose/material3/TextFieldLabelScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def ddLam43Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$3:(Landroidx/compose/runtime/MutableState;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def ddLam44000Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$0$0:(Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"
private def ddLam440100Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1$0$0:(Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def ddLam4401010Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1$0$1$0:(Lkotlin/jvm/functions/Function1;Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Landroidx/compose/runtime/MutableState;)Lkotlin/Unit;"
private def ddLam4401Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4$0$1:(Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/MutableState;Landroidx/compose/foundation/layout/ColumnScope;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def ddLam44Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$4:(Landroidx/compose/foundation/interaction/MutableInteractionSource;Landroidx/compose/runtime/MutableState;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def ddLam45Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$4$5:(Ljava/lang/String;Landroidx/compose/runtime/Composer;I)Lkotlin/Unit;"
private def ddLam5Sig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.TextFieldDropdown$lambda$5:(Ljava/lang/String;Lcom/alexvanyo/composelife/ui/mobile/component/DropdownOption;Lkotlinx/collections/immutable/ImmutableList;Lkotlin/jvm/functions/Function1;Landroidx/compose/ui/Modifier;IILandroidx/compose/runtime/Composer;I)Lkotlin/Unit;"

private def ddUserArity (cls method : String) : Option Nat :=
  match cls, method with
  | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default" => some 4
  | "androidx/compose/runtime/State", "getValue" => some 0
  | "androidx/compose/runtime/MutableState", "setValue" => some 1
  | "androidx/compose/foundation/ClickableKt", "clickable-oSLSa3U$default" => some 8
  | "androidx/compose/foundation/interaction/InteractionSourceKt", "MutableInteractionSource" => some 0
  | "androidx/compose/foundation/layout/PaddingKt", "padding-qDBjuR0$default" => some 7
  | "androidx/compose/foundation/text/input/TextFieldState", "<init>" => some 4
  | "androidx/compose/foundation/text/input/TextFieldDecorator", "Decoration" => some 3
  | "androidx/compose/material3/OutlinedTextFieldDefaults", "decorator" => some 21
  | "androidx/compose/material3/OutlinedTextFieldDefaults", "Container-4EFweAY" => some 11
  | "androidx/compose/material3/SkikoMenu_skikoKt", "DropdownMenu-IlH_yew" => some 16
  | "androidx/compose/material3/SkikoMenu_skikoKt", "DropdownMenuItem" => some 12
  | "androidx/compose/material/icons/filled/ArrowDropDownKt", "getArrowDropDown" => some 1
  | "androidx/compose/material/icons/filled/ArrowDropUpKt", "getArrowDropUp" => some 1
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
      "parameterizedStringResource" => some 3
  | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", "getDisplayText" => some 0
  | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", "getLeadingIcon" => some 0
  | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown" => some 8
  | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown$lambda$1" => some 1
  | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown$lambda$2" => some 2
  | "java/lang/Iterable", "iterator" => some 0
  | "java/util/Iterator", "hasNext" => some 0
  | "java/util/Iterator", "next" => some 0
  | "kotlin/jvm/functions/Function1", "invoke" => some 1
  | "LambdaMetafactory", m =>
    match m.toByteArray.data.toList.length with
    | 166 | 172 | 181 | 202 | 229 | 233 => some 1
    | 270 | 331 => some 3
    | 345 => some 4
    | 350 => some 7
    | _ => none
  | _, _ => none

private def getMutBool (jh : Jvm.JvmHeap DropdownExt) (addr : Nat) (fallback : Bool) : Bool :=
  match jh.get? addr with
  | some (.instance _ [("v", .i32 b)]) => b != 0
  | _ => fallback

private def extractLamSig (v : Jvm.JvmVal DropdownExt) : String :=
  match v with
  | .ext (.composableLambda _ t _) | .ext (.lambda t _) => t
  | _ => ""

/-- Compose JVM hooks for `TextFieldDropdownKt`. -/
def ddHooks : Jvm.JvmHooks DropdownExt DropdownHeap :=
  mkComposeHooks
    (userCheckCast := fun cls u =>
      match u, cls with
      | .mutBoolState, "androidx/compose/runtime/MutableState"
      | .mutBoolState, "androidx/compose/runtime/State" => some (.ext (.user u))
      | .interactionSource, "androidx/compose/foundation/interaction/MutableInteractionSource"
      | .interactionSource, "androidx/compose/foundation/interaction/InteractionSource" => some (.ext (.user u))
      | .textFieldState _, "androidx/compose/foundation/text/input/TextFieldState" => some (.ext (.user u))
      | .singleLine, "androidx/compose/foundation/text/input/TextFieldLineLimits" => some (.ext (.user u))
      | .option _ _, "com/alexvanyo/composelife/ui/mobile/component/DropdownOption" => some (.ext (.user u))
      | .optionList _, "java/lang/Iterable" => some (.ext (.user u))
      | .leadingIconLam _, "kotlin/jvm/functions/Function2" => some (.ext (.user u))
      | _, _ => none)
    (userArity := ddUserArity)
    (userGetStatic := fun st cls field _ =>
      match cls, field with
      | "androidx/compose/foundation/text/input/TextFieldLineLimits$SingleLine", "INSTANCE" =>
        some (.ext (.user .singleLine))
      | "androidx/compose/material3/OutlinedTextFieldDefaults", "INSTANCE" =>
        some (.ext (.user .defaultsObj))
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
        some (.i32 0)
      | _, _ => st.jvmHeap.getStatic? cls field)
    (userInvokeSpecial := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/foundation/text/input/TextFieldState", "<init>", [_, .str _, _, _, _] =>
        some (none, st.jvmHeap, st.heap)
      | _, _, _ => none)
    (userInvokeVirtual := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/material3/OutlinedTextFieldDefaults", "decorator",
          [_, _, _, _, _, _, _, labelVal, _, leadingVal, trailingVal, _, _, _, _, _, _, containerVal, _, _, _, _] =>
        let leadOpt := match leadingVal with
          | .ext (.user (.leadingIconLam nm)) => some nm
          | _ => none
        some (some (.ext (.user (.decorator (extractLamSig labelVal) (extractLamSig trailingVal)
          (extractLamSig containerVal) leadOpt))), st.jvmHeap, st.heap)
      | "androidx/compose/material3/OutlinedTextFieldDefaults", "Container-4EFweAY",
          [_, .i32 en, .i32 isErr, _, _, _, _, _, _, _, _, _] =>
        let props :=
          [ ("enabled", if en != 0 then "true" else "false"),
            ("isError", if isErr != 0 then "true" else "false") ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "OutlinedTextFieldContainer" props [] []))
      | _, _, _ => none)
    (userInvokeInterface := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/State", "getValue", [.ext (.user .mutBoolState)] =>
        some (some (.boxedBool st.heap.user.showingValue), st.jvmHeap, st.heap)
      | "androidx/compose/runtime/MutableState", "setValue", [.ext (.user .mutBoolState), .boxedBool b] =>
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with lastShowingSet := some b, showingValue := b } })
      | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", "getDisplayText",
          [.ext (.user (.option nm _))] =>
        some (some (.ext (.user (.paramStr nm))), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/DropdownOption", "getLeadingIcon",
          [.ext (.user (.option nm hasLead))] =>
        some (some (if hasLead then .ext (.user (.leadingIconLam nm)) else .null), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/text/input/TextFieldDecorator", "Decoration",
          [.ext (.user (.decorator lSig tSig cSig leadOpt)), innerVal, _, _] =>
        let props :=
          [ ("label", lSig),
            ("trailingIcon", tSig),
            ("container", cSig),
            ("leadingIcon", leadOpt.getD "none"),
            ("inner", extractLamSig innerVal) ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "TextFieldDecoration" props [] []))
      | "java/lang/Iterable", "iterator", [.ext (.user (.optionList opts))] =>
        some (some (.ext (.user (.optionIter opts))), st.jvmHeap,
          { st.heap with user := { st.heap.user with iterIdx := 0 } })
      | "java/util/Iterator", "hasNext", [.ext (.user (.optionIter opts))] =>
        some (some (.i32 (if st.heap.user.iterIdx < opts.length then 1 else 0)), st.jvmHeap, st.heap)
      | "java/util/Iterator", "next", [.ext (.user (.optionIter opts))] =>
        match opts[st.heap.user.iterIdx]? with
        | some (nm, hasLead) =>
          some (some (.ext (.user (.option nm hasLead))), st.jvmHeap,
            { st.heap with user := { st.heap.user with iterIdx := st.heap.user.iterIdx + 1 } })
        | none => none
      | "kotlin/jvm/functions/Function1", "invoke", [.ext (.user (.setValueFn _)), .ext (.user (.option nm _))] =>
        some (some (.ext .unitObj), st.jvmHeap,
          { st.heap with user := { st.heap.user with lastSetValueOption := some nm } })
      | _, _, _ => none)
    (userInvokeStatic := fun st cls method _ args =>
      match cls, method, args with
      | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default", [.boxedBool b, _, _, _] =>
        some (some (.ext (.user .mutBoolState)), st.jvmHeap,
          { st.heap with user := { st.heap.user with showingValue := b } })
      | "androidx/compose/foundation/ClickableKt", "clickable-oSLSa3U$default",
          [modVal, .i32 en, _, _, _, onClickVal, .i32 mask, _] =>
        match extractMods? modVal with
        | some ms =>
          let enabled := if (mask &&& 1) != 0 then true else en != 0
          some (some (.ext (.modifier (ms ++ [.clickable enabled none (extractLamSig onClickVal)]))), st.jvmHeap, st.heap)
        | none => none
      | "androidx/compose/foundation/interaction/InteractionSourceKt", "MutableInteractionSource", [] =>
        some (some (.ext (.user .interactionSource)), st.jvmHeap, st.heap)
      | "androidx/compose/foundation/layout/PaddingKt", "padding-qDBjuR0$default",
          [modVal, .f32 _, .f32 _, .f32 _, .f32 _, .i32 mask, _] =>
        match extractMods? modVal with
        | some ms =>
          let s := if (mask &&& 1) != 0 then "0" else "set"
          let t := if (mask &&& 2) != 0 then "0" else "set"
          let e := if (mask &&& 4) != 0 then "0" else "set"
          let b := if (mask &&& 8) != 0 then "0" else "set"
          some (some (.ext (.modifier (ms ++ [.custom "padding" [s, t, e, b]]))), st.jvmHeap, st.heap)
        | none => none
      | "androidx/compose/material/icons/filled/ArrowDropDownKt", "getArrowDropDown", [_] =>
        some (some (.ext (.iconVector "ArrowDropDown")), st.jvmHeap, st.heap)
      | "androidx/compose/material/icons/filled/ArrowDropUpKt", "getArrowDropUp", [_] =>
        some (some (.ext (.iconVector "ArrowDropUp")), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
          "parameterizedStringResource", [.ext (.user (.paramStr s)), _, _] =>
        some (some (.str s), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown$lambda$1",
          [.ext (.user .mutBoolState)] =>
        some (some (.i32 (if st.heap.user.showingValue then 1 else 0)), st.jvmHeap, st.heap)
      | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown$lambda$2",
          [.ext (.user .mutBoolState), .i32 b] =>
        let bv := b != 0
        some (none, st.jvmHeap,
          { st.heap with user := { st.heap.user with lastShowingSet := some bv, showingValue := bv } })
      | "androidx/compose/material3/SkikoMenu_skikoKt", "DropdownMenu-IlH_yew",
          [.i32 exp, onDismissVal, _, _, _, _, _, _, _, _, _, contentVal, _, _, _, _] =>
        let props :=
          [ ("expanded", if exp != 0 then "true" else "false"),
            ("onDismissRequest", extractLamSig onDismissVal),
            ("content", extractLamSig contentVal) ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "DropdownMenu" props [] []))
      | "androidx/compose/material3/SkikoMenu_skikoKt", "DropdownMenuItem",
          [textVal, onClickVal, _, leadingVal, _, _, _, _, _, _, _, _] =>
        let leadStr := match leadingVal with
          | .ext (.user (.leadingIconLam nm)) => nm
          | _ => "none"
        let props :=
          [ ("text", extractLamSig textVal),
            ("onClick", extractLamSig onClickVal),
            ("leadingIcon", leadStr) ]
        some (none, st.jvmHeap, emitNode st.heap (.custom "DropdownMenuItem" props [] []))
      | "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt", "TextFieldDropdown", args =>
        if args.length == 8 then
          some (none, st.jvmHeap,
            { st.heap with user := { st.heap.user with recomposeCalls := st.heap.user.recomposeCalls + 1 } })
        else none
      | _, _, _ => none)

private def ddMidFlat (hasLead : Bool) : FlatState DropdownExt DropdownHeap :=
  let padMod : List ModAttr := [.custom "padding" ["0", "set", "0", "0"]]
  let clickMod : List ModAttr := padMod ++ [.clickable true none ddLam30Sig]
  { pc := 327
    stack := [.ext .composer]
    locs :=
      [ (0, .str "Label"),
        (1, .ext (.user (.option "Opt" hasLead))),
        (2, .ext (.user (.optionList []))),
        (3, .ext (.user (.setValueFn 0))),
        (4, .ext (.modifier [])),
        (5, .ext .composer),
        (6, .i32 0),
        (7, .i32 0),
        (8, .i32 18724),
        (11, .ext (.alignment "TopStart")),
        (12, .i32 0),
        (13, .ext .composer),
        (14, .i32 0),
        (15, .i32 0),
        (16, .ext (.measurePolicy "Box")),
        (10, .ext (.modifier clickMod)),
        (9, .ext (.user .mutBoolState)),
        (53, .null),
        (52, .null),
        (51, .null),
        (50, .i32 0),
        (49, .ext (.modifier padMod)),
        (54, .ext (.lambda ddLam30Sig 0)),
        (17, .ext (.modifier clickMod)),
        (18, .ext (.measurePolicy "Box")),
        (19, .ext .composer),
        (20, .i32 0),
        (21, .i32 0),
        (22, .i32 0),
        (23, .ext .compositionLocalMap),
        (24, .ext (.modifier clickMod)),
        (25, .ext .composeUiNodeConstructor),
        (26, .ext .composer),
        (27, .i32 0),
        (28, .i32 0) ]
    jvmHeap := {}
    heap :=
      { frameStack := []
        rootNodes := []
        slots := [(1, .ext (.lambda ddLam30Sig 0)), (0, .ext (.user .mutBoolState))]
        nextSlot := 2
        lambdas := [(0, ddLam30Sig, [.ext (.user .mutBoolState)])]
        nextLambdaId := 1
        user := {} } }

private theorem dd_outer_chunk1_false :
    stepFlatChunk ddHooks 300 TextFieldDropdownKt_TextFieldDropdown_prog 0
      TextFieldDropdownKt_TextFieldDropdown_prog
      (initFlatComposeState (UserHeap := DropdownUserHeap)
        [ (0, .str "Label"),
          (1, .ext (.user (.option "Opt" false))),
          (2, .ext (.user (.optionList []))),
          (3, .ext (.user (.setValueFn 0))),
          (4, .ext (.modifier [])),
          (5, .ext .composer),
          (6, .i32 0),
          (7, .i32 0) ]) =
      some (ddMidFlat false) := rfl

private theorem dd_outer_chunk1_true :
    stepFlatChunk ddHooks 300 TextFieldDropdownKt_TextFieldDropdown_prog 0
      TextFieldDropdownKt_TextFieldDropdown_prog
      (initFlatComposeState (UserHeap := DropdownUserHeap)
        [ (0, .str "Label"),
          (1, .ext (.user (.option "Opt" true))),
          (2, .ext (.user (.optionList []))),
          (3, .ext (.user (.setValueFn 0))),
          (4, .ext (.modifier [])),
          (5, .ext .composer),
          (6, .i32 0),
          (7, .i32 0) ]) =
      some (ddMidFlat true) := rfl

private def ddMid2Flat (hasLead : Bool) : FlatState DropdownExt DropdownHeap :=
  let padMod : List ModAttr := [.custom "padding" ["0", "set", "0", "0"]]
  let clickMod : List ModAttr := padMod ++ [.clickable true none ddLam30Sig]
  let leadVal : Jvm.JvmVal DropdownExt := if hasLead then .ext (.user (.leadingIconLam "Opt")) else .null
  let tfs : Jvm.JvmVal DropdownExt := .allocRef "androidx/compose/foundation/text/input/TextFieldState"
  { pc := 536
    stack :=
      [ .ext (.user (.optionList [])),
        .ext (.user .mutBoolState),
        .ext .interactionSource,
        .i32 1,
        .i32 2880562550,
        .null, .null, .i32 0, .null, .null, .null,
        .ext (.composableLambda 1242390306 ddLam43Sig 2),
        leadVal,
        .null,
        .ext (.composableLambda 432928894 ddLam42Sig 1),
        .null,
        .ext .interactionSource,
        .null,
        .ext (.user .singleLine),
        .i32 1,
        tfs,
        .ext (.user .defaultsObj) ]
    locs :=
      (ddMidFlat hasLead).locs ++
      [ (29, .ext .composer),
        (30, .i32 0),
        (31, .i32 0),
        (32, .ext .composer),
        (33, .i32 0),
        (34, .i32 6),
        (35, .ext .composer),
        (36, .ext .boxScope),
        (37, .i32 0),
        (38, tfs),
        (39, tfs),
        (40, .ext .composer),
        (41, .i32 1),
        (42, .i32 0),
        (43, .ext .composerEmpty),
        (44, .str "Opt"),
        (45, .ext .interactionSource),
        (46, .i32 0),
        (47, .i32 0),
        (48, tfs) ]
    jvmHeap := {}
    heap :=
      { frameStack := [{ kind := "Box", mods := clickMod, children := [] }]
        rootNodes := []
        slots :=
          [ (3, tfs),
            (2, .ext .interactionSource),
            (1, .ext (.lambda ddLam30Sig 0)),
            (0, .ext (.user .mutBoolState)) ]
        nextSlot := 4
        lambdas :=
          [ (2, ddLam43Sig, [.ext (.user .mutBoolState)]),
            (1, ddLam42Sig, [.str "Label"]),
            (0, ddLam30Sig, [.ext (.user .mutBoolState)]) ]
        nextLambdaId := 3
        user := {} } }

private theorem dd_outer_chunk2_false :
    stepFlatChunk ddHooks 200 TextFieldDropdownKt_TextFieldDropdown_prog 327
      (TextFieldDropdownKt_TextFieldDropdown_prog.drop 327) (ddMidFlat false) =
      some (ddMid2Flat false) := rfl

private theorem dd_outer_chunk2_true :
    stepFlatChunk ddHooks 200 TextFieldDropdownKt_TextFieldDropdown_prog 327
      (TextFieldDropdownKt_TextFieldDropdown_prog.drop 327) (ddMidFlat true) =
      some (ddMid2Flat true) := rfl

private theorem dd_outer_chunk3_false :
    runComposeUiAt ddHooks 150 TextFieldDropdownKt_TextFieldDropdown_prog (ddMid2Flat false).toJvmState =
      some (.unit,
        [ .layout "Box"
            [ .custom "padding" ["0", "set", "0", "0"],
              .clickable true none ddLam30Sig ]
            [ .custom "TextFieldDecoration"
                [ ("label", ddLam42Sig),
                  ("trailingIcon", ddLam43Sig),
                  ("container", ddLam44Sig),
                  ("leadingIcon", "none"),
                  ("inner", ddLam45Sig) ] [] [] ] ],
        false, true) := rfl

private theorem dd_outer_chunk3_true :
    runComposeUiAt ddHooks 150 TextFieldDropdownKt_TextFieldDropdown_prog (ddMid2Flat true).toJvmState =
      some (.unit,
        [ .layout "Box"
            [ .custom "padding" ["0", "set", "0", "0"],
              .clickable true none ddLam30Sig ]
            [ .custom "TextFieldDecoration"
                [ ("label", ddLam42Sig),
                  ("trailingIcon", ddLam43Sig),
                  ("container", ddLam44Sig),
                  ("leadingIcon", "Opt"),
                  ("inner", ddLam45Sig) ] [] [] ] ],
        false, true) := rfl

/-- UI Theorem 1: `TextFieldDropdown` emits a `Box` with `padding(top = 8.dp)` and `clickable`
    (pointing to `lambda$3$0`), wrapping `OutlinedTextFieldDefaults.decorator(...).Decoration(...)`
    with the exact label, trailingIcon, container, leadingIcon, and inner text lambdas. -/
theorem textFieldDropdown_outer_ui_equiv (hasLead : Bool) :
    ∃ endSt,
      Jvm.runJvmRes ddHooks 650 TextFieldDropdownKt_TextFieldDropdown_prog
        (initComposeState
          [ (0, .str "Label"),
            (1, .ext (.user (.option "Opt" hasLead))),
            (2, .ext (.user (.optionList []))),
            (3, .ext (.user (.setValueFn 0))),
            (4, .ext (.modifier [])),
            (5, .ext .composer),
            (6, .i32 0),
            (7, .i32 0) ]) =
        some (.unit, endSt) ∧
      endSt.heap.rootNodes =
        [ .layout "Box"
            [ .custom "padding" ["0", "set", "0", "0"],
              .clickable true none ddLam30Sig ]
            [ .custom "TextFieldDecoration"
                [ ("label", ddLam42Sig),
                  ("trailingIcon", ddLam43Sig),
                  ("container", ddLam44Sig),
                  ("leadingIcon", if hasLead then "Opt" else "none"),
                  ("inner", ddLam45Sig) ] [] [] ] ] := by
  rw [← initFlatComposeState_toJvmState]
  cases hasLead
  · have ⟨endSt, hr3, hn, _, _⟩ := runComposeUiAt_some_iff dd_outer_chunk3_false
    have hr2 := runJvmRes_of_stepFlatChunk mkComposeHooks_preservesLocals 200 150 _ 327 _ _ _ _ rfl rfl
      dd_outer_chunk2_false hr3
    exact ⟨endSt,
      runJvmRes_of_stepFlatChunk mkComposeHooks_preservesLocals 300 350 _ 0 _ _ _ _ rfl rfl dd_outer_chunk1_false hr2,
      hn⟩
  · have ⟨endSt, hr3, hn, _, _⟩ := runComposeUiAt_some_iff dd_outer_chunk3_true
    have hr2 := runJvmRes_of_stepFlatChunk mkComposeHooks_preservesLocals 200 150 _ 327 _ _ _ _ rfl rfl
      dd_outer_chunk2_true hr3
    exact ⟨endSt,
      runJvmRes_of_stepFlatChunk mkComposeHooks_preservesLocals 300 350 _ 0 _ _ _ _ rfl rfl dd_outer_chunk1_true hr2,
      hn⟩

/-- UI Theorem 2: State getter (`lambda$1`), setter (`lambda$2`), box click (`lambda$3$0` → opens menu),
    and menu dismiss (`lambda$4$4$0$0$0` → closes menu). -/
theorem textFieldDropdown_menu_toggle_lambdas_equiv (b : Bool) :
    Jvm.runJvm ddHooks 25 TextFieldDropdownKt_TextFieldDropdown_lambda_1_prog
      (initComposeState [(0, .ext (.user .mutBoolState))] { user := { showingValue := b } }) =
      some (.i32 (if b then 1 else 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes ddHooks 25 TextFieldDropdownKt_TextFieldDropdown_lambda_2_prog
        (initComposeState [(0, .ext (.user .mutBoolState)), (1, .i32 (if b then 1 else 0))]) =
        some (.unit, endSt) ∧
      endSt.heap.user.lastShowingSet = some b) ∧
    (∃ endSt,
      Jvm.runJvmRes ddHooks 20 TextFieldDropdownKt_TextFieldDropdown_lambda_3_0_prog
        (initComposeState [(0, .ext (.user .mutBoolState))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.lastShowingSet = some true) ∧
    (∃ endSt,
      Jvm.runJvmRes ddHooks 20 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_0_0_prog
        (initComposeState [(0, .ext (.user .mutBoolState))]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.lastShowingSet = some false) := by
  cases b <;> exact ⟨rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- UI Theorem 3: `label` (`lambda$4$2`), `trailingIcon` (`lambda$4$3`: `ArrowDropUp` when expanded,
    `ArrowDropDown` when collapsed), and `Decoration` inner text (`lambda$4$5`: `Text(displayText, fillMaxWidth)`). -/
theorem textFieldDropdown_label_icon_inner_ui_equiv
    (label displayText : String) (isShowing : Bool) :
    (∃ endSt,
      Jvm.runJvmRes ddHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_2_prog
        (initComposeState
          [(0, .str label), (1, .ext (.user .labelScope)), (2, .ext .composer), (3, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text label []]) ∧
    (∃ endSt,
      Jvm.runJvmRes ddHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog
        (initComposeState
          [(0, .ext (.user .mutBoolState)), (1, .ext .composer), (2, .i32 0)]
          { user := { showingValue := isShowing } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [.icon (if isShowing then "ArrowDropUp" else "ArrowDropDown") none []]) ∧
    (∃ endSt,
      Jvm.runJvmRes ddHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
        (initComposeState [(0, .str displayText), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text displayText [.fillMaxWidth none]]) := by
  cases isShowing <;> exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- UI Theorem 4: `container` (`lambda$4$4`) emits `Box` containing `OutlinedTextFieldContainer(enabled=true, isError=false)`
    and `DropdownMenu(expanded = isShowing)` with dismiss & content lambdas. -/
theorem textFieldDropdown_container_ui_equiv (isShowing : Bool) :
    ∃ endSt,
      Jvm.runJvmRes ddHooks 500 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_prog
        (initComposeState
          [ (0, .ext (.user .interactionSource)),
            (1, .ext (.user .mutBoolState)),
            (2, .ext (.user (.optionList []))),
            (3, .ext (.user (.setValueFn 0))),
            (4, .ext .composer),
            (5, .i32 0) ]
          { user := { showingValue := isShowing } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .layout "Box" []
            [ .custom "OutlinedTextFieldContainer" [("enabled", "true"), ("isError", "false")] [] [],
              .custom "DropdownMenu"
                [ ("expanded", if isShowing then "true" else "false"),
                  ("onDismissRequest", ddLam44000Sig),
                  ("content", ddLam4401Sig) ] [] [] ] ] := by
  cases isShowing <;> exact runComposeUiClean_ui (sk := false) (hasUpd := false) rfl rfl

/-- UI Theorem 5: `DropdownMenu` content (`lambda$4$4$0$1`) emits one `DropdownMenuItem` per option
    in `allValues` (verified for 0 and 2 options), each item's `text` lambda (`lambda$4$4$0$1$0$0`)
    emits `Text(option.displayText)`, and clicking an item (`lambda$4$4$0$1$0$1$0`) invokes
    `setValue(option)` and closes the menu (`isShowingDropdownMenu = false`). -/
theorem textFieldDropdown_menu_items_and_click_equiv (opt1 : String) :
    (∃ endSt,
      Jvm.runJvmRes ddHooks 400 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_prog
        (initComposeState
          [ (0, .ext (.user (.optionList [("OptionA", true), ("OptionB", false)]))),
            (1, .ext (.user (.setValueFn 0))),
            (2, .ext (.user .mutBoolState)),
            (3, .ext (.user .columnScope)),
            (4, .ext .composer),
            (5, .i32 0) ]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes =
        [ .custom "DropdownMenuItem"
            [("text", ddLam440100Sig), ("onClick", ddLam4401010Sig), ("leadingIcon", "OptionA")] [] [],
          .custom "DropdownMenuItem"
            [("text", ddLam440100Sig), ("onClick", ddLam4401010Sig), ("leadingIcon", "none")] [] [] ]) ∧
    (∃ endSt,
      Jvm.runJvmRes ddHooks 80 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_0_prog
        (initComposeState [(0, .ext (.user (.option opt1 true))), (1, .ext .composer), (2, .i32 0)]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.rootNodes = [.text opt1 []]) ∧
    (∃ endSt,
      Jvm.runJvmRes ddHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_4_4_0_1_0_1_0_prog
        (initComposeState
          [(0, .ext (.user (.setValueFn 0))), (1, .ext (.user (.option opt1 true))),
           (2, .ext (.user .mutBoolState))]
          { user := { showingValue := true } }) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.lastSetValueOption = some opt1 ∧
      endSt.heap.user.lastShowingSet = some false) :=
  ⟨runComposeUi_ui (sk := false) (hasUpd := false) rfl rfl, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Recompose lambda delegates to `TextFieldDropdown`. -/
theorem textFieldDropdown_recompose_lambda_equiv (label optName : String) :
    ∃ endSt,
      Jvm.runJvmRes ddHooks 30 TextFieldDropdownKt_TextFieldDropdown_lambda_5_prog
        (initComposeState
          [ (0, .str label),
            (1, .ext (.user (.option optName false))),
            (2, .ext (.user (.optionList []))),
            (3, .ext (.user (.setValueFn 0))),
            (4, .ext (.modifier [])),
            (5, .i32 0),
            (6, .i32 0),
            (7, .ext .composer),
            (8, .i32 0) ]) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.user.recomposeCalls = 1 :=
  ⟨_, rfl, rfl⟩

end UiMobile.KotlinJvmVerification
