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

import ComposeJvmSemantics

namespace UiApp.InfoItemUiModel
open ComposeJvm

/-- Pure UI-tree specification of the trailing `AnimatedContent` in `InfoItem`:
    emits a `Checkbox(checked = isChecked, onCheckedChange = null)` iff editing,
    otherwise a `48.dp` width `Spacer`. -/
def infoItemTrailingUi (targetIsEditing isChecked : Bool) : List UiNode :=
  if targetIsEditing then
    [.checkbox isChecked none [.sizeDp (Jvm.i32ToFloat32 48).toBits]]
  else
    [.spacer [.widthDp (Jvm.i32ToFloat32 48).toBits]]

/-- Pure UI-tree specification of `InfoItem`'s inner `Box` body. -/
def infoItemBoxUi (isEditing isChecked : Bool) (labelText : String) : List UiNode :=
  let boxMods : List ModAttr :=
    (if isEditing then
      [.triStateToggleable (if isChecked then "On" else "Off") true (some "Checkbox")
        "REF_invokeStatic com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.InfoItem$lambda$0$0$0:(Lcom/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemContent;)Lkotlin/Unit;"]
    else []) ++
    [.semantics true, .paddingHorizontalDp (Jvm.i32ToFloat32 8).toBits (Jvm.i32ToFloat32 0).toBits]
  let rowChildren : List UiNode :=
    [ .text labelText [.weight (Float32.ofBits 0x3f800000).toBits],
      .animatedContent (if isEditing then "true" else "false") []
        (if isEditing then [.spacer [.sizeDp (Jvm.i32ToFloat32 48).toBits]] else []) ]
  let trailing : UiNode :=
    .animatedContent (if isEditing then "true" else "false") [.align "CenterEnd"]
      (infoItemTrailingUi isEditing isChecked)
  [ .layout "Box" boxMods [.layout "Row" [] rowChildren, trailing] ]

/-- Pure UI-tree specification of top-level `InfoItem`: wraps `infoItemBoxUi` in
    `AnimatedVisibility(visible = isEditing || isChecked)`, emitting children iff visible. -/
def infoItemUi (isEditing isChecked : Bool) (labelText : String) : List UiNode :=
  [ .animatedVisibility (isEditing || isChecked) []
      (if isEditing || isChecked then infoItemBoxUi isEditing isChecked labelText else []) ]

end UiApp.InfoItemUiModel
