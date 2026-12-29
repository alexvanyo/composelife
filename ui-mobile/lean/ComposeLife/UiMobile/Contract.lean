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

import ComposeLayout
import ComposeLife.ExternalDeps.Model
import Jvm.Semantics
import ComposeLife.UiMobile.Model

namespace ComposeLife.UiMobile.Contract

open ComposeLife.ExternalDeps.Model
open UiMobile.SceneStrategiesModel

/-- Exact JVM class, method, and descriptor strings for `DialogSceneStrategy` and
    `ListDetailSceneStrategy`. -/
def dialogSceneStrategyClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogSceneStrategy"
def dialogSceneClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/DialogScene"
def listDetailSceneStrategyClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailSceneStrategy"
def listDetailPaneSceneClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScene"
def calculateSceneMethod : String := "calculateScene"
def calculateSceneDesc : String :=
  "(Lcom/alexvanyo/composelife/navigation3/scene/SceneStrategyScope;Ljava/util/List;)Landroidx/navigation3/scene/Scene;"

/-- Cross-module assume-guarantee contract for `DialogSceneStrategy.calculateScene`:
    returns `null` when the wrapped strategy returns `null`, returns the wrapped scene unchanged when
    any entry is not dialogable, and allocates a `DialogScene` matching `dialogSceneStrategyCalculate`
    when every entry in the wrapped scene is dialogable. -/
def DialogSceneStrategyCalleeContract {Ext : Type}
    (extractWrappedScene : Jvm.JvmVal Ext → Option SceneModel)
    (readDialogScene : Jvm.JvmHeap Ext → Nat →
      Option (DialogSceneModel × List NavEntryModel × List NavEntryModel × List NavEntryModel))
    (invokeCalculateScene : Option SceneModel → List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext)) : Prop :=
  ∀ (wrappedResult : Option SceneModel) (entries : List NavEntryModel) (onBack : String),
    match dialogSceneStrategyCalculate wrappedResult onBack with
    | .none =>
      ∃ jh', invokeCalculateScene wrappedResult entries onBack = some (.null, jh')
    | .wrapped ws =>
      ∃ ret jh',
        invokeCalculateScene wrappedResult entries onBack = some (ret, jh') ∧
        extractWrappedScene ret = some ws
    | .dialog ds =>
      ∃ addr jh',
        invokeCalculateScene wrappedResult entries onBack = some (.heapRef addr, jh') ∧
        readDialogScene jh' addr =
          some (ds, ds.entries, ds.previousEntries, ds.overlaidEntries)

/-- Cross-module assume-guarantee contract for `ListDetailSceneStrategy.calculateScene`:
    returns `null` when the last two entries are not a visible `(ListEntry, DetailEntry)` pair, and
    allocates a `ListDetailPaneScene` matching `listDetailSceneStrategyCalculate` (dropping the last
    two entries from `previousEntries`) otherwise. -/
def ListDetailSceneStrategyCalleeContract {Ext : Type}
    (readListDetailScene : Jvm.JvmHeap Ext → Nat →
      Option (ListDetailPaneSceneModel × List NavEntryModel))
    (invokeCalculateScene : List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext)) : Prop :=
  ∀ (entries : List NavEntryModel) (onBack : String),
    entries.length < 2 ^ 31 →
    match listDetailSceneStrategyCalculate entries onBack with
    | none =>
      ∃ jh', invokeCalculateScene entries onBack = some (.null, jh')
    | some expected =>
      ∃ addr jh',
        invokeCalculateScene entries onBack = some (.heapRef addr, jh') ∧
        readListDetailScene jh' addr = some (expected, expected.entries)

/-- Bundled cross-module assume-guarantee contract for `:ui-mobile` scene strategies covering
    `DialogSceneStrategy.calculateScene` and `ListDetailSceneStrategy.calculateScene`.
    Discharged against compiled `:ui-mobile` JVM bytecode in `ui-mobile/lean/proofs/KotlinJvmEquiv/`
    and consumed by dependent UI modules such as `:ui-settings` and `:ui-app`. -/
structure SceneStrategiesCalleeContract {Ext : Type}
    (extractWrappedScene : Jvm.JvmVal Ext → Option SceneModel)
    (readDialogScene : Jvm.JvmHeap Ext → Nat →
      Option (DialogSceneModel × List NavEntryModel × List NavEntryModel × List NavEntryModel))
    (readListDetailScene : Jvm.JvmHeap Ext → Nat →
      Option (ListDetailPaneSceneModel × List NavEntryModel))
    (invokeDialogCalculateScene : Option SceneModel → List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext))
    (invokeListDetailCalculateScene : List NavEntryModel → String →
      Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext)) : Prop where
  dialog :
    DialogSceneStrategyCalleeContract
      extractWrappedScene readDialogScene invokeDialogCalculateScene
  listDetail :
    ListDetailSceneStrategyCalleeContract
      readListDetailScene invokeListDetailCalculateScene

/-! ### `ListDetailPaneScaffold` Two-Pane `MeasurePolicy` Contract -/

/-- Exact JVM class, method, and descriptor strings for `ListDetailPaneScaffold`'s two-pane
    `MeasurePolicy` (`measure-3p2s80s` and its placement lambda `measure_3p2s80s$lambda$0`). -/
def listDetailMeasurePolicyClass : String :=
  "com/alexvanyo/composelife/ui/mobile/component/ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1"
def listDetailMeasureMethod : String := "measure-3p2s80s"
def listDetailMeasureDesc : String :=
  "(Landroidx/compose/ui/layout/MeasureScope;Ljava/util/Map;J)Landroidx/compose/ui/layout/MeasureResult;"
def listDetailPlaceLambdaMethod : String := "measure_3p2s80s$lambda$0"

/-- Faithful `kotlin.ranges.RangesKt.coerceAtLeast(x, minVal)` on IEEE-754 `Float32`. -/
def listDetailCoerceAtLeast (x minVal : Float32) : Float32 :=
  if x < minVal then minVal else x

/-- Faithful `kotlin.ranges.RangesKt.coerceIn(x, lo, hi)` on IEEE-754 `Float32` (when `¬(lo > hi)`). -/
def listDetailCoerceIn (x lo hi : Float32) : Float32 :=
  if x < lo then lo else if x > hi then hi else x

/-- Faithful `kotlin.math.MathKt.roundToInt(Float)`: rejects `NaN` and non-finite floats
    (matching Kotlin's `IllegalArgumentException("Cannot round NaN value.")`) and rounds finite
    `Float32` values to signed 32-bit `UInt32` (never ignoring its float argument). -/
def listDetailRoundToInt? (x : Float32) : Option UInt32 :=
  if x.isNaN || !x.isFinite then none
  else some (Jvm.floatToI32 (Float.round x.toFloat))

/-- Exact IEEE-754 `Float32` `freeSpace` computed by `ListDetailPaneScaffold.kt:287-290`:
    `(windowW - startInsets - endInsets).toFloat() - (minPaneWidth * density) * 2f`. -/
def listDetailFreeSpaceF32
    (windowW startInsets endInsets : Int) (minPaneWidth density : Float32) : Float32 :=
  let wU := UInt32.ofNat windowW.toNat
  let sU := UInt32.ofNat startInsets.toNat
  let eU := UInt32.ofNat endInsets.toNat
  Jvm.i32ToFloat32 (wU - sU - eU) - (minPaneWidth * density) * Jvm.i32ToFloat32 2

/-- Exact IEEE-754 `Float32` pre-rounding list pane width computed by
    `ListDetailPaneScaffold.kt:293-312` composed with real `ContinuousDraggableAnchors.closestAnchor`:
    `startInsets.toFloat() + minPaneWidth * density + freeSpace * ((offset.coerceIn(0f, maxPos) - 0f) / (maxPos - 0f))`. -/
def listDetailListPaneWidthF32
    (windowW startInsets endInsets : Int) (minPaneWidth density offset : Float32) : Float32 :=
  let sU := UInt32.ofNat startInsets.toNat
  let minPx := minPaneWidth * density
  let freeSpace := listDetailFreeSpaceF32 windowW startInsets endInsets minPaneWidth density
  let zeroF := Float32.ofBits 0
  let maxPos := listDetailCoerceAtLeast freeSpace zeroF
  let curFrac := (listDetailCoerceIn offset zeroF maxPos - zeroF) / (maxPos - zeroF)
  Jvm.i32ToFloat32 sU + minPx + freeSpace * curFrac

/-- Valid geometric and floating-point parameters for `ListDetailPaneScaffold`'s two-pane
    `MeasurePolicy`:
    - `freeSpace_pos : Float32.ofBits 0 < listDetailFreeSpaceF32 windowW startInsets endInsets minPaneWidth density`
      directly guards the exact IEEE-754 `Float32` `freeSpace` computed by
      `ListDetailPaneScaffold.kt:287-290` against `freeSpace ≤ 0f` (GitHub issue #3742), where
      `ContinuousDraggableAnchors(0f, 0f).closestAnchor` divides `0f / 0f = NaN` and causes
      `MathKt.roundToInt()` to fail on `NaN`.
    - `anchors_range_valid` ensures `RangesKt.coerceIn(offset, 0f, maxPos)` is well-formed.
    - `roundToInt_eq` ties `listPaneWidth` directly to the REAL `Float32` computed by
      `measure-3p2s80s`, `ContinuousDraggableAnchors.closestAnchor`, and `MathKt.roundToInt`.
    - `listPaneWidth_ge_halfDiv` / `listPaneWidth_le_max` ensure the centered `Divider` drag
      handle (`listPaneWidth - dividerW / 2`) stays within `[0, windowW]`. -/
structure ListDetailLayoutValidParams
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density offset : Float32) : Prop where
  windowW_pos : 0 < windowW
  windowH_pos : 0 < windowH
  windowW_i32 : windowW < 2147483648
  windowH_i32 : windowH < 2147483648
  startInsets_nonneg : 0 ≤ startInsets
  endInsets_nonneg : 0 ≤ endInsets
  insets_lt_windowW : startInsets + endInsets < windowW
  freeSpace_pos :
    Float32.ofBits 0 <
      listDetailFreeSpaceF32 windowW startInsets endInsets minPaneWidth density
  anchors_range_valid :
    ¬(Float32.ofBits 0 >
      listDetailCoerceAtLeast
        (listDetailFreeSpaceF32 windowW startInsets endInsets minPaneWidth density)
        (Float32.ofBits 0))
  roundToInt_eq :
    listDetailRoundToInt?
      (listDetailListPaneWidthF32 windowW startInsets endInsets minPaneWidth density offset) =
      some (UInt32.ofNat listPaneWidth.toNat)
  dividerW_nonneg : 0 ≤ dividerW
  dividerW_le_windowW : dividerW ≤ windowW
  listPaneWidth_ge_halfDiv : dividerW / 2 ≤ listPaneWidth
  listPaneWidth_le_max : listPaneWidth + (dividerW - dividerW / 2) ≤ windowW

/-- Exact `Placeable.PlacementScope.placeRelative(x, y)` bounding rectangle for a child of size
    `(w, h)` inside a parent of width `parentW` under `dir : LayoutDirectionModel`. -/
def listDetailPlaceRelativeRect (dir : LayoutDirectionModel) (parentW x y w h : Int) :
    ComposeJvm.Layout.LayoutRect :=
  match dir with
  | .ltr =>
    ComposeJvm.Layout.LayoutRect.ofOriginSize { x := x, y := y } { width := w, height := h }
  | .rtl =>
    ComposeJvm.Layout.LayoutRect.ofOriginSize
      { x := parentW - w - x, y := y } { width := w, height := h }

/-- Exact bytecode-emitted layout output of `ListDetailPaneScaffold`'s two-pane `MeasurePolicy`.
    Note: `dividerRect` is the draggable handle centered on the list/detail seam
    (`x = listPaneWidth - dividerW / 2` in LTR, mirrored in RTL) and intentionally straddles
    both panes while staying contained in `[0, windowW] × [0, windowH]`. -/
structure ListDetailPlacedRects where
  measuredWidth : Int
  measuredHeight : Int
  listRect : ComposeJvm.Layout.LayoutRect
  detailRect : ComposeJvm.Layout.LayoutRect
  dividerRect : ComposeJvm.Layout.LayoutRect
  deriving DecidableEq, Repr, Inhabited

/-- Cross-module assume-guarantee contract for `ListDetailPaneScaffold`'s two-pane `MeasurePolicy`
    (`ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1.measure-3p2s80s` +
    `measure_3p2s80s$lambda$0` composed with real lifted `ContinuousDraggableAnchors.<init>` and
    `ContinuousDraggableAnchors.closestAnchor` bytecode, full 4-field `Constraints`, faithful
    `MathKt.roundToInt`, and signed `placeRelative` coordinates), discharged against real lifted
    `:ui-mobile` JVM bytecode in `ui-mobile/lean/proofs/KotlinJvmEquiv/ListDetailLayoutBounds.lean`.
    Guarantees across both `LayoutDirectionModel.ltr` and `.rtl`:
    1. Container measures to `(windowW, windowH)`.
    2. `listRect`, `detailRect`, and `dividerRect` match the exact `placeRelative` placements
       (`0`, `listPaneWidth`, and `listPaneWidth - dividerW / 2`).
    3. All three rectangles are contained in `[0, windowW] × [0, windowH]`.
    4. `listRect` and `detailRect` are strictly disjoint and horizontally tile `[0, windowW]`
       (`listRect.right ≤ detailRect.left` in `.ltr`, `detailRect.right ≤ listRect.left` in `.rtl`). -/
def ListDetailMeasurePolicyCalleeContract
    (invokeMeasureAndPlace :
      LayoutDirectionModel → Int → Int → Int → Int → Int → Float32 → Float32 → Float32 → Float32 →
      Option ListDetailPlacedRects) : Prop :=
  ∀ (dir : LayoutDirectionModel)
    (windowW windowH startInsets endInsets dividerW listPaneWidth : Int)
    (minPaneWidth density targetVal offset : Float32),
    ListDetailLayoutValidParams
      windowW windowH startInsets endInsets dividerW listPaneWidth
      minPaneWidth density offset →
    ∃ res,
      invokeMeasureAndPlace
        dir windowW windowH startInsets endInsets dividerW minPaneWidth density targetVal offset =
        some res ∧
      res.measuredWidth = windowW ∧
      res.measuredHeight = windowH ∧
      res.listRect = listDetailPlaceRelativeRect dir windowW 0 0 listPaneWidth windowH ∧
      res.detailRect =
        listDetailPlaceRelativeRect dir windowW listPaneWidth 0 (windowW - listPaneWidth) windowH ∧
      res.dividerRect =
        listDetailPlaceRelativeRect dir windowW (listPaneWidth - dividerW / 2) 0 dividerW windowH ∧
      res.listRect.containedIn { left := 0, top := 0, right := windowW, bottom := windowH } ∧
      res.detailRect.containedIn { left := 0, top := 0, right := windowW, bottom := windowH } ∧
      res.dividerRect.containedIn { left := 0, top := 0, right := windowW, bottom := windowH } ∧
      res.listRect.disjoint res.detailRect ∧
      (dir = .ltr → res.listRect.right ≤ res.detailRect.left) ∧
      (dir = .rtl → res.detailRect.right ≤ res.listRect.left) ∧
      res.listRect.width + res.detailRect.width = windowW

end ComposeLife.UiMobile.Contract
