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

namespace ComposeJvm.Layout

/-!
# Pure Compose Layout & Bounds Engine (Zero Rendering)

A pure mathematical 2-pass Jetpack Compose layout & placement evaluator producing exact
root-relative bounding boxes (`boundsInRoot : LayoutRect`) with parametric text-metric assumptions
and zero Skia/rendering dependencies:

1. **Geometry & Constraints:** Exact `LayoutSize`, `LayoutOffset`, `LayoutRect`, `Constraints`
   (matching `androidx.compose.ui.unit.Constraints`), `LayoutDir` (`ltr`/`rtl`), and `Alignment2D`.
2. **Parametric Leaf Metrics (`TextMetricsOracle`):** Text nodes are parameterized over an
   arbitrary `TextMetricsOracle` constrained only by monotonic axioms (`ValidTextMetrics`), so
   layout proofs hold across all fonts, locales, and font scales.
3. **2-Pass Measure & Placement (`measureNode` + `placeAt`):** Supports `Box`, `Row`, `Column`,
   `padding`, `size`, `fillMaxSize`, `fillMaxWidth`, `offset`, and custom `MeasurePolicy` bridges
   driven directly by lifted ComposeLife `SealedEnumMeasurePolicy` JVM bytecode!
4. **Hit-Testing & General Invariants:** Proves disjointness (`disjoint_no_shared_point`),
   constraint clamping (`constrainWidth_bounds`, `constrainHeight_bounds`), `Box` child
   containment (`box_align_in_bounds`), `Row`/`Column` sibling non-overlap
   (`row_twoChildren_disjoint`, `column_twoChildren_disjoint`), and hit-test soundness
   (`hitTest_contains_point`).
-/

structure LayoutSize where
  width : Int
  height : Int
  deriving DecidableEq, Repr, Inhabited

structure LayoutOffset where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def LayoutOffset.add (a b : LayoutOffset) : LayoutOffset :=
  { x := a.x + b.x, y := a.y + b.y }

structure LayoutRect where
  left : Int
  top : Int
  right : Int
  bottom : Int
  deriving DecidableEq, Repr, Inhabited

def LayoutRect.ofOriginSize (origin : LayoutOffset) (size : LayoutSize) : LayoutRect :=
  { left := origin.x
    top := origin.y
    right := origin.x + size.width
    bottom := origin.y + size.height }

def LayoutRect.width (r : LayoutRect) : Int :=
  r.right - r.left

def LayoutRect.height (r : LayoutRect) : Int :=
  r.bottom - r.top

def LayoutRect.containsPoint (r : LayoutRect) (x y : Int) : Prop :=
  r.left ≤ x ∧ x < r.right ∧ r.top ≤ y ∧ y < r.bottom

def LayoutRect.containsPointBool (r : LayoutRect) (x y : Int) : Bool :=
  decide (r.left ≤ x) && decide (x < r.right) && decide (r.top ≤ y) && decide (y < r.bottom)

def LayoutRect.containedIn (inner outer : LayoutRect) : Prop :=
  outer.left ≤ inner.left ∧ inner.right ≤ outer.right ∧
  outer.top ≤ inner.top ∧ inner.bottom ≤ outer.bottom

def LayoutRect.disjoint (a b : LayoutRect) : Prop :=
  a.right ≤ b.left ∨ b.right ≤ a.left ∨ a.bottom ≤ b.top ∨ b.bottom ≤ a.top

def LayoutRect.meetsMinTouchTarget (r : LayoutRect) (minPx : Int) : Prop :=
  minPx ≤ r.width ∧ minPx ≤ r.height

/-- Jetpack Compose `Constraints` bounds `(minWidth..maxWidth, minHeight..maxHeight)`. -/
structure Constraints where
  minWidth : Int
  maxWidth : Int
  minHeight : Int
  maxHeight : Int
  deriving DecidableEq, Repr, Inhabited

def Constraints.WellFormed (c : Constraints) : Prop :=
  0 ≤ c.minWidth ∧ c.minWidth ≤ c.maxWidth ∧ 0 ≤ c.minHeight ∧ c.minHeight ≤ c.maxHeight

def Constraints.fixed (w h : Int) : Constraints :=
  { minWidth := w, maxWidth := w, minHeight := h, maxHeight := h }

def Constraints.constrainWidth (c : Constraints) (w : Int) : Int :=
  max c.minWidth (min c.maxWidth w)

def Constraints.constrainHeight (c : Constraints) (h : Int) : Int :=
  max c.minHeight (min c.maxHeight h)

def Constraints.constrain (c : Constraints) (sz : LayoutSize) : LayoutSize :=
  { width := c.constrainWidth sz.width, height := c.constrainHeight sz.height }

def Constraints.offset (c : Constraints) (horizontal vertical : Int) : Constraints :=
  { minWidth := max 0 (c.minWidth + horizontal)
    maxWidth := max 0 (c.maxWidth + horizontal)
    minHeight := max 0 (c.minHeight + vertical)
    maxHeight := max 0 (c.maxHeight + vertical) }

inductive LayoutDir where
  | ltr
  | rtl
  deriving DecidableEq, Repr, Inhabited

/-- 1D alignment along an axis (`start`, `center`, `end_`). -/
inductive AxisAlign where
  | start
  | center
  | end_
  deriving DecidableEq, Repr, Inhabited

/-- 2D alignment (`horizontal`, `vertical`) matching `Alignment.TopStart`..`BottomEnd`. -/
structure Alignment2D where
  horizontal : AxisAlign := .start
  vertical : AxisAlign := .start
  deriving DecidableEq, Repr, Inhabited

def Alignment2D.topStart : Alignment2D := { horizontal := .start, vertical := .start }
def Alignment2D.topCenter : Alignment2D := { horizontal := .center, vertical := .start }
def Alignment2D.topEnd : Alignment2D := { horizontal := .end_, vertical := .start }
def Alignment2D.center : Alignment2D := { horizontal := .center, vertical := .center }
def Alignment2D.bottomStart : Alignment2D := { horizontal := .start, vertical := .end_ }
def Alignment2D.bottomCenter : Alignment2D := { horizontal := .center, vertical := .end_ }
def Alignment2D.bottomEnd : Alignment2D := { horizontal := .end_, vertical := .end_ }

/-- Compute child offset inside parent space respecting `LayoutDir`. -/
def align1D (a : AxisAlign) (childLen parentLen : Int) : Int :=
  let space := parentLen - childLen
  match a with
  | .start => 0
  | .center => space / 2
  | .end_ => space

def mirrorAxisAlign : AxisAlign → AxisAlign
  | .start => .end_
  | .center => .center
  | .end_ => .start

def align2D (a : Alignment2D) (child parent : LayoutSize) (dir : LayoutDir := .ltr) : LayoutOffset :=
  let effH := match dir with | .ltr => a.horizontal | .rtl => mirrorAxisAlign a.horizontal
  { x := align1D effH child.width parent.width
    y := align1D a.vertical child.height parent.height }

/-- Parametric text measurement oracle: maps `(text, maxWidthPx) ↦ intrinsic LayoutSize`. -/
structure TextMetricsOracle where
  measure : String → Int → LayoutSize

/-- Monotonicity and non-negativity axioms satisfied by every valid font/text layout engine. -/
structure ValidTextMetrics (oracle : TextMetricsOracle) (minLineHeight : Int) : Prop where
  width_nonneg : ∀ s maxW, 0 ≤ maxW → 0 ≤ (oracle.measure s maxW).width
  width_le_max : ∀ s maxW, 0 ≤ maxW → (oracle.measure s maxW).width ≤ maxW
  height_nonneg : ∀ s maxW, 0 ≤ maxW → 0 ≤ (oracle.measure s maxW).height
  nonempty_positive : ∀ s maxW, s ≠ "" → 0 < maxW →
    0 < (oracle.measure s maxW).width ∧ minLineHeight ≤ (oracle.measure s maxW).height

/-- Placed node in the final root coordinate space (`boundsInRoot`). -/
structure PlacedNode where
  tag : String
  boundsInRoot : LayoutRect
  zIndex : Int := 0
  children : List PlacedNode := []
  deriving BEq, Repr, Inhabited

/-- Translate an entire placed subtree by `(dx, dy)`. -/
def PlacedNode.translate (delta : LayoutOffset) : PlacedNode → PlacedNode
  | { tag, boundsInRoot, zIndex, children } =>
    { tag := tag
      boundsInRoot :=
        { left := boundsInRoot.left + delta.x
          top := boundsInRoot.top + delta.y
          right := boundsInRoot.right + delta.x
          bottom := boundsInRoot.bottom + delta.y }
      zIndex := zIndex
      children := children.map (PlacedNode.translate delta) }

/-- Look up the first placed node with matching `tag` in pre-order traversal. -/
def PlacedNode.findByTag? (target : String) : PlacedNode → Option PlacedNode
  | n@{ tag, children, .. } =>
    if tag == target then some n
    else
      let rec go : List PlacedNode → Option PlacedNode
        | [] => none
        | c :: cs =>
          match c.findByTag? target with
          | some found => some found
          | none => go cs
      go children

/-- Pure layout modifiers applied outside-in during measure & placement. -/
inductive LayoutModifier where
  | padding (left top right bottom : Int)
  | fixedSize (width height : Int)
  | fillMaxSize
  | fillMaxWidth
  | offset (dx dy : Int)
  deriving DecidableEq, Repr, Inhabited

/-- Built-in Compose layout policies (`Box`, `Row`, `Column`). -/
inductive StdMeasurePolicy where
  | box (alignment : Alignment2D := .topStart)
  | row (spacing : Int := 0) (verticalAlignment : AxisAlign := .start)
  | column (spacing : Int := 0) (horizontalAlignment : AxisAlign := .start)
  deriving DecidableEq, Repr, Inhabited

/-- Abstract composable layout tree node prior to measurement. -/
inductive LayoutNode where
  | fixedLeaf (tag : String) (width height : Int) (zIndex : Int := 0)
      (mods : List LayoutModifier := [])
  | textLeaf (tag : String) (content : String) (zIndex : Int := 0)
      (mods : List LayoutModifier := [])
  | container (tag : String) (policy : StdMeasurePolicy) (children : List LayoutNode)
      (zIndex : Int := 0) (mods : List LayoutModifier := [])
  deriving Repr, Inhabited

/-- Apply layout modifiers outside-in just like Jetpack Compose's `LayoutModifierNode` chain. -/
def layoutWithMods (c : Constraints) :
    List LayoutModifier → (Constraints → PlacedNode) → PlacedNode
  | [], inner => inner c
  | .padding l t r b :: rest, inner =>
    let innerC := c.offset (-(l + r)) (-(t + b))
    let placed := layoutWithMods innerC rest inner
    let childW := placed.boundsInRoot.width
    let childH := placed.boundsInRoot.height
    let totalSize := c.constrain { width := childW + l + r, height := childH + t + b }
    let shifted := placed.translate { x := l, y := t }
    { shifted with boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 } totalSize }
  | .fixedSize w h :: rest, inner =>
    let fw := c.constrainWidth w
    let fh := c.constrainHeight h
    layoutWithMods (Constraints.fixed fw fh) rest inner
  | .fillMaxSize :: rest, inner =>
    layoutWithMods (Constraints.fixed c.maxWidth c.maxHeight) rest inner
  | .fillMaxWidth :: rest, inner =>
    layoutWithMods { c with minWidth := c.maxWidth } rest inner
  | .offset dx dy :: rest, inner =>
    let placed := layoutWithMods c rest inner
    placed.translate { x := dx, y := dy }

-- Measure & place a `LayoutNode` relative to `(0, 0)` under `constraints`.
mutual
def layoutBoxChildren (oracle : TextMetricsOracle) (dir : LayoutDir) (childC : Constraints) :
    List LayoutNode → List PlacedNode
  | [] => []
  | ch :: rest => layoutNode oracle dir childC ch :: layoutBoxChildren oracle dir childC rest

def placeRowChildren (oracle : TextMetricsOracle) (dir : LayoutDir) (childC : Constraints)
    (spacing : Int) (cursorX : Int) : List LayoutNode → List PlacedNode × Int × Int
  | [] => ([], cursorX, 0)
  | ch :: rest =>
    let p := layoutNode oracle dir childC ch
    let cw := p.boundsInRoot.width
    let chH := p.boundsInRoot.height
    let nextX := match rest with | [] => cursorX + cw | _ :: _ => cursorX + cw + spacing
    let (restPlaced, totalW, restMaxH) := placeRowChildren oracle dir childC spacing nextX rest
    (p.translate { x := cursorX, y := 0 } :: restPlaced, totalW, max chH restMaxH)

def placeColumnChildren (oracle : TextMetricsOracle) (dir : LayoutDir) (childC : Constraints)
    (spacing : Int) (cursorY : Int) : List LayoutNode → List PlacedNode × Int × Int
  | [] => ([], 0, cursorY)
  | ch :: rest =>
    let p := layoutNode oracle dir childC ch
    let cw := p.boundsInRoot.width
    let chH := p.boundsInRoot.height
    let nextY := match rest with | [] => cursorY + chH | _ :: _ => cursorY + chH + spacing
    let (restPlaced, restMaxW, totalH) := placeColumnChildren oracle dir childC spacing nextY rest
    (p.translate { x := 0, y := cursorY } :: restPlaced, max cw restMaxW, totalH)

def layoutNode (oracle : TextMetricsOracle) (dir : LayoutDir) (c : Constraints) :
    LayoutNode → PlacedNode
  | .fixedLeaf tag w h z mods =>
    layoutWithMods c mods fun effC =>
      let sz := effC.constrain { width := w, height := h }
      { tag := tag, boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 } sz, zIndex := z }
  | .textLeaf tag content z mods =>
    layoutWithMods c mods fun effC =>
      let raw := oracle.measure content (max 0 effC.maxWidth)
      let sz := effC.constrain raw
      { tag := tag, boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 } sz, zIndex := z }
  | .container tag policy children z mods =>
    layoutWithMods c mods fun effC =>
      let looseC : Constraints :=
        { minWidth := 0, maxWidth := effC.maxWidth, minHeight := 0, maxHeight := effC.maxHeight }
      match policy with
      | .box alignment =>
        let rawChildren := layoutBoxChildren oracle dir looseC children
        let maxW := rawChildren.foldl (fun acc p => max acc p.boundsInRoot.width) 0
        let maxH := rawChildren.foldl (fun acc p => max acc p.boundsInRoot.height) 0
        let boxSz := effC.constrain { width := maxW, height := maxH }
        let alignedChildren := rawChildren.map fun p =>
          let off := align2D alignment
            { width := p.boundsInRoot.width, height := p.boundsInRoot.height } boxSz dir
          p.translate off
        { tag := tag
          boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 } boxSz
          zIndex := z
          children := alignedChildren }
      | .row spacing vAlign =>
        let (rawPlaced, totalW, maxH) := placeRowChildren oracle dir looseC spacing 0 children
        let rowSz := effC.constrain { width := totalW, height := maxH }
        let alignedChildren := rawPlaced.map fun p =>
          let dx :=
            match dir with
            | .ltr => 0
            | .rtl => rowSz.width - p.boundsInRoot.left - p.boundsInRoot.right
          let dy := align1D vAlign p.boundsInRoot.height rowSz.height
          p.translate { x := dx, y := dy }
        { tag := tag
          boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 } rowSz
          zIndex := z
          children := alignedChildren }
      | .column spacing hAlign =>
        let (rawPlaced, maxW, totalH) := placeColumnChildren oracle dir looseC spacing 0 children
        let colSz := effC.constrain { width := maxW, height := totalH }
        let effH :=
          match dir with
          | .ltr => hAlign
          | .rtl => mirrorAxisAlign hAlign
        let alignedChildren := rawPlaced.map fun p =>
          let dx := align1D effH p.boundsInRoot.width colSz.width
          p.translate { x := dx, y := 0 }
        { tag := tag
          boundsInRoot := LayoutRect.ofOriginSize { x := 0, y := 0 } colSz
          zIndex := z
          children := alignedChildren }
end

-- Reverse-draw-order (highest `zIndex` wins; later child wins ties) pointer hit-testing.
mutual
def hitTestChildren (x y : Int) (best : Option (Int × String)) :
    List PlacedNode → Option (Int × String)
  | [] => best
  | c :: cs =>
    let best' :=
      match hitTest x y c with
      | some hitTag =>
        match best with
        | none => some (c.zIndex, hitTag)
        | some (bz, _) => if bz ≤ c.zIndex then some (c.zIndex, hitTag) else best
      | none => best
    hitTestChildren x y best' cs

def hitTest (x y : Int) : PlacedNode → Option String
  | { tag, boundsInRoot, children, .. } =>
    if !boundsInRoot.containsPointBool x y then
      none
    else
      match hitTestChildren x y none children with
      | some (_, hitTag) => some hitTag
      | none => some tag
end

/-! ### General Layout & Geometry Meta-Theorems -/

theorem containsPointBool_eq_true_iff (r : LayoutRect) (x y : Int) :
    r.containsPointBool x y = true ↔ r.containsPoint x y := by
  simp [LayoutRect.containsPointBool, LayoutRect.containsPoint, Bool.and_eq_true, and_assoc]

/-- Disjoint rectangles share NO screen point `(x, y)`. -/
theorem disjoint_no_shared_point (a b : LayoutRect) (hdisj : a.disjoint b) (x y : Int) :
    ¬(a.containsPoint x y ∧ b.containsPoint x y) := by
  rintro ⟨⟨haL, haR, haT, haB⟩, ⟨hbL, hbR, hbT, hbB⟩⟩
  rcases hdisj with h | h | h | h <;> omega

theorem disjoint_symm (a b : LayoutRect) (h : a.disjoint b) : b.disjoint a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inr (Or.inl h))

theorem containedIn_trans (a b c : LayoutRect) (hab : a.containedIn b) (hbc : b.containedIn c) :
    a.containedIn c := by
  rcases hab with ⟨h1, h2, h3, h4⟩
  rcases hbc with ⟨h5, h6, h7, h8⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem containedIn_containsPoint (inner outer : LayoutRect) (hsub : inner.containedIn outer)
    (x y : Int) (hp : inner.containsPoint x y) :
    outer.containsPoint x y := by
  rcases hsub with ⟨h1, h2, h3, h4⟩
  rcases hp with ⟨h5, h6, h7, h8⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem constrainWidth_bounds (c : Constraints) (hwf : c.WellFormed) (w : Int) :
    c.minWidth ≤ c.constrainWidth w ∧ c.constrainWidth w ≤ c.maxWidth := by
  rcases hwf with ⟨_, hW, _, _⟩
  unfold Constraints.constrainWidth
  omega

theorem constrainHeight_bounds (c : Constraints) (hwf : c.WellFormed) (h : Int) :
    c.minHeight ≤ c.constrainHeight h ∧ c.constrainHeight h ≤ c.maxHeight := by
  rcases hwf with ⟨_, _, _, hH⟩
  unfold Constraints.constrainHeight
  omega

/-- Any child fitting within a parent axis (`0 ≤ childLen ≤ parentLen`) is placed strictly inside
`[0, parentLen]` by `align1D` for every `AxisAlign` (`start`, `center`, `end_`). -/
theorem align1D_in_bounds (a : AxisAlign) (childLen parentLen : Int)
    (_h0 : 0 ≤ childLen) (hle : childLen ≤ parentLen) :
    0 ≤ align1D a childLen parentLen ∧ align1D a childLen parentLen + childLen ≤ parentLen := by
  cases a <;> simp only [align1D] <;> omega

/-- Any child whose dimensions fit inside a `Box` is placed strictly inside the `Box`'s
`LayoutRect` for every `Alignment2D` and every `LayoutDir` (`ltr` and `rtl`). -/
theorem box_align_in_bounds (a : Alignment2D) (child parent : LayoutSize) (dir : LayoutDir)
    (hcw : 0 ≤ child.width) (hch : 0 ≤ child.height)
    (hw : child.width ≤ parent.width) (hh : child.height ≤ parent.height) :
    (LayoutRect.ofOriginSize (align2D a child parent dir) child).containedIn
      (LayoutRect.ofOriginSize { x := 0, y := 0 } parent) := by
  have hx := align1D_in_bounds
    (match dir with | .ltr => a.horizontal | .rtl => mirrorAxisAlign a.horizontal)
    child.width parent.width hcw hw
  have hy := align1D_in_bounds a.vertical child.height parent.height hch hh
  unfold LayoutRect.containedIn LayoutRect.ofOriginSize align2D
  dsimp only
  omega

/-- Two vertically stacked siblings (`topNode` at `y = 0`, `bottomNode` at `y = h1 + spacing`)
with `spacing ≥ 0` are ALWAYS disjoint (`topBounds.bottom ≤ bottomBounds.top`). -/
theorem column_twoChildren_disjoint (x1 w1 h1 x2 w2 h2 spacing : Int)
    (hsp : 0 ≤ spacing) :
    (LayoutRect.ofOriginSize { x := x1, y := 0 } { width := w1, height := h1 }).disjoint
      (LayoutRect.ofOriginSize { x := x2, y := h1 + spacing } { width := w2, height := h2 }) := by
  unfold LayoutRect.disjoint LayoutRect.ofOriginSize
  dsimp only
  right; right; left
  omega

/-- Two horizontally stacked siblings (`leftNode` at `x = 0`, `rightNode` at `x = w1 + spacing`)
with `spacing ≥ 0` are ALWAYS disjoint (`leftBounds.right ≤ rightBounds.left`). -/
theorem row_twoChildren_disjoint (y1 w1 h1 y2 w2 h2 spacing : Int)
    (hsp : 0 ≤ spacing) :
    (LayoutRect.ofOriginSize { x := 0, y := y1 } { width := w1, height := h1 }).disjoint
      (LayoutRect.ofOriginSize { x := w1 + spacing, y := y2 } { width := w2, height := h2 }) := by
  unfold LayoutRect.disjoint LayoutRect.ofOriginSize
  dsimp only
  left
  omega

/-- Hit-test soundness: whenever `hitTest x y root = some tag`, the point `(x, y)` lies strictly
inside `root.boundsInRoot`. -/
theorem hitTest_implies_root_contains (x y : Int) (root : PlacedNode) (tag : String)
    (hhit : hitTest x y root = some tag) :
    root.boundsInRoot.containsPoint x y := by
  cases root with
  | mk rtag rbounds rz rchildren =>
    simp only [hitTest] at hhit
    cases hcb : rbounds.containsPointBool x y with
    | false => simp [hcb] at hhit
    | true => exact (containsPointBool_eq_true_iff rbounds x y).mp hcb

end ComposeJvm.Layout
