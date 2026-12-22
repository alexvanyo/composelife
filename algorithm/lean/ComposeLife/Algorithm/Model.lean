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

namespace ComposeLife.Algorithm.Model

/-!
# Canonical Conway's Game of Life Specification and Cell-State Model

Collision-free, pure core Lean 4 specification exported from `:algorithm` for reuse by upper
modules (`:ui-cells`, `:ui-app`). Contains the mathematical B3/S23 evolution operator, finite
cell-set operations, packed `IntOffset` coordinate codecs, the Gosper Glider Gun seed pattern,
and proven algebraic/symmetry theorems.
-/

/-- Unbounded 2D integer lattice coordinate `(x, y)`. -/
abbrev Coord := Int × Int

/-- Finite list of live cell coordinates. -/
abbrev CellGrid := List Coord

/-- Conway's Game of Life B3/S23 birth/survival transition rule. -/
def conwayRule (alive : Bool) (neighbors : Nat) : Bool :=
  neighbors == 3 || (alive && neighbors == 2)

/-- The 8 Moore neighborhood offsets around `(0, 0)`. -/
def mooreOffsets : List Coord :=
  [ (-1, -1), (0, -1), (1, -1),
    (-1,  0),          (1,  0),
    (-1,  1), (0,  1), (1,  1) ]

/-- The 8 Moore neighbors of coordinate `c`. -/
def mooreNeighbors (c : Coord) : List Coord :=
  mooreOffsets.map fun (dx, dy) => (c.1 + dx, c.2 + dy)

/-- Number of live Moore neighbors of `c` in grid function `g`. -/
def neighborCount (g : Coord → Bool) (c : Coord) : Nat :=
  ((mooreNeighbors c).filter g).length

/-- Single-generation Conway's Game of Life evolution on a grid function `g : Coord → Bool`. -/
def conwayNextGen (g : Coord → Bool) : Coord → Bool :=
  fun c => conwayRule (g c) (neighborCount g c)

/-- Iterated `n`-generation Conway's Game of Life evolution on a grid function `g`. -/
def conwayIterate : Nat → (Coord → Bool) → (Coord → Bool)
  | 0, g => g
  | n + 1, g => conwayIterate n (conwayNextGen g)

/-- Spatial translation of a grid function by `(dx, dy)`. -/
def translateGridFn (dx dy : Int) (g : Coord → Bool) : Coord → Bool :=
  fun (x, y) => g (x - dx, y - dy)

/-- Characteristic function of a finite list of live coordinates. -/
def gridOfCells (cells : List Coord) : Coord → Bool :=
  fun c => cells.contains c

/-- Pure finite-pattern model of `CellState.withCell(c, isAlive)`. -/
def withCell (cells : List Coord) (c : Coord) (isAlive : Bool) : List Coord :=
  if isAlive then
    if cells.contains c then cells else cells ++ [c]
  else
    cells.filter (· != c)

/-- Pure finite-pattern model of `CellState.union(other)` preserving first-occurrence order. -/
def unionCells (a b : List Coord) : List Coord :=
  b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a

/-- Pure finite-pattern model of `CellState.subtract(other)`. -/
def subtractCells (a b : List Coord) : List Coord :=
  a.filter fun c => !b.contains c

/-- Translate every coordinate in `cells` by `(dx, dy)`. -/
def translateCells (dx dy : Int) (cells : List Coord) : List Coord :=
  cells.map fun (x, y) => (x + dx, y + dy)

/-- Minimal half-open bounding box `(left, top, right, bottom)` enclosing `cells`, or `(0, 0, 0, 0)` if empty. -/
def boundingBoxCells (cells : List Coord) : Int × Int × Int × Int :=
  match cells with
  | [] => (0, 0, 0, 0)
  | c :: cs =>
    let minX := cs.foldl (fun m p => if p.1 < m then p.1 else m) c.1
    let minY := cs.foldl (fun m p => if p.2 < m then p.2 else m) c.2
    let maxX := cs.foldl (fun m p => if m < p.1 then p.1 else m) c.1
    let maxY := cs.foldl (fun m p => if m < p.2 then p.2 else m) c.2
    (minX, minY, maxX + 1, maxY + 1)

/-- Pack signed 32-bit coordinates `(x, y)` into Compose's 64-bit `IntOffset` representation. -/
def packCoord32 (x y : Int32) : UInt64 :=
  (x.toUInt32.toUInt64 <<< 32) ||| y.toUInt32.toUInt64

/-- Unpack signed 32-bit `(x, y)` coordinates from Compose's 64-bit `IntOffset`. -/
def unpackCoord32 (p : UInt64) : Int32 × Int32 :=
  ((p >>> 32).toUInt32.toInt32, p.toUInt32.toInt32)

/-- Unpack a Compose 64-bit `IntOffset` into an unbounded `Coord`. -/
def unpackCoord (p : UInt64) : Coord :=
  let (x, y) := unpackCoord32 p
  (x.toInt, y.toInt)

/-- Unpack a list of Compose 64-bit `IntOffset`s into `CellGrid`. -/
def unpackCells (ps : List UInt64) : CellGrid :=
  ps.map unpackCoord

/-- Characteristic grid function of a list of packed 64-bit `IntOffset`s. -/
def gridOfPackedCells (ps : List UInt64) : Coord → Bool :=
  gridOfCells (unpackCells ps)

/-- Whether coordinate `c` stays at least `margin` cells inside the signed 32-bit coordinate bounds,
ensuring `margin` generations of Conway's Game of Life cannot wrap around `Int32` boundaries. -/
def InInt32Margin (margin : Nat) (c : Coord) : Prop :=
  -2147483648 + (margin : Int) ≤ c.1 ∧ c.1 ≤ 2147483647 - (margin : Int) ∧
  -2147483648 + (margin : Int) ≤ c.2 ∧ c.2 ≤ 2147483647 - (margin : Int)

/-- Two finite cell lists represent the same pattern up to integer translation (origin normalization). -/
def cellSetEquivModOffset (a b : List Coord) : Prop :=
  ∃ dx dy : Int, ∀ c : Coord, gridOfCells a c = translateGridFn dx dy (gridOfCells b) c

/-- Exact 36 live cells of the default Gosper Glider Gun pattern from `CellUniversePaneState.kt`. -/
def gosperGliderGunCells : List Coord :=
  [ (24, 0),
    (22, 1), (24, 1),
    (12, 2), (13, 2), (20, 2), (21, 2), (34, 2), (35, 2),
    (11, 3), (15, 3), (20, 3), (21, 3), (34, 3), (35, 3),
    (0, 4), (1, 4), (10, 4), (16, 4), (20, 4), (21, 4),
    (0, 5), (1, 5), (10, 5), (14, 5), (16, 5), (17, 5), (22, 5), (24, 5),
    (10, 6), (16, 6), (24, 6),
    (11, 7), (15, 7),
    (12, 8), (13, 8) ]

-- =========================================================================
-- Conway Rule Theorems
-- =========================================================================

theorem conwayRule_birth (alive : Bool) :
    conwayRule alive 3 = true := by
  simp [conwayRule]

theorem conwayRule_survive :
    conwayRule true 2 = true := by
  decide

theorem conwayRule_dead_two :
    conwayRule false 2 = false := by
  decide

theorem conwayRule_other (alive : Bool) (n : Nat) (h2 : n ≠ 2) (h3 : n ≠ 3) :
    conwayRule alive n = false := by
  unfold conwayRule
  have hb2 : (n == 2) = false := beq_false_of_ne h2
  have hb3 : (n == 3) = false := beq_false_of_ne h3
  simp [hb2, hb3]

-- =========================================================================
-- Iteration Semigroup Theorems
-- =========================================================================

theorem conwayIterate_zero (g : Coord → Bool) :
    conwayIterate 0 g = g := rfl

theorem conwayIterate_one (g : Coord → Bool) :
    conwayIterate 1 g = conwayNextGen g := rfl

theorem conwayIterate_succ_left (n : Nat) (g : Coord → Bool) :
    conwayIterate (n + 1) g = conwayIterate n (conwayNextGen g) := rfl

theorem conwayIterate_add (m n : Nat) (g : Coord → Bool) :
    conwayIterate (m + n) g = conwayIterate n (conwayIterate m g) := by
  induction m generalizing g with
  | zero =>
    simp [conwayIterate]
  | succ k ih =>
    rw [Nat.succ_add, conwayIterate, ih (conwayNextGen g), conwayIterate]

theorem conwayIterate_succ_right (n : Nat) (g : Coord → Bool) :
    conwayIterate (n + 1) g = conwayNextGen (conwayIterate n g) := by
  rw [conwayIterate_add n 1 g, conwayIterate_one]

-- =========================================================================
-- Translation Invariance of Conway's Game of Life
-- =========================================================================

theorem neighborCount_translate (dx dy : Int) (g : Coord → Bool) (c : Coord) :
    neighborCount (translateGridFn dx dy g) c = neighborCount g (c.1 - dx, c.2 - dy) := by
  rcases c with ⟨x, y⟩
  unfold neighborCount mooreNeighbors translateGridFn
  rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro d _
  rcases d with ⟨ox, oy⟩
  show g (x + ox - dx, y + oy - dy) = g (x - dx + ox, y - dy + oy)
  have hx : x + ox - dx = x - dx + ox := by omega
  have hy : y + oy - dy = y - dy + oy := by omega
  rw [hx, hy]

theorem conwayNextGen_translate (dx dy : Int) (g : Coord → Bool) :
    conwayNextGen (translateGridFn dx dy g) = translateGridFn dx dy (conwayNextGen g) := by
  funext c
  rcases c with ⟨x, y⟩
  unfold conwayNextGen
  rw [neighborCount_translate]
  rfl

theorem conwayIterate_translate (n : Nat) (dx dy : Int) (g : Coord → Bool) :
    conwayIterate n (translateGridFn dx dy g) = translateGridFn dx dy (conwayIterate n g) := by
  induction n generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [conwayIterate, conwayNextGen_translate, ih]

-- =========================================================================
-- Finite-Pattern Set Operation Theorems
-- =========================================================================

theorem gridOfCells_withCell (cells : List Coord) (c target : Coord) (isAlive : Bool) :
    gridOfCells (withCell cells c isAlive) target =
      if target == c then isAlive else gridOfCells cells target := by
  unfold gridOfCells withCell
  cases isAlive
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases h : target = c
    · subst h
      simp
    · have hbeq : (target == c) = false := beq_false_of_ne h
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem, List.mem_filter, bne_iff_ne, ne_eq]
      exact ⟨fun hm => hm.1, fun hm => ⟨hm, h⟩⟩
  · simp only [↓reduceIte]
    by_cases hmem : cells.contains c
    · simp only [hmem, ↓reduceIte]
      by_cases h : target = c
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte]
        exact hmem
      · simp [beq_false_of_ne h]
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
      by_cases h : target = c
      · subst h
        simp
      · have hbeq : (target == c) = false := beq_false_of_ne h
        rw [hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp only [List.contains_iff_mem, List.mem_append, List.mem_singleton]
        exact ⟨fun hm => hm.resolve_right h, fun hm => Or.inl hm⟩

private theorem unionCells_foldl_contains (b acc : List Coord) (c : Coord) :
    (b.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).contains c =
      (acc.contains c || b.contains c) := by
  induction b generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.contains_cons]
    by_cases h : acc.contains x
    · simp only [h, ↓reduceIte]
      rw [ih acc]
      by_cases hcx : c = x
      · subst hcx; rw [h]; simp
      · simp [beq_false_of_ne hcx]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ [x])]
      have happ : (acc ++ [x]).contains c = (acc.contains c || (c == x)) := by
        apply Bool.eq_iff_iff.mpr
        simp [beq_iff_eq]
      rw [happ, Bool.or_assoc]

theorem gridOfCells_union (a b : List Coord) (c : Coord) :
    gridOfCells (unionCells a b) c = (gridOfCells a c || gridOfCells b c) :=
  unionCells_foldl_contains b a c

theorem gridOfCells_subtract (a b : List Coord) (c : Coord) :
    gridOfCells (subtractCells a b) c = (gridOfCells a c && !gridOfCells b c) := by
  unfold gridOfCells subtractCells
  apply Bool.eq_iff_iff.mpr
  simp

theorem gridOfCells_translate (dx dy : Int) (cells : List Coord) :
    gridOfCells (translateCells dx dy cells) = translateGridFn dx dy (gridOfCells cells) := by
  funext c
  rcases c with ⟨x, y⟩
  unfold gridOfCells translateCells translateGridFn
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hmem, h1, h2⟩
    have ha : a = x - dx := by omega
    have hb : b = y - dy := by omega
    rw [← ha, ← hb]
    exact hmem
  · intro hmem
    exact ⟨x - dx, y - dy, hmem, by omega, by omega⟩

-- =========================================================================
-- Packed Coordinate Codec and Modulo-Offset Equivalence Theorems
-- =========================================================================

private theorem int32_eq_of_toBitVec_eq {a b : Int32} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b
  congr 1
  exact UInt32.eq_of_toBitVec_eq h

theorem unpackCoord32_packCoord32 (x y : Int32) :
    unpackCoord32 (packCoord32 x y) = (x, y) := by
  apply Prod.ext
  · apply int32_eq_of_toBitVec_eq
    ext i hi
    change ((((x.toBitVec.setWidth 64 <<< (32 : Nat)) ||| y.toBitVec.setWidth 64).ushiftRight 32).setWidth 32)[i] =
      x.toBitVec[i]
    have h1 : ¬ (32 + i < 32) := by omega
    have h2 : 32 + i - 32 = i := by omega
    have h3 : 32 + i < 64 := by omega
    simp [BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_shiftLeft, h1, h2, h3, hi]
  · apply int32_eq_of_toBitVec_eq
    ext i hi
    change (((x.toBitVec.setWidth 64 <<< (32 : Nat)) ||| y.toBitVec.setWidth 64).setWidth 32)[i] =
      y.toBitVec[i]
    simp

theorem packCoord32_unpackCoord32 (p : UInt64) :
    packCoord32 (unpackCoord32 p).1 (unpackCoord32 p).2 = p := by
  cases p with | ofBitVec pb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change (((pb.ushiftRight 32).setWidth 32 |>.setWidth 64) <<< (32 : Nat) |||
    (pb.setWidth 32).setWidth 64)[i] = pb[i]
  by_cases hlt : i < 32
  · simp [hlt, hi, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem]
  · have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hlt, hi, hsub, hadd, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem]

theorem unpackCoord_packCoord32 (x y : Int32) :
    unpackCoord (packCoord32 x y) = (x.toInt, y.toInt) := by
  simp [unpackCoord, unpackCoord32_packCoord32]

theorem unpackCoord_inj {a b : UInt64} (h : unpackCoord a = unpackCoord b) : a = b := by
  unfold unpackCoord at h
  have hxInt : (unpackCoord32 a).1.toInt = (unpackCoord32 b).1.toInt := congrArg Prod.fst h
  have hyInt : (unpackCoord32 a).2.toInt = (unpackCoord32 b).2.toInt := congrArg Prod.snd h
  have hx : (unpackCoord32 a).1 = (unpackCoord32 b).1 := Int32.toInt_inj.mp hxInt
  have hy : (unpackCoord32 a).2 = (unpackCoord32 b).2 := Int32.toInt_inj.mp hyInt
  rw [← packCoord32_unpackCoord32 a, ← packCoord32_unpackCoord32 b, hx, hy]

theorem cellSetEquivModOffset_refl (a : List Coord) :
    cellSetEquivModOffset a a :=
  ⟨0, 0, fun (x, y) => by simp [translateGridFn]⟩

theorem cellSetEquivModOffset_of_gridEq {a b : List Coord}
    (h : ∀ c : Coord, gridOfCells a c = gridOfCells b c) :
    cellSetEquivModOffset a b :=
  ⟨0, 0, fun (x, y) => by simpa [translateGridFn] using h (x, y)⟩

-- =========================================================================
-- Gosper Glider Gun Properties
-- =========================================================================

theorem gosperGliderGunCells_length :
    gosperGliderGunCells.length = 36 := rfl

theorem gosperGliderGunCells_nonempty :
    gosperGliderGunCells ≠ [] := by
  decide

private def ltYX (a b : Coord) : Bool :=
  a.2 < b.2 || (a.2 == b.2 && a.1 < b.1)

private theorem ltYX_trans {a b c : Coord} (h1 : ltYX a b = true) (h2 : ltYX b c = true) :
    ltYX a c = true := by
  unfold ltYX at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢
  omega

private theorem ltYX_irrefl (a : Coord) : ltYX a a = false := by
  unfold ltYX
  simp

private def strictlySortedYX : List Coord → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => ltYX a b && strictlySortedYX (b :: rest)

private theorem not_mem_of_lt_sorted :
    ∀ {a : Coord} {xs : List Coord},
      strictlySortedYX (a :: xs) = true → ∀ x ∈ xs, ltYX a x = true
  | _, [], _, _, hmem => nomatch hmem
  | a, b :: rest, h, x, hmem => by
    simp only [strictlySortedYX, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hmem with rfl | htail
    · exact h.1
    · exact ltYX_trans h.1 (not_mem_of_lt_sorted h.2 x htail)

private theorem nodup_of_strictlySortedYX :
    ∀ {xs : List Coord}, strictlySortedYX xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | [_], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: b :: rest, h => by
    have hall := not_mem_of_lt_sorted h
    simp only [strictlySortedYX, Bool.and_eq_true] at h
    refine List.nodup_cons.mpr ⟨fun hmem => ?_, nodup_of_strictlySortedYX h.2⟩
    have hlt := hall a hmem
    rw [ltYX_irrefl] at hlt
    exact Bool.false_ne_true hlt

theorem gosperGliderGunCells_nodup :
    gosperGliderGunCells.Nodup :=
  nodup_of_strictlySortedYX rfl

theorem gosperGliderGunCells_boundingBox :
    boundingBoxCells gosperGliderGunCells = (0, 0, 36, 9) := by
  simp [boundingBoxCells, gosperGliderGunCells]

end ComposeLife.Algorithm.Model
