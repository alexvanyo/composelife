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

import ComposeLife.Algorithm.Model

namespace Patterns.Model

open ComposeLife.Algorithm.Model

/-!
# Pure Lean Model for `:patterns`

Models all 19 Conway's Game of Life test patterns (`OscillatorPattern`, `StillLifePattern`,
`SpaceshipPatterns`, `MethuselahPattern`, and direct `GameOfLifeTestPattern` objects),
their plaintext parser, bounding boxes, periodic state schedules, and generated `SealedEnum`
bijections.
-/

/-- Pure `IntRect` / `CellWindow` bounding box `(left, top, right, bottom)`. -/
structure CellWindowRect where
  left : Int
  top : Int
  right : Int
  bottom : Int
  deriving DecidableEq, Repr, Inhabited

/-- Bounding box of a finite cell grid as a `CellWindowRect`. -/
def boundingBoxRect (cells : List Coord) : CellWindowRect :=
  let (l, t, r, b) := boundingBoxCells cells
  { left := l, top := t, right := r, bottom := b }

/-- Union of two non-empty `CellWindowRect` bounding boxes. -/
def unionRect (a b : CellWindowRect) : CellWindowRect :=
  { left := min a.left b.left
    top := min a.top b.top
    right := max a.right b.right
    bottom := max a.bottom b.bottom }

/-- Minimal enclosing `CellWindowRect` of a list of cell states, matching `OscillatorPatternsTests`. -/
def unionBoundingBox (states : List (List Coord)) : CellWindowRect :=
  match states with
  | [] => { left := 0, top := 0, right := 0, bottom := 0 }
  | s :: rest =>
    rest.foldl (fun acc st => unionRect acc (boundingBoxRect st)) (boundingBoxRect s)

/-- Whether a byte list consists only of ASCII whitespace (`' '`, `'\t'`, `'\r'`). -/
private def isBlankBytes : List UInt8 → Bool
  | [] => true
  | b :: bs => (b == 32 || b == 9 || b == 13) && isBlankBytes bs

/-- Strip leading ASCII spaces/tabs followed by a `'|'` (124) margin prefix, matching
`String.trimMargin("|")`. -/
private def stripMarginBytes : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    if b == 32 || b == 9 then stripMarginBytes bs
    else if b == 124 then bs
    else b :: bs

/-- Split a UTF-8 byte list on `'\n'` (10). -/
private def splitNewlinesBytes (bs : List UInt8) : List (List UInt8) :=
  let rec go (rest cur : List UInt8) (acc : List (List UInt8)) : List (List UInt8) :=
    match rest with
    | [] => (cur.reverse :: acc).reverse
    | b :: tl =>
      if b == 10 then go tl [] (cur.reverse :: acc)
      else go tl (b :: cur) acc
  go bs [] []

/-- Drop leading and trailing blank lines if present (exact mirror of Kotlin `trimMargin`). -/
private def dropOuterBlankByteLines (lines : List (List UInt8)) : List (List UInt8) :=
  let lines1 := match lines with
    | l :: rest => if isBlankBytes l then rest else lines
    | [] => []
  match lines1.reverse with
  | l :: rest => if isBlankBytes l then rest.reverse else lines1
  | [] => []

/-- Parse a plaintext ASCII pattern string (with Kotlin `|` margin syntax) into live cell coordinates,
matching `String.trimMargin().toCellState()` with `PlaintextCellStateSerializer`.
Operates directly on UTF-8 bytes for fast kernel reduction. -/
def parsePlaintextCells (raw : String) : List Coord :=
  let trimmedLines := (dropOuterBlankByteLines (splitNewlinesBytes raw.toUTF8.data.toList)).map
    stripMarginBytes
  let rec parseRow (row : List UInt8) (x y : Int) (acc : List Coord) : List Coord :=
    match row with
    | [] => acc
    | b :: bs =>
      let acc' := if b == 79 then (x, y) :: acc else acc
      parseRow bs (x + 1) y acc'
  let rec parseLines (lines : List (List UInt8)) (y : Int) (acc : List Coord) : List Coord :=
    match lines with
    | [] => acc.reverse
    | line :: rest =>
      match line with
      | b :: _ =>
        if b == 33 then parseLines rest y acc
        else parseLines rest (y + 1) (parseRow line 0 y acc)
      | [] => parseLines rest (y + 1) acc
  parseLines trimmedLines 0 []

/-- Constant test generation counts matching the companion objects in `:patterns`. -/
def oscillatorTestGenerations : Nat := 50
def stillLifeTestGenerations : Nat := 50
def spaceshipTestGenerations : Nat := 100

/-- Pure specification of an `OscillatorPattern`. -/
structure OscillatorSpec where
  patternName : String
  seedCells : List Coord
  otherStates : List (List Coord)
  boundingBox : CellWindowRect
  deriving DecidableEq, Repr, Inhabited

/-- Period of an oscillator (`otherCellStates.size + 1`). -/
def OscillatorSpec.period (spec : OscillatorSpec) : Nat :=
  spec.otherStates.length + 1

/-- Ordered list of all repeating states `[seed, phase_1, ..., phase_{p-1}]`. -/
def OscillatorSpec.repeatingStates (spec : OscillatorSpec) : List (List Coord) :=
  spec.seedCells :: spec.otherStates

/-- List used in Kotlin's `OscillatorPattern` constructor: `otherCellStates + seedCellState`. -/
def OscillatorSpec.kotlinCycleStates (spec : OscillatorSpec) : List (List Coord) :=
  spec.otherStates ++ [spec.seedCells]

/-- State at 0-based index `idx` in `List(50)` (corresponding to generation `idx + 1`). -/
def OscillatorSpec.generationState (spec : OscillatorSpec) (gen : Nat) : List Coord :=
  let cycle := spec.repeatingStates
  if h : cycle.length = 0 then []
  else cycle[gen % cycle.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))

/-- State at 0-based index `idx` produced by Kotlin `OscillatorPattern`'s `List(50)` loop
(`(otherCellStates + seedCellState)[idx % period]`), representing generation `idx + 1`. -/
def OscillatorSpec.kotlinListEntry (spec : OscillatorSpec) (idx : Nat) : List Coord :=
  let cycle := spec.kotlinCycleStates
  if h : cycle.length = 0 then []
  else cycle[idx % cycle.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))

/-- Pure specification of a `StillLifePattern`. -/
structure StillLifeSpec where
  patternName : String
  seedCells : List Coord
  deriving DecidableEq, Repr, Inhabited

/-- Pure specification of a `SpaceshipPatterns` object. -/
structure SpaceshipSpec where
  patternName : String
  seedCells : List Coord
  otherStates : List (List Coord)
  offsetX : Int
  offsetY : Int
  deriving DecidableEq, Repr, Inhabited

def SpaceshipSpec.period (spec : SpaceshipSpec) : Nat :=
  spec.otherStates.length + 1

/-- Exact raw plaintext strings matching the compiled JVM bytecode constants. -/
def blinkerSeedRaw : String := "\n    |...\n    |OOO\n    |...\n    "
def blinkerOther0Raw : String := "\n        |.O.\n        |.O.\n        |.O.\n        "

def toadSeedRaw : String := "\n    |.OO.\n    |O...\n    |...O\n    |.OO.\n    "
def toadOther0Raw : String := "\n        |.O..\n        |.OO.\n        |.OO.\n        |..O.\n        "

def beaconSeedRaw : String := "\n    |OO..\n    |O...\n    |...O\n    |..OO\n    "
def beaconOther0Raw : String := "\n        |OO..\n        |OO..\n        |..OO\n        |..OO\n        "

def pulsarSeedRaw : String :=
  "\n    |...............\n    |...OOO...OOO...\n    |...............\n" ++
  "    |.O....O.O....O.\n    |.O....O.O....O.\n    |.O....O.O....O.\n" ++
  "    |...OOO...OOO...\n    |...............\n    |...OOO...OOO...\n" ++
  "    |.O....O.O....O.\n    |.O....O.O....O.\n    |.O....O.O....O.\n" ++
  "    |...............\n    |...OOO...OOO...\n    |...............\n    "

def pulsarOther0Raw : String :=
  "\n        |....O.....O....\n        |....O.....O....\n        |....OO...OO....\n" ++
  "        |...............\n        |OOO..OO.OO..OOO\n        |..O.O.O.O.O.O..\n" ++
  "        |....OO...OO....\n        |...............\n        |....OO...OO....\n" ++
  "        |..O.O.O.O.O.O..\n        |OOO..OO.OO..OOO\n        |...............\n" ++
  "        |....OO...OO....\n        |....O.....O....\n        |....O.....O....\n        "

def pulsarOther1Raw : String :=
  "\n        |...............\n        |...OO.....OO...\n        |....OO...OO....\n" ++
  "        |.O..O.O.O.O..O.\n        |.OOO.OO.OO.OOO.\n        |..O.O.O.O.O.O..\n" ++
  "        |...OOO...OOO...\n        |...............\n        |...OOO...OOO...\n" ++
  "        |..O.O.O.O.O.O..\n        |.OOO.OO.OO.OOO.\n        |.O..O.O.O.O..O.\n" ++
  "        |....OO...OO....\n        |...OO.....OO...\n        |...............\n        "

def blockSeedRaw : String := "\n    |OO\n    |OO\n    "
def tubSeedRaw : String := "\n    |.O.\n    |O.O\n    |.O.\n    "
def beeHiveSeedRaw : String := "\n    |.OO.\n    |O..O\n    |.OO.\n    "
def pondSeedRaw : String := "\n    |.OO.\n    |O..O\n    |O..O\n    |.OO.\n    "
def hatSeedRaw : String := "\n    |..O..\n    |.O.O.\n    |.O.O.\n    |OO.OO\n    "
def honeycombSeedRaw : String :=
  "\n    |..OO..\n    |.O..O.\n    |O.OO.O\n    |.O..O.\n    |..OO..\n    "

def gliderSeedRaw : String := "\n    |..O.\n    |O.O.\n    |.OO.\n    |....\n    "
def gliderOther0Raw : String :=
  "\n        |.O..\n        |..OO\n        |.OO.\n        |....\n        "
def gliderOther1Raw : String :=
  "\n        |..O..\n        |...O.\n        |.OOO.\n        |.....\n        "
def gliderOther2Raw : String :=
  "\n        |....\n        |.O.O\n        |..OO\n        |..O.\n        "

def lwssSeedRaw : String :=
  "\n    |...O..O\n    |..O....\n    |..O...O\n    |..OOOO.\n    |.......\n    "
def lwssOther0Raw : String :=
  "\n        |.......\n        |..OO...\n        |.OO.OO.\n        |..OOOO.\n        |...OO..\n        "
def lwssOther1Raw : String :=
  "\n        |.......\n        |.OOOO..\n        |.O...O.\n        |.O.....\n        |..O..O.\n        "
def lwssOther2Raw : String :=
  "\n        |..OO...\n        |.OOOO..\n        |OO.OO..\n        |.OO....\n        |.......\n        "

def singleCellSeedRaw : String := "\n    |O\n    "

def gosperGliderGunSeedRaw : String :=
  "\n    |........................O...........\n" ++
  "    |......................O.O...........\n" ++
  "    |............OO......OO............OO\n" ++
  "    |...........O...O....OO............OO\n" ++
  "    |OO........O.....O...OO..............\n" ++
  "    |OO........O...O.OO....O.O...........\n" ++
  "    |..........O.....O.......O...........\n" ++
  "    |...........O...O....................\n" ++
  "    |............OO......................\n    "

/-- Concrete `OscillatorSpec` definitions for all 4 oscillators in `:patterns`. -/
def beaconSpec : OscillatorSpec :=
  { patternName := "Beacon"
    seedCells := parsePlaintextCells beaconSeedRaw
    otherStates := [parsePlaintextCells beaconOther0Raw]
    boundingBox := { left := 0, top := 0, right := 4, bottom := 4 } }

def blinkerSpec : OscillatorSpec :=
  { patternName := "Blinker"
    seedCells := parsePlaintextCells blinkerSeedRaw
    otherStates := [parsePlaintextCells blinkerOther0Raw]
    boundingBox := { left := 0, top := 0, right := 3, bottom := 3 } }

/-- Explicit cell coordinates for Pulsar's 3 phases (proved equal to `parsePlaintextCells` of the
raw strings in `PatternsModelProofs`). -/
def pulsarSeedCells : List Coord := [
  (3, 1), (4, 1), (5, 1), (9, 1), (10, 1), (11, 1), (1, 3), (6, 3),
  (8, 3), (13, 3), (1, 4), (6, 4), (8, 4), (13, 4), (1, 5), (6, 5),
  (8, 5), (13, 5), (3, 6), (4, 6), (5, 6), (9, 6), (10, 6), (11, 6),
  (3, 8), (4, 8), (5, 8), (9, 8), (10, 8), (11, 8), (1, 9), (6, 9),
  (8, 9), (13, 9), (1, 10), (6, 10), (8, 10), (13, 10), (1, 11), (6, 11),
  (8, 11), (13, 11), (3, 13), (4, 13), (5, 13), (9, 13), (10, 13), (11, 13)
]

def pulsarOther0Cells : List Coord := [
  (4, 0), (10, 0), (4, 1), (10, 1), (4, 2), (5, 2), (9, 2), (10, 2),
  (0, 4), (1, 4), (2, 4), (5, 4), (6, 4), (8, 4), (9, 4), (12, 4),
  (13, 4), (14, 4), (2, 5), (4, 5), (6, 5), (8, 5), (10, 5), (12, 5),
  (4, 6), (5, 6), (9, 6), (10, 6), (4, 8), (5, 8), (9, 8), (10, 8),
  (2, 9), (4, 9), (6, 9), (8, 9), (10, 9), (12, 9), (0, 10), (1, 10),
  (2, 10), (5, 10), (6, 10), (8, 10), (9, 10), (12, 10), (13, 10), (14, 10),
  (4, 12), (5, 12), (9, 12), (10, 12), (4, 13), (10, 13), (4, 14), (10, 14)
]

def pulsarOther1Cells : List Coord := [
  (3, 1), (4, 1), (10, 1), (11, 1), (4, 2), (5, 2), (9, 2), (10, 2),
  (1, 3), (4, 3), (6, 3), (8, 3), (10, 3), (13, 3), (1, 4), (2, 4),
  (3, 4), (5, 4), (6, 4), (8, 4), (9, 4), (11, 4), (12, 4), (13, 4),
  (2, 5), (4, 5), (6, 5), (8, 5), (10, 5), (12, 5), (3, 6), (4, 6),
  (5, 6), (9, 6), (10, 6), (11, 6), (3, 8), (4, 8), (5, 8), (9, 8),
  (10, 8), (11, 8), (2, 9), (4, 9), (6, 9), (8, 9), (10, 9), (12, 9),
  (1, 10), (2, 10), (3, 10), (5, 10), (6, 10), (8, 10), (9, 10), (11, 10),
  (12, 10), (13, 10), (1, 11), (4, 11), (6, 11), (8, 11), (10, 11), (13, 11),
  (4, 12), (5, 12), (9, 12), (10, 12), (3, 13), (4, 13), (10, 13), (11, 13)
]

def pulsarSpec : OscillatorSpec :=
  { patternName := "Pulsar"
    seedCells := pulsarSeedCells
    otherStates := [pulsarOther0Cells, pulsarOther1Cells]
    boundingBox := { left := 0, top := 0, right := 15, bottom := 15 } }

def toadSpec : OscillatorSpec :=
  { patternName := "Toad"
    seedCells := parsePlaintextCells toadSeedRaw
    otherStates := [parsePlaintextCells toadOther0Raw]
    boundingBox := { left := 0, top := 0, right := 4, bottom := 4 } }

/-- Concrete `StillLifeSpec` definitions for all 7 still lifes in `:patterns`. -/
def emptySpec : StillLifeSpec := { patternName := "Empty", seedCells := [] }
def blockSpec : StillLifeSpec := { patternName := "Block", seedCells := parsePlaintextCells blockSeedRaw }
def tubSpec : StillLifeSpec := { patternName := "Tub", seedCells := parsePlaintextCells tubSeedRaw }
def beeHiveSpec : StillLifeSpec := { patternName := "Bee-hive", seedCells := parsePlaintextCells beeHiveSeedRaw }
def pondSpec : StillLifeSpec := { patternName := "Pond", seedCells := parsePlaintextCells pondSeedRaw }
def hatSpec : StillLifeSpec := { patternName := "Hat", seedCells := parsePlaintextCells hatSeedRaw }
def honeycombSpec : StillLifeSpec := { patternName := "Honeycomb", seedCells := parsePlaintextCells honeycombSeedRaw }

def allStillLifes : List StillLifeSpec :=
  [emptySpec, blockSpec, tubSpec, beeHiveSpec, pondSpec, hatSpec, honeycombSpec]

/-- Concrete `SpaceshipSpec` definitions for both spaceships in `:patterns`. -/
def gliderSpec : SpaceshipSpec :=
  { patternName := "Glider"
    seedCells := parsePlaintextCells gliderSeedRaw
    otherStates :=
      [ parsePlaintextCells gliderOther0Raw,
        parsePlaintextCells gliderOther1Raw,
        parsePlaintextCells gliderOther2Raw ]
    offsetX := 1
    offsetY := 1 }

def lightweightSpaceshipSpec : SpaceshipSpec :=
  { patternName := "Lightweight Spaceship"
    seedCells := parsePlaintextCells lwssSeedRaw
    otherStates :=
      [ parsePlaintextCells lwssOther0Raw,
        parsePlaintextCells lwssOther1Raw,
        parsePlaintextCells lwssOther2Raw ]
    offsetX := -2
    offsetY := 0 }

-- =========================================================================
-- SealedEnum Models
-- =========================================================================

/-- Closed-world enumeration of all 4 `OscillatorPattern` objects, in exact `OscillatorPatternEnum` order. -/
inductive OscillatorPatternId where
  | beacon
  | blinker
  | pulsar
  | toad
  deriving DecidableEq, Repr, Inhabited

def allOscillatorIds : List OscillatorPatternId :=
  [.beacon, .blinker, .pulsar, .toad]

def oscillatorSpecOf : OscillatorPatternId → OscillatorSpec
  | .beacon => beaconSpec
  | .blinker => blinkerSpec
  | .pulsar => pulsarSpec
  | .toad => toadSpec

def allOscillators : List OscillatorSpec :=
  allOscillatorIds.map oscillatorSpecOf

def OscillatorPatternId.ordinal : OscillatorPatternId → Nat
  | .beacon => 0
  | .blinker => 1
  | .pulsar => 2
  | .toad => 3

def OscillatorPatternId.sealedName : OscillatorPatternId → String
  | .beacon => "BeaconPattern"
  | .blinker => "BlinkerPattern"
  | .pulsar => "PulsarPattern"
  | .toad => "ToadPattern"

def OscillatorPatternId.fromName? : String → Option OscillatorPatternId
  | "BeaconPattern" => some .beacon
  | "BlinkerPattern" => some .blinker
  | "PulsarPattern" => some .pulsar
  | "ToadPattern" => some .toad
  | _ => none

/-- Closed-world enumeration of all 3 `MethuselahPattern` objects, in exact `MethuselahPatternEnum` order. -/
inductive MethuselahPatternId where
  | blom
  | pattern52448M
  | rPentomino
  deriving DecidableEq, Repr, Inhabited

def allMethuselahIds : List MethuselahPatternId :=
  [.blom, .pattern52448M, .rPentomino]

def MethuselahPatternId.ordinal : MethuselahPatternId → Nat
  | .blom => 0
  | .pattern52448M => 1
  | .rPentomino => 2

def MethuselahPatternId.sealedName : MethuselahPatternId → String
  | .blom => "BlomPattern"
  | .pattern52448M => "Pattern52448M"
  | .rPentomino => "RPentominoPattern"

def MethuselahPatternId.lifespan : MethuselahPatternId → Nat
  | .blom => 23314
  | .pattern52448M => 52448
  | .rPentomino => 1103

def MethuselahPatternId.fromName? : String → Option MethuselahPatternId
  | "BlomPattern" => some .blom
  | "Pattern52448M" => some .pattern52448M
  | "RPentominoPattern" => some .rPentomino
  | _ => none

/-- Closed-world enumeration of all 19 `GameOfLifeTestPattern` objects,
in exact `GameOfLifeTestPatternEnum` order. -/
inductive GameOfLifeTestPatternId where
  | gosperGliderGun
  | blom
  | pattern52448M
  | rPentomino
  | beacon
  | blinker
  | pulsar
  | toad
  | singleCell
  | sixLongLine
  | glider
  | lightweightSpaceship
  | beeHive
  | block
  | empty
  | hat
  | honeycomb
  | pond
  | tub
  deriving DecidableEq, Repr, Inhabited

def allGameOfLifeTestPatternIds : List GameOfLifeTestPatternId :=
  [ .gosperGliderGun, .blom, .pattern52448M, .rPentomino,
    .beacon, .blinker, .pulsar, .toad,
    .singleCell, .sixLongLine,
    .glider, .lightweightSpaceship,
    .beeHive, .block, .empty, .hat, .honeycomb, .pond, .tub ]

def GameOfLifeTestPatternId.ordinal : GameOfLifeTestPatternId → Nat
  | .gosperGliderGun => 0
  | .blom => 1
  | .pattern52448M => 2
  | .rPentomino => 3
  | .beacon => 4
  | .blinker => 5
  | .pulsar => 6
  | .toad => 7
  | .singleCell => 8
  | .sixLongLine => 9
  | .glider => 10
  | .lightweightSpaceship => 11
  | .beeHive => 12
  | .block => 13
  | .empty => 14
  | .hat => 15
  | .honeycomb => 16
  | .pond => 17
  | .tub => 18

def GameOfLifeTestPatternId.sealedName : GameOfLifeTestPatternId → String
  | .gosperGliderGun => "GosperGliderGunPattern"
  | .blom => "BlomPattern"
  | .pattern52448M => "Pattern52448M"
  | .rPentomino => "RPentominoPattern"
  | .beacon => "BeaconPattern"
  | .blinker => "BlinkerPattern"
  | .pulsar => "PulsarPattern"
  | .toad => "ToadPattern"
  | .singleCell => "SingleCellPattern"
  | .sixLongLine => "SixLongLinePattern"
  | .glider => "GliderPattern"
  | .lightweightSpaceship => "LightweightSpaceshipPattern"
  | .beeHive => "BeeHivePattern"
  | .block => "BlockPattern"
  | .empty => "EmptyPattern"
  | .hat => "HatPattern"
  | .honeycomb => "HoneycombPattern"
  | .pond => "PondPattern"
  | .tub => "TubPattern"

def GameOfLifeTestPatternId.patternName : GameOfLifeTestPatternId → String
  | .gosperGliderGun => "Gosper glider gun"
  | .blom => "Blom"
  | .pattern52448M => "52448M"
  | .rPentomino => "R-pentomino"
  | .beacon => "Beacon"
  | .blinker => "Blinker"
  | .pulsar => "Pulsar"
  | .toad => "Toad"
  | .singleCell => "Single cell"
  | .sixLongLine => "Six long line"
  | .glider => "Glider"
  | .lightweightSpaceship => "Lightweight Spaceship"
  | .beeHive => "Bee-hive"
  | .block => "Block"
  | .empty => "Empty"
  | .hat => "Hat"
  | .honeycomb => "Honeycomb"
  | .pond => "Pond"
  | .tub => "Tub"

def GameOfLifeTestPatternId.fromName? : String → Option GameOfLifeTestPatternId
  | "GosperGliderGunPattern" => some .gosperGliderGun
  | "BlomPattern" => some .blom
  | "Pattern52448M" => some .pattern52448M
  | "RPentominoPattern" => some .rPentomino
  | "BeaconPattern" => some .beacon
  | "BlinkerPattern" => some .blinker
  | "PulsarPattern" => some .pulsar
  | "ToadPattern" => some .toad
  | "SingleCellPattern" => some .singleCell
  | "SixLongLinePattern" => some .sixLongLine
  | "GliderPattern" => some .glider
  | "LightweightSpaceshipPattern" => some .lightweightSpaceship
  | "BeeHivePattern" => some .beeHive
  | "BlockPattern" => some .block
  | "EmptyPattern" => some .empty
  | "HatPattern" => some .hat
  | "HoneycombPattern" => some .honeycomb
  | "PondPattern" => some .pond
  | "TubPattern" => some .tub
  | _ => none

end Patterns.Model
