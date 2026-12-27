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
import ComposeLife.Algorithm.Model
import models.PatternsModel

namespace Patterns.JvmVerification

export Jvm (JvmInstr setLocal)

open ComposeLife.Algorithm.Model
open Patterns.Model

/-- Domain representation of a `com.alexvanyo.composelife.model.CellState` value on the JVM stack/heap.
Plaintext patterns are parsed directly into exact `List Coord` live cells; large RLE strings
(such as 52448M / Blom 20KB snapshots) preserve their exact RLE string; `offsetBy` preserves the
packed 64-bit `IntOffset` translation without forcing opaque `Float32` reduction in the kernel. -/
inductive CellStateRepr where
  | cells (cs : List Coord)
  | rle (raw : String)
  | shifted (base : CellStateRepr) (packedOffset : UInt64)
  deriving Repr, Inhabited

/-- Scale a packed 64-bit Compose `IntOffset` by a `Float32` scalar factor
(`IntOffset.times-Bjo55l4(JF)J`), matching `IntOffset((x * f).roundToInt(), (y * f).roundToInt())`. -/
def scaleIntOffset (packed : UInt64) (factor : Float32) : UInt64 :=
  let (x, y) := unpackCoord32 packed
  let k := (Jvm.float32ToI32 factor).toInt32
  packCoord32 (x * k) (y * k)

/-- Domain-specific JVM extension values for `:patterns`. -/
inductive PatternsExt where
  | cellState (repr : CellStateRepr)
  | rleSerializer
  | lazyThreadSafetyMode (name : String)
  | lazyValuesLambda (cls : String)
  | lazyDelegate (mode : String) (cls : String)
  | enumEntries (arrAddr : Nat)
  | kClass (cls : String)
  | immList (id : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state for `:patterns`: `IntOffset.times` float scaling plus an O(1)-cons
immutable list store for `CollectionsKt.plus` temporary lists. -/
structure PatternsHeap where
  scaleOffset : UInt64 → Float32 → UInt64 := scaleIntOffset
  nextImmListId : Nat := 0
  immLists : List (Nat × Array (Jvm.JvmVal PatternsExt)) := []
  deriving Inhabited

abbrev PatternsVal := Jvm.JvmVal PatternsExt
abbrev PatternsState := Jvm.JvmState PatternsExt PatternsHeap

-- =========================================================================
-- Class Name Constants
-- =========================================================================

def clsGameOfLifeTestPattern : String := "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern"
def clsGameOfLifeTestPatternCompanion : String :=
  "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern$Companion"
def clsGameOfLifeTestPatternEnum : String :=
  "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum"
def clsGameOfLifeTestPatternSealedEnum : String :=
  "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum"
def clsGameOfLifeTestPatternWhenMappings : String :=
  "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum$WhenMappings"

def clsOscillatorPattern : String := "com/alexvanyo/composelife/patterns/OscillatorPattern"
def clsOscillatorPatternCompanion : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPattern$Companion"
def clsOscillatorPatternEnum : String := "com/alexvanyo/composelife/patterns/OscillatorPatternEnum"
def clsOscillatorPatternSealedEnum : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum"
def clsOscillatorPatternWhenMappings : String :=
  "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum$WhenMappings"

def clsStillLifePattern : String := "com/alexvanyo/composelife/patterns/StillLifePattern"
def clsStillLifePatternCompanion : String :=
  "com/alexvanyo/composelife/patterns/StillLifePattern$Companion"

def clsSpaceshipPatterns : String := "com/alexvanyo/composelife/patterns/SpaceshipPatterns"
def clsSpaceshipPatternsCompanion : String :=
  "com/alexvanyo/composelife/patterns/SpaceshipPatterns$Companion"

def clsMethuselahPattern : String := "com/alexvanyo/composelife/patterns/MethuselahPattern"
def clsMethuselahPatternCompanion : String :=
  "com/alexvanyo/composelife/patterns/MethuselahPattern$Companion"
def clsMethuselahPatternEnum : String := "com/alexvanyo/composelife/patterns/MethuselahPatternEnum"
def clsMethuselahPatternSealedEnum : String :=
  "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum"
def clsMethuselahPatternWhenMappings : String :=
  "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum$WhenMappings"

def clsBeaconPattern : String := "com/alexvanyo/composelife/patterns/BeaconPattern"
def clsBeeHivePattern : String := "com/alexvanyo/composelife/patterns/BeeHivePattern"
def clsBlinkerPattern : String := "com/alexvanyo/composelife/patterns/BlinkerPattern"
def clsBlockPattern : String := "com/alexvanyo/composelife/patterns/BlockPattern"
def clsBlomPattern : String := "com/alexvanyo/composelife/patterns/BlomPattern"
def clsEmptyPattern : String := "com/alexvanyo/composelife/patterns/EmptyPattern"
def clsGliderPattern : String := "com/alexvanyo/composelife/patterns/GliderPattern"
def clsGosperGliderGunPattern : String := "com/alexvanyo/composelife/patterns/GosperGliderGunPattern"
def clsHatPattern : String := "com/alexvanyo/composelife/patterns/HatPattern"
def clsHoneycombPattern : String := "com/alexvanyo/composelife/patterns/HoneycombPattern"
def clsLightweightSpaceshipPattern : String :=
  "com/alexvanyo/composelife/patterns/LightweightSpaceshipPattern"
def clsPattern52448M : String := "com/alexvanyo/composelife/patterns/Pattern52448M"
def clsPondPattern : String := "com/alexvanyo/composelife/patterns/PondPattern"
def clsPulsarPattern : String := "com/alexvanyo/composelife/patterns/PulsarPattern"
def clsRPentominoPattern : String := "com/alexvanyo/composelife/patterns/RPentominoPattern"
def clsSingleCellPattern : String := "com/alexvanyo/composelife/patterns/SingleCellPattern"
def clsSixLongLinePattern : String := "com/alexvanyo/composelife/patterns/SixLongLinePattern"
def clsToadPattern : String := "com/alexvanyo/composelife/patterns/ToadPattern"
def clsTubPattern : String := "com/alexvanyo/composelife/patterns/TubPattern"

def clsIntRect : String := "androidx/compose/ui/unit/IntRect"

def initPatternsJvmState (slots : List (Nat × PatternsVal))
    (hp : PatternsHeap := {}) (jh : Jvm.JvmHeap PatternsExt := {}) : PatternsState :=
  Jvm.initJvmState slots (.i32 0) hp jh

-- =========================================================================
-- Sealed Hierarchy, Subtyping, InstanceOf, CheckCast & Equality
-- =========================================================================

def isOscillatorSubclass (cls : String) : Bool :=
  cls == clsBeaconPattern || cls == clsBlinkerPattern ||
  cls == clsPulsarPattern || cls == clsToadPattern

def isStillLifeSubclass (cls : String) : Bool :=
  cls == clsBeeHivePattern || cls == clsBlockPattern || cls == clsEmptyPattern ||
  cls == clsHatPattern || cls == clsHoneycombPattern || cls == clsPondPattern ||
  cls == clsTubPattern

def isSpaceshipSubclass (cls : String) : Bool :=
  cls == clsGliderPattern || cls == clsLightweightSpaceshipPattern

def isMethuselahSubclass (cls : String) : Bool :=
  cls == clsBlomPattern || cls == clsPattern52448M || cls == clsRPentominoPattern

def isDirectTestPatternSubclass (cls : String) : Bool :=
  cls == clsGosperGliderGunPattern || cls == clsSingleCellPattern || cls == clsSixLongLinePattern

def isGameOfLifeTestPatternSubclass (cls : String) : Bool :=
  cls == clsGameOfLifeTestPattern ||
  cls == clsOscillatorPattern || isOscillatorSubclass cls ||
  cls == clsStillLifePattern || isStillLifeSubclass cls ||
  cls == clsSpaceshipPatterns || isSpaceshipSubclass cls ||
  cls == clsMethuselahPattern || isMethuselahSubclass cls ||
  isDirectTestPatternSubclass cls

def patternsIsSubtypeOf (subCls supCls : String) : Bool :=
  if subCls == supCls then true
  else if supCls == clsGameOfLifeTestPattern then isGameOfLifeTestPatternSubclass subCls
  else if supCls == clsOscillatorPattern then isOscillatorSubclass subCls
  else if supCls == clsStillLifePattern then isStillLifeSubclass subCls
  else if supCls == clsSpaceshipPatterns then isSpaceshipSubclass subCls
  else if supCls == clsMethuselahPattern then isMethuselahSubclass subCls
  else
    match subCls, supCls with
    | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum", "java/lang/Enum"
    | "com/alexvanyo/composelife/patterns/MethuselahPatternEnum", "java/lang/Enum"
    | "com/alexvanyo/composelife/patterns/OscillatorPatternEnum", "java/lang/Enum"
    | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum",
        "com/livefront/sealedenum/SealedEnum"
    | "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum",
        "com/livefront/sealedenum/SealedEnum"
    | "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum",
        "com/livefront/sealedenum/SealedEnum"
    | "java/util/ArrayList", "java/util/List"
    | "java/util/ArrayList", "java/util/Collection"
    | "java/util/ArrayList", "java/lang/Iterable"
    | "java/util/List", "java/util/Collection"
    | "java/util/List", "java/lang/Iterable"
    | "java/util/Set", "java/util/Collection"
    | "java/util/Set", "java/lang/Iterable"
    | "java/util/LinkedHashMap", "java/util/Map"
    | "java/lang/IllegalArgumentException", "java/lang/RuntimeException"
    | "java/lang/IllegalArgumentException", "java/lang/Exception"
    | "java/lang/IllegalArgumentException", "java/lang/Throwable"
    | "java/util/NoSuchElementException", "java/lang/RuntimeException"
    | "java/util/NoSuchElementException", "java/lang/Exception"
    | "java/util/NoSuchElementException", "java/lang/Throwable"
    | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
    | "kotlin/KotlinNothingValueException", "java/lang/Exception"
    | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def patternsCheckInstanceOf (cls : String) (v : PatternsVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/model/CellState", .cellState _ => true
    | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer", .rleSerializer => true
    | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", .rleSerializer => true
    | "kotlin/LazyThreadSafetyMode", .lazyThreadSafetyMode _ => true
    | "kotlin/jvm/functions/Function0", .lazyValuesLambda _ => true
    | "kotlin/Lazy", .lazyDelegate _ _ => true
    | "kotlin/enums/EnumEntries", .enumEntries _ => true
    | "kotlin/reflect/KClass", .kClass _ => true
    | "java/util/List", .immList _ => true
    | "java/util/Collection", .immList _ => true
    | "java/lang/Iterable", .immList _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def patternsCheckCast (cls : String) (v : PatternsVal) : Option PatternsVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/model/CellState", .cellState _ => some (.ext ext)
    | "com/alexvanyo/composelife/model/FixedFormatCellStateSerializer", .rleSerializer =>
      some (.ext ext)
    | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", .rleSerializer =>
      some (.ext ext)
    | "kotlin/LazyThreadSafetyMode", .lazyThreadSafetyMode _ => some (.ext ext)
    | "kotlin/jvm/functions/Function0", .lazyValuesLambda _ => some (.ext ext)
    | "kotlin/Lazy", .lazyDelegate _ _ => some (.ext ext)
    | "kotlin/enums/EnumEntries", .enumEntries _ => some (.ext ext)
    | "kotlin/reflect/KClass", .kClass _ => some (.ext ext)
    | "java/util/List", .immList _ => some (.ext ext)
    | "java/util/Collection", .immList _ => some (.ext ext)
    | "java/lang/Iterable", .immList _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Fast reference equality for `PatternsExt` sentinels (avoids large `DecidableEq` blowup). -/
def beqRefPatternsExt : PatternsExt → PatternsExt → Option Bool
  | .rleSerializer, .rleSerializer => some true
  | .lazyThreadSafetyMode a, .lazyThreadSafetyMode b => some (a == b)
  | .kClass a, .kClass b => some (a == b)
  | _, _ => none

-- =========================================================================
-- Heap Helpers for Lists, Maps, IntOffset Scaling, and SealedEnums
-- =========================================================================

/-- Extract the underlying element array of a `java/util/List` or `java/util/ArrayList` reference. -/
def getListElems? (jh : Jvm.JvmHeap PatternsExt) (v : PatternsVal) : Option (Array PatternsVal) :=
  match v with
  | .heapRef addr => Jvm.extractListArray? jh addr
  | _ => none

/-- Extract the underlying element array of a heap list or O(1)-cons immutable list in `PatternsHeap`. -/
def getAnyListElems? (jh : Jvm.JvmHeap PatternsExt) (hp : PatternsHeap) (v : PatternsVal) :
    Option (Array PatternsVal) :=
  match v with
  | .heapRef addr => Jvm.extractListArray? jh addr
  | .ext (.immList id) => (hp.immLists.find? (fun p => p.1 == id)).map Prod.snd
  | _ => none

/-- Allocate an immutable list in `PatternsHeap` in O(1) without growing `JvmHeap.objects`. -/
def allocImmList (hp : PatternsHeap) (elems : Array PatternsVal) : Nat × PatternsHeap :=
  let id := hp.nextImmListId
  (id, { hp with nextImmListId := id + 1, immLists := (id, elems) :: hp.immLists })

/-- Allocate a `java/util/List` backed by an `.objArray` in `JvmHeap`. -/
def allocList (jh : Jvm.JvmHeap PatternsExt) (elems : Array PatternsVal) :
    Nat × Jvm.JvmHeap PatternsExt :=
  let (arrAddr, h1) := jh.allocFast (.objArray "java/lang/Object" elems)
  h1.allocFast (.instance "java/util/List" [("arr", .heapRef arrAddr)])

/-- Allocate a `java/util/Map$Entry` instance in `JvmHeap`. -/
def allocMapEntry (jh : Jvm.JvmHeap PatternsExt) (k v : PatternsVal) :
    Nat × Jvm.JvmHeap PatternsExt :=
  jh.allocFast (.instance "java/util/Map$Entry" [("key", k), ("value", v)])

/-- Allocate a `java/util/LinkedHashMap` from key-value pairs in `JvmHeap`. -/
def allocLinkedHashMap (jh : Jvm.JvmHeap PatternsExt) (kvs : List (PatternsVal × PatternsVal)) :
    Nat × Jvm.JvmHeap PatternsExt :=
  let rec buildEntries (h : Jvm.JvmHeap PatternsExt) (rem : List (PatternsVal × PatternsVal))
      (acc : List PatternsVal) : List PatternsVal × Jvm.JvmHeap PatternsExt :=
    match rem with
    | [] => (acc.reverse, h)
    | (k, v) :: rest =>
      let (ea, h1) := allocMapEntry h k v
      buildEntries h1 rest (.heapRef ea :: acc)
  let (entryRefs, h1) := buildEntries jh kvs []
  let (arrAddr, h2) := h1.allocFast (.objArray "java/util/Map$Entry" entryRefs.toArray)
  h2.allocFast (.instance "java/util/LinkedHashMap" [("arr", .heapRef arrAddr)])

/-- Extract the `arr` `objArray` reference from a `java/util/LinkedHashMap`. -/
def getMapArrAddr? (jh : Jvm.JvmHeap PatternsExt) (mapVal : PatternsVal) : Option Nat :=
  match jh.readField? mapVal "arr" with
  | some (.heapRef arrAddr) => some arrAddr
  | _ => none

/-- Compute the maximum signed 32-bit integer key across a `LinkedHashMap`'s entries
(matching `cellStates.maxOf { it.key }` in `GameOfLifeTestPattern.<init>`). -/
def maxMapIntKey? (jh : Jvm.JvmHeap PatternsExt) (mapVal : PatternsVal) : Option UInt32 :=
  match getMapArrAddr? jh mapVal with
  | none => none
  | some arrAddr =>
    match jh.get? arrAddr with
    | some (.objArray _ entries) =>
      let rec go (es : List PatternsVal) (cur : Option UInt32) : Option UInt32 :=
        match es with
        | [] => cur
        | e :: rest =>
          match jh.readField? e "key" with
          | some (.boxedInt k) =>
            let cur' := match cur with
              | none => some k
              | some m => some (if m.toBitVec.slt k.toBitVec then k else m)
            go rest cur'
          | _ => none
      go entries.toList none
    | _ => none

/-- Initialize a `GameOfLifeTestPattern` instance from `(name, seed, mapVal)` in `JvmHeap`. -/
def initTestPatternFromMap? (jh : Jvm.JvmHeap PatternsExt) (addr : Nat)
    (name seed mapVal : PatternsVal) : Option (Jvm.JvmHeap PatternsExt) :=
  match maxMapIntKey? jh mapVal with
  | none => none
  | some maxKey =>
    let h1 := jh.writeField addr "patternName" name
    let h2 := h1.writeField addr "seedCellState" seed
    let h3 := h2.writeField addr "cellStates" mapVal
    let h4 := h3.writeField addr "maxGenerationCellState" (.i32 maxKey)
    some h4

/-- Initialize a `GameOfLifeTestPattern` instance from `(name, seed, listVal)` in `JvmHeap`,
building the 1-indexed `LinkedHashMap` `1 ↦ list[0], ..., n ↦ list[n-1]`. -/
def initTestPatternFromList? (jh : Jvm.JvmHeap PatternsExt) (addr : Nat)
    (name seed listVal : PatternsVal) (hp : PatternsHeap := {}) :
    Option (Jvm.JvmHeap PatternsExt) :=
  match getAnyListElems? jh hp listVal with
  | none => none
  | some elems =>
    let kvs := (elems.toList.zipIdx 1).map fun (v, idx) => (.boxedInt idx.toUInt32, v)
    let (mapAddr, h1) := allocLinkedHashMap jh kvs
    initTestPatternFromMap? h1 addr name seed (.heapRef mapAddr)

/-- Build the 50-element periodic list of `OscillatorPattern` states
(`List(50) { (otherCellStates + seedCellState)[it % (otherCellStates.size + 1)] }`). -/
def buildOscillatorCellStates (seed : PatternsVal) (others : Array PatternsVal) :
    Array PatternsVal :=
  let cycle := others.push seed
  let n := cycle.size
  Array.ofFn (n := oscillatorTestGenerations) fun i =>
    if h : i.val % n < cycle.size then cycle[i.val % n] else seed

/-- Build the 50-element replicated list of `StillLifePattern` states (`List(50) { cellState }`). -/
def buildStillLifeCellStates (cellState : PatternsVal) : Array PatternsVal :=
  Array.replicate stillLifeTestGenerations cellState

/-- Build the 100-element shifted list of `SpaceshipPatterns` states. -/
def buildSpaceshipCellStates (scaleFn : UInt64 → Float32 → UInt64)
    (seed : PatternsVal) (others : Array PatternsVal) (offset : UInt64) :
    Array PatternsVal :=
  let cycle := others.push seed
  let n := cycle.size
  Array.ofFn (n := spaceshipTestGenerations) fun i =>
    let base := if h : i.val % n < cycle.size then cycle[i.val % n] else seed
    let q : UInt32 := ((i.val + 1) / n).toUInt32
    let scaled := scaleFn offset (Jvm.i32ToFloat32 q)
    match base with
    | .ext (.cellState cs) => .ext (.cellState (.shifted cs scaled))
    | other => other

/-- Ordered class names of sealed objects for each generated `*SealedEnum`. -/
def sealedEnumMemberClasses (sealedCls : String) : Option (List String) :=
  match sealedCls with
  | "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum" =>
    some [clsBeaconPattern, clsBlinkerPattern, clsPulsarPattern, clsToadPattern]
  | "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum" =>
    some [clsBlomPattern, clsPattern52448M, clsRPentominoPattern]
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum" =>
    some [ clsGosperGliderGunPattern, clsBlomPattern, clsPattern52448M, clsRPentominoPattern,
           clsBeaconPattern, clsBlinkerPattern, clsPulsarPattern, clsToadPattern,
           clsSingleCellPattern, clsSixLongLinePattern,
           clsGliderPattern, clsLightweightSpaceshipPattern,
           clsBeeHivePattern, clsBlockPattern, clsEmptyPattern, clsHatPattern,
           clsHoneycombPattern, clsPondPattern, clsTubPattern ]
  | _ => none

/-- Exact `ordinalOf` for any sealed object class within a `*SealedEnum`. -/
def sealedEnumOrdinalOfClass? (sealedCls objCls : String) : Option Nat :=
  match sealedEnumMemberClasses sealedCls with
  | none => none
  | some members => members.findIdx? (· == objCls)

/-- Fast direct lookup of simple class name for the 19 concrete pattern classes (avoids kernel
`String.splitOn` overhead). -/
def patternSimpleName? : String → Option String
  | "com/alexvanyo/composelife/patterns/GosperGliderGunPattern" => some "GosperGliderGunPattern"
  | "com/alexvanyo/composelife/patterns/BlomPattern" => some "BlomPattern"
  | "com/alexvanyo/composelife/patterns/Pattern52448M" => some "Pattern52448M"
  | "com/alexvanyo/composelife/patterns/RPentominoPattern" => some "RPentominoPattern"
  | "com/alexvanyo/composelife/patterns/BeaconPattern" => some "BeaconPattern"
  | "com/alexvanyo/composelife/patterns/BlinkerPattern" => some "BlinkerPattern"
  | "com/alexvanyo/composelife/patterns/PulsarPattern" => some "PulsarPattern"
  | "com/alexvanyo/composelife/patterns/ToadPattern" => some "ToadPattern"
  | "com/alexvanyo/composelife/patterns/SingleCellPattern" => some "SingleCellPattern"
  | "com/alexvanyo/composelife/patterns/SixLongLinePattern" => some "SixLongLinePattern"
  | "com/alexvanyo/composelife/patterns/GliderPattern" => some "GliderPattern"
  | "com/alexvanyo/composelife/patterns/LightweightSpaceshipPattern" =>
    some "LightweightSpaceshipPattern"
  | "com/alexvanyo/composelife/patterns/BeeHivePattern" => some "BeeHivePattern"
  | "com/alexvanyo/composelife/patterns/BlockPattern" => some "BlockPattern"
  | "com/alexvanyo/composelife/patterns/EmptyPattern" => some "EmptyPattern"
  | "com/alexvanyo/composelife/patterns/HatPattern" => some "HatPattern"
  | "com/alexvanyo/composelife/patterns/HoneycombPattern" => some "HoneycombPattern"
  | "com/alexvanyo/composelife/patterns/PondPattern" => some "PondPattern"
  | "com/alexvanyo/composelife/patterns/TubPattern" => some "TubPattern"
  | _ => none

/-- Exact `nameOf` for any sealed object class within a `*SealedEnum`. -/
def sealedEnumNameOfClass? (sealedCls objCls : String) : Option String :=
  match sealedEnumOrdinalOfClass? sealedCls objCls with
  | none => none
  | some _ => patternSimpleName? objCls

/-- Exact enum class corresponding to a `*SealedEnum`. -/
def sealedEnumTargetEnumClass? (sealedCls : String) : Option String :=
  match sealedCls with
  | "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum" =>
    some clsOscillatorPatternEnum
  | "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum" =>
    some clsMethuselahPatternEnum
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum" =>
    some clsGameOfLifeTestPatternEnum
  | _ => none

/-- Exact class name of a heap-allocated pattern instance. -/
def getInstanceClass? (jh : Jvm.JvmHeap PatternsExt) (v : PatternsVal) : Option String :=
  match v with
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) => some cls
    | _ => none
  | _ => none

/-- Resolve all static `INSTANCE` values for a `*SealedEnum`'s `values` list. -/
def resolveSealedEnumValuesList? (jh : Jvm.JvmHeap PatternsExt) (sealedCls : String) :
    Option (Nat × Jvm.JvmHeap PatternsExt) :=
  match sealedEnumMemberClasses sealedCls with
  | none => none
  | some members =>
    let vals? := members.mapM fun mCls => jh.getStatic? mCls "INSTANCE"
    match vals? with
    | some vals => some (allocList jh vals.toArray)
    | none => none

/-- Exact enum constant names for each `*Enum` class in declaration order. -/
def enumConstantNames? (enumCls : String) : Option (List String) :=
  match enumCls with
  | "com/alexvanyo/composelife/patterns/OscillatorPatternEnum" =>
    some ["BeaconPattern", "BlinkerPattern", "PulsarPattern", "ToadPattern"]
  | "com/alexvanyo/composelife/patterns/MethuselahPatternEnum" =>
    some ["BlomPattern", "Pattern52448M", "RPentominoPattern"]
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum" =>
    some [ "GosperGliderGunPattern", "BlomPattern", "Pattern52448M", "RPentominoPattern",
           "BeaconPattern", "BlinkerPattern", "PulsarPattern", "ToadPattern",
           "SingleCellPattern", "SixLongLinePattern",
           "GliderPattern", "LightweightSpaceshipPattern",
           "BeeHivePattern", "BlockPattern", "EmptyPattern", "HatPattern",
           "HoneycombPattern", "PondPattern", "TubPattern" ]
  | _ => none

/-- Build a fresh `.objArray` containing all enum constants of `enumCls` from static fields. -/
def resolveEnumValuesArray? (jh : Jvm.JvmHeap PatternsExt) (enumCls : String) :
    Option (Nat × Jvm.JvmHeap PatternsExt) :=
  match enumConstantNames? enumCls with
  | none => none
  | some names =>
    match names.mapM fun nm => jh.getStatic? enumCls nm with
    | some vals => some (jh.allocFast (.objArray enumCls vals.toArray))
    | none => none

/-- Initialize a concrete `OscillatorPattern` object directly (used by `*_clinit_prog` when
`<clinit>` invokes `<init>()V`). -/
def initOscillatorObj? (jh : Jvm.JvmHeap PatternsExt) (addr : Nat) (spec : OscillatorSpec) :
    Option (Jvm.JvmHeap PatternsExt) :=
  let seedVal : PatternsVal := .ext (.cellState (.cells spec.seedCells))
  let otherArr : Array PatternsVal :=
    (spec.otherStates.map fun s => Jvm.JvmVal.ext (.cellState (.cells s))).toArray
  let (otherListAddr, h1) := allocList jh otherArr
  let (bbAddr, h2) := h1.allocFast (.instance clsIntRect
    [ ("left", .i32 spec.boundingBox.left.toInt32.toUInt32),
      ("top", .i32 spec.boundingBox.top.toInt32.toUInt32),
      ("right", .i32 spec.boundingBox.right.toInt32.toUInt32),
      ("bottom", .i32 spec.boundingBox.bottom.toInt32.toUInt32) ])
  let genArr := buildOscillatorCellStates seedVal otherArr
  let (genListAddr, h3) := allocList h2 genArr
  match initTestPatternFromList? h3 addr (.str spec.patternName) seedVal (.heapRef genListAddr) with
  | none => none
  | some h4 =>
    let h5 := h4.writeField addr "otherCellStates" (.heapRef otherListAddr)
    let h6 := h5.writeField addr "boundingBox" (.heapRef bbAddr)
    let h7 := h6.writeField addr "period" (.i32 spec.period.toUInt32)
    some h7

/-- Initialize a concrete `StillLifePattern` object directly (used by `*_clinit_prog`). -/
def initStillLifeObj? (jh : Jvm.JvmHeap PatternsExt) (addr : Nat) (spec : StillLifeSpec) :
    Option (Jvm.JvmHeap PatternsExt) :=
  let seedVal : PatternsVal := .ext (.cellState (.cells spec.seedCells))
  let (genListAddr, h1) := allocList jh (buildStillLifeCellStates seedVal)
  initTestPatternFromList? h1 addr (.str spec.patternName) seedVal (.heapRef genListAddr)

/-- Initialize a concrete `SpaceshipPatterns` object directly (used by `*_clinit_prog`). -/
def initSpaceshipObj? (scaleFn : UInt64 → Float32 → UInt64)
    (jh : Jvm.JvmHeap PatternsExt) (addr : Nat) (spec : SpaceshipSpec) :
    Option (Jvm.JvmHeap PatternsExt) :=
  let seedVal : PatternsVal := .ext (.cellState (.cells spec.seedCells))
  let otherArr : Array PatternsVal :=
    (spec.otherStates.map fun s => Jvm.JvmVal.ext (.cellState (.cells s))).toArray
  let packedOff := packCoord32 spec.offsetX.toInt32 spec.offsetY.toInt32
  let (genListAddr, h1) :=
    allocList jh (buildSpaceshipCellStates scaleFn seedVal otherArr packedOff)
  initTestPatternFromList? h1 addr (.str spec.patternName) seedVal (.heapRef genListAddr)

/-- Initialize a concrete `MethuselahPattern` object directly (used by `*_clinit_prog`). -/
def initMethuselahObj? (jh : Jvm.JvmHeap PatternsExt) (addr : Nat)
    (name : String) (seed : PatternsVal) (checkpoints : List (UInt32 × PatternsVal))
    (lifespan : UInt32) : Option (Jvm.JvmHeap PatternsExt) :=
  let kvs := checkpoints.map fun (k, v) => (.boxedInt k, v)
  let (mapAddr, h1) := allocLinkedHashMap jh kvs
  match initTestPatternFromMap? h1 addr (.str name) seed (.heapRef mapAddr) with
  | none => none
  | some h2 => some (h2.writeField addr "lifespan" (.i32 lifespan))

-- =========================================================================
-- 2-Level Hook Dispatchers (invokespecial / invokestatic / invokevirtual / invokeinterface)
-- =========================================================================

/-- Helper to handle `invokespecial` on any `*SealedEnum` parent `SealedEnum.compare`. -/
private def stepSealedEnumCompare (st : PatternsState) (aVal bVal recvVal : PatternsVal)
    (rest : List PatternsVal) : Sum (Option PatternsState) (Option PatternsVal) :=
  match getInstanceClass? st.jvmHeap recvVal, getInstanceClass? st.jvmHeap aVal,
      getInstanceClass? st.jvmHeap bVal with
  | some sealedCls, some aCls, some bCls =>
    match sealedEnumOrdinalOfClass? sealedCls aCls, sealedEnumOrdinalOfClass? sealedCls bCls with
    | some oa, some ob =>
      let diff : UInt32 := oa.toUInt32 - ob.toUInt32
      .inl (some { st with pc := st.pc + 1, stack := .i32 diff :: rest })
    | _, _ => .inr none
  | _, _, _ => .inr none

/-- 2-level `invokespecial` dispatcher for `:patterns`. -/
def patternsStepInvokeSpecial (st : PatternsState) (cls method desc : String) :
    Sum (Option PatternsState) (Option PatternsVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/Enum" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;I)V", .i32 ord :: .str name :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) =>
        let h1 := st.jvmHeap.writeField addr "name" (.str name)
        let h2 := h1.writeField addr "ordinal" (.i32 ord)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalArgumentException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalArgumentException" _) =>
        let h' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/util/NoSuchElementException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/NoSuchElementException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/KotlinNothingValueException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/KotlinNothingValueException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntRect" =>
    match method, desc, st.stack with
    | "<init>", "(IIII)V",
        .i32 b :: .i32 r :: .i32 t :: .i32 l :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/compose/ui/unit/IntRect" _) =>
        let h1 := st.jvmHeap.writeField addr "left" (.i32 l)
        let h2 := h1.writeField addr "top" (.i32 t)
        let h3 := h2.writeField addr "right" (.i32 r)
        let h4 := h3.writeField addr "bottom" (.i32 b)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h4 })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/util/ArrayList" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", .i32 cap :: .heapRef addr :: rest =>
      if cap.toBitVec.slt 0#32 then .inr none
      else match st.jvmHeap.get? addr with
        | some (.instance "java/util/ArrayList" _) =>
          let (arrAddr, h1) := st.jvmHeap.allocFast (.objArray "java/lang/Object" #[])
          let h2 := h1.writeField addr "arr" (.heapRef arrAddr)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | _ => .inr none
    | _, _, _ => .inr none
  | "java/util/LinkedHashMap" =>
    match method, desc, st.stack with
    | "<init>", "(I)V", .i32 cap :: .heapRef addr :: rest =>
      if cap.toBitVec.slt 0#32 then .inr none
      else match st.jvmHeap.get? addr with
        | some (.instance "java/util/LinkedHashMap" _) =>
          let (arrAddr, h1) := st.jvmHeap.allocFast (.objArray "java/util/Map$Entry" #[])
          let h2 := h1.writeField addr "arr" (.heapRef arrAddr)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | _ => .inr none
    | _, _, _ => .inr none
  | "com/livefront/sealedenum/SealedEnum" =>
    match method, desc, st.stack with
    | "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I", bVal :: aVal :: recvVal :: rest =>
      stepSealedEnumCompare st aVal bVal recvVal rest
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/Map;)V",
        mapVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match initTestPatternFromMap? st.jvmHeap addr nameVal seedVal mapVal with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>",
        "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/Map;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: mapVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match initTestPatternFromMap? st.jvmHeap addr nameVal seedVal mapVal with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>", "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/List;)V",
        listVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match initTestPatternFromList? st.jvmHeap addr nameVal seedVal listVal st.heap with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "<init>",
        "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/List;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: listVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match initTestPatternFromList? st.jvmHeap addr nameVal seedVal listVal st.heap with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/OscillatorPattern" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/List;Landroidx/compose/ui/unit/IntRect;)V",
        bbVal :: othersVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match getListElems? st.jvmHeap othersVal with
      | some others =>
        let (genListAddr, h1) := allocList st.jvmHeap (buildOscillatorCellStates seedVal others)
        match initTestPatternFromList? h1 addr nameVal seedVal (.heapRef genListAddr) with
        | some h2 =>
          let h3 := h2.writeField addr "otherCellStates" othersVal
          let h4 := h3.writeField addr "boundingBox" bbVal
          let h5 := h4.writeField addr "period" (.i32 (others.size + 1).toUInt32)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h5 })
        | none => .inr none
      | none => .inr none
    | "<init>",
        "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/List;Landroidx/compose/ui/unit/IntRect;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: bbVal :: othersVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match getListElems? st.jvmHeap othersVal with
      | some others =>
        let (genListAddr, h1) := allocList st.jvmHeap (buildOscillatorCellStates seedVal others)
        match initTestPatternFromList? h1 addr nameVal seedVal (.heapRef genListAddr) with
        | some h2 =>
          let h3 := h2.writeField addr "otherCellStates" othersVal
          let h4 := h3.writeField addr "boundingBox" bbVal
          let h5 := h4.writeField addr "period" (.i32 (others.size + 1).toUInt32)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h5 })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/StillLifePattern" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;)V",
        seedVal :: nameVal :: .heapRef addr :: rest =>
      let (genListAddr, h1) := allocList st.jvmHeap (buildStillLifeCellStates seedVal)
      match initTestPatternFromList? h1 addr nameVal seedVal (.heapRef genListAddr) with
      | some h2 => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | none => .inr none
    | "<init>",
        "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: seedVal :: nameVal :: .heapRef addr :: rest =>
      let (genListAddr, h1) := allocList st.jvmHeap (buildStillLifeCellStates seedVal)
      match initTestPatternFromList? h1 addr nameVal seedVal (.heapRef genListAddr) with
      | some h2 => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/SpaceshipPatterns" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/List;J)V",
        .i64 off :: othersVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match getListElems? st.jvmHeap othersVal with
      | some others =>
        let (genListAddr, h1) :=
          allocList st.jvmHeap (buildSpaceshipCellStates st.heap.scaleOffset seedVal others off)
        match initTestPatternFromList? h1 addr nameVal seedVal (.heapRef genListAddr) with
        | some h2 => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | none => .inr none
      | none => .inr none
    | "<init>",
        "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/List;JLkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: .i64 off :: othersVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match getListElems? st.jvmHeap othersVal with
      | some others =>
        let (genListAddr, h1) :=
          allocList st.jvmHeap (buildSpaceshipCellStates st.heap.scaleOffset seedVal others off)
        match initTestPatternFromList? h1 addr nameVal seedVal (.heapRef genListAddr) with
        | some h2 => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | none => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/MethuselahPattern" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/Map;I)V",
        .i32 life :: mapVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match initTestPatternFromMap? st.jvmHeap addr nameVal seedVal mapVal with
      | some h1 =>
        let h2 := h1.writeField addr "lifespan" (.i32 life)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | none => .inr none
    | "<init>",
        "(Ljava/lang/String;Lcom/alexvanyo/composelife/model/CellState;Ljava/util/Map;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: .i32 life :: mapVal :: seedVal :: nameVal :: .heapRef addr :: rest =>
      match initTestPatternFromMap? st.jvmHeap addr nameVal seedVal mapVal with
      | some h1 =>
        let h2 := h1.writeField addr "lifespan" (.i32 life)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/OscillatorPattern$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/StillLifePattern$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/SpaceshipPatterns$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/MethuselahPattern$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;I)V", .i32 ord :: .str name :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "name" (.str name)
      let h2 := h1.writeField addr "ordinal" (.i32 ord)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/MethuselahPatternEnum" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;I)V", .i32 ord :: .str name :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "name" (.str name)
      let h2 := h1.writeField addr "ordinal" (.i32 ord)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/OscillatorPatternEnum" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;I)V", .i32 ord :: .str name :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "name" (.str name)
      let h2 := h1.writeField addr "ordinal" (.i32 ord)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/BeaconPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initOscillatorObj? st.jvmHeap addr beaconSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/BlinkerPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initOscillatorObj? st.jvmHeap addr blinkerSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/PulsarPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initOscillatorObj? st.jvmHeap addr pulsarSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/ToadPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initOscillatorObj? st.jvmHeap addr toadSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/EmptyPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initStillLifeObj? st.jvmHeap addr emptySpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/BlockPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initStillLifeObj? st.jvmHeap addr blockSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/TubPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initStillLifeObj? st.jvmHeap addr tubSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/BeeHivePattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initStillLifeObj? st.jvmHeap addr beeHiveSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/PondPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initStillLifeObj? st.jvmHeap addr pondSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/HatPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initStillLifeObj? st.jvmHeap addr hatSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/HoneycombPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initStillLifeObj? st.jvmHeap addr honeycombSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GliderPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initSpaceshipObj? st.heap.scaleOffset st.jvmHeap addr gliderSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/LightweightSpaceshipPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initSpaceshipObj? st.heap.scaleOffset st.jvmHeap addr lightweightSpaceshipSpec with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/BlomPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initMethuselahObj? st.jvmHeap addr "Blom" (.ext (.cellState (.rle "Blom")))
          [(23314, .ext (.cellState (.rle "Blom:23314")))] 23314 with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/Pattern52448M" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initMethuselahObj? st.jvmHeap addr "52448M" (.ext (.cellState (.rle "52448M")))
          [(52448, .ext (.cellState (.rle "52448M:52448")))] 52448 with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/RPentominoPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match initMethuselahObj? st.jvmHeap addr "R-pentomino"
          (.ext (.cellState (.rle "R-pentomino")))
          [ (123, .ext (.cellState (.rle "R-pentomino:123"))),
            (265, .ext (.cellState (.rle "R-pentomino:265"))),
            (1103, .ext (.cellState (.rle "R-pentomino:1103"))) ] 1103 with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/SingleCellPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      let seedVal : PatternsVal := .ext (.cellState (.cells (parsePlaintextCells singleCellSeedRaw)))
      let (genListAddr, h1) :=
        allocList st.jvmHeap (Array.replicate 50 (.ext (.cellState (.cells []))))
      match initTestPatternFromList? h1 addr (.str "Single cell") seedVal (.heapRef genListAddr) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/SixLongLinePattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      let seedVal : PatternsVal := .ext (.cellState (.cells []))
      let (genListAddr, h1) :=
        allocList st.jvmHeap (Array.replicate 61 (.ext (.cellState (.cells []))))
      match initTestPatternFromList? h1 addr (.str "Six long line") seedVal (.heapRef genListAddr) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GosperGliderGunPattern" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      let seedVal : PatternsVal := .ext (.cellState (.cells gosperGliderGunCells))
      let (genListAddr, h1) := allocList st.jvmHeap
        #[.ext (.cellState (.rle "Gosper:1")), .ext (.cellState (.rle "Gosper:2"))]
      match initTestPatternFromList? h1 addr (.str "Gosper glider gun") seedVal (.heapRef genListAddr) with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:patterns`. -/
def patternsStepInvokeStatic (st : PatternsState) (cls method desc : String) :
    Sum (Option PatternsState) (Option PatternsVal) :=
  match cls with
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _name :: v :: rest =>
      if v.isNull then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlin/ranges/RangesKt" =>
    match method, desc, st.stack with
    | "coerceAtLeast", "(II)I", .i32 minVal :: .i32 val :: rest =>
      let res := if val.toBitVec.slt minVal.toBitVec then minVal else val
      .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
    | _, _, _ => .inr none
  | "kotlin/TuplesKt" =>
    match method, desc, st.stack with
    | "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;", b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | _, _, _ => .inr none
  | "java/lang/Integer" =>
    match method, desc, st.stack with
    | "valueOf", "(I)Ljava/lang/Integer;", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
    | _, _, _ => .inr none
  | "java/lang/Enum" =>
    match method, desc, st.stack with
    | "valueOf", "(Ljava/lang/Class;Ljava/lang/String;)Ljava/lang/Enum;",
        .str name :: .classRef enumCls :: rest =>
      match st.jvmHeap.getStatic? enumCls name with
      | some enumVal => .inl (some { st with pc := st.pc + 1, stack := enumVal :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlin/enums/EnumEntriesKt" =>
    match method, desc, st.stack with
    | "enumEntries", "([Ljava/lang/Enum;)Lkotlin/enums/EnumEntries;", .heapRef arrAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.enumEntries arrAddr) :: rest })
    | _, _, _ => .inr none
  | "kotlin/LazyKt" =>
    match method, desc, st.stack with
    | "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.lazyValuesLambda targetCls) :: .ext (.lazyThreadSafetyMode mode) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.lazyDelegate mode targetCls) :: rest })
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Reflection" =>
    match method, desc, st.stack with
    | "getOrCreateKotlinClass", "(Ljava/lang/Class;)Lkotlin/reflect/KClass;",
        .classRef targetCls :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass targetCls) :: rest })
    | _, _, _ => .inr none
  | "kotlin/collections/MapsKt" =>
    match method, desc, st.stack with
    | "mapCapacity", "(I)I", .i32 expectedSize :: rest =>
      let cap : UInt32 :=
        if expectedSize.toBitVec.slt 0#32 then expectedSize
        else if expectedSize.toBitVec.slt 3#32 then expectedSize + 1
        else expectedSize + expectedSize / 3 + 1
      .inl (some { st with pc := st.pc + 1, stack := .i32 cap :: rest })
    | "mapOf", "(Lkotlin/Pair;)Ljava/util/Map;", .pair k v :: rest =>
      let (mapAddr, h') := allocLinkedHashMap st.jvmHeap [(k, v)]
      .inl (some { st with pc := st.pc + 1, stack := .heapRef mapAddr :: rest, jvmHeap := h' })
    | "mapOf", "([Lkotlin/Pair;)Ljava/util/Map;", .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.objArray _ elems) =>
        match elems.toList.mapM (fun e => match e with | .pair k v => some (k, v) | _ => none) with
        | some kvs =>
          let (mapAddr, h') := allocLinkedHashMap st.jvmHeap kvs
          .inl (some { st with pc := st.pc + 1, stack := .heapRef mapAddr :: rest, jvmHeap := h' })
        | none => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/collections/CollectionsKt" =>
    match method, desc, st.stack with
    | "listOf", "(Ljava/lang/Object;)Ljava/util/List;", elem :: rest =>
      let (listAddr, h') := allocList st.jvmHeap #[elem]
      .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
    | "plus", "(Ljava/util/Collection;Ljava/lang/Object;)Ljava/util/List;",
        elem :: colVal :: rest =>
      match getAnyListElems? st.jvmHeap st.heap colVal with
      | some elems =>
        let (lid, hp') := allocImmList st.heap (elems.push elem)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.immList lid) :: rest, heap := hp' })
      | none => .inr none
    | "plus", "(Ljava/util/Collection;Ljava/lang/Iterable;)Ljava/util/List;",
        otherVal :: colVal :: rest =>
      match getAnyListElems? st.jvmHeap st.heap colVal,
            getAnyListElems? st.jvmHeap st.heap otherVal with
      | some e1, some e2 =>
        let (lid, hp') := allocImmList st.heap (e1 ++ e2)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.immList lid) :: rest, heap := hp' })
      | _, _ => .inr none
    | "withIndex", "(Ljava/lang/Iterable;)Ljava/lang/Iterable;", colVal :: rest =>
      match getListElems? st.jvmHeap colVal with
      | some elems =>
        let rec buildIndexed (h : Jvm.JvmHeap PatternsExt) (rem : List (PatternsVal × Nat))
            (acc : List PatternsVal) : List PatternsVal × Jvm.JvmHeap PatternsExt :=
          match rem with
          | [] => (acc.reverse, h)
          | (el, idx) :: tl =>
            let (ia, h1) := h.allocFast (.instance "kotlin/collections/IndexedValue"
              [("index", .i32 idx.toUInt32), ("value", el)])
            buildIndexed h1 tl (.heapRef ia :: acc)
        let (idxRefs, h1) := buildIndexed st.jvmHeap (elems.toList.zipIdx 0) []
        let (listAddr, h2) := allocList h1 idxRefs.toArray
        .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h2 })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellStateKt" =>
    match method, desc, st.stack with
    | "emptyCellState", "()Lcom/alexvanyo/composelife/model/CellState;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState (.cells [])) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellStateSerializationKt" =>
    match method, desc, st.stack with
    | "toCellState-aW-9-wM$default",
        "(Ljava/lang/String;JLcom/alexvanyo/composelife/model/FixedFormatCellStateSerializer;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/CellState;",
        _marker :: _mask :: _throwOnWarn :: serializer :: .i64 _off :: .str raw :: rest =>
      let repr : CellStateRepr :=
        match serializer with
        | .ext .rleSerializer => .rle raw
        | _ => .cells (parsePlaintextCells raw)
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState repr) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellWindow" =>
    match method, desc, st.stack with
    | "constructor-impl", "(Landroidx/compose/ui/unit/IntRect;)Landroidx/compose/ui/unit/IntRect;",
        rectVal :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rectVal :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 packed :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
    | "times-Bjo55l4", "(JF)J", .f32 factor :: .i64 packed :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .i64 (st.heap.scaleOffset packed factor) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum;", rest
    | "values", "()[Lcom/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum;", rest =>
      match resolveEnumValuesArray? st.jvmHeap clsGameOfLifeTestPatternEnum with
      | some (arrAddr, h') =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/MethuselahPatternEnum" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/patterns/MethuselahPatternEnum;", rest
    | "values", "()[Lcom/alexvanyo/composelife/patterns/MethuselahPatternEnum;", rest =>
      match resolveEnumValuesArray? st.jvmHeap clsMethuselahPatternEnum with
      | some (arrAddr, h') =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/OscillatorPatternEnum" =>
    match method, desc, st.stack with
    | "$values", "()[Lcom/alexvanyo/composelife/patterns/OscillatorPatternEnum;", rest
    | "values", "()[Lcom/alexvanyo/composelife/patterns/OscillatorPatternEnum;", rest =>
      match resolveEnumValuesArray? st.jvmHeap clsOscillatorPatternEnum with
      | some (arrAddr, h') =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef arrAddr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/OscillatorPattern_SealedEnumKt" =>
    match method, desc, st.stack with
    | "getValues", "(Lcom/alexvanyo/composelife/patterns/OscillatorPattern$Companion;)Ljava/util/List;",
        comp :: rest =>
      if comp.isNull then .inr none
      else match resolveSealedEnumValuesList? st.jvmHeap clsOscillatorPatternSealedEnum with
        | some (listAddr, h') =>
          .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
        | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Shared `invokevirtual` dispatch for the three generated `*SealedEnum` singletons (used by
bridge methods `*_1_prog` and `*_SealedEnumKt` wrappers). -/
private def stepSealedEnumVirtual (st : PatternsState) (sealedCls method : String)
    (stk : List PatternsVal) : Sum (Option PatternsState) (Option PatternsVal) :=
  match method, stk with
  | "getValues", _recv :: rest =>
    match resolveSealedEnumValuesList? st.jvmHeap sealedCls with
    | some (listAddr, h') =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
    | none => .inr none
  | "ordinalOf", objVal :: _recv :: rest =>
    match getInstanceClass? st.jvmHeap objVal with
    | some objCls =>
      match sealedEnumOrdinalOfClass? sealedCls objCls with
      | some ord => .inl (some { st with pc := st.pc + 1, stack := .i32 ord.toUInt32 :: rest })
      | none => .inr none
    | none => .inr none
  | "nameOf", objVal :: _recv :: rest =>
    match getInstanceClass? st.jvmHeap objVal with
    | some objCls =>
      match sealedEnumNameOfClass? sealedCls objCls with
      | some nm => .inl (some { st with pc := st.pc + 1, stack := .str nm :: rest })
      | none => .inr none
    | none => .inr none
  | "valueOf", .str nm :: _recv :: rest =>
    let fullCls := "com/alexvanyo/composelife/patterns/" ++ nm
    match sealedEnumOrdinalOfClass? sealedCls fullCls, st.jvmHeap.getStatic? fullCls "INSTANCE" with
    | some _, some instVal =>
      .inl (some { st with pc := st.pc + 1, stack := instVal :: rest })
    | _, _ => .inr none
  | "sealedObjectToEnum", objVal :: _recv :: rest =>
    match getInstanceClass? st.jvmHeap objVal, sealedEnumTargetEnumClass? sealedCls with
    | some objCls, some enumCls =>
      match sealedEnumNameOfClass? sealedCls objCls with
      | some nm =>
        match st.jvmHeap.getStatic? enumCls nm with
        | some ev => .inl (some { st with pc := st.pc + 1, stack := ev :: rest })
        | none => .inr none
      | none => .inr none
    | _, _ => .inr none
  | "enumToSealedObject", enumVal :: _recv :: rest =>
    match st.jvmHeap.readField? enumVal "name" with
    | some (.str nm) =>
      let fullCls := "com/alexvanyo/composelife/patterns/" ++ nm
      match sealedEnumOrdinalOfClass? sealedCls fullCls, st.jvmHeap.getStatic? fullCls "INSTANCE" with
      | some _, some instVal =>
        .inl (some { st with pc := st.pc + 1, stack := instVal :: rest })
      | _, _ => .inr none
    | _ => .inr none
  | "compare", bVal :: aVal :: recvVal :: rest =>
    stepSealedEnumCompare st aVal bVal recvVal rest
  | _, _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:patterns`. -/
def patternsStepInvokeVirtual (st : PatternsState) (cls method desc : String) :
    Sum (Option PatternsState) (Option PatternsVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "clone", "()Ljava/lang/Object;", .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.objArray elemCls elems) =>
        let (newAddr, h') := st.jvmHeap.allocFast (.objArray elemCls elems)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/Number" =>
    match method, desc, st.stack with
    | "intValue", "()I", .boxedInt v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _, _ => .inr none
  | "java/util/ArrayList" =>
    match method, desc, st.stack with
    | "add", "(Ljava/lang/Object;)Z", elem :: .heapRef listAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef listAddr) "arr" with
      | some (.heapRef arrAddr) =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray arrCls elems) =>
          let h' := st.jvmHeap.setFast arrAddr (.objArray arrCls (elems.push elem))
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/Pair" =>
    match method, desc, st.stack with
    | "getFirst", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "getSecond", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | _, _, _ => .inr none
  | "kotlin/collections/IndexedValue" =>
    match method, desc, st.stack with
    | "getIndex", "()I", v :: rest =>
      match st.jvmHeap.readField? v "index" with
      | some (.i32 idx) => .inl (some { st with pc := st.pc + 1, stack := .i32 idx :: rest })
      | _ => .inr none
    | "getValue", "()Ljava/lang/Object;", v :: rest =>
      match st.jvmHeap.readField? v "value" with
      | some val => .inl (some { st with pc := st.pc + 1, stack := val :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellState" =>
    match method, desc, st.stack with
    | "offsetBy--gyyYBs", "(J)Lcom/alexvanyo/composelife/model/CellState;",
        .i64 off :: .ext (.cellState cs) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.cellState (.shifted cs off)) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternEnum" =>
    match method, desc, st.stack with
    | "ordinal", "()I", enumVal :: rest =>
      match st.jvmHeap.readField? enumVal "ordinal" with
      | some (.i32 ord) => .inl (some { st with pc := st.pc + 1, stack := .i32 ord :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/MethuselahPatternEnum" =>
    match method, desc, st.stack with
    | "ordinal", "()I", enumVal :: rest =>
      match st.jvmHeap.readField? enumVal "ordinal" with
      | some (.i32 ord) => .inl (some { st with pc := st.pc + 1, stack := .i32 ord :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/OscillatorPatternEnum" =>
    match method, desc, st.stack with
    | "ordinal", "()I", enumVal :: rest =>
      match st.jvmHeap.readField? enumVal "ordinal" with
      | some (.i32 ord) => .inl (some { st with pc := st.pc + 1, stack := .i32 ord :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum" =>
    stepSealedEnumVirtual st clsGameOfLifeTestPatternSealedEnum method st.stack
  | "com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum" =>
    stepSealedEnumVirtual st clsMethuselahPatternSealedEnum method st.stack
  | "com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum" =>
    stepSealedEnumVirtual st clsOscillatorPatternSealedEnum method st.stack
  | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:patterns`. -/
def patternsStepInvokeInterface (st : PatternsState) (cls method desc : String) :
    Sum (Option PatternsState) (Option PatternsVal) :=
  match cls with
  | "java/util/List" =>
    match method, desc, st.stack with
    | "size", "()I", listVal :: rest =>
      match getAnyListElems? st.jvmHeap st.heap listVal with
      | some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 elems.size.toUInt32 :: rest })
      | none => .inr none
    | "get", "(I)Ljava/lang/Object;", .i32 idx :: listVal :: rest =>
      if idx.toBitVec.slt 0#32 then .inr none
      else match getAnyListElems? st.jvmHeap st.heap listVal with
        | some elems =>
          if h : idx.toNat < elems.size then
            .inl (some { st with pc := st.pc + 1, stack := elems[idx.toNat] :: rest })
          else .inr none
        | none => .inr none
    | _, _, _ => .inr none
  | "java/util/Map" =>
    match method, desc, st.stack with
    | "entrySet", "()Ljava/util/Set;", mapVal :: rest =>
      match getMapArrAddr? st.jvmHeap mapVal with
      | some arrAddr =>
        let (setAddr, h') := st.jvmHeap.allocFast (.instance "java/util/Set" [("arr", .heapRef arrAddr)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest, jvmHeap := h' })
      | none => .inr none
    | "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        v :: k :: mapVal :: rest =>
      match getMapArrAddr? st.jvmHeap mapVal with
      | some arrAddr =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray elemCls entries) =>
          let (ea, h1) := allocMapEntry st.jvmHeap k v
          let h2 := h1.setFast arrAddr (.objArray elemCls (entries.push (.heapRef ea)))
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest, jvmHeap := h2 })
        | _ => .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | "java/util/Map$Entry" =>
    match method, desc, st.stack with
    | "getKey", "()Ljava/lang/Object;", entryVal :: rest =>
      match st.jvmHeap.readField? entryVal "key" with
      | some k => .inl (some { st with pc := st.pc + 1, stack := k :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlin/Lazy" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .ext (.lazyDelegate _ sealedCls) :: rest =>
      match resolveSealedEnumValuesList? st.jvmHeap sealedCls with
      | some (listAddr, h') =>
        .inl (some { st with pc := st.pc + 1, stack := .heapRef listAddr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:patterns`. -/
def patternsBaseHooks : Jvm.JvmHooks PatternsExt PatternsHeap where
  isSubtypeOf := patternsIsSubtypeOf
  checkInstanceOf := patternsCheckInstanceOf
  checkCast := patternsCheckCast
  beqRefExt := beqRefPatternsExt
  resolveStatic st cls field _desc :=
    match st.jvmHeap.getStatic? cls field with
    | some v => some v
    | none =>
      match cls, field with
      | "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer", "INSTANCE" =>
        some (.ext .rleSerializer)
      | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
        some (.ext (.lazyThreadSafetyMode "PUBLICATION"))
      | "com/alexvanyo/composelife/patterns/GameOfLifeTestPattern", "$stable" =>
        some (.i32 8)
      | _, _ => none
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := patternsStepInvokeSpecial
  stepInvokeStatic := patternsStepInvokeStatic
  stepInvokeInterface := patternsStepInvokeInterface
  stepInvokeVirtual := patternsStepInvokeVirtual
  stepInvokeDynamic st bsm name _desc :=
    match bsm with
    | "LambdaMetafactory" =>
      let targetCls? : Option String :=
        if name == "REF_invokeStatic com/alexvanyo/composelife/patterns/GameOfLifeTestPatternSealedEnum.values_delegate$lambda$0:()Ljava/util/List;" then
          some clsGameOfLifeTestPatternSealedEnum
        else if name == "REF_invokeStatic com/alexvanyo/composelife/patterns/MethuselahPatternSealedEnum.values_delegate$lambda$0:()Ljava/util/List;" then
          some clsMethuselahPatternSealedEnum
        else if name == "REF_invokeStatic com/alexvanyo/composelife/patterns/OscillatorPatternSealedEnum.values_delegate$lambda$0:()Ljava/util/List;" then
          some clsOscillatorPatternSealedEnum
        else none
      match targetCls? with
      | some targetCls =>
        Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.lazyValuesLambda targetCls))
      | none => .inr none
    | _ => .inr none

end Patterns.JvmVerification
