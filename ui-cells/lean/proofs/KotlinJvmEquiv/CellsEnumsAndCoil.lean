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

namespace UiCells.KotlinJvmVerification
open UiCells.JvmVerification
open UiCells.KotlinJvmBytecode

set_option maxRecDepth 2000

/-- Local extension values for `CellsCoilModel`, `CellsKeyer`, `DrawState`, and `NonInteractableCellsImplementationType`. -/
inductive CoilEnumExt where
  | cellState (id : Nat)
  | density (id : Nat)
  | layoutDir (id : Nat)
  | intRect (id : Nat)
  | shape (id : Nat)
  | coilOpts (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Parametric oracle heap for `CellsCoilModel` / `CellsKeyer`. -/
structure CoilEnumHeap where
  cellStateHash : Nat → UInt32 := fun id => UInt32.ofNat id
  densityHash : Nat → UInt32 := fun id => UInt32.ofNat id
  layoutDirHash : Nat → UInt32 := fun id => UInt32.ofNat id
  colorHash : UInt64 → UInt32 := fun c => (c ^^^ (c >>> 32)).toUInt32
  cellWindowHash : Nat → UInt32 := fun id => UInt32.ofNat id
  floatHash : Float32 → UInt32 := fun f => if f.isNaN then 0x7fc00000 else f.toBits
  floatCmp : Float32 → Float32 → UInt32 := fun a b =>
    if a.isNaN then (if b.isNaN then 0 else 1)
    else if b.isNaN then 0xffffffff
    else if a.toBits == b.toBits then 0
    else if a.toBits == 0x80000000 && b.toBits == 0x00000000 then 0xffffffff
    else if a.toBits == 0x00000000 && b.toBits == 0x80000000 then 1
    else if a < b then 0xffffffff else 1
  shapeHash : Nat → UInt32 := fun id => UInt32.ofNat id
  colorToStr : UInt64 → String := fun c => "Color(" ++ toString c ++ ")"
  cellWindowToStr : Nat → String := fun id => "CellWindow(" ++ toString id ++ ")"
  fmtExt : CoilEnumExt → String := fun
    | .cellState id => "CellState#" ++ toString id
    | .density id => "Density#" ++ toString id
    | .layoutDir id => "LayoutDir#" ++ toString id
    | .intRect id => "IntRect#" ++ toString id
    | .shape id => "Shape#" ++ toString id
    | .coilOpts id => "Options#" ++ toString id
  fmtFloat : Float32 → String := fun f => "Float#" ++ toString f.toBits
  cacheKeyOf : Nat → String := fun addr => "key#" ++ toString addr

abbrev CeVal := Jvm.JvmVal CoilEnumExt
abbrev CeState := Jvm.JvmState CoilEnumExt CoilEnumHeap

def initCeState (slots : List (Nat × CeVal))
    (hp : CoilEnumHeap := {}) (jh : Jvm.JvmHeap CoilEnumExt := {}) : CeState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def clsCellsCoilModel : String := "com/alexvanyo/composelife/ui/cells/CellsCoilModel"
def clsCellsKeyer : String := "com/alexvanyo/composelife/ui/cells/CellsKeyer"
def clsCellsKeyerFactory : String := "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory"
def clsCellsKeyerFactoryComp : String := "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory$Companion"

structure CoilModelSpec where
  cellState : Nat
  density : Nat
  layoutDir : Nat
  aliveColor : UInt64
  deadColor : UInt64
  cellWindow : Nat
  scaledCellPixelSize : Float32
  shape : Nat
  deriving DecidableEq

def coilModelFields (m : CoilModelSpec) : List (String × CeVal) :=
  [("cellState", .ext (.cellState m.cellState)),
   ("density", .ext (.density m.density)),
   ("layoutDirection", .ext (.layoutDir m.layoutDir)),
   ("aliveColor", .i64 m.aliveColor),
   ("deadColor", .i64 m.deadColor),
   ("cellWindow", .ext (.intRect m.cellWindow)),
   ("scaledCellPixelSize", .f32 m.scaledCellPixelSize),
   ("shape", .ext (.shape m.shape))]

def coilModelHash (hp : CoilEnumHeap) (m : CoilModelSpec) : UInt32 :=
  let h0 := hp.cellStateHash m.cellState
  let h1 := h0 * 31 + hp.densityHash m.density
  let h2 := h1 * 31 + hp.layoutDirHash m.layoutDir
  let h3 := h2 * 31 + hp.colorHash m.aliveColor
  let h4 := h3 * 31 + hp.colorHash m.deadColor
  let h5 := h4 * 31 + hp.cellWindowHash m.cellWindow
  let h6 := h5 * 31 + hp.floatHash m.scaledCellPixelSize
  h6 * 31 + hp.shapeHash m.shape

def coilModelToStr (hp : CoilEnumHeap) (m : CoilModelSpec) : String :=
  "CellsCoilModel(cellState=" ++ hp.fmtExt (.cellState m.cellState) ++
  ", density=" ++ hp.fmtExt (.density m.density) ++
  ", layoutDirection=" ++ hp.fmtExt (.layoutDir m.layoutDir) ++
  ", aliveColor=" ++ hp.colorToStr m.aliveColor ++
  ", deadColor=" ++ hp.colorToStr m.deadColor ++
  ", cellWindow=" ++ hp.cellWindowToStr m.cellWindow ++
  ", scaledCellPixelSize=" ++ hp.fmtFloat m.scaledCellPixelSize ++
  ", shape=" ++ hp.fmtExt (.shape m.shape) ++ ")"

private def ceBeqRefExt : CoilEnumExt → CoilEnumExt → Option Bool
  | .layoutDir a, .layoutDir b => some (a == b)
  | _, _ => none

private def ceBeqExt : CoilEnumExt → CoilEnumExt → Bool
  | .cellState a, .cellState b => a == b
  | .density a, .density b => a == b
  | .layoutDir a, .layoutDir b => a == b
  | .intRect a, .intRect b => a == b
  | .shape a, .shape b => a == b
  | .coilOpts a, .coilOpts b => a == b
  | _, _ => false

private def ceFormatConcat (_jh : Jvm.JvmHeap CoilEnumExt) (hp : CoilEnumHeap) : CeVal → Option String
  | .ext e => some (hp.fmtExt e)
  | .f32 f => some (hp.fmtFloat f)
  | _ => none

private def ceStepInvokeSpecial (st : CeState) (cls method desc : String) :
    Sum (Option CeState) (Option CeVal) :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "<init>",
      "(Lcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;)V",
      sh :: .f32 sz :: cw :: .i64 dc :: .i64 ac :: ld :: d :: cs :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/cells/CellsCoilModel" _) =>
      let flds : List (String × CeVal) :=
        [("cellState", cs), ("density", d), ("layoutDirection", ld),
         ("aliveColor", .i64 ac), ("deadColor", .i64 dc),
         ("cellWindow", cw), ("scaledCellPixelSize", .f32 sz), ("shape", sh)]
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance clsCellsCoilModel flds)
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "<init>",
      "(Lcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
      .null :: sh :: .f32 sz :: cw :: .i64 dc :: .i64 ac :: ld :: d :: cs :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/ui/cells/CellsCoilModel" _) =>
      let flds : List (String × CeVal) :=
        [("cellState", cs), ("density", d), ("layoutDirection", ld),
         ("aliveColor", .i64 ac), ("deadColor", .i64 dc),
         ("cellWindow", cw), ("scaledCellPixelSize", .f32 sz), ("shape", sh)]
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance clsCellsCoilModel flds)
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory$Companion", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/DrawState$Alive", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/DrawState$Dead", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/DrawState$PendingAlive", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/DrawState$PendingDead", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Canvas", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Coil", "<init>", "()V", .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$SKSL", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", .null :: .heapRef addr :: rest
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory$Companion", "<init>",
      "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", .null :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if objCls == cls then .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

private def ceStepInvokeStatic (st : CeState) (cls method desc : String) :
    Sum (Option CeState) (Option CeVal) :=
  match cls, method, desc, st.stack with
  | "androidx/compose/ui/graphics/Color", "toString-impl", "(J)Ljava/lang/String;", .i64 c :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.colorToStr c) :: rest })
  | "androidx/compose/ui/graphics/Color", "hashCode-impl", "(J)I", .i64 c :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.colorHash c) :: rest })
  | "androidx/compose/ui/graphics/Color", "equals-impl0", "(JJ)Z", .i64 b :: .i64 a :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
  | "com/alexvanyo/composelife/model/CellWindow", "toString-impl",
      "(Landroidx/compose/ui/unit/IntRect;)Ljava/lang/String;", .ext (.intRect cw) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.cellWindowToStr cw) :: rest })
  | "com/alexvanyo/composelife/model/CellWindow", "hashCode-impl",
      "(Landroidx/compose/ui/unit/IntRect;)I", .ext (.intRect cw) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellWindowHash cw) :: rest })
  | "com/alexvanyo/composelife/model/CellWindow", "equals-impl0",
      "(Landroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/unit/IntRect;)Z",
      .ext (.intRect b) :: .ext (.intRect a) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
  | "java/lang/Float", "hashCode", "(F)I", .f32 f :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.floatHash f) :: rest })
  | "java/lang/Float", "compare", "(FF)I", .f32 b :: .f32 a :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.floatCmp a b) :: rest })
  | "com/alexvanyo/composelife/ui/cells/CoilNonInteractableCellsKt", "cacheKey",
      "(Lcom/alexvanyo/composelife/ui/cells/CellsCoilModel;)Ljava/lang/String;", .heapRef addr :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.cacheKeyOf addr) :: rest })
  | _, _, _, _ => .inr none

private def ceStepInvokeVirtual (st : CeState) (cls method desc : String) :
    Sum (Option CeState) (Option CeVal) :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/model/CellState", "hashCode", "()I", .ext (.cellState cs) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.cellStateHash cs) :: rest })
  | "androidx/compose/ui/unit/LayoutDirection", "hashCode", "()I", .ext (.layoutDir ld) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.layoutDirHash ld) :: rest })
  | "java/lang/Object", "hashCode", "()I", .ext (.density d) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.densityHash d) :: rest })
  | "java/lang/Object", "hashCode", "()I", .ext (.shape sh) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.shapeHash sh) :: rest })
  | "com/alexvanyo/composelife/ui/cells/CellsCoilModel", "copy-3H_UFVI",
      "(Lcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;JJLandroidx/compose/ui/unit/IntRect;FLcom/alexvanyo/composelife/preferences/CurrentShape;)Lcom/alexvanyo/composelife/ui/cells/CellsCoilModel;",
      sh :: .f32 sz :: cw :: .i64 dc :: .i64 ac :: ld :: d :: cs :: _self :: rest =>
    let flds : List (String × CeVal) :=
      [("cellState", cs), ("density", d), ("layoutDirection", ld),
       ("aliveColor", .i64 ac), ("deadColor", .i64 dc),
       ("cellWindow", cw), ("scaledCellPixelSize", .f32 sz), ("shape", sh)]
    let (addr, h') := st.jvmHeap.alloc (.instance clsCellsCoilModel flds)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer", "key",
      "(Lcom/alexvanyo/composelife/ui/cells/CellsCoilModel;Lcoil3/request/Options;)Ljava/lang/String;",
      _opts :: .heapRef addr :: _self :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (st.heap.cacheKeyOf addr) :: rest })
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory$Companion", "create",
      "()Lcom/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory;", _comp :: rest =>
    let (addr, h') := st.jvmHeap.alloc (.instance clsCellsKeyerFactory [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory$Companion", "newInstance",
      "()Lcom/alexvanyo/composelife/ui/cells/CellsKeyer;", _comp :: rest =>
    let (addr, h') := st.jvmHeap.alloc (.instance clsCellsKeyer [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory", "invoke",
      "()Lcom/alexvanyo/composelife/ui/cells/CellsKeyer;", _self :: rest =>
    let (addr, h') := st.jvmHeap.alloc (.instance clsCellsKeyer [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
  | _, _, _, _ => .inr none

private def ceHooks : Jvm.JvmHooks CoilEnumExt CoilEnumHeap where
  beqExt := ceBeqExt
  beqRefExt := ceBeqRefExt
  formatConcatArgExt := ceFormatConcat
  resolveStatic st cls field _desc := st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := ceStepInvokeSpecial
  stepInvokeStatic := ceStepInvokeStatic
  stepInvokeVirtual := ceStepInvokeVirtual

local instance : Jvm.HasDefaultIsZero ceHooks := ⟨rfl⟩

private def foldCharsAppend : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ foldCharsAppend cs tail

private theorem foldCharsAppend_eq (cs : List Char) (tail : String) :
    foldCharsAppend cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [foldCharsAppend]
  | cons c cs ih =>
    simp only [foldCharsAppend, ih]
    rw [← String.append_assoc]
    congr 1
    apply String.toList_inj.mp
    simp [String.toList_append]

/-! ### `CellsCoilModel` (24 methods) -/

theorem cellsCoilModel_init_equiv (m : CoilModelSpec) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel [])).2
    ∃ endSt,
      Jvm.runJvmRes ceHooks 60 CellsCoilModel_init_prog
        (initCeState
          [(0, .heapRef 0), (1, .ext (.cellState m.cellState)), (2, .ext (.density m.density)),
           (3, .ext (.layoutDir m.layoutDir)), (4, .i64 m.aliveColor), (6, .i64 m.deadColor),
           (8, .ext (.intRect m.cellWindow)), (9, .f32 m.scaledCellPixelSize),
           (10, .ext (.shape m.shape))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellsCoilModel (coilModelFields m).reverse) := by
  dsimp only; jvm_to_fast
  · dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem cellsCoilModel_init_1_equiv (m : CoilModelSpec) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel [])).2
    ∃ endSt,
      Jvm.runJvmRes ceHooks 25 CellsCoilModel_init_1_prog
        (initCeState
          [(0, .heapRef 0), (1, .ext (.cellState m.cellState)), (2, .ext (.density m.density)),
           (3, .ext (.layoutDir m.layoutDir)), (4, .i64 m.aliveColor), (6, .i64 m.deadColor),
           (8, .ext (.intRect m.cellWindow)), (9, .f32 m.scaledCellPixelSize),
           (10, .ext (.shape m.shape)), (11, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellsCoilModel (coilModelFields m)) := by
  dsimp only; jvm_to_fast
  · dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem cellsCoilModel_getters_equiv (m : CoilModelSpec) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel (coilModelFields m))).2
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getCellState_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.cellState m.cellState), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getDensity_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.density m.density), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getLayoutDirection_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.layoutDir m.layoutDir), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getAliveColor_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.i64 m.aliveColor, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getDeadColor_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.i64 m.deadColor, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getCellWindow_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.intRect m.cellWindow), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getScaledCellPixelSize_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.f32 m.scaledCellPixelSize, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_getShape_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.shape m.shape), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem cellsCoilModel_components_equiv (m : CoilModelSpec) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel (coilModelFields m))).2
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component1_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.cellState m.cellState), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component2_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.density m.density), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component3_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.layoutDir m.layoutDir), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component4_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.i64 m.aliveColor, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component5_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.i64 m.deadColor, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component6_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.intRect m.cellWindow), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component7_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.f32 m.scaledCellPixelSize, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsCoilModel_component8_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.ext (.shape m.shape), s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem cellsCoilModel_copy_equiv (self : CeVal) (m : CoilModelSpec) (hp : CoilEnumHeap) :
    ∃ endSt,
      Jvm.runJvmRes ceHooks 40 CellsCoilModel_copy_prog
        (initCeState
          [(0, self), (1, .ext (.cellState m.cellState)), (2, .ext (.density m.density)),
           (3, .ext (.layoutDir m.layoutDir)), (4, .i64 m.aliveColor), (6, .i64 m.deadColor),
           (8, .ext (.intRect m.cellWindow)), (9, .f32 m.scaledCellPixelSize),
           (10, .ext (.shape m.shape))] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellsCoilModel (coilModelFields m)) := by
  jvm_to_fast
  · dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem cellsCoilModel_copy_default_equiv (m ovr : CoilModelSpec) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel (coilModelFields m))).2
    (∃ endSt,
      Jvm.runJvmRes ceHooks 90 CellsCoilModel_copy_3H_UFVI_default_prog
        (initCeState
          [(0, .heapRef 0), (1, .ext (.cellState ovr.cellState)), (2, .ext (.density ovr.density)),
           (3, .ext (.layoutDir ovr.layoutDir)), (4, .i64 ovr.aliveColor), (6, .i64 ovr.deadColor),
           (8, .ext (.intRect ovr.cellWindow)), (9, .f32 ovr.scaledCellPixelSize),
           (10, .ext (.shape ovr.shape)), (11, .i32 0), (12, .null)] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsCellsCoilModel (coilModelFields ovr))) ∧
    (∃ endSt,
      Jvm.runJvmRes ceHooks 90 CellsCoilModel_copy_3H_UFVI_default_prog
        (initCeState
          [(0, .heapRef 0), (1, .ext (.cellState ovr.cellState)), (2, .ext (.density ovr.density)),
           (3, .ext (.layoutDir ovr.layoutDir)), (4, .i64 ovr.aliveColor), (6, .i64 ovr.deadColor),
           (8, .ext (.intRect ovr.cellWindow)), (9, .f32 ovr.scaledCellPixelSize),
           (10, .ext (.shape ovr.shape)), (11, .i32 255), (12, .null)] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsCellsCoilModel (coilModelFields m))) := by
  dsimp only
  constructor
  · jvm_to_fast
    · dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
    · rfl

theorem cellsCoilModel_toString_equiv (m : CoilModelSpec) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel (coilModelFields m))).2
    ∃ endSt,
      Jvm.runJvmRes ceHooks 30 CellsCoilModel_toString_prog
        (initCeState [(0, .heapRef 0)] hp jh0) = some (.str (coilModelToStr hp m), endSt) := by
  dsimp only
  let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel (coilModelFields m))).2
  let locs := (initCeState [(0, .heapRef 0)] hp jh0).locals
  let stk : List CeVal :=
    [.ext (.shape m.shape), .f32 m.scaledCellPixelSize, .str (hp.cellWindowToStr m.cellWindow),
     .str (hp.colorToStr m.deadColor), .str (hp.colorToStr m.aliveColor),
     .ext (.layoutDir m.layoutDir), .ext (.density m.density), .ext (.cellState m.cellState)]
  have hcat :
      Jvm.stepInstr ceHooks
        (.invokedynamic "makeConcatWithConstants"
          "CellsCoilModel(cellState=\x01, density=\x01, layoutDirection=\x01, aliveColor=\x01, deadColor=\x01, cellWindow=\x01, scaledCellPixelSize=\x01, shape=\x01)"
          "(Lcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;FLcom/alexvanyo/composelife/preferences/CurrentShape;)Ljava/lang/String;")
        ⟨19, stk, locs, jh0, hp⟩ =
        .inl (some ⟨20, [.str (coilModelToStr hp m)], locs, jh0, hp⟩) := by
    have hev :
        Jvm.evalMakeConcatWithConstants
          "CellsCoilModel(cellState=\x01, density=\x01, layoutDirection=\x01, aliveColor=\x01, deadColor=\x01, cellWindow=\x01, scaledCellPixelSize=\x01, shape=\x01)"
          "(Lcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;FLcom/alexvanyo/composelife/preferences/CurrentShape;)Ljava/lang/String;"
          stk (ceHooks.formatConcatArgExt jh0 hp) =
          some (coilModelToStr hp m, []) := by
      have hraw :
          Jvm.evalMakeConcatWithConstants
            "CellsCoilModel(cellState=\x01, density=\x01, layoutDirection=\x01, aliveColor=\x01, deadColor=\x01, cellWindow=\x01, scaledCellPixelSize=\x01, shape=\x01)"
            "(Lcom/alexvanyo/composelife/model/CellState;Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;FLcom/alexvanyo/composelife/preferences/CurrentShape;)Ljava/lang/String;"
            stk (ceHooks.formatConcatArgExt jh0 hp) =
            some (foldCharsAppend "CellsCoilModel(cellState=".toList
              (hp.fmtExt (.cellState m.cellState) ++
                foldCharsAppend ", density=".toList
                  (hp.fmtExt (.density m.density) ++
                    foldCharsAppend ", layoutDirection=".toList
                      (hp.fmtExt (.layoutDir m.layoutDir) ++
                        foldCharsAppend ", aliveColor=".toList
                          (hp.colorToStr m.aliveColor ++
                            foldCharsAppend ", deadColor=".toList
                              (hp.colorToStr m.deadColor ++
                                foldCharsAppend ", cellWindow=".toList
                                  (hp.cellWindowToStr m.cellWindow ++
                                    foldCharsAppend ", scaledCellPixelSize=".toList
                                      (hp.fmtFloat m.scaledCellPixelSize ++
                                        foldCharsAppend ", shape=".toList
                                          (hp.fmtExt (.shape m.shape) ++
                                            foldCharsAppend ")".toList "")))))))), []) := rfl
      rw [hraw]
      simp only [foldCharsAppend_eq, String.ofList_toList, String.append_empty, String.append_assoc, coilModelToStr]
    unfold Jvm.stepInstr
    simp only [beq_self_eq_true, ↓reduceIte, hev]
  jvm_to_fast
  dsimp only [initCeState, Jvm.initJvmState, List.foldl]
  jvm_auto_step 19; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr ceHooks rfl (by simp) hcat rfl]
  jvm_auto_step

theorem cellsCoilModel_hashCode_equiv (m : CoilModelSpec) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel (coilModelFields m))).2
    ∃ endSt,
      Jvm.runJvmRes ceHooks 70 CellsCoilModel_hashCode_prog
        (initCeState [(0, .heapRef 0)] hp jh0) = some (.i32 (coilModelHash hp m), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initCeState, Jvm.initJvmState, List.foldl, coilModelHash]
  jvm_auto_step

private theorem step_ce_areEqual_self {pc : Nat} {e : CoilEnumExt}
    {rest : List CeVal} {locs : Nat → CeVal} {jh : Jvm.JvmHeap CoilEnumExt} {hp : CoilEnumHeap} :
    Jvm.stepInstr ceHooks (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .ext e :: .ext e :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .bool true :: rest, locs, jh, hp⟩) := by
  have heq : ceBeqExt e e = true := by cases e <;> simp [ceBeqExt]
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
  dsimp only [ceHooks]
  simp only [Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, heq, Bool.and_self, ↓reduceIte]

theorem cellsCoilModel_equals_equiv (m : CoilModelSpec) (hp : CoilEnumHeap)
    (hcmpSelf : hp.floatCmp m.scaledCellPixelSize m.scaledCellPixelSize = 0) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsCoilModel (coilModelFields m))).2
    let jh1 := (jh0.alloc (.instance clsCellsCoilModel (coilModelFields m))).2
    (∃ s, Jvm.runJvmRes ceHooks 90 CellsCoilModel_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 0)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 90 CellsCoilModel_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 90 CellsCoilModel_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) := by
  have hld :
      Jvm.JvmVal.refEq? ceHooks.beqRefExt (.ext (.layoutDir m.layoutDir)) (.ext (.layoutDir m.layoutDir))
        ceHooks.extDisjointFromHeap = some true := by
    simp [Jvm.JvmVal.refEq?, ceHooks, ceBeqRefExt]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · jvm_to_fast
    dsimp only [initCeState, Jvm.initJvmState, List.foldl]
    jvm_auto_step; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr ceHooks rfl (by simp) step_ce_areEqual_self rfl]
    jvm_auto_step; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr ceHooks rfl (by simp) step_ce_areEqual_self rfl]
    jvm_auto_step; dsimp only
    rw [Jvm.runJvmResFast_at_branch_cons ceHooks _ _ _ _ _ _ rfl]
    dsimp only [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch]
    rw [hld]
    simp only [↓reduceIte]
    jvm_auto_step; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_auto_step; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_auto_step; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    jvm_auto_step; dsimp only
    simp only [hcmpSelf]
    jvm_auto_step; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr ceHooks rfl (by simp) step_ce_areEqual_self rfl]
    jvm_auto_step

theorem cellsCoilModel_clinit_equiv (hp : CoilEnumHeap) :
    ∃ endSt,
      Jvm.runJvmRes ceHooks 10 CellsCoilModel_clinit_prog (initCeState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCellsCoilModel "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

/-! ### `CellsKeyer` & `CellsKeyer$MetroFactory` & `Companion` (15 methods) -/

theorem cellsKeyer_equiv (modelAddr optsId : Nat) (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsKeyer [])).2
    let jh1 := (jh0.alloc (.instance clsCellsCoilModel [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsKeyer_init_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_key_prog
      (initCeState [(0, .heapRef 0), (1, .heapRef modelAddr), (2, .ext (.coilOpts optsId))] hp jh0) =
      some (.str (hp.cacheKeyOf modelAddr), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_key_1_prog
      (initCeState [(0, .heapRef 0), (1, .heapRef 1), (2, .ext (.coilOpts optsId))] hp jh1) =
      some (.str (hp.cacheKeyOf 1), s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 CellsKeyer_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem cellsKeyer_metroFactory_equiv (hp : CoilEnumHeap) :
    let jh0 := (({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance clsCellsKeyerFactory [])).2
    let jh1 := (jh0.alloc (.instance clsCellsKeyerFactoryComp [])).2
    let jh2 := jh1.setStatic clsCellsKeyerFactory "Companion" (.heapRef 1)
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsKeyer_MetroFactory_init_prog (initCeState [(0, .heapRef 0)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsKeyer_MetroFactory_init_1_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_MetroFactory_invoke_prog (initCeState [(0, .heapRef 0)] hp jh2) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_MetroFactory_invoke_1_prog (initCeState [(0, .heapRef 0)] hp jh2) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_MetroFactory_create_prog (initCeState [] hp jh2) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_MetroFactory_newInstance_prog (initCeState [] hp jh2) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_MetroFactory_clinit_prog (initCeState [] hp {}) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsKeyer_MetroFactory_Companion_init_prog (initCeState [(0, .heapRef 1)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 CellsKeyer_MetroFactory_Companion_init_1_prog (initCeState [(0, .heapRef 1), (1, .null)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_MetroFactory_Companion_create_prog (initCeState [(0, .heapRef 1)] hp jh1) = some (.heapRef 2, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 15 CellsKeyer_MetroFactory_Companion_newInstance_prog (initCeState [(0, .heapRef 1)] hp jh1) = some (.heapRef 2, s)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-! ### `DrawState` data objects (20 methods) -/

theorem drawState_alive_equiv (hp : CoilEnumHeap) :
    let cls := "com/alexvanyo/composelife/ui/cells/DrawState$Alive"
    let jh1 := ((({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_Alive_init_prog (initCeState [(0, .heapRef 0)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_Alive_toString_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.str "Alive", s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_Alive_hashCode_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.i32 3743037173, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_Alive_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_Alive_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_Alive_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem drawState_dead_equiv (hp : CoilEnumHeap) :
    let cls := "com/alexvanyo/composelife/ui/cells/DrawState$Dead"
    let jh1 := ((({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_Dead_init_prog (initCeState [(0, .heapRef 0)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_Dead_toString_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.str "Dead", s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_Dead_hashCode_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.i32 813562172, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_Dead_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_Dead_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_Dead_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem drawState_pendingAlive_equiv (hp : CoilEnumHeap) :
    let cls := "com/alexvanyo/composelife/ui/cells/DrawState$PendingAlive"
    let jh1 := ((({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_PendingAlive_init_prog (initCeState [(0, .heapRef 0)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_PendingAlive_toString_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.str "PendingAlive", s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_PendingAlive_hashCode_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.i32 2170563150, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_PendingAlive_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_PendingAlive_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_PendingAlive_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem drawState_pendingDead_equiv (hp : CoilEnumHeap) :
    let cls := "com/alexvanyo/composelife/ui/cells/DrawState$PendingDead"
    let jh1 := ((({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_PendingDead_init_prog (initCeState [(0, .heapRef 0)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_PendingDead_toString_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.str "PendingDead", s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 DrawState_PendingDead_hashCode_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.i32 208647875, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_PendingDead_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 DrawState_PendingDead_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 DrawState_PendingDead_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

/-! ### `NonInteractableCellsImplementationType` data objects (15 methods) -/

theorem nonInteractableCellsImplType_canvas_equiv (hp : CoilEnumHeap) :
    let cls := "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Canvas"
    let jh1 := ((({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 NonInteractableCellsImplementationType_Canvas_init_prog (initCeState [(0, .heapRef 0)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 NonInteractableCellsImplementationType_Canvas_toString_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.str "Canvas", s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 NonInteractableCellsImplementationType_Canvas_hashCode_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.i32 4060302511, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 NonInteractableCellsImplementationType_Canvas_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 NonInteractableCellsImplementationType_Canvas_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 NonInteractableCellsImplementationType_Canvas_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem nonInteractableCellsImplType_coil_equiv (hp : CoilEnumHeap) :
    let cls := "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$Coil"
    let jh1 := ((({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 NonInteractableCellsImplementationType_Coil_init_prog (initCeState [(0, .heapRef 0)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 NonInteractableCellsImplementationType_Coil_toString_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.str "Coil", s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 NonInteractableCellsImplementationType_Coil_hashCode_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.i32 3722669990, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 NonInteractableCellsImplementationType_Coil_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 NonInteractableCellsImplementationType_Coil_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 NonInteractableCellsImplementationType_Coil_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

theorem nonInteractableCellsImplType_sksl_equiv (hp : CoilEnumHeap) :
    let cls := "com/alexvanyo/composelife/ui/cells/NonInteractableCellsImplementationType$SKSL"
    let jh1 := ((({} : Jvm.JvmHeap CoilEnumExt).alloc (.instance cls [])).2.alloc (.instance cls [])).2
    (∃ s, Jvm.runJvmRes ceHooks 10 NonInteractableCellsImplementationType_SKSL_init_prog (initCeState [(0, .heapRef 0)] hp jh1) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 NonInteractableCellsImplementationType_SKSL_toString_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.str "SKSL", s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 5 NonInteractableCellsImplementationType_SKSL_hashCode_prog (initCeState [(0, .heapRef 0)] hp {}) = some (.i32 3723111336, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 NonInteractableCellsImplementationType_SKSL_equals_prog (initCeState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.i32 1, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 20 NonInteractableCellsImplementationType_SKSL_equals_prog (initCeState [(0, .heapRef 0), (1, .null)] hp jh1) = some (.i32 0, s)) ∧
    (∃ s, Jvm.runJvmRes ceHooks 10 NonInteractableCellsImplementationType_SKSL_clinit_prog (initCeState [] hp {}) = some (.unit, s)) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initCeState, Jvm.initJvmState, List.foldl]; jvm_auto_step)

end UiCells.KotlinJvmVerification
