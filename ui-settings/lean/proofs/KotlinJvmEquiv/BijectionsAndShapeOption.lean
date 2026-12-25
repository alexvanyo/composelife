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
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Part 1: `CellStatePruningPeriodBijection` and `PatternCollectionsSynchronizationPeriodBijection` -/

/-- Domain extension for `SliderBijection<Double>` implementations (`java/lang/Double`). -/
inductive BijectionExt where
  | boxedDouble (v : Float)
  deriving Repr, Inhabited

abbrev BijectionVal := Jvm.JvmVal BijectionExt

/-- IEEE-754 double constant `2.0` (`0x4000000000000000 = 4611686018427387904`). -/
def jvmDoubleTwo : Float := Float.ofBits 4611686018427387904

private def bijectionBaseHooks (log2Fn : Float → Float) (powFn : Float → Float → Float) :
    Jvm.JvmHooks BijectionExt Unit where
  isSubtypeOf := fun a b =>
    a == b || b == "java/lang/Object" ||
    (a == "java/lang/Double" && (b == "java/lang/Number" || b == "java/lang/Comparable"))
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "java/lang/Number", .boxedDouble v
    | "java/lang/Comparable", .boxedDouble v
    | "java/lang/Double", .boxedDouble v => some (.ext (.boxedDouble v))
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Number", "doubleValue", "()D", .ext (.boxedDouble v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 v :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "kotlin/math/MathKt", "log2", "(D)D", .f64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (log2Fn v) :: rest })
    | "java/lang/Math", "pow", "(DD)D", .f64 exp :: .f64 base :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f64 (powFn base exp) :: rest })
    | "java/lang/Double", "valueOf", "(D)Ljava/lang/Double;", .f64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedDouble v) :: rest })
    | _, _, _, _ => .inr none

/-- Full hooks for the two slider bijections, dispatching synthetic bridge methods and `<clinit>`
    constructors directly to their real lifted bytecode programs. -/
def bijectionHooks (log2Fn : Float → Float) (powFn : Float → Float → Float) :
    Jvm.JvmHooks BijectionExt Unit :=
  let base := bijectionBaseHooks log2Fn powFn
  { base with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection", "<init>", "()V",
          .allocRef c1 :: .allocRef c2 :: rest =>
        if c1 == cls && c2 == cls then
          let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
          match Jvm.runJvmResFast base 10 CellStatePruningPeriodBijection_init_prog 0
              CellStatePruningPeriodBijection_init_prog (Jvm.initJvmState [(0, .heapRef addr)] .null () jh1) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection", "<init>", "()V",
          .allocRef c1 :: .allocRef c2 :: rest =>
        if c1 == cls && c2 == cls then
          let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
          match Jvm.runJvmResFast base 10 PatternCollectionsSynchronizationPeriodBijection_init_prog 0
              PatternCollectionsSynchronizationPeriodBijection_init_prog
              (Jvm.initJvmState [(0, .heapRef addr)] .null () jh1) with
          | some (.unit, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else .inr none
      | _, _, _, _ => base.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection",
          "valueToSlider", "(D)F", .f64 v :: recv :: rest =>
        match Jvm.runJvmResFast base 10 CellStatePruningPeriodBijection_valueToSlider_prog 0
            CellStatePruningPeriodBijection_valueToSlider_prog
            (Jvm.initJvmState [(0, recv), (1, .f64 v)] .null () st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection",
          "sliderToValue", "(F)Ljava/lang/Double;", .f32 s :: recv :: rest =>
        match Jvm.runJvmResFast base 10 CellStatePruningPeriodBijection_sliderToValue_prog 0
            CellStatePruningPeriodBijection_sliderToValue_prog
            (Jvm.initJvmState [(0, recv), (1, .f32 s)] .null () st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection",
          "valueToSlider", "(D)F", .f64 v :: recv :: rest =>
        match Jvm.runJvmResFast base 10 PatternCollectionsSynchronizationPeriodBijection_valueToSlider_prog 0
            PatternCollectionsSynchronizationPeriodBijection_valueToSlider_prog
            (Jvm.initJvmState [(0, recv), (1, .f64 v)] .null () st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection",
          "sliderToValue", "(F)Ljava/lang/Double;", .f32 s :: recv :: rest =>
        match Jvm.runJvmResFast base 10 PatternCollectionsSynchronizationPeriodBijection_sliderToValue_prog 0
            PatternCollectionsSynchronizationPeriodBijection_sliderToValue_prog
            (Jvm.initJvmState [(0, recv), (1, .f32 s)] .null () st.jvmHeap) with
        | some (ret, endSt) => .inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => base.stepInvokeVirtual st cls method desc }

theorem cellStatePruningPeriodBijection_init_equiv (log2Fn : Float → Float) (powFn : Float → Float → Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 CellStatePruningPeriodBijection_init_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null ()
          { objects := #[.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection" []] }) =
        some (.unit, endSt) := by
  jvm_auto_step

theorem cellStatePruningPeriodBijection_clinit_equiv (log2Fn : Float → Float) (powFn : Float → Float → Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 20 CellStatePruningPeriodBijection_clinit_prog
        (Jvm.initJvmState [] .null ()) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection" "INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodBijection" []) := by
  jvm_auto_step
  exact ⟨rfl, rfl⟩

theorem cellStatePruningPeriodBijection_valueToSlider_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 CellStatePruningPeriodBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ()) =
        some (.f32 (log2Fn v).toFloat32, endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

theorem cellStatePruningPeriodBijection_sliderToValue_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (s : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 CellStatePruningPeriodBijection_sliderToValue_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) =
        some (.ext (.boxedDouble (powFn jvmDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

theorem cellStatePruningPeriodBijection_valueToSlider_bridge_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 CellStatePruningPeriodBijection_valueToSlider_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.boxedDouble v))] .null ()) =
        some (.f32 (log2Fn v).toFloat32, endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

theorem cellStatePruningPeriodBijection_sliderToValue_bridge_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (s : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 CellStatePruningPeriodBijection_sliderToValue_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) =
        some (.ext (.boxedDouble (powFn jvmDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

/-- Round-trip bijection property for `CellStatePruningPeriodBijection`:
    composing `sliderToValue` with `valueToSlider` recovers `s`, and composing `valueToSlider`
    with `sliderToValue` recovers `v`, under inverse `log2Fn`/`powFn` semantics. -/
theorem cellStatePruningPeriodBijection_roundTrip
    (log2Fn : Float → Float) (powFn : Float → Float → Float)
    (hSlider : ∀ s : Float32, (log2Fn (powFn jvmDoubleTwo s.toFloat)).toFloat32 = s)
    (hVal : ∀ v : Float, powFn jvmDoubleTwo (log2Fn v).toFloat32.toFloat = v)
    (s : Float32) (v : Float) :
    (∃ endSt,
      (Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 CellStatePruningPeriodBijection_sliderToValue_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) >>= fun (boxed, st1) =>
        Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 CellStatePruningPeriodBijection_valueToSlider_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, boxed)] .null () st1.jvmHeap)) = some (.f32 s, endSt)) ∧
    (∃ endSt,
      (Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 CellStatePruningPeriodBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ()) >>= fun (slider, st1) =>
        Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 CellStatePruningPeriodBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, slider)] .null () st1.jvmHeap)) =
        some (.ext (.boxedDouble v), endSt)) := by
  obtain ⟨st1, h1, h1Eq⟩ := cellStatePruningPeriodBijection_sliderToValue_bridge_equiv log2Fn powFn s
  obtain ⟨st2, h2, _⟩ := cellStatePruningPeriodBijection_valueToSlider_bridge_equiv log2Fn powFn (powFn jvmDoubleTwo s.toFloat)
  obtain ⟨st3, h3, h3Eq⟩ := cellStatePruningPeriodBijection_valueToSlider_equiv log2Fn powFn v
  obtain ⟨st4, h4, _⟩ := cellStatePruningPeriodBijection_sliderToValue_equiv log2Fn powFn (log2Fn v).toFloat32
  constructor
  · refine ⟨st2, ?_⟩
    rw [h1]
    dsimp only [Bind.bind, Option.bind]
    rw [h1Eq, h2, hSlider]
  · refine ⟨st4, ?_⟩
    rw [h3]
    dsimp only [Bind.bind, Option.bind]
    rw [h3Eq, h4, hVal]

theorem patternCollectionsSyncPeriodBijection_init_equiv (log2Fn : Float → Float) (powFn : Float → Float → Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 PatternCollectionsSynchronizationPeriodBijection_init_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null ()
          { objects := #[.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection" []] }) =
        some (.unit, endSt) := by
  jvm_auto_step

theorem patternCollectionsSyncPeriodBijection_clinit_equiv (log2Fn : Float → Float) (powFn : Float → Float → Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 20 PatternCollectionsSynchronizationPeriodBijection_clinit_prog
        (Jvm.initJvmState [] .null ()) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection" "INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodBijection" []) := by
  jvm_auto_step
  exact ⟨rfl, rfl⟩

theorem patternCollectionsSyncPeriodBijection_valueToSlider_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 PatternCollectionsSynchronizationPeriodBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ()) =
        some (.f32 (log2Fn v).toFloat32, endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

theorem patternCollectionsSyncPeriodBijection_sliderToValue_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (s : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 PatternCollectionsSynchronizationPeriodBijection_sliderToValue_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) =
        some (.ext (.boxedDouble (powFn jvmDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

theorem patternCollectionsSyncPeriodBijection_valueToSlider_bridge_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (v : Float) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 PatternCollectionsSynchronizationPeriodBijection_valueToSlider_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.boxedDouble v))] .null ()) =
        some (.f32 (log2Fn v).toFloat32, endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

theorem patternCollectionsSyncPeriodBijection_sliderToValue_bridge_equiv
    (log2Fn : Float → Float) (powFn : Float → Float → Float) (s : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 PatternCollectionsSynchronizationPeriodBijection_sliderToValue_1_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) =
        some (.ext (.boxedDouble (powFn jvmDoubleTwo s.toFloat)), endSt) ∧
      endSt.jvmHeap = {} := by
  jvm_auto_step
  rfl

/-- Round-trip bijection property for `PatternCollectionsSynchronizationPeriodBijection`,
    plus behavioral equivalence with `CellStatePruningPeriodBijection`. -/
theorem patternCollectionsSyncPeriodBijection_roundTrip
    (log2Fn : Float → Float) (powFn : Float → Float → Float)
    (hSlider : ∀ s : Float32, (log2Fn (powFn jvmDoubleTwo s.toFloat)).toFloat32 = s)
    (hVal : ∀ v : Float, powFn jvmDoubleTwo (log2Fn v).toFloat32.toFloat = v)
    (s : Float32) (v : Float) :
    (∃ endSt,
      (Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 PatternCollectionsSynchronizationPeriodBijection_sliderToValue_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f32 s)] .null ()) >>= fun (boxed, st1) =>
        Jvm.runJvmRes (bijectionHooks log2Fn powFn) 15 PatternCollectionsSynchronizationPeriodBijection_valueToSlider_1_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, boxed)] .null () st1.jvmHeap)) = some (.f32 s, endSt)) ∧
    (∃ endSt,
      (Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 PatternCollectionsSynchronizationPeriodBijection_valueToSlider_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ()) >>= fun (slider, st1) =>
        Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 PatternCollectionsSynchronizationPeriodBijection_sliderToValue_prog
          (Jvm.initJvmState [(0, .heapRef 0), (1, slider)] .null () st1.jvmHeap)) =
        some (.ext (.boxedDouble v), endSt)) ∧
    (Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 PatternCollectionsSynchronizationPeriodBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ())).map Prod.fst =
      (Jvm.runJvmRes (bijectionHooks log2Fn powFn) 10 CellStatePruningPeriodBijection_valueToSlider_prog
        (Jvm.initJvmState [(0, .heapRef 0), (1, .f64 v)] .null ())).map Prod.fst := by
  obtain ⟨st1, h1, h1Eq⟩ := patternCollectionsSyncPeriodBijection_sliderToValue_bridge_equiv log2Fn powFn s
  obtain ⟨st2, h2, _⟩ := patternCollectionsSyncPeriodBijection_valueToSlider_bridge_equiv log2Fn powFn (powFn jvmDoubleTwo s.toFloat)
  obtain ⟨st3, h3, h3Eq⟩ := patternCollectionsSyncPeriodBijection_valueToSlider_equiv log2Fn powFn v
  obtain ⟨st4, h4, _⟩ := patternCollectionsSyncPeriodBijection_sliderToValue_equiv log2Fn powFn (log2Fn v).toFloat32
  obtain ⟨_, h5, _⟩ := cellStatePruningPeriodBijection_valueToSlider_equiv log2Fn powFn v
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨st2, ?_⟩
    rw [h1]
    dsimp only [Bind.bind, Option.bind]
    rw [h1Eq, h2, hSlider]
  · refine ⟨st4, ?_⟩
    rw [h3]
    dsimp only [Bind.bind, Option.bind]
    rw [h3Eq, h4, hVal]
  · rw [h3, h5]
    rfl

/-! ### Part 2: `ShapeDropdownOption*` (7 classes, 30 methods) -/

/-- Domain extension for `ShapeDropdownOption*` and its `SealedEnum` runtime. -/
inductive ShapeOptExt where
  | stringsSingleton
  | paramStr (key : String)
  | lazyThreadSafetyMode (mode : String)
  | fn0 (target : String)
  | lazy (target : String)
  | list (elems : List (Jvm.JvmVal ShapeOptExt))
  | otherObj (tag : Nat)

instance : Inhabited ShapeOptExt := ⟨.stringsSingleton⟩

abbrev ShapeOptVal := Jvm.JvmVal ShapeOptExt

private def shapeOptClassPrefix : String := "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption"
private def shapeOptRoundRectCls : String := shapeOptClassPrefix ++ "$RoundRectangle"
private def shapeOptCompanionCls : String := shapeOptClassPrefix ++ "$Companion"
private def shapeOptSealedEnumCls : String := shapeOptClassPrefix ++ "SealedEnum"
private def shapeOptValuesLam : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum.values_delegate$lambda$0:()Ljava/util/List;"

private def shapeOptIsSubtypeOf (a b : String) : Bool :=
  a == b || b == "java/lang/Object" ||
  (a == shapeOptRoundRectCls &&
    (b == shapeOptClassPrefix || b == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption")) ||
  (a == shapeOptClassPrefix && b == "com/alexvanyo/composelife/ui/mobile/component/DropdownOption") ||
  (a == shapeOptSealedEnumCls &&
    (b == "com/livefront/sealedenum/SealedEnum" || b == "java/util/Comparator"))

private def shapeOptBaseHooks : Jvm.JvmHooks ShapeOptExt Unit where
  isSubtypeOf := shapeOptIsSubtypeOf
  beqExt := fun a b =>
    match a, b with
    | .stringsSingleton, .stringsSingleton => true
    | .paramStr x, .paramStr y => x == y
    | .lazyThreadSafetyMode x, .lazyThreadSafetyMode y => x == y
    | .fn0 x, .fn0 y => x == y
    | .lazy x, .lazy y => x == y
    | .otherObj x, .otherObj y => x == y
    | _, _ => false
  beqRefExt := fun a b =>
    match a, b with
    | .stringsSingleton, .stringsSingleton => some true
    | .otherObj x, .otherObj y => some (x == y)
    | _, _ => some false
  extDisjointFromHeap := fun _ => true
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "java/util/List", .list xs => some (.ext (.list xs))
    | _, _ => none
  stepNewClass := fun st cls =>
    let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh1 })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
      some (.ext .stringsSingleton)
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.ext (.lazyThreadSafetyMode "PUBLICATION"))
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption", "getLeadingIcon",
        "()Lkotlin/jvm/functions/Function2;", .heapRef _ :: rest =>
      -- `DropdownOption.leadingIcon` defaults to `null`.
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        let jh' := st.jvmHeap.set addr (.instance objCls (("message", .str msg) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getRoundRectangle",
        "(Lcom/alexvanyo/composelife/ui/settings/resources/Strings;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "RoundRectangle") :: rest })
    | "kotlin/collections/CollectionsKt", "listOf", "(Ljava/lang/Object;)Ljava/util/List;", elem :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.list [elem]) :: rest })
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: .ext (.lazyThreadSafetyMode _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazy target) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg desc =>
    if bsmKind == "LambdaMetafactory" && desc == "()Lkotlin/jvm/functions/Function0;" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: st.stack })
    else .inr none

/-- Full hooks for `ShapeDropdownOption*`, dispatching every intra-family call (`<init>`, `ordinalOf`,
    `nameOf`, `valueOf`, `getValues`, `compare`, `access$getLeadingIcon$jd`, `SealedEnumKt.*`, and
    lazy `values_delegate$lambda$0`) to the real lifted JVM bytecode programs. -/
def shapeOptHooks : Jvm.JvmHooks ShapeOptExt Unit :=
  let h1 : Jvm.JvmHooks ShapeOptExt Unit :=
    { shapeOptBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption$Companion", "<init>", "()V",
            .heapRef addr :: rest =>
          match Jvm.runJvmResFast shapeOptBaseHooks 10 ShapeDropdownOption_Companion_init_prog 0
              ShapeDropdownOption_Companion_init_prog (Jvm.initJvmState [(0, .heapRef addr)] .null () st.jvmHeap) with
          | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption$RoundRectangle", "<init>", "()V",
            .heapRef addr :: rest =>
          match Jvm.runJvmResFast shapeOptBaseHooks 10 ShapeDropdownOption_RoundRectangle_init_prog 0
              ShapeDropdownOption_RoundRectangle_init_prog
              (Jvm.initJvmState [(0, .heapRef addr)] .null () st.jvmHeap) with
          | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum", "<init>", "()V",
            .heapRef addr :: rest =>
          match Jvm.runJvmResFast shapeOptBaseHooks 10 ShapeDropdownOptionSealedEnum_init_prog 0
              ShapeDropdownOptionSealedEnum_init_prog (Jvm.initJvmState [(0, .heapRef addr)] .null () st.jvmHeap) with
          | some (.unit, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmResFast shapeOptBaseHooks 30 ShapeDropdownOptionSealedEnum_ordinalOf_prog 0
              ShapeDropdownOptionSealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o1)] .null () st.jvmHeap),
            Jvm.runJvmResFast shapeOptBaseHooks 30 ShapeDropdownOptionSealedEnum_ordinalOf_prog 0
              ShapeDropdownOptionSealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o2)] .null () st.jvmHeap) with
          | some (.i32 n1, _), some (.i32 n2, _) =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (n1 - n2) :: rest })
          | _, _ => .inr none
        | _, _, _, _ => shapeOptBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeInterface := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .ext (.lazy target) :: rest =>
          if target == shapeOptValuesLam then
            match Jvm.runJvmResFast shapeOptBaseHooks 20 ShapeDropdownOptionSealedEnum_values_delegate_lambda_0_prog 0
                ShapeDropdownOptionSealedEnum_values_delegate_lambda_0_prog
                (Jvm.initJvmState [] .null () st.jvmHeap) with
            | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          else .inr none
        | _, _, _, _ => .inr none }
  let h2 : Jvm.JvmHooks ShapeOptExt Unit :=
    { h1 with
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum",
            "ordinalOf", "(Lcom/alexvanyo/composelife/ui/settings/ShapeDropdownOption;)I",
            obj :: self :: rest =>
          match Jvm.runJvmResFast h1 30 ShapeDropdownOptionSealedEnum_ordinalOf_prog 0
              ShapeDropdownOptionSealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, obj)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum",
            "nameOf", "(Lcom/alexvanyo/composelife/ui/settings/ShapeDropdownOption;)Ljava/lang/String;",
            obj :: self :: rest =>
          match Jvm.runJvmResFast h1 30 ShapeDropdownOptionSealedEnum_nameOf_prog 0
              ShapeDropdownOptionSealedEnum_nameOf_prog
              (Jvm.initJvmState [(0, self), (1, obj)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum",
            "valueOf", "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/ShapeDropdownOption;",
            name :: self :: rest =>
          match Jvm.runJvmResFast h1 40 ShapeDropdownOptionSealedEnum_valueOf_prog 0
              ShapeDropdownOptionSealedEnum_valueOf_prog
              (Jvm.initJvmState [(0, self), (1, name)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum",
            "getValues", "()Ljava/util/List;", self :: rest =>
          match Jvm.runJvmResFast h1 30 ShapeDropdownOptionSealedEnum_getValues_prog 0
              ShapeDropdownOptionSealedEnum_getValues_prog
              (Jvm.initJvmState [(0, self)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOptionSealedEnum",
            "compare", "(Lcom/alexvanyo/composelife/ui/settings/ShapeDropdownOption;Lcom/alexvanyo/composelife/ui/settings/ShapeDropdownOption;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmResFast h1 30 ShapeDropdownOptionSealedEnum_compare_prog 0
              ShapeDropdownOptionSealedEnum_compare_prog
              (Jvm.initJvmState [(0, self), (1, o1), (2, o2)] .null () st.jvmHeap) with
          | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _, _ => .inr none }
  { h2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption",
          "access$getLeadingIcon$jd",
          "(Lcom/alexvanyo/composelife/ui/settings/ShapeDropdownOption;)Lkotlin/jvm/functions/Function2;",
          obj :: rest =>
        match Jvm.runJvmResFast h2 10 ShapeDropdownOption_access_getLeadingIcon_jd_prog 0
            ShapeDropdownOption_access_getLeadingIcon_jd_prog
            (Jvm.initJvmState [(0, obj)] .null () st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/ShapeDropdownOption_SealedEnumKt",
          "getValues", "(Lcom/alexvanyo/composelife/ui/settings/ShapeDropdownOption$Companion;)Ljava/util/List;",
          comp :: rest =>
        match Jvm.runJvmResFast h2 30 ShapeDropdownOption_SealedEnumKt_getValues_prog 0
            ShapeDropdownOption_SealedEnumKt_getValues_prog
            (Jvm.initJvmState [(0, comp)] .null () st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => h2.stepInvokeStatic st cls method desc }

/-- Canonical post-`<clinit>` heap for all `ShapeDropdownOption*` classes. -/
def shapeOptInitHeap : Jvm.JvmHeap ShapeOptExt :=
  { objects := #[
      .instance shapeOptCompanionCls [],
      .instance shapeOptRoundRectCls [],
      .instance shapeOptSealedEnumCls []
    ]
    statics := [
      (shapeOptCompanionCls, "$$INSTANCE", .heapRef 0),
      (shapeOptClassPrefix, "Companion", .heapRef 0),
      (shapeOptRoundRectCls, "INSTANCE", .heapRef 1),
      (shapeOptRoundRectCls, "displayText", .ext (.paramStr "RoundRectangle")),
      (shapeOptSealedEnumCls, "INSTANCE", .heapRef 2),
      (shapeOptSealedEnumCls, "values$delegate", .ext (.lazy shapeOptValuesLam))
    ] }

theorem shapeDropdownOption_clinits_and_inits_equiv :
    (∃ st1,
      Jvm.runJvmRes shapeOptHooks 20 ShapeDropdownOption_Companion_clinit_prog
        (Jvm.initJvmState [] .null ()) = some (.unit, st1) ∧
      st1.jvmHeap.getStatic? shapeOptCompanionCls "$$INSTANCE" = some (.heapRef 0)) ∧
    (∃ st2,
      Jvm.runJvmRes shapeOptHooks 20 ShapeDropdownOption_clinit_prog
        (Jvm.initJvmState [] .null ()
          { objects := #[.instance shapeOptCompanionCls []],
            statics := [(shapeOptCompanionCls, "$$INSTANCE", .heapRef 0)] }) = some (.unit, st2) ∧
      st2.jvmHeap.getStatic? shapeOptClassPrefix "Companion" = some (.heapRef 0)) ∧
    (∃ st3,
      Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOption_RoundRectangle_clinit_prog
        (Jvm.initJvmState [] .null ()) = some (.unit, st3) ∧
      st3.jvmHeap.getStatic? shapeOptRoundRectCls "INSTANCE" = some (.heapRef 0) ∧
      st3.jvmHeap.getStatic? shapeOptRoundRectCls "displayText" = some (.ext (.paramStr "RoundRectangle"))) ∧
    (∃ st4,
      Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOptionSealedEnum_clinit_prog
        (Jvm.initJvmState [] .null ()) = some (.unit, st4) ∧
      st4.jvmHeap.getStatic? shapeOptSealedEnumCls "INSTANCE" = some (.heapRef 0) ∧
      st4.jvmHeap.getStatic? shapeOptSealedEnumCls "values$delegate" = some (.ext (.lazy shapeOptValuesLam))) ∧
    (∃ endSt,
      Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOption_Companion_init_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null () shapeOptInitHeap) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOption_RoundRectangle_init_prog
        (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOptionSealedEnum_init_prog
        (Jvm.initJvmState [(0, .heapRef 2)] .null () shapeOptInitHeap) = some (.unit, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

theorem shapeDropdownOption_roundRectangle_methods_equiv (otherTag : Nat) :
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOption_RoundRectangle_getDisplayText_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.ext (.paramStr "RoundRectangle"), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOption_RoundRectangle_toString_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.str "RoundRectangle", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOption_RoundRectangle_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.i32 225758809, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 20 ShapeDropdownOption_RoundRectangle_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 20 ShapeDropdownOption_RoundRectangle_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .null)] .null () shapeOptInitHeap) =
      some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 20 ShapeDropdownOption_RoundRectangle_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .ext (.otherObj otherTag))] .null () shapeOptInitHeap) =
      some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOption_RoundRectangle_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) = some (.null, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 10 ShapeDropdownOption_access_getLeadingIcon_jd_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) = some (.null, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 15 ShapeDropdownOption_DefaultImpls_getLeadingIcon_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) = some (.null, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

theorem shapeDropdownOption_sealedEnum_core_equiv :
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 20 ShapeDropdownOptionSealedEnum_values_delegate_lambda_0_prog
      (Jvm.initJvmState [] .null () shapeOptInitHeap) = some (.ext (.list [.heapRef 1]), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 30 ShapeDropdownOptionSealedEnum_getValues_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null () shapeOptInitHeap) = some (.ext (.list [.heapRef 1]), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOptionSealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef 1)] .null () shapeOptInitHeap) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOptionSealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef 1)] .null () shapeOptInitHeap) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOptionSealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.str "ShapeDropdownOption_RoundRectangle", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOptionSealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.str "ShapeDropdownOption_RoundRectangle", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 30 ShapeDropdownOptionSealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .str "ShapeDropdownOption_RoundRectangle")] .null () shapeOptInitHeap) =
      some (.heapRef 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 30 ShapeDropdownOptionSealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .str "ShapeDropdownOption_RoundRectangle")] .null () shapeOptInitHeap) =
      some (.heapRef 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOptionSealedEnum_compare_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 25 ShapeDropdownOptionSealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.i32 0, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

/-- For any unknown `name ≠ "ShapeDropdownOption_RoundRectangle"`, `ShapeDropdownOptionSealedEnum.valueOf`
    throws `IllegalArgumentException("No sealed enum constant " ++ name)`. -/
theorem shapeDropdownOption_sealedEnum_valueOf_invalid_throws (name : String)
    (hNe : name ≠ "ShapeDropdownOption_RoundRectangle") :
    ∃ endSt,
      Jvm.runJvmResWithHandlers shapeOptHooks [] (fun _ _ => none) 40
        ShapeDropdownOptionSealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 2), (1, .str name)] .null () shapeOptInitHeap) =
        some (.thrown (.heapRef 3), endSt) ∧
      endSt.jvmHeap.get? 3 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  jvm_to_fast
  · jvm_step_to 6
    have hBeq : (name == "ShapeDropdownOption_RoundRectangle") = false := by
      simp [hNe]
    simp only [Jvm.initJvmState, Jvm.setLocal, Jvm.JvmVal.beqVal, List.foldl_cons, List.foldl_nil,
      ↓reduceIte, hBeq]
    jvm_auto_step
  · dsimp only [Jvm.JvmHeap.get?, Jvm.JvmHeap.set, Jvm.JvmHeap.alloc, shapeOptInitHeap]
    simp only [Array.size_push, String.append_empty, ← String.append_assoc]
    rfl

theorem shapeDropdownOption_extensions_equiv :
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 30 ShapeDropdownOption_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 30 ShapeDropdownOption_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null () shapeOptInitHeap) =
      some (.str "ShapeDropdownOption_RoundRectangle", endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 30 ShapeDropdownOption_SealedEnumKt_getValues_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () shapeOptInitHeap) =
      some (.ext (.list [.heapRef 1]), endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 20 ShapeDropdownOption_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () shapeOptInitHeap) =
      some (.heapRef 2, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 35 ShapeDropdownOption_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .str "ShapeDropdownOption_RoundRectangle")] .null () shapeOptInitHeap) =
      some (.heapRef 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes shapeOptHooks 35 ShapeDropdownOption_desktopKt_get_values_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null () shapeOptInitHeap) =
      some (.ext (.list [.heapRef 1]), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

end UiSettings.KotlinJvmVerification
