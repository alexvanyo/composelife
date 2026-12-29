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

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

/-! ### Local JVM Semantics & Hooks for `NavDisplayKt` Inner Classes (20 classes, 55 methods) -/

/-- Domain extension values for the 20 inner classes of `NavDisplayKt`. -/
inductive NdInnerExt where
  | composer
  | path (id : Nat)
  | layoutDir (id : Nat)
  | density (id : Nat)
  | dpCompanion
  | dpBox (v : Float32)
  | springSpec (visibilityThreshold : Option Float32)
  | transition (targetId : Nat) (segmentId : Nat)
  | targetObj (id : Nat)
  | segmentObj (id : Nat)
  | scene (clsTag : String) (key : Nat)
  | overlayScene (clsTag : String) (key : Nat)
  | sceneState (cur : NdInnerExt) (prev : List NdInnerExt) (overlays : List NdInnerExt)
  | valList (xs : List (Jvm.JvmVal NdInnerExt))
  | listIterRef (id : Nat)
  | kClass (clsTag : String)
  | animatedContentState (id : Nat)
  | mapObj (id : Nat)
  deriving Inhabited

abbrev NdInnerVal := Jvm.JvmVal NdInnerExt

/-- Heap state for `NavDisplayKt` inner-class execution (tracks `ListIterator` cursors and Composer groups). -/
structure NdInnerHeap where
  listIters : Array (List NdInnerVal × Nat) := #[]
  replaceGroups : List UInt32 := []
  endedReplaceGroups : Nat := 0
  deriving Inhabited

abbrev NdInnerState := Jvm.JvmState NdInnerExt NdInnerHeap

private def ndInnerInitState (slots : List (Nat × NdInnerVal))
    (hp : NdInnerHeap := {}) (jh : Jvm.JvmHeap NdInnerExt := {}) : NdInnerState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def ndInnerBeqExt : NdInnerExt → NdInnerExt → Bool
  | .kClass a, .kClass b => a == b
  | .scene c1 k1, .scene c2 k2 => c1 == c2 && k1 == k2
  | .overlayScene c1 k1, .overlayScene c2 k2 => c1 == c2 && k1 == k2
  | .path a, .path b => a == b
  | .dpBox a, .dpBox b => a.toBits == b.toBits
  | .targetObj a, .targetObj b => a == b
  | .segmentObj a, .segmentObj b => a == b
  | _, _ => false

private def ndInnerCheckCast (cls : String) (v : NdInnerVal) : Option NdInnerVal :=
  match v with
  | .null => some .null
  | .heapRef _ | .ext _ | .boxedInt _ | .pair _ _ => some v
  | _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def ndInnerCompareInt32 (a b : UInt32) : UInt32 :=
  if a == b then 0
  else if a.toBitVec.slt b.toBitVec then 0xFFFFFFFF
  else 1

private def ndInnerCompareVals (a b : NdInnerVal) : Option UInt32 :=
  match a, b with
  | .null, .null => some 0
  | .null, _ => some 0xFFFFFFFF
  | _, .null => some 1
  | .boxedInt x, .boxedInt y => some (ndInnerCompareInt32 x y)
  | _, _ => none

private def ndInnerIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  (subCls == "androidx/compose/ui/graphics/Outline$Generic" &&
    supCls == "androidx/compose/ui/graphics/Outline") ||
  Jvm.defaultIsSubtypeOf subCls supCls

private def ndInnerMkHooks
    (runInvokeSpecial : NdInnerState → String → String → String →
      Option (Option NdInnerState ⊕ Option NdInnerVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : NdInnerState → String → String → String →
      Option (Option NdInnerState ⊕ Option NdInnerVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks NdInnerExt NdInnerHeap where
  beqExt := ndInnerBeqExt
  beqRefExt := fun _ _ => none
  isSubtypeOf := ndInnerIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  checkCast := ndInnerCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "androidx/compose/ui/unit/Dp", "Companion" => some (.ext .dpCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls, method, st.stack with
      | "java/lang/Object", "<init>", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "androidx/compose/ui/graphics/Outline$Generic", "<init>", pathVal :: .heapRef addr :: rest =>
        let jh' := st.jvmHeap.writeField addr "path" pathVal
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match method, st.stack with
      | "intValue", .boxedInt n :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
      | "getTargetState", .ext (.transition tgt _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.targetObj tgt) :: rest })
      | "getSegment", .ext (.transition _ seg) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.segmentObj seg) :: rest })
      | "getCurrentScene", .ext (.sceneState cur _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext cur :: rest })
      | "getPreviousScenes", .ext (.sceneState _ prev _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (prev.map .ext)) :: rest })
      | "getOverlayScenes", .ext (.sceneState _ _ ovs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (ovs.map .ext)) :: rest })
      | "getClass", .ext (.scene c _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .classRef c :: rest })
      | "getClass", .ext (.overlayScene c _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .classRef c :: rest })
      | _, _ => .inr none
  stepInvokeInterface st _cls method _desc :=
    match method, st.stack with
    | "startReplaceGroup", .i32 k :: .ext .composer :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest,
        heap := { st.heap with replaceGroups := st.heap.replaceGroups ++ [k] } })
    | "endReplaceGroup", .ext .composer :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest,
        heap := { st.heap with endedReplaceGroups := st.heap.endedReplaceGroups + 1 } })
    | "getKey", .ext (.scene _ k) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt (UInt32.ofNat k) :: rest })
    | "getKey", .ext (.overlayScene _ k) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt (UInt32.ofNat k) :: rest })
    | "size", .ext (.valList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "listIterator", .i32 idx :: .ext (.valList xs) :: rest =>
      let id := st.heap.listIters.size
      let hp' := { st.heap with listIters := st.heap.listIters.push (xs, idx.toNat) }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listIterRef id) :: rest, heap := hp' })
    | "hasPrevious", .ext (.listIterRef id) :: rest =>
      match st.heap.listIters[id]? with
      | some (_, cur) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if cur > 0 then 1 else 0) :: rest })
      | none => .inr none
    | "previous", .ext (.listIterRef id) :: rest =>
      if h : id < st.heap.listIters.size then
        let (xs, cur) := st.heap.listIters[id]
        match cur with
        | c + 1 =>
          match xs[c]? with
          | some v =>
            let hp' := { st.heap with listIters := st.heap.listIters.set id (xs, c) h }
            .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := hp' })
          | none => .inr none
        | 0 => .inr none
      else .inr none
    | "nextIndex", .ext (.listIterRef id) :: rest =>
      match st.heap.listIters[id]? with
      | some (_, cur) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat cur) :: rest })
      | none => .inr none
    | _, _ => .inr none
  stepInvokeStatic st _cls method _desc :=
    match Jvm.composeStdStaticStep st method with
    | some r => r
    | none =>
      match method, st.stack with
      | "checkNotNullParameter", .str _ :: obj :: rest =>
        match obj with
        | .null => .inr none
        | _ => .inl (some { st with pc := st.pc + 1, stack := rest })
      | "getVisibilityThreshold", .ext .dpCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 (0.1 : Float32) :: rest })
      | "box-impl", .f32 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.dpBox v) :: rest })
      | "spring$default", _ :: .i32 _ :: vt :: .f32 _ :: .f32 _ :: rest =>
        let vtOpt : Option Float32 := match vt with | .ext (.dpBox f) => some f | _ => none
        .inl (some { st with pc := st.pc + 1, stack := .ext (.springSpec vtOpt) :: rest })
      | "listOf", x :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList [x]) :: rest })
      | "reversed", .ext (.valList xs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList xs.reverse) :: rest })
      | "plus", .ext (.valList ys) :: .ext (.valList xs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.valList (xs ++ ys)) :: rest })
      | "getOrCreateKotlinClass", .classRef c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass c) :: rest })
      | "to", b :: a :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
      | "areEqual", b :: a :: rest =>
        let eq := Jvm.JvmVal.beqVal ndInnerBeqExt a b
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
      | "valueOf", .i32 n :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedInt n :: rest })
      | "compareValues", b :: a :: rest =>
        match ndInnerCompareVals a b with
        | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
        | none => .inr none
      | _, _ => .inr none

private def ndInnerBaseHooks : Jvm.JvmHooks NdInnerExt NdInnerHeap := ndInnerMkHooks

private def runSubVoid (prog : List Jvm.JvmInstr) (st : NdInnerState) (args : List (Nat × NdInnerVal))
    (rest : List NdInnerVal) : Option (Option NdInnerState ⊕ Option NdInnerVal) :=
  match Jvm.runJvmResFast ndInnerBaseHooks 40 prog 0 prog (ndInnerInitState args st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }))
  | _ => some (.inr none)

private def runSubRet (prog : List Jvm.JvmInstr) (st : NdInnerState) (args : List (Nat × NdInnerVal))
    (rest : List NdInnerVal) : Option (Option NdInnerState ⊕ Option NdInnerVal) :=
  match Jvm.runJvmResFast ndInnerBaseHooks 60 prog 0 prog (ndInnerInitState args st.heap st.jvmHeap) with
  | some (rv, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }))
  | _ => some (.inr none)

private abbrev clsAnimateDp1 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$1"
private abbrev clsAnimateDp3 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$3"
private abbrev clsAnimateDp4 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$4"
private abbrev clsAnimateDp6 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$6"
private abbrev clsAnimateFloat2 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$2"
private abbrev clsAnimateFloat3 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$3"
private abbrev clsAnimateFloat5 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$5"
private abbrev clsAnimateFloat6 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$6"
private abbrev clsAnimateFloat8 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$8"

/-- Compositional hooks executing lifted `<init>` and `invoke` targets from `<clinit>` and bridge `invoke_1`. -/
private def ndInnerHooks : Jvm.JvmHooks NdInnerExt NdInnerHeap :=
  ndInnerMkHooks
    (runInvokeSpecial := fun st cls method _desc =>
      if method != "<init>" then none
      else match cls, st.stack with
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$1",
          recv :: rest =>
        runSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_1_init_prog st [(0, recv)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$4",
          recv :: rest =>
        runSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_4_init_prog st [(0, recv)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$3",
          recv :: rest =>
        runSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_3_init_prog st [(0, recv)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$6",
          recv :: rest =>
        runSubVoid NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_6_init_prog st [(0, recv)] rest
      | _, _ => none)
    (runInvokeVirtual := fun st cls method _desc =>
      if method != "invoke" then none
      else match cls, st.stack with
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$1",
          ch :: comp :: seg :: recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_1_invoke_prog
          st [(0, recv), (1, seg), (2, comp), (3, ch)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$4",
          ch :: comp :: seg :: recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_4_invoke_prog
          st [(0, recv), (1, seg), (2, comp), (3, ch)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$3",
          ch :: comp :: seg :: recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_3_invoke_prog
          st [(0, recv), (1, seg), (2, comp), (3, ch)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$6",
          ch :: comp :: seg :: recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_6_invoke_prog
          st [(0, recv), (1, seg), (2, comp), (3, ch)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$3",
          recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_3_invoke_prog st [(0, recv)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$6",
          recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_6_invoke_prog st [(0, recv)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$2",
          recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_2_invoke_prog st [(0, recv)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$5",
          recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_5_invoke_prog st [(0, recv)] rest
      | "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$8",
          recv :: rest =>
        runSubRet NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_8_invoke_prog st [(0, recv)] rest
      | _, _ => none)

/-! ### 1. Clipping Window `Shape` Inner Class (`MaterialPredictiveNavDisplay$1$1$2$1$1`) -/

theorem navDisplay_clipShape_init_and_createOutline_equiv
    (pathId dirId densId : Nat) (sz : UInt64) :
    let cls := "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$1$1$2$1$1"
    let jh0 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls []] }
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20 NavDisplayKt_MaterialPredictiveNavDisplay_1_1_2_1_1_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, .ext (.path pathId))] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$clippingPath" = some (.ext (.path pathId))) ∧
    (let jh1 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls [("$clippingPath", .ext (.path pathId))]] }
     ∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 30 NavDisplayKt_MaterialPredictiveNavDisplay_1_1_2_1_1_createOutline_prog
        (ndInnerInitState
          [(0, .heapRef 0), (1, .i64 sz), (3, .ext (.layoutDir dirId)), (4, .ext (.density densId))] {} jh1) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "path" = some (.ext (.path pathId))) := by
  jvm_prove

/-! ### 2. `compareByDescending$1` (Main Scene Z-Order Comparator) & `compareByDescending$2` (Overlay Comparator) -/

theorem navDisplay_compareByDescending_1_init_equiv :
    let cls := "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$$inlined$compareByDescending$1"
    let sc0 : NdInnerExt := .scene "S" 0
    let stVal : NdInnerVal := .ext (.sceneState sc0 [] [])
    let jh0 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls []] }
    ∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_1_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, stVal)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$sceneState$inlined" = some stVal := by
  jvm_prove

/-- Main scene Z-order invariant:
    1. `currentScene` (index 0 in `[current] + previous.reversed()`) compares AFTER `previousScene` (index 1)
       so `currentScene` renders on top of `previousScene` (`compare(prev, cur) < 0`).
    2. A popped scene absent from the backstack (index `-1`) compares AFTER `currentScene` (index 0)
       so disappearing popped scenes render on top (`compare(cur, popped) < 0`). -/
theorem navDisplay_compareByDescending_1_zOrder_equiv :
    let cls := "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$$inlined$compareByDescending$1"
    let scPrev : NdInnerExt := .scene "Main" 1
    let scCur : NdInnerExt := .scene "Main" 2
    let scPopped : NdInnerExt := .scene "Main" 3
    let stVal : NdInnerVal := .ext (.sceneState scCur [scPrev] [])
    let jh0 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls [("$sceneState$inlined", stVal)]] }
    Jvm.runJvm ndInnerBaseHooks 260
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_1_compare_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext scPrev), (2, .ext scCur)] {} jh0) =
      some (.i32 0xFFFFFFFF) ∧
    Jvm.runJvm ndInnerBaseHooks 260
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_1_compare_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext scCur), (2, .ext scPopped)] {} jh0) =
      some (.i32 0xFFFFFFFF) ∧
    Jvm.runJvm ndInnerBaseHooks 260
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_1_compare_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext scCur), (2, .ext scCur)] {} jh0) =
      some (.i32 0) := by
  jvm_prove

theorem navDisplay_compareByDescending_2_init_and_zOrder_equiv :
    let cls := "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$$inlined$compareByDescending$2"
    let ovBottom : NdInnerExt := .overlayScene "Ov" 1
    let ovTop : NdInnerExt := .overlayScene "Ov" 2
    let stVal : NdInnerVal := .ext (.sceneState (.scene "Main" 0) [] [ovBottom, ovTop])
    let jhInit : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls []] }
    let jhCmp : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls [("$sceneState$inlined", stVal)]] }
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_2_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, stVal)] {} jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$sceneState$inlined" = some stVal) ∧
    Jvm.runJvm ndInnerBaseHooks 280
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_2_compare_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext ovBottom), (2, .ext ovTop)] {} jhCmp) =
      some (.i32 0xFFFFFFFF) ∧
    Jvm.runJvm ndInnerBaseHooks 280
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0__inlined_compareByDescending_2_compare_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext ovTop), (2, .null)] {} jhCmp) =
      some (.i32 0xFFFFFFFF) := by
  jvm_prove

/-! ### 3. Inlined `animateDp` Inner Classes (`animateDp$1`..`animateDp$6`, 18 methods) -/

theorem navDisplay_animateDp_1_and_4_equiv (segId : Nat) (ch : UInt32) :
    let jh1 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateDp1 []] }
    let jh4 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateDp4 []] }
    (∃ endSt,
      Jvm.runJvmRes ndInnerHooks 40
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_1_clinit_prog
        (ndInnerInitState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsAnimateDp1 "INSTANCE" = some (.heapRef 0)) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_1_init_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh1) = some .unit ∧
    Jvm.runJvm ndInnerBaseHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_1_invoke_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .i32 ch)] {} jh1) =
      some (.ext (.springSpec (some (0.1 : Float32)))) ∧
    Jvm.runJvm ndInnerHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_1_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .boxedInt ch)] {} jh1) =
      some (.ext (.springSpec (some (0.1 : Float32)))) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerHooks 40
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_4_clinit_prog
        (ndInnerInitState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsAnimateDp4 "INSTANCE" = some (.heapRef 0)) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_4_init_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh4) = some .unit ∧
    Jvm.runJvm ndInnerBaseHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_4_invoke_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .i32 ch)] {} jh4) =
      some (.ext (.springSpec (some (0.1 : Float32)))) ∧
    Jvm.runJvm ndInnerHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_4_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .boxedInt ch)] {} jh4) =
      some (.ext (.springSpec (some (0.1 : Float32)))) := by
  jvm_prove

private abbrev clsAnimateDp2 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$2"
private abbrev clsAnimateDp5 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateDp$5"
private abbrev clsAnimateFloat1 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$1"
private abbrev clsAnimateFloat4 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$4"
private abbrev clsAnimateFloat7 : String :=
  "com/alexvanyo/composelife/navigation/NavDisplayKt$MaterialPredictiveNavDisplay$lambda$0$0$$inlined$animateFloat$7"

theorem navDisplay_animateDp_2_3_5_6_equiv (tgtId segId : Nat) :
    let tr : NdInnerVal := .ext (.transition tgtId segId)
    let jh2 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateDp2 [("$this_animateValue", tr)]] }
    let jh3 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateDp3 [("$this_animateValue", tr)]] }
    let jh5 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateDp5 [("$this_animateValue", tr)]] }
    let jh6 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateDp6 [("$this_animateValue", tr)]] }
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_2_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateDp2 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_2_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh2) = some (.ext (.targetObj tgtId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_3_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateDp3 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_3_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh3) = some (.ext (.segmentObj segId)) ∧
    Jvm.runJvm ndInnerHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_3_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh3) = some (.ext (.segmentObj segId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_5_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateDp5 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_5_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh5) = some (.ext (.targetObj tgtId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_6_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateDp6 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_6_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh6) = some (.ext (.segmentObj segId)) ∧
    Jvm.runJvm ndInnerHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateDp_6_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh6) = some (.ext (.segmentObj segId)) := by
  jvm_prove

/-! ### 4. Inlined `animateFloat` Inner Classes (`animateFloat$1`..`animateFloat$8`, 23 methods) -/

theorem navDisplay_animateFloat_3_and_6_equiv (segId : Nat) (ch : UInt32) :
    let jh3 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat3 []] }
    let jh6 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat6 []] }
    (∃ endSt,
      Jvm.runJvmRes ndInnerHooks 40
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_3_clinit_prog
        (ndInnerInitState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsAnimateFloat3 "INSTANCE" = some (.heapRef 0)) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_3_init_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh3) = some .unit ∧
    Jvm.runJvm ndInnerBaseHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_3_invoke_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .i32 ch)] {} jh3) =
      some (.ext (.springSpec none)) ∧
    Jvm.runJvm ndInnerHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_3_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .boxedInt ch)] {} jh3) =
      some (.ext (.springSpec none)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerHooks 40
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_6_clinit_prog
        (ndInnerInitState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsAnimateFloat6 "INSTANCE" = some (.heapRef 0)) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_6_init_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh6) = some .unit ∧
    Jvm.runJvm ndInnerBaseHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_6_invoke_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .i32 ch)] {} jh6) =
      some (.ext (.springSpec none)) ∧
    Jvm.runJvm ndInnerHooks 40
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_6_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0), (1, .ext (.segmentObj segId)), (2, .ext .composer), (3, .boxedInt ch)] {} jh6) =
      some (.ext (.springSpec none)) := by
  jvm_prove

theorem navDisplay_animateFloat_1_2_4_5_7_8_equiv (tgtId segId : Nat) :
    let tr : NdInnerVal := .ext (.transition tgtId segId)
    let jh1 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat1 [("$this_animateValue", tr)]] }
    let jh2 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat2 [("$this_animateValue", tr)]] }
    let jh4 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat4 [("$this_animateValue", tr)]] }
    let jh5 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat5 [("$this_animateValue", tr)]] }
    let jh7 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat7 [("$this_animateValue", tr)]] }
    let jh8 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance clsAnimateFloat8 [("$this_animateValue", tr)]] }
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_1_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateFloat1 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_1_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh1) = some (.ext (.targetObj tgtId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_2_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateFloat2 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_2_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh2) = some (.ext (.segmentObj segId)) ∧
    Jvm.runJvm ndInnerHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_2_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh2) = some (.ext (.segmentObj segId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_4_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateFloat4 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_4_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh4) = some (.ext (.targetObj tgtId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_5_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateFloat5 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_5_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh5) = some (.ext (.segmentObj segId)) ∧
    Jvm.runJvm ndInnerHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_5_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh5) = some (.ext (.segmentObj segId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_7_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateFloat7 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_7_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh7) = some (.ext (.targetObj tgtId)) ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20
        NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_8_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, tr)] {} { objects := #[.instance clsAnimateFloat8 []] }) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_animateValue" = some tr) ∧
    Jvm.runJvm ndInnerBaseHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_8_invoke_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh8) = some (.ext (.segmentObj segId)) ∧
    Jvm.runJvm ndInnerHooks 20
      NavDisplayKt_MaterialPredictiveNavDisplay_lambda_0_0__inlined_animateFloat_8_invoke_1_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jh8) = some (.ext (.segmentObj segId)) := by
  jvm_prove

/-! ### 5. `rememberNavDisplayState$3` (`NavDisplayState` Implementation) & `onDispose$1` Objects -/

theorem navDisplay_rememberNavDisplayState_3_equiv (acsId oacsId mapId : Nat) :
    let cls := "com/alexvanyo/composelife/navigation/NavDisplayKt$rememberNavDisplayState$3"
    let acs : NdInnerVal := .ext (.animatedContentState acsId)
    let oacs : NdInnerVal := .ext (.animatedContentState oacsId)
    let excl : NdInnerVal := .ext (.mapObj mapId)
    let jhInit : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls []] }
    let jhObj : Jvm.JvmHeap NdInnerExt := { objects := #[.instance cls [
      ("$animatedContentState", acs),
      ("$overlayAnimatedContentState", oacs),
      ("$entriesToExcludeFromCurrentScene", excl)]] }
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 20 NavDisplayKt_rememberNavDisplayState_3_init_prog
        (ndInnerInitState [(0, .heapRef 0), (1, acs), (2, oacs), (3, excl)] {} jhInit) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$animatedContentState" = some acs ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$overlayAnimatedContentState" = some oacs ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$entriesToExcludeFromCurrentScene" = some excl) ∧
    Jvm.runJvm ndInnerBaseHooks 10 NavDisplayKt_rememberNavDisplayState_3_getAnimatedContentState_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jhObj) = some acs ∧
    Jvm.runJvm ndInnerBaseHooks 10 NavDisplayKt_rememberNavDisplayState_3_getOverlayAnimatedContentState_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jhObj) = some oacs ∧
    Jvm.runJvm ndInnerBaseHooks 10 NavDisplayKt_rememberNavDisplayState_3_getEntriesToExcludeFromCurrentScene_prog
      (ndInnerInitState [(0, .heapRef 0)] {} jhObj) = some excl := by
  jvm_prove

theorem navDisplay_onDispose_1_equiv (hp : NdInnerHeap) :
    let jh8 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance "disp8" []] }
    let jh9 : Jvm.JvmHeap NdInnerExt := { objects := #[.instance "disp9" []] }
    Jvm.runJvm ndInnerBaseHooks 10
      NavDisplayKt_rememberNavDisplayState_lambda_8_0__inlined_onDispose_1_init_prog
      (ndInnerInitState [(0, .heapRef 0)] hp jh8) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 10
        NavDisplayKt_rememberNavDisplayState_lambda_8_0__inlined_onDispose_1_dispose_prog
        (ndInnerInitState [(0, .heapRef 0)] hp jh8) = some (.unit, endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh8) ∧
    Jvm.runJvm ndInnerBaseHooks 10
      NavDisplayKt_rememberNavDisplayState_lambda_9_0__inlined_onDispose_1_init_prog
      (ndInnerInitState [(0, .heapRef 0)] hp jh9) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes ndInnerBaseHooks 10
        NavDisplayKt_rememberNavDisplayState_lambda_9_0__inlined_onDispose_1_dispose_prog
        (ndInnerInitState [(0, .heapRef 0)] hp jh9) = some (.unit, endSt) ∧
      endSt.heap = hp ∧ endSt.jvmHeap = jh9) := by
  jvm_prove

end Navigation.KotlinJvmVerification
