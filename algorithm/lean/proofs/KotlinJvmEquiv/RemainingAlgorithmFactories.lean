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
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# JVM Bytecode Equivalence Proofs for Remaining Algorithm `$MetroFactory` & Bindings Classes

Formally verifies all 48 lifted methods across 10 classes:
1. `ConfigurableGameOfLifeAlgorithm$MetroFactory` & `$Companion` (11 methods)
2. `NaiveGameOfLifeAlgorithm$MetroFactory` & `$Companion` (11 methods)
3. `CellStateParser$MetroFactory` & `$Companion` (11 methods)
4. `FlexibleCellStateSerializer$MetroFactory` & `$Companion` (11 methods)
5. `ConfigurableGameOfLifeAlgorithmBindings` & `$DefaultImpls` (4 methods)

All factory `newInstance` / `invoke` proofs delegate directly to the real lifted target
constructor bytecode (`ConfigurableGameOfLifeAlgorithm_init_prog`,
`NaiveGameOfLifeAlgorithm_init_prog`, `CellStateParser_init_prog`, and
`FlexibleCellStateSerializer_init_prog`), proving end-to-end Metro DI factory soundness.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Domain Semantics & 2-Level Hook Dispatchers -/

/-- Extension values for the remaining `:algorithm` `$MetroFactory` and bindings proofs. -/
private inductive RafExt where
  | preferences (id : Nat)
  | naiveAlg (id : Nat)
  | hashLifeAlg (id : Nat)
  | leanHashLifeAlg (id : Nat)
  | flatLeanHashLifeAlg (id : Nat)
  | dispatchers (id : Nat)
  | flexSerializer (id : Nat)
  | providerPrefs (id : Nat)
  | providerNaive (id : Nat)
  | providerHash (id : Nat)
  | providerLean (id : Nat)
  | providerFlat (id : Nat)
  | providerDisp (id : Nat)
  | providerFlexSer (id : Nat)
  | bindings (id : Nat)
  | configurableAlg (id : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state for remaining factory proofs. -/
private structure RafHeap where
  dummy : Unit := ()
  deriving Repr, Inhabited

private abbrev RafVal := Jvm.JvmVal RafExt
private abbrev RafState := Jvm.JvmState RafExt RafHeap

private def rafInitState (slots : List (Nat × RafVal))
    (hp : RafHeap := {}) (jh : Jvm.JvmHeap RafExt := {}) : RafState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def clsCfgAlg : String :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm"
private def clsCfgFactory : String :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory"
private def clsCfgCompanion : String :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory$Companion"

private def clsNaiveAlg : String :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
private def clsNaiveFactory : String :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory"
private def clsNaiveCompanion : String :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory$Companion"

private def clsParser : String :=
  "com/alexvanyo/composelife/model/CellStateParser"
private def clsParserFactory : String :=
  "com/alexvanyo/composelife/model/CellStateParser$MetroFactory"
private def clsParserCompanion : String :=
  "com/alexvanyo/composelife/model/CellStateParser$MetroFactory$Companion"

private def clsFlexSer : String :=
  "com/alexvanyo/composelife/model/FlexibleCellStateSerializer"
private def clsFlexSerFactory : String :=
  "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory"
private def clsFlexSerCompanion : String :=
  "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory$Companion"

private def rafIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def rafCheckInstanceOf (cls : String) (v : RafVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .preferences _ => true
    | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm", .naiveAlg _ => true
    | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm", .hashLifeAlg _ => true
    | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm", .leanHashLifeAlg _ => true
    | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm", .flatLeanHashLifeAlg _ => true
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer", .flexSerializer _ => true
    | "dev/zacsweers/metro/Provider", .providerPrefs _ => true
    | "dev/zacsweers/metro/Provider", .providerNaive _ => true
    | "dev/zacsweers/metro/Provider", .providerHash _ => true
    | "dev/zacsweers/metro/Provider", .providerLean _ => true
    | "dev/zacsweers/metro/Provider", .providerFlat _ => true
    | "dev/zacsweers/metro/Provider", .providerDisp _ => true
    | "dev/zacsweers/metro/Provider", .providerFlexSer _ => true
    | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings", .bindings _ => true
    | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm", .configurableAlg _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

private def rafCheckCast (cls : String) (v : RafVal) : Option RafVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .preferences _ => some (.ext ext)
    | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm", .naiveAlg _ => some (.ext ext)
    | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm", .hashLifeAlg _ => some (.ext ext)
    | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm", .leanHashLifeAlg _ => some (.ext ext)
    | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm", .flatLeanHashLifeAlg _ => some (.ext ext)
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => some (.ext ext)
    | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer", .flexSerializer _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerPrefs _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerNaive _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerHash _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerLean _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerFlat _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerDisp _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerFlexSer _ => some (.ext ext)
    | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings", .bindings _ => some (.ext ext)
    | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm", .configurableAlg _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Layer-0 base `invokespecial` (`Object.<init>` and `IllegalStateException.<init>`). -/
private def rafBaseStepInvokeSpecial (st : RafState) (cls method desc : String) :
    Sum (Option RafState) (Option RafVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let h' := st.jvmHeap.setFast addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 base `invokevirtual` (`Object.toString`). -/
private def rafBaseStepInvokeVirtual (st : RafState) (cls method desc : String) :
    Sum (Option RafState) (Option RafVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 base `invokeinterface` (`dev/zacsweers/metro/Provider.invoke`). -/
private def rafBaseStepInvokeInterface (st : RafState) (cls method desc : String) :
    Sum (Option RafState) (Option RafVal) :=
  match cls with
  | "dev/zacsweers/metro/Provider" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.providerPrefs id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.preferences id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerNaive id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.naiveAlg id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerHash id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.hashLifeAlg id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerLean id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.leanHashLifeAlg id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerFlat id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flatLeanHashLifeAlg id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerDisp id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatchers id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerFlexSer id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flexSerializer id) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def rafBaseHooks : Jvm.JvmHooks RafExt RafHeap where
  isSubtypeOf := rafIsSubtypeOf
  checkInstanceOf := rafCheckInstanceOf
  checkCast := rafCheckCast
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := rafBaseStepInvokeSpecial
  stepInvokeVirtual := rafBaseStepInvokeVirtual
  stepInvokeInterface := rafBaseStepInvokeInterface

/-- Layer-1 `invokespecial` delegating primary `<init>` of all 8 factory/companion classes AND
all 4 lifted target classes (`ConfigurableGameOfLifeAlgorithm`, `NaiveGameOfLifeAlgorithm`,
`CellStateParser`, `FlexibleCellStateSerializer`) to their real lifted bytecode. -/
private def rafLayer1StepInvokeSpecial (st : RafState) (cls method desc : String) :
    Sum (Option RafState) (Option RafVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)V",
        flat :: lean :: hash :: naive :: prefs :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 40 ConfigurableGameOfLifeAlgorithm_init_prog
          (rafInitState [(0, self), (1, prefs), (2, naive), (3, hash), (4, lean), (5, flat)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)V",
        disp :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 20 NaiveGameOfLifeAlgorithm_init_prog
          (rafInitState [(0, self), (1, disp)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellStateParser" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;)V",
        ser :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 20 CellStateParser_init_prog
          (rafInitState [(0, self), (1, ser)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)V",
        disp :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 20 FlexibleCellStateSerializer_init_prog
          (rafInitState [(0, self), (1, disp)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 25 ConfigurableGameOfLifeAlgorithm_MetroFactory_init_prog
          (rafInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 10 ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_init_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_init_prog
          (rafInitState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 10 NaiveGameOfLifeAlgorithm_MetroFactory_Companion_init_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 15 CellStateParser_MetroFactory_init_prog
          (rafInitState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 10 CellStateParser_MetroFactory_Companion_init_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 15 FlexibleCellStateSerializer_MetroFactory_init_prog
          (rafInitState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes rafBaseHooks 10 FlexibleCellStateSerializer_MetroFactory_Companion_init_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => rafBaseStepInvokeSpecial st cls method desc

private def rafLayer1Hooks : Jvm.JvmHooks RafExt RafHeap :=
  { rafBaseHooks with stepInvokeSpecial := rafLayer1StepInvokeSpecial }

/-- Layer-2 `invokespecial` delegating synthetic `(..., DefaultConstructorMarker)V` constructors
of all 8 factory/companion classes to their real lifted bytecode. -/
private def rafLayer2StepInvokeSpecial (st : RafState) (cls method desc : String) :
    Sum (Option RafState) (Option RafVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 ConfigurableGameOfLifeAlgorithm_MetroFactory_init_1_prog
          (rafInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, marker)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_init_1_prog
          (rafInitState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_init_1_prog
          (rafInitState [(0, self), (1, p1), (2, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_Companion_init_1_prog
          (rafInitState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 CellStateParser_MetroFactory_init_1_prog
          (rafInitState [(0, self), (1, p1), (2, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 CellStateParser_MetroFactory_Companion_init_1_prog
          (rafInitState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 FlexibleCellStateSerializer_MetroFactory_init_1_prog
          (rafInitState [(0, self), (1, p1), (2, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes rafLayer1Hooks 15 FlexibleCellStateSerializer_MetroFactory_Companion_init_1_prog
          (rafInitState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => rafLayer1StepInvokeSpecial st cls method desc
  | _ => rafLayer1StepInvokeSpecial st cls method desc

private def rafLayer2Hooks : Jvm.JvmHooks RafExt RafHeap :=
  { rafLayer1Hooks with stepInvokeSpecial := rafLayer2StepInvokeSpecial }

/-- Layer-3 `invokevirtual` delegating `Companion.create` and `Companion.newInstance` for all 4
`$MetroFactory$Companion` classes to their real lifted bytecode. -/
private def rafLayer3StepInvokeVirtual (st : RafState) (cls method desc : String) :
    Sum (Option RafState) (Option RafVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory;",
        p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 35
          ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_create_prog
          (rafInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;",
        a5 :: a4 :: a3 :: a2 :: a1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 35
          ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_newInstance_prog
          (rafInitState [(0, self), (1, a1), (2, a2), (3, a3), (4, a4), (5, a5)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory;",
        p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 25
          NaiveGameOfLifeAlgorithm_MetroFactory_Companion_create_prog
          (rafInitState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;",
        a1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 25
          NaiveGameOfLifeAlgorithm_MetroFactory_Companion_newInstance_prog
          (rafInitState [(0, self), (1, a1)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/model/CellStateParser$MetroFactory;",
        p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 25
          CellStateParser_MetroFactory_Companion_create_prog
          (rafInitState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;)Lcom/alexvanyo/composelife/model/CellStateParser;",
        a1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 25
          CellStateParser_MetroFactory_Companion_newInstance_prog
          (rafInitState [(0, self), (1, a1)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory;",
        p1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 25
          FlexibleCellStateSerializer_MetroFactory_Companion_create_prog
          (rafInitState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;",
        a1 :: self :: rest =>
      match Jvm.runJvmRes rafLayer2Hooks 25
          FlexibleCellStateSerializer_MetroFactory_Companion_newInstance_prog
          (rafInitState [(0, self), (1, a1)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => rafBaseStepInvokeVirtual st cls method desc

private def rafLayer3Hooks : Jvm.JvmHooks RafExt RafHeap :=
  { rafLayer2Hooks with stepInvokeVirtual := rafLayer3StepInvokeVirtual }

/-- Full dispatch hooks delegating bridge `MetroFactory.invoke()Ljava/lang/Object;` to the typed
`invoke()` bytecode of each factory. -/
private def rafDispatchStepInvokeVirtual (st : RafState) (cls method desc : String) :
    Sum (Option RafState) (Option RafVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;", self :: rest =>
      match Jvm.runJvmRes rafLayer3Hooks 40 ConfigurableGameOfLifeAlgorithm_MetroFactory_invoke_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;", self :: rest =>
      match Jvm.runJvmRes rafLayer3Hooks 25 NaiveGameOfLifeAlgorithm_MetroFactory_invoke_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/model/CellStateParser;", self :: rest =>
      match Jvm.runJvmRes rafLayer3Hooks 25 CellStateParser_MetroFactory_invoke_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;", self :: rest =>
      match Jvm.runJvmRes rafLayer3Hooks 25 FlexibleCellStateSerializer_MetroFactory_invoke_prog
          (rafInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => rafLayer3StepInvokeVirtual st cls method desc

private def rafDispatchHooks : Jvm.JvmHooks RafExt RafHeap :=
  { rafLayer3Hooks with stepInvokeVirtual := rafDispatchStepInvokeVirtual }

/-- Exception-aware hooks for `ConfigurableGameOfLifeAlgorithmBindings` throwing `IllegalStateException`. -/
private def rafBindingsExStep (st : RafState) (instr : Jvm.JvmInstr) :
    Option (RafVal × Jvm.JvmHeap RafExt × RafHeap) :=
  match instr with
  | .invokespecial "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings"
      "getBind"
      "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;" =>
    match st.stack with
    | alg :: self :: _ =>
      match Jvm.runJvmResWithHandlers rafBaseHooks [] (fun _ _ => none) 20
          ConfigurableGameOfLifeAlgorithmBindings_getBind_prog
          (rafInitState [(0, self), (1, alg)] st.heap st.jvmHeap) with
      | some (.thrown ex, endSt) => some (ex, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _ => none
  | .invokestatic "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings"
      "access$getBind$jd"
      "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings;Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;" =>
    match st.stack with
    | alg :: self :: _ =>
      match Jvm.runJvmResWithHandlers rafBaseHooks []
          (fun st' i' =>
            match i' with
            | .invokespecial "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings"
                "getBind"
                "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;" =>
              match st'.stack with
              | a' :: s' :: _ =>
                match Jvm.runJvmResWithHandlers rafBaseHooks [] (fun _ _ => none) 20
                    ConfigurableGameOfLifeAlgorithmBindings_getBind_prog
                    (rafInitState [(0, s'), (1, a')] st'.heap st'.jvmHeap) with
                | some (.thrown ex, eSt) => some (ex, eSt.jvmHeap, eSt.heap)
                | _ => none
              | _ => none
            | _ => none)
          20 ConfigurableGameOfLifeAlgorithmBindings_access_getBind_jd_prog
          (rafInitState [(0, self), (1, alg)] st.heap st.jvmHeap) with
      | some (.thrown ex, endSt) => some (ex, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _ => none
  | _ => none

local instance : Jvm.HasDefaultIsZero rafBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero rafLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero rafLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero rafLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero rafDispatchHooks := ⟨rfl⟩

/-- Canonical heap with `Companion` initialized at addr 0 and stored in `factoryCls.Companion`. -/
private def rafMkCompanionHeap (factoryCls companionCls : String) : Jvm.JvmHeap RafExt :=
  let (cAddr, jh1) := ({} : Jvm.JvmHeap RafExt).allocFast (.instance companionCls [])
  jh1.setStatic factoryCls "Companion" (.heapRef cAddr)

/-! ### 1. `ConfigurableGameOfLifeAlgorithm$MetroFactory` & `$Companion` (11 methods) -/

theorem configurableGameOfLifeAlgorithm_metroFactory_companion_init_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsCfgCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 10
        ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_init_prog
        (rafInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem configurableGameOfLifeAlgorithm_metroFactory_companion_init_marker_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsCfgCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15
        ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_init_1_prog
        (rafInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem configurableGameOfLifeAlgorithm_metroFactory_init_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsCfgFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 25 ConfigurableGameOfLifeAlgorithm_MetroFactory_init_prog
        (rafInitState
          [(0, .heapRef 0), (1, .ext (.providerPrefs pId)), (2, .ext (.providerNaive nId)),
           (3, .ext (.providerHash hId)), (4, .ext (.providerLean lId)),
           (5, .ext (.providerFlat fId))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferences" = some (.ext (.providerPrefs pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "naiveGameOfLifeAlgorithm" = some (.ext (.providerNaive nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "hashLifeAlgorithm" = some (.ext (.providerHash hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "leanHashLifeAlgorithm" = some (.ext (.providerLean lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "flatLeanHashLifeAlgorithm" = some (.ext (.providerFlat fId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithm_metroFactory_init_marker_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsCfgFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_MetroFactory_init_1_prog
        (rafInitState
          [(0, .heapRef 0), (1, .ext (.providerPrefs pId)), (2, .ext (.providerNaive nId)),
           (3, .ext (.providerHash hId)), (4, .ext (.providerLean lId)),
           (5, .ext (.providerFlat fId)), (6, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferences" = some (.ext (.providerPrefs pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "naiveGameOfLifeAlgorithm" = some (.ext (.providerNaive nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "hashLifeAlgorithm" = some (.ext (.providerHash hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "leanHashLifeAlgorithm" = some (.ext (.providerLean lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "flatLeanHashLifeAlgorithm" = some (.ext (.providerFlat fId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithm_metroFactory_clinit_equiv (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_MetroFactory_clinit_prog
        (rafInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCfgFactory "Companion" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem configurableGameOfLifeAlgorithm_metroFactory_companion_create_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 35
        ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_create_prog
        (rafInitState
          [(0, .heapRef 0), (1, .ext (.providerPrefs pId)), (2, .ext (.providerNaive nId)),
           (3, .ext (.providerHash hId)), (4, .ext (.providerLean lId)),
           (5, .ext (.providerFlat fId))]
          hp (rafMkCompanionHeap clsCfgFactory clsCfgCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferences" = some (.ext (.providerPrefs pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "naiveGameOfLifeAlgorithm" = some (.ext (.providerNaive nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "hashLifeAlgorithm" = some (.ext (.providerHash hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "leanHashLifeAlgorithm" = some (.ext (.providerLean lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flatLeanHashLifeAlgorithm" = some (.ext (.providerFlat fId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithm_metroFactory_companion_newInstance_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 35
        ConfigurableGameOfLifeAlgorithm_MetroFactory_Companion_newInstance_prog
        (rafInitState
          [(0, .heapRef 0), (1, .ext (.preferences pId)), (2, .ext (.naiveAlg nId)),
           (3, .ext (.hashLifeAlg hId)), (4, .ext (.leanHashLifeAlg lId)),
           (5, .ext (.flatLeanHashLifeAlg fId))]
          hp (rafMkCompanionHeap clsCfgFactory clsCfgCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferences" = some (.ext (.preferences pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "naiveGameOfLifeAlgorithm" = some (.ext (.naiveAlg nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "hashLifeAlgorithm" = some (.ext (.hashLifeAlg hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "leanHashLifeAlgorithm" = some (.ext (.leanHashLifeAlg lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flatLeanHashLifeAlgorithm" = some (.ext (.flatLeanHashLifeAlg fId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithm_metroFactory_create_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_MetroFactory_create_prog
        (rafInitState
          [(0, .ext (.providerPrefs pId)), (1, .ext (.providerNaive nId)),
           (2, .ext (.providerHash hId)), (3, .ext (.providerLean lId)),
           (4, .ext (.providerFlat fId))]
          hp (rafMkCompanionHeap clsCfgFactory clsCfgCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferences" = some (.ext (.providerPrefs pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "naiveGameOfLifeAlgorithm" = some (.ext (.providerNaive nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "hashLifeAlgorithm" = some (.ext (.providerHash hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "leanHashLifeAlgorithm" = some (.ext (.providerLean lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flatLeanHashLifeAlgorithm" = some (.ext (.providerFlat fId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithm_metroFactory_newInstance_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_MetroFactory_newInstance_prog
        (rafInitState
          [(0, .ext (.preferences pId)), (1, .ext (.naiveAlg nId)),
           (2, .ext (.hashLifeAlg hId)), (3, .ext (.leanHashLifeAlg lId)),
           (4, .ext (.flatLeanHashLifeAlg fId))]
          hp (rafMkCompanionHeap clsCfgFactory clsCfgCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "preferences" = some (.ext (.preferences pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "naiveGameOfLifeAlgorithm" = some (.ext (.naiveAlg nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "hashLifeAlgorithm" = some (.ext (.hashLifeAlg hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "leanHashLifeAlgorithm" = some (.ext (.leanHashLifeAlg lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flatLeanHashLifeAlgorithm" = some (.ext (.flatLeanHashLifeAlg fId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithm_metroFactory_invoke_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsCfgFactory clsCfgCompanion
    let (fAddr, jh1) := jh0.allocFast
      (.instance clsCfgFactory
        [("preferences", .ext (.providerPrefs pId)),
         ("naiveGameOfLifeAlgorithm", .ext (.providerNaive nId)),
         ("hashLifeAlgorithm", .ext (.providerHash hId)),
         ("leanHashLifeAlgorithm", .ext (.providerLean lId)),
         ("flatLeanHashLifeAlgorithm", .ext (.providerFlat fId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 40 ConfigurableGameOfLifeAlgorithm_MetroFactory_invoke_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "preferences" = some (.ext (.preferences pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "naiveGameOfLifeAlgorithm" = some (.ext (.naiveAlg nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "hashLifeAlgorithm" = some (.ext (.hashLifeAlg hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "leanHashLifeAlgorithm" = some (.ext (.leanHashLifeAlg lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "flatLeanHashLifeAlgorithm" = some (.ext (.flatLeanHashLifeAlg fId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithm_metroFactory_invoke_bridge_equiv
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsCfgFactory clsCfgCompanion
    let (fAddr, jh1) := jh0.allocFast
      (.instance clsCfgFactory
        [("preferences", .ext (.providerPrefs pId)),
         ("naiveGameOfLifeAlgorithm", .ext (.providerNaive nId)),
         ("hashLifeAlgorithm", .ext (.providerHash hId)),
         ("leanHashLifeAlgorithm", .ext (.providerLean lId)),
         ("flatLeanHashLifeAlgorithm", .ext (.providerFlat fId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 10 ConfigurableGameOfLifeAlgorithm_MetroFactory_invoke_1_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "preferences" = some (.ext (.preferences pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "naiveGameOfLifeAlgorithm" = some (.ext (.naiveAlg nId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "hashLifeAlgorithm" = some (.ext (.hashLifeAlg hId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "leanHashLifeAlgorithm" = some (.ext (.leanHashLifeAlg lId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "flatLeanHashLifeAlgorithm" = some (.ext (.flatLeanHashLifeAlg fId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- End-to-end Metro lifecycle for `ConfigurableGameOfLifeAlgorithm$MetroFactory`:
`<clinit>` → `create` → `invoke()` constructs a `ConfigurableGameOfLifeAlgorithm` wired to all 5
provided dependencies. -/
theorem configurableGameOfLifeAlgorithm_metroFactory_end_to_end
    (pId nId hId lId fId : Nat) (hp : RafHeap) :
    ∃ st1 fVal st2 algVal st3,
      Jvm.runJvmRes rafDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_MetroFactory_clinit_prog
        (rafInitState [] hp {}) = some (.unit, st1) ∧
      Jvm.runJvmRes rafDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_MetroFactory_create_prog
        (rafInitState
          [(0, .ext (.providerPrefs pId)), (1, .ext (.providerNaive nId)),
           (2, .ext (.providerHash hId)), (3, .ext (.providerLean lId)),
           (4, .ext (.providerFlat fId))] st1.heap st1.jvmHeap) = some (fVal, st2) ∧
      Jvm.runJvmRes rafDispatchHooks 10 ConfigurableGameOfLifeAlgorithm_MetroFactory_invoke_1_prog
        (rafInitState [(0, fVal)] st2.heap st2.jvmHeap) = some (algVal, st3) ∧
      st3.jvmHeap.readField? algVal "preferences" = some (.ext (.preferences pId)) ∧
      st3.jvmHeap.readField? algVal "naiveGameOfLifeAlgorithm" = some (.ext (.naiveAlg nId)) ∧
      st3.jvmHeap.readField? algVal "hashLifeAlgorithm" = some (.ext (.hashLifeAlg hId)) ∧
      st3.jvmHeap.readField? algVal "leanHashLifeAlgorithm" = some (.ext (.leanHashLifeAlg lId)) ∧
      st3.jvmHeap.readField? algVal "flatLeanHashLifeAlgorithm" = some (.ext (.flatLeanHashLifeAlg fId)) := by
  exact ⟨_, .heapRef 1, _, .heapRef 2, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. `NaiveGameOfLifeAlgorithm$MetroFactory` & `$Companion` (11 methods) -/

theorem naiveGameOfLifeAlgorithm_metroFactory_companion_init_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsNaiveCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 10 NaiveGameOfLifeAlgorithm_MetroFactory_Companion_init_prog
        (rafInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem naiveGameOfLifeAlgorithm_metroFactory_companion_init_marker_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsNaiveCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_Companion_init_1_prog
        (rafInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem naiveGameOfLifeAlgorithm_metroFactory_init_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsNaiveFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_init_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerDisp dId))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem naiveGameOfLifeAlgorithm_metroFactory_init_marker_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsNaiveFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_init_1_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerDisp dId)), (2, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem naiveGameOfLifeAlgorithm_metroFactory_clinit_equiv (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 20 NaiveGameOfLifeAlgorithm_MetroFactory_clinit_prog
        (rafInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsNaiveFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsNaiveFactory "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem naiveGameOfLifeAlgorithm_metroFactory_companion_create_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 NaiveGameOfLifeAlgorithm_MetroFactory_Companion_create_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerDisp dId))]
          hp (rafMkCompanionHeap clsNaiveFactory clsNaiveCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem naiveGameOfLifeAlgorithm_metroFactory_companion_newInstance_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 NaiveGameOfLifeAlgorithm_MetroFactory_Companion_newInstance_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.dispatchers dId))]
          hp (rafMkCompanionHeap clsNaiveFactory clsNaiveCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem naiveGameOfLifeAlgorithm_metroFactory_create_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_create_prog
        (rafInitState [(0, .ext (.providerDisp dId))]
          hp (rafMkCompanionHeap clsNaiveFactory clsNaiveCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem naiveGameOfLifeAlgorithm_metroFactory_newInstance_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 NaiveGameOfLifeAlgorithm_MetroFactory_newInstance_prog
        (rafInitState [(0, .ext (.dispatchers dId))]
          hp (rafMkCompanionHeap clsNaiveFactory clsNaiveCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem naiveGameOfLifeAlgorithm_metroFactory_invoke_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsNaiveFactory clsNaiveCompanion
    let (fAddr, jh1) := jh0.allocFast (.instance clsNaiveFactory [("dispatchers", .ext (.providerDisp dId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 NaiveGameOfLifeAlgorithm_MetroFactory_invoke_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem naiveGameOfLifeAlgorithm_metroFactory_invoke_bridge_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsNaiveFactory clsNaiveCompanion
    let (fAddr, jh1) := jh0.allocFast (.instance clsNaiveFactory [("dispatchers", .ext (.providerDisp dId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 10 NaiveGameOfLifeAlgorithm_MetroFactory_invoke_1_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 3. `CellStateParser$MetroFactory` & `$Companion` (11 methods) -/

theorem cellStateParser_metroFactory_companion_init_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsParserCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 10 CellStateParser_MetroFactory_Companion_init_prog
        (rafInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem cellStateParser_metroFactory_companion_init_marker_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsParserCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 CellStateParser_MetroFactory_Companion_init_1_prog
        (rafInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem cellStateParser_metroFactory_init_equiv (sId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsParserFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 15 CellStateParser_MetroFactory_init_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerFlexSer sId))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "flexibleCellStateSerializer" = some (.ext (.providerFlexSer sId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateParser_metroFactory_init_marker_equiv (sId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsParserFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 CellStateParser_MetroFactory_init_1_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerFlexSer sId)), (2, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "flexibleCellStateSerializer" = some (.ext (.providerFlexSer sId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateParser_metroFactory_clinit_equiv (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 20 CellStateParser_MetroFactory_clinit_prog
        (rafInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsParserFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsParserFactory "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem cellStateParser_metroFactory_companion_create_equiv (sId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 CellStateParser_MetroFactory_Companion_create_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerFlexSer sId))]
          hp (rafMkCompanionHeap clsParserFactory clsParserCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flexibleCellStateSerializer" = some (.ext (.providerFlexSer sId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateParser_metroFactory_companion_newInstance_equiv (sId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 CellStateParser_MetroFactory_Companion_newInstance_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.flexSerializer sId))]
          hp (rafMkCompanionHeap clsParserFactory clsParserCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flexibleCellStateSerializer" = some (.ext (.flexSerializer sId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateParser_metroFactory_create_equiv (sId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 CellStateParser_MetroFactory_create_prog
        (rafInitState [(0, .ext (.providerFlexSer sId))]
          hp (rafMkCompanionHeap clsParserFactory clsParserCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flexibleCellStateSerializer" = some (.ext (.providerFlexSer sId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateParser_metroFactory_newInstance_equiv (sId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 CellStateParser_MetroFactory_newInstance_prog
        (rafInitState [(0, .ext (.flexSerializer sId))]
          hp (rafMkCompanionHeap clsParserFactory clsParserCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "flexibleCellStateSerializer" = some (.ext (.flexSerializer sId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateParser_metroFactory_invoke_equiv (sId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsParserFactory clsParserCompanion
    let (fAddr, jh1) := jh0.allocFast
      (.instance clsParserFactory [("flexibleCellStateSerializer", .ext (.providerFlexSer sId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 CellStateParser_MetroFactory_invoke_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "flexibleCellStateSerializer" = some (.ext (.flexSerializer sId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateParser_metroFactory_invoke_bridge_equiv (sId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsParserFactory clsParserCompanion
    let (fAddr, jh1) := jh0.allocFast
      (.instance clsParserFactory [("flexibleCellStateSerializer", .ext (.providerFlexSer sId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 10 CellStateParser_MetroFactory_invoke_1_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "flexibleCellStateSerializer" = some (.ext (.flexSerializer sId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 4. `FlexibleCellStateSerializer$MetroFactory` & `$Companion` (11 methods) -/

theorem flexibleCellStateSerializer_metroFactory_companion_init_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsFlexSerCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 10 FlexibleCellStateSerializer_MetroFactory_Companion_init_prog
        (rafInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem flexibleCellStateSerializer_metroFactory_companion_init_marker_equiv (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsFlexSerCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 FlexibleCellStateSerializer_MetroFactory_Companion_init_1_prog
        (rafInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only; jvm_prove

theorem flexibleCellStateSerializer_metroFactory_init_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsFlexSerFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 15 FlexibleCellStateSerializer_MetroFactory_init_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerDisp dId))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flexibleCellStateSerializer_metroFactory_init_marker_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := (({} : Jvm.JvmHeap RafExt).allocFast (.instance clsFlexSerFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 FlexibleCellStateSerializer_MetroFactory_init_1_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerDisp dId)), (2, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flexibleCellStateSerializer_metroFactory_clinit_equiv (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 20 FlexibleCellStateSerializer_MetroFactory_clinit_prog
        (rafInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFlexSerFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsFlexSerFactory "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem flexibleCellStateSerializer_metroFactory_companion_create_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 FlexibleCellStateSerializer_MetroFactory_Companion_create_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.providerDisp dId))]
          hp (rafMkCompanionHeap clsFlexSerFactory clsFlexSerCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flexibleCellStateSerializer_metroFactory_companion_newInstance_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 FlexibleCellStateSerializer_MetroFactory_Companion_newInstance_prog
        (rafInitState [(0, .heapRef 0), (1, .ext (.dispatchers dId))]
          hp (rafMkCompanionHeap clsFlexSerFactory clsFlexSerCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flexibleCellStateSerializer_metroFactory_create_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 FlexibleCellStateSerializer_MetroFactory_create_prog
        (rafInitState [(0, .ext (.providerDisp dId))]
          hp (rafMkCompanionHeap clsFlexSerFactory clsFlexSerCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flexibleCellStateSerializer_metroFactory_newInstance_equiv (dId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 15 FlexibleCellStateSerializer_MetroFactory_newInstance_prog
        (rafInitState [(0, .ext (.dispatchers dId))]
          hp (rafMkCompanionHeap clsFlexSerFactory clsFlexSerCompanion)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flexibleCellStateSerializer_metroFactory_invoke_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsFlexSerFactory clsFlexSerCompanion
    let (fAddr, jh1) := jh0.allocFast (.instance clsFlexSerFactory [("dispatchers", .ext (.providerDisp dId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 25 FlexibleCellStateSerializer_MetroFactory_invoke_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flexibleCellStateSerializer_metroFactory_invoke_bridge_equiv (dId : Nat) (hp : RafHeap) :
    let jh0 := rafMkCompanionHeap clsFlexSerFactory clsFlexSerCompanion
    let (fAddr, jh1) := jh0.allocFast (.instance clsFlexSerFactory [("dispatchers", .ext (.providerDisp dId))])
    ∃ endSt,
      Jvm.runJvmRes rafDispatchHooks 10 FlexibleCellStateSerializer_MetroFactory_invoke_1_prog
        (rafInitState [(0, .heapRef fAddr)] hp jh1) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dId)) := by
  dsimp only [rafMkCompanionHeap]; jvm_to_fast
  · dsimp only [rafInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 5. `ConfigurableGameOfLifeAlgorithmBindings` & `$DefaultImpls` (4 methods) -/

theorem configurableGameOfLifeAlgorithmBindings_getBind_throws (bId aId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers rafBaseHooks [] (fun _ _ => none) 20
        ConfigurableGameOfLifeAlgorithmBindings_getBind_prog
        (rafInitState [(0, .ext (.bindings bId)), (1, .ext (.configurableAlg aId))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "java/lang/IllegalStateException" [("message", .str "Never called")]) :=
  ⟨_, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithmBindings_access_getBind_throws (bId aId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers rafBaseHooks [] rafBindingsExStep 20
        ConfigurableGameOfLifeAlgorithmBindings_access_getBind_jd_prog
        (rafInitState [(0, .ext (.bindings bId)), (1, .ext (.configurableAlg aId))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "java/lang/IllegalStateException" [("message", .str "Never called")]) :=
  ⟨_, rfl, rfl⟩

theorem configurableGameOfLifeAlgorithmBindings_defaultImpls_getBind_throws (bId aId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers rafBaseHooks [] rafBindingsExStep 20
        ConfigurableGameOfLifeAlgorithmBindings_DefaultImpls_getBind_prog
        (rafInitState [(0, .ext (.bindings bId)), (1, .ext (.configurableAlg aId))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance "java/lang/IllegalStateException" [("message", .str "Never called")]) :=
  ⟨_, rfl, rfl⟩

/-- Normal delegation hooks for `ConfigurableGameOfLifeAlgorithmBindings` bridge methods. -/
private def rafBindingsReturnHooks : Jvm.JvmHooks RafExt RafHeap :=
  { rafBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings" =>
        match method, desc, st.stack with
        | "getBind",
            "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;",
            alg :: _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := alg :: rest })
        | _, _, _ => rafBaseStepInvokeSpecial st cls method desc
      | _ => rafBaseStepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings" =>
        match method, desc, st.stack with
        | "access$getBind$jd",
            "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings;Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;",
            alg :: b :: rest =>
          match Jvm.runJvmRes
            { rafBaseHooks with
              stepInvokeSpecial := fun st' c' m' d' =>
                match c' with
                | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithmBindings" =>
                  match m', d', st'.stack with
                  | "getBind",
                      "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;",
                      a' :: _ :: r' =>
                    .inl (some { st' with pc := st'.pc + 1, stack := a' :: r' })
                  | _, _, _ => rafBaseStepInvokeSpecial st' c' m' d'
                | _ => rafBaseStepInvokeSpecial st' c' m' d' }
            15 ConfigurableGameOfLifeAlgorithmBindings_access_getBind_jd_prog
            (rafInitState [(0, b), (1, alg)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _ => rafBaseHooks.stepInvokeStatic st cls method desc
      | _ => rafBaseHooks.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero rafBindingsReturnHooks := ⟨rfl⟩

theorem configurableGameOfLifeAlgorithmBindings_access_getBind_delegates (bId aId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafBindingsReturnHooks 15
        ConfigurableGameOfLifeAlgorithmBindings_access_getBind_jd_prog
        (rafInitState [(0, .ext (.bindings bId)), (1, .ext (.configurableAlg aId))] hp {}) =
        some (.ext (.configurableAlg aId), endSt) := by
  jvm_prove

theorem configurableGameOfLifeAlgorithmBindings_defaultImpls_getBind_delegates (bId aId : Nat) (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafBindingsReturnHooks 20
        ConfigurableGameOfLifeAlgorithmBindings_DefaultImpls_getBind_prog
        (rafInitState [(0, .ext (.bindings bId)), (1, .ext (.configurableAlg aId))] hp {}) =
        some (.ext (.configurableAlg aId), endSt) := by
  jvm_prove

theorem configurableGameOfLifeAlgorithmBindings_defaultImpls_annotations_equiv (hp : RafHeap) :
    ∃ endSt,
      Jvm.runJvmRes rafBaseHooks 5
        ConfigurableGameOfLifeAlgorithmBindings_DefaultImpls_getBind_annotations_prog
        (rafInitState [] hp {}) = some (.unit, endSt) := by
  jvm_prove

end Algorithm.KotlinJvmVerification
