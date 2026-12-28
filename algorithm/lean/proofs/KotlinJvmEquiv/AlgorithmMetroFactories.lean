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
# JVM Bytecode Equivalence Proofs for Algorithm `$MetroFactory` Classes

Formally verifies all 6 compiled algorithm Metro DI factory classes (45 methods total):
- `FlatLeanHashLifeAlgorithm$MetroFactory` & `$Companion` (15 methods)
- `HashLifeAlgorithm$MetroFactory` & `$Companion` (15 methods)
- `LeanHashLifeAlgorithm$MetroFactory` & `$Companion` (15 methods)

Includes full symbolic verification of `create$default` and `newInstance$default` across all
default-argument bitmasks, plus end-to-end lifecycle theorems (`<clinit>` → `create$default` with
mask `12` → `invoke()`) executing the real lifted default-value lambda bytecode (`14`/`18` and
`256`/`1024`).
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 4000

/-! ### Domain Semantics & 2-Level Hook Dispatchers -/

/-- Extension values for algorithm `$MetroFactory` bytecode verification. -/
private inductive AmfExt where
  | dispatchers (id : Nat)
  | tracer (id : Nat)
  | boxedInt (v : UInt32)
  | providerDisp (id : Nat)
  | providerTracer (id : Nat)
  | providerInt (v : UInt32)
  | lambdaFn0 (target : String)
  | lambdaProvider (target : String)
  deriving Repr, Inhabited

/-- Auxiliary heap state for algorithm `$MetroFactory` proofs. -/
private structure AmfHeap where
  dummy : Unit := ()
  deriving Repr, Inhabited

private abbrev AmfVal := Jvm.JvmVal AmfExt
private abbrev AmfState := Jvm.JvmState AmfExt AmfHeap

private def amfInitState (slots : List (Nat × AmfVal))
    (hp : AmfHeap := {}) (jh : Jvm.JvmHeap AmfExt := {}) : AmfState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def clsFlatAlg : String :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
private def clsFlatFactory : String :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory"
private def clsFlatCompanion : String :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion"

private def clsHashAlg : String :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
private def clsHashFactory : String :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory"
private def clsHashCompanion : String :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion"

private def clsLeanAlg : String :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm"
private def clsLeanFactory : String :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory"
private def clsLeanCompanion : String :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion"

private def flatLambda0Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion.create$lambda$0:()I"
private def flatLambda1Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion.create$lambda$1:()I"
private def hashLambda0Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion.create$lambda$0:()I"
private def hashLambda1Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion.create$lambda$1:()I"
private def leanLambda0Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion.create$lambda$0:()I"
private def leanLambda1Target : String :=
  "REF_invokeStatic com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion.create$lambda$1:()I"

private def amfIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/internal/Factory"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory",
      "dev/zacsweers/metro/Provider"
  | "dev/zacsweers/metro/LambdaProvider", "dev/zacsweers/metro/Provider" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def amfCheckInstanceOf (cls : String) (v : AmfVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
    | "androidx/tracing/Tracer", .tracer _ => true
    | "java/lang/Number", .boxedInt _ => true
    | "java/lang/Integer", .boxedInt _ => true
    | "dev/zacsweers/metro/Provider", .providerDisp _ => true
    | "dev/zacsweers/metro/Provider", .providerTracer _ => true
    | "dev/zacsweers/metro/Provider", .providerInt _ => true
    | "dev/zacsweers/metro/Provider", .lambdaProvider _ => true
    | "dev/zacsweers/metro/LambdaProvider", .lambdaProvider _ => true
    | "kotlin/jvm/functions/Function0", .lambdaFn0 _ => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

private def amfCheckCast (cls : String) (v : AmfVal) : Option AmfVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => some (.ext ext)
    | "androidx/tracing/Tracer", .tracer _ => some (.ext ext)
    | "java/lang/Number", .boxedInt _ => some (.ext ext)
    | "java/lang/Integer", .boxedInt _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerDisp _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerTracer _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .providerInt _ => some (.ext ext)
    | "dev/zacsweers/metro/Provider", .lambdaProvider _ => some (.ext ext)
    | "dev/zacsweers/metro/LambdaProvider", .lambdaProvider _ => some (.ext ext)
    | "kotlin/jvm/functions/Function0", .lambdaFn0 _ => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

/-- Pure hooks used to execute the constant-returning `create$lambda$*` bytecode bodies. -/
private def amfLambdaHooks : Jvm.JvmHooks AmfExt AmfHeap where
  isSubtypeOf := amfIsSubtypeOf
  checkInstanceOf := amfCheckInstanceOf
  checkCast := amfCheckCast

/-- Executes the lifted `create$lambda$*` bytecode for a `LambdaProvider` target and boxes its
returned `Int` as `.ext (.boxedInt v)`. -/
private def amfEvalLambdaProvider (target : String) (st : AmfState) : Option (AmfVal × AmfState) :=
  let prog? : Option (List Jvm.JvmInstr) :=
    if target == flatLambda0Target then
      some FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_0_prog
    else if target == flatLambda1Target then
      some FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_1_prog
    else if target == hashLambda0Target then
      some HashLifeAlgorithm_MetroFactory_Companion_create_lambda_0_prog
    else if target == hashLambda1Target then
      some HashLifeAlgorithm_MetroFactory_Companion_create_lambda_1_prog
    else if target == leanLambda0Target then
      some LeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_0_prog
    else if target == leanLambda1Target then
      some LeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_1_prog
    else
      none
  match prog? with
  | some prog =>
    match Jvm.runJvmRes amfLambdaHooks 10 prog (amfInitState [] st.heap st.jvmHeap) with
    | some (.i32 v, endSt) => some (.ext (.boxedInt v), endSt)
    | _ => none
  | none => none

/-- 2-level base `invokespecial` dispatcher (`Object.<init>` and the 3 concrete algorithm `<init>`). -/
private def amfBaseStepInvokeSpecial (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)V",
        maxPow2 :: initPow2 :: tracer :: disp :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, initPow2.asI32?, maxPow2.asI32? with
      | some (.instance "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" _),
          some ip, some mp =>
        let h' := st.jvmHeap.setFast addr
          (.instance clsFlatAlg
            [("dispatchers", disp), ("tracer", tracer),
             ("initialCapacityPow2", .i32 ip), ("maxCapacityPow2", .i32 mp)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)V",
        leafCap :: macroCap :: tracer :: disp :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, macroCap.asI32?, leafCap.asI32? with
      | some (.instance "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" _),
          some mc, some lc =>
        let h' := st.jvmHeap.setFast addr
          (.instance clsHashAlg
            [("dispatchers", disp), ("tracer", tracer),
             ("generationsToCacheInMacroCellMaps", .i32 mc),
             ("generationsToCacheInLeafNodeMap", .i32 lc)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)V",
        leafCap :: macroCap :: tracer :: disp :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, macroCap.asI32?, leafCap.asI32? with
      | some (.instance "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" _),
          some mc, some lc =>
        let h' := st.jvmHeap.setFast addr
          (.instance clsLeanAlg
            [("dispatchers", disp), ("tracer", tracer),
             ("generationsToCacheInMacroCellMaps", .i32 mc),
             ("generationsToCacheInLeafNodeMap", .i32 lc)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _, _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level base `invokestatic` dispatcher (`dev/zacsweers/metro/LambdaProvider` inline wrapper). -/
private def amfBaseStepInvokeStatic (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "dev/zacsweers/metro/LambdaProvider" =>
    match method, desc, st.stack with
    | "constructor-impl",
        "(Lkotlin/jvm/functions/Function0;)Lkotlin/jvm/functions/Function0;",
        .ext (.lambdaFn0 target) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaFn0 target) :: rest })
    | "box-impl",
        "(Lkotlin/jvm/functions/Function0;)Ldev/zacsweers/metro/LambdaProvider;",
        .ext (.lambdaFn0 target) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaProvider target) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level base `invokevirtual` dispatcher (`java/lang/Number.intValue`). -/
private def amfBaseStepInvokeVirtual (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "java/lang/Number" =>
    match method, desc, st.stack with
    | "intValue", "()I", .ext (.boxedInt v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level base `invokeinterface` dispatcher (`dev/zacsweers/metro/Provider.invoke`). -/
private def amfBaseStepInvokeInterface (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "dev/zacsweers/metro/Provider" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.providerDisp id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.dispatchers id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerTracer id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.tracer id) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.providerInt v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedInt v) :: rest })
    | "invoke", "()Ljava/lang/Object;", .ext (.lambdaProvider target) :: rest =>
      match amfEvalLambdaProvider target st with
      | some (boxed, endSt) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := boxed :: rest
          heap := endSt.heap
          jvmHeap := endSt.jvmHeap
        })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Base `invokedynamic` dispatcher for zero-capture `LambdaMetafactory` `Function0` lambdas. -/
private def amfBaseStepInvokeDynamic (st : AmfState) (bsmKind bsmArg desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match bsmKind, desc with
  | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function0;" =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambdaFn0 bsmArg) :: st.stack })
  | _, _ => .inr none

/-- Layer-0 base hooks for algorithm `$MetroFactory` classes. -/
private def amfBaseHooks : Jvm.JvmHooks AmfExt AmfHeap where
  isSubtypeOf := amfIsSubtypeOf
  checkInstanceOf := amfCheckInstanceOf
  checkCast := amfCheckCast
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := amfBaseStepInvokeSpecial
  stepInvokeStatic := amfBaseStepInvokeStatic
  stepInvokeVirtual := amfBaseStepInvokeVirtual
  stepInvokeInterface := amfBaseStepInvokeInterface
  stepInvokeDynamic := amfBaseStepInvokeDynamic

/-- Layer-1 `invokespecial` dispatcher delegating primary `<init>` of all 6 factory/companion
classes to their real lifted bytecode. -/
private def amfLayer1StepInvokeSpecial (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfBaseHooks 20 FlatLeanHashLifeAlgorithm_MetroFactory_init_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes amfBaseHooks 10 FlatLeanHashLifeAlgorithm_MetroFactory_Companion_init_prog
          (amfInitState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfBaseHooks 20 HashLifeAlgorithm_MetroFactory_init_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes amfBaseHooks 10 HashLifeAlgorithm_MetroFactory_Companion_init_prog
          (amfInitState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfBaseHooks 20 LeanHashLifeAlgorithm_MetroFactory_init_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes amfBaseHooks 10 LeanHashLifeAlgorithm_MetroFactory_Companion_init_prog
          (amfInitState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => amfBaseStepInvokeSpecial st cls method desc

private def amfLayer1Hooks : Jvm.JvmHooks AmfExt AmfHeap :=
  { amfBaseHooks with stepInvokeSpecial := amfLayer1StepInvokeSpecial }

/-- Layer-2 `invokespecial` dispatcher delegating synthetic `(..., DefaultConstructorMarker)V`
constructors of all 6 classes to their real lifted bytecode. -/
private def amfLayer2StepInvokeSpecial (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer1Hooks 15 FlatLeanHashLifeAlgorithm_MetroFactory_init_1_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, marker)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => amfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes amfLayer1Hooks 15 FlatLeanHashLifeAlgorithm_MetroFactory_Companion_init_1_prog
          (amfInitState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => amfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer1Hooks 15 HashLifeAlgorithm_MetroFactory_init_1_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, marker)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => amfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes amfLayer1Hooks 15 HashLifeAlgorithm_MetroFactory_Companion_init_1_prog
          (amfInitState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => amfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer1Hooks 15 LeanHashLifeAlgorithm_MetroFactory_init_1_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, marker)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => amfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes amfLayer1Hooks 15 LeanHashLifeAlgorithm_MetroFactory_Companion_init_1_prog
          (amfInitState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => amfLayer1StepInvokeSpecial st cls method desc
  | _ => amfLayer1StepInvokeSpecial st cls method desc

private def amfLayer2Hooks : Jvm.JvmHooks AmfExt AmfHeap :=
  { amfLayer1Hooks with stepInvokeSpecial := amfLayer2StepInvokeSpecial }

/-- Layer-3 `invokevirtual` dispatcher delegating `Companion.create` and `Companion.newInstance`
of all 3 `$MetroFactory$Companion` classes to their real lifted bytecode. -/
private def amfLayer3StepInvokeVirtual (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory;",
        p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer2Hooks 30
          FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;",
        a4 :: a3 :: a2 :: a1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer2Hooks 25
          FlatLeanHashLifeAlgorithm_MetroFactory_Companion_newInstance_prog
          (amfInitState [(0, self), (1, a1), (2, a2), (3, a3), (4, a4)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory;",
        p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer2Hooks 30
          HashLifeAlgorithm_MetroFactory_Companion_create_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;",
        a4 :: a3 :: a2 :: a1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer2Hooks 25
          HashLifeAlgorithm_MetroFactory_Companion_newInstance_prog
          (amfInitState [(0, self), (1, a1), (2, a2), (3, a3), (4, a4)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory;",
        p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer2Hooks 30
          LeanHashLifeAlgorithm_MetroFactory_Companion_create_prog
          (amfInitState [(0, self), (1, p1), (2, p2), (3, p3), (4, p4)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;",
        a4 :: a3 :: a2 :: a1 :: self :: rest =>
      match Jvm.runJvmRes amfLayer2Hooks 25
          LeanHashLifeAlgorithm_MetroFactory_Companion_newInstance_prog
          (amfInitState [(0, self), (1, a1), (2, a2), (3, a3), (4, a4)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => amfBaseStepInvokeVirtual st cls method desc

private def amfLayer3Hooks : Jvm.JvmHooks AmfExt AmfHeap :=
  { amfLayer2Hooks with stepInvokeVirtual := amfLayer3StepInvokeVirtual }

/-- Full intra-module dispatch hooks delegating bridge `MetroFactory.invoke()Ljava/lang/Object;`
to the real lifted `MetroFactory.invoke()L...Algorithm;` bytecode. -/
private def amfDispatchStepInvokeVirtual (st : AmfState) (cls method desc : String) :
    Sum (Option AmfState) (Option AmfVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;", self :: rest =>
      match Jvm.runJvmRes amfLayer3Hooks 30 FlatLeanHashLifeAlgorithm_MetroFactory_invoke_prog
          (amfInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;", self :: rest =>
      match Jvm.runJvmRes amfLayer3Hooks 30 HashLifeAlgorithm_MetroFactory_invoke_prog
          (amfInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;", self :: rest =>
      match Jvm.runJvmRes amfLayer3Hooks 30 LeanHashLifeAlgorithm_MetroFactory_invoke_prog
          (amfInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => amfLayer3StepInvokeVirtual st cls method desc

private def amfDispatchHooks : Jvm.JvmHooks AmfExt AmfHeap :=
  { amfLayer3Hooks with stepInvokeVirtual := amfDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero amfLambdaHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero amfBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero amfLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero amfLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero amfLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero amfDispatchHooks := ⟨rfl⟩

/-- Canonical heap with `Companion` initialized at addr 0 and stored in `factoryCls.Companion`. -/
private def amfMkCompanionHeap (factoryCls companionCls : String) : Jvm.JvmHeap AmfExt :=
  let (cAddr, jh1) := ({} : Jvm.JvmHeap AmfExt).allocFast (.instance companionCls [])
  jh1.setStatic factoryCls "Companion" (.heapRef cAddr)

/-- Helper theorem for symbolic `ifeq` stepping under `Jvm.runJvmResFast`. -/
private theorem amfRunJvmResFast_ifeq_i32 {hooks : Jvm.JvmHooks AmfExt AmfHeap}
    {fuel pc target : Nat} {prog restInstrs : List Jvm.JvmInstr}
    {x : UInt32} {stkRest : List AmfVal} {locs : Nat → AmfVal}
    {jh : Jvm.JvmHeap AmfExt} {hp : AmfHeap}
    (hzero : hooks.isZero? (.i32 x) = some (x == 0) := by rfl) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.ifeq target :: restInstrs)
      ⟨pc, .i32 x :: stkRest, locs, jh, hp⟩ =
    if x == 0 then
      Jvm.runJvmResFast hooks fuel prog target (prog.drop target) ⟨target, stkRest, locs, jh, hp⟩
    else
      Jvm.runJvmResFast hooks fuel prog (pc + 1) restInstrs ⟨pc + 1, stkRest, locs, jh, hp⟩ := by
  cases hx : (x == 0) <;> simp [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch, hzero, hx]

/-! ### 1. `FlatLeanHashLifeAlgorithm$MetroFactory` & `$Companion` (15 methods) -/

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_init_equiv (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsFlatCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10 FlatLeanHashLifeAlgorithm_MetroFactory_Companion_init_prog
        (amfInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_init_marker_equiv (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsFlatCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 15 FlatLeanHashLifeAlgorithm_MetroFactory_Companion_init_1_prog
        (amfInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_create_lambda_0_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10
        FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_0_prog
        (amfInitState [] hp {}) = some (.i32 14, endSt) := by
  jvm_prove

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_create_lambda_1_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10
        FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_1_prog
        (amfInitState [] hp {}) = some (.i32 18, endSt) := by
  jvm_prove

theorem flatLeanHashLifeAlgorithm_metroFactory_init_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsFlatFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 20 FlatLeanHashLifeAlgorithm_MetroFactory_init_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt initPow2)), (4, .ext (.providerInt maxPow2))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initialCapacityPow2" = some (.ext (.providerInt initPow2)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxCapacityPow2" = some (.ext (.providerInt maxPow2)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_init_marker_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsFlatFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 FlatLeanHashLifeAlgorithm_MetroFactory_init_1_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt initPow2)), (4, .ext (.providerInt maxPow2)), (5, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initialCapacityPow2" = some (.ext (.providerInt initPow2)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxCapacityPow2" = some (.ext (.providerInt maxPow2)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_clinit_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 FlatLeanHashLifeAlgorithm_MetroFactory_clinit_prog
        (amfInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFlatFactory "Companion" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_create_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt initPow2)), (4, .ext (.providerInt maxPow2))]
          hp (amfMkCompanionHeap clsFlatFactory clsFlatCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacityPow2" = some (.ext (.providerInt initPow2)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "maxCapacityPow2" = some (.ext (.providerInt maxPow2)) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_create_default_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 mask : UInt32) (hp : AmfHeap) :
    let expInit : AmfVal :=
      if (mask &&& 4) == 0 then .ext (.providerInt initPow2)
      else .ext (.lambdaProvider flatLambda0Target)
    let expMax : AmfVal :=
      if (mask &&& 8) == 0 then .ext (.providerInt maxPow2)
      else .ext (.lambdaProvider flatLambda1Target)
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 60
        FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt initPow2)), (4, .ext (.providerInt maxPow2)),
           (5, .i32 mask), (6, .null)]
          hp (amfMkCompanionHeap clsFlatFactory clsFlatCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacityPow2" = some expInit ∧
      endSt.jvmHeap.readField? (.heapRef 1) "maxCapacityPow2" = some expMax := by
  dsimp only
  dsimp only [amfMkCompanionHeap]
  cases h4 : ((mask &&& (4 : UInt32)) == 0) <;> cases h8 : ((mask &&& (8 : UInt32)) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 15
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 15
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_newInstance_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 25
        FlatLeanHashLifeAlgorithm_MetroFactory_Companion_newInstance_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dispId)), (2, .ext (.tracer tracerId)),
           (3, .i32 initPow2), (4, .i32 maxPow2)]
          hp (amfMkCompanionHeap clsFlatFactory clsFlatCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacityPow2" = some (.i32 initPow2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "maxCapacityPow2" = some (.i32 maxPow2) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_companion_newInstance_default_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 mask : UInt32) (hp : AmfHeap) :
    let expInit : UInt32 := if (mask &&& 4) == 0 then initPow2 else 14
    let expMax : UInt32 := if (mask &&& 8) == 0 then maxPow2 else 18
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30
        FlatLeanHashLifeAlgorithm_MetroFactory_Companion_newInstance_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dispId)), (2, .ext (.tracer tracerId)),
           (3, .i32 initPow2), (4, .i32 maxPow2), (5, .i32 mask), (6, .null)]
          hp (amfMkCompanionHeap clsFlatFactory clsFlatCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacityPow2" = some (.i32 expInit) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "maxCapacityPow2" = some (.i32 expMax) := by
  dsimp only
  dsimp only [amfMkCompanionHeap]
  cases h4 : ((mask &&& (4 : UInt32)) == 0) <;> cases h8 : ((mask &&& (8 : UInt32)) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 5
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 5
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_create_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 FlatLeanHashLifeAlgorithm_MetroFactory_create_prog
        (amfInitState
          [(0, .ext (.providerDisp dispId)), (1, .ext (.providerTracer tracerId)),
           (2, .ext (.providerInt initPow2)), (3, .ext (.providerInt maxPow2))]
          hp (amfMkCompanionHeap clsFlatFactory clsFlatCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacityPow2" = some (.ext (.providerInt initPow2)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "maxCapacityPow2" = some (.ext (.providerInt maxPow2)) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_newInstance_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 FlatLeanHashLifeAlgorithm_MetroFactory_newInstance_prog
        (amfInitState
          [(0, .ext (.dispatchers dispId)), (1, .ext (.tracer tracerId)),
           (2, .i32 initPow2), (3, .i32 maxPow2)]
          hp (amfMkCompanionHeap clsFlatFactory clsFlatCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "initialCapacityPow2" = some (.i32 initPow2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "maxCapacityPow2" = some (.i32 maxPow2) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_invoke_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    let jh0 := ((amfMkCompanionHeap clsFlatFactory clsFlatCompanion).allocFast
      (.instance clsFlatFactory
        [("dispatchers", .ext (.providerDisp dispId)),
         ("tracer", .ext (.providerTracer tracerId)),
         ("initialCapacityPow2", .ext (.providerInt initPow2)),
         ("maxCapacityPow2", .ext (.providerInt maxPow2))])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 FlatLeanHashLifeAlgorithm_MetroFactory_invoke_prog
        (amfInitState [(0, .heapRef 1)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "initialCapacityPow2" = some (.i32 initPow2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "maxCapacityPow2" = some (.i32 maxPow2) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem flatLeanHashLifeAlgorithm_metroFactory_invokeBridge_equiv
    (dispId tracerId : Nat) (initPow2 maxPow2 : UInt32) (hp : AmfHeap) :
    let jh0 := ((amfMkCompanionHeap clsFlatFactory clsFlatCompanion).allocFast
      (.instance clsFlatFactory
        [("dispatchers", .ext (.providerDisp dispId)),
         ("tracer", .ext (.providerTracer tracerId)),
         ("initialCapacityPow2", .ext (.providerInt initPow2)),
         ("maxCapacityPow2", .ext (.providerInt maxPow2))])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 FlatLeanHashLifeAlgorithm_MetroFactory_invoke_1_prog
        (amfInitState [(0, .heapRef 1)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "initialCapacityPow2" = some (.i32 initPow2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "maxCapacityPow2" = some (.i32 maxPow2) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- End-to-end lifecycle for `FlatLeanHashLifeAlgorithm$MetroFactory`:
`<clinit>` → `Companion.create$default(..., mask = 12)` → `invoke()` executes the real lifted
default lambdas (`14`, `18`) and constructs `FlatLeanHashLifeAlgorithm(disp, tracer, 14, 18)`. -/
theorem flatLeanHashLifeAlgorithm_metroFactory_end_to_end_default_sound
    (dispId tracerId : Nat) (hp : AmfHeap) :
    ∃ s1 s2 s3,
      Jvm.runJvmRes amfDispatchHooks 20 FlatLeanHashLifeAlgorithm_MetroFactory_clinit_prog
        (amfInitState [] hp {}) = some (.unit, s1) ∧
      Jvm.runJvmRes amfDispatchHooks 60
        FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .null), (4, .null), (5, .i32 12), (6, .null)]
          s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      Jvm.runJvmRes amfDispatchHooks 30 FlatLeanHashLifeAlgorithm_MetroFactory_invoke_prog
        (amfInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "initialCapacityPow2" = some (.i32 14) ∧
      s3.jvmHeap.readField? (.heapRef 2) "maxCapacityPow2" = some (.i32 18) := by
  have h1 : ∃ s1, Jvm.runJvmRes amfDispatchHooks 20
      FlatLeanHashLifeAlgorithm_MetroFactory_clinit_prog
      (amfInitState [] hp {}) = some (.unit, s1) ∧
      s1.jvmHeap = amfMkCompanionHeap clsFlatFactory clsFlatCompanion ∧ s1.heap = hp := by
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h1 with ⟨s1, hs1, hjh1, hhp1⟩
  have h2 : ∃ s2, Jvm.runJvmRes amfDispatchHooks 60
      FlatLeanHashLifeAlgorithm_MetroFactory_Companion_create_default_prog
      (amfInitState
        [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
         (3, .null), (4, .null), (5, .i32 12), (6, .null)]
        s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      s2.jvmHeap = ((amfMkCompanionHeap clsFlatFactory clsFlatCompanion).allocFast
        (.instance clsFlatFactory
          [("maxCapacityPow2", .ext (.lambdaProvider flatLambda1Target)),
           ("initialCapacityPow2", .ext (.lambdaProvider flatLambda0Target)),
           ("tracer", .ext (.providerTracer tracerId)),
           ("dispatchers", .ext (.providerDisp dispId))])).2 ∧
      s2.heap = hp := by
    rw [hjh1, hhp1]
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h2 with ⟨s2, hs2, hjh2, hhp2⟩
  have h3 : ∃ s3, Jvm.runJvmRes amfDispatchHooks 30
      FlatLeanHashLifeAlgorithm_MetroFactory_invoke_prog
      (amfInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "initialCapacityPow2" = some (.i32 14) ∧
      s3.jvmHeap.readField? (.heapRef 2) "maxCapacityPow2" = some (.i32 18) := by
    rw [hjh2, hhp2]
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  rcases h3 with ⟨s3, hs3, hD, hT, hI, hM⟩
  exact ⟨s1, s2, s3, hs1, hs2, hs3, hD, hT, hI, hM⟩

/-! ### 2. `HashLifeAlgorithm$MetroFactory` & `$Companion` (15 methods) -/

theorem hashLifeAlgorithm_metroFactory_companion_init_equiv (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsHashCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10 HashLifeAlgorithm_MetroFactory_Companion_init_prog
        (amfInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem hashLifeAlgorithm_metroFactory_companion_init_marker_equiv (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsHashCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 15 HashLifeAlgorithm_MetroFactory_Companion_init_1_prog
        (amfInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem hashLifeAlgorithm_metroFactory_companion_create_lambda_0_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10
        HashLifeAlgorithm_MetroFactory_Companion_create_lambda_0_prog
        (amfInitState [] hp {}) = some (.i32 256, endSt) := by
  jvm_prove

theorem hashLifeAlgorithm_metroFactory_companion_create_lambda_1_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10
        HashLifeAlgorithm_MetroFactory_Companion_create_lambda_1_prog
        (amfInitState [] hp {}) = some (.i32 1024, endSt) := by
  jvm_prove

theorem hashLifeAlgorithm_metroFactory_init_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsHashFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 20 HashLifeAlgorithm_MetroFactory_init_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_init_marker_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsHashFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 HashLifeAlgorithm_MetroFactory_init_1_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap)), (5, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_clinit_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 HashLifeAlgorithm_MetroFactory_clinit_prog
        (amfInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsHashFactory "Companion" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem hashLifeAlgorithm_metroFactory_companion_create_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 HashLifeAlgorithm_MetroFactory_Companion_create_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap))]
          hp (amfMkCompanionHeap clsHashFactory clsHashCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_companion_create_default_equiv
    (dispId tracerId : Nat) (macroCap leafCap mask : UInt32) (hp : AmfHeap) :
    let expMacro : AmfVal :=
      if (mask &&& 4) == 0 then .ext (.providerInt macroCap)
      else .ext (.lambdaProvider hashLambda0Target)
    let expLeaf : AmfVal :=
      if (mask &&& 8) == 0 then .ext (.providerInt leafCap)
      else .ext (.lambdaProvider hashLambda1Target)
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 60
        HashLifeAlgorithm_MetroFactory_Companion_create_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap)),
           (5, .i32 mask), (6, .null)]
          hp (amfMkCompanionHeap clsHashFactory clsHashCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" = some expMacro ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" = some expLeaf := by
  dsimp only
  dsimp only [amfMkCompanionHeap]
  cases h4 : ((mask &&& (4 : UInt32)) == 0) <;> cases h8 : ((mask &&& (8 : UInt32)) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 15
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 15
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_companion_newInstance_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 25
        HashLifeAlgorithm_MetroFactory_Companion_newInstance_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dispId)), (2, .ext (.tracer tracerId)),
           (3, .i32 macroCap), (4, .i32 leafCap)]
          hp (amfMkCompanionHeap clsHashFactory clsHashCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_companion_newInstance_default_equiv
    (dispId tracerId : Nat) (macroCap leafCap mask : UInt32) (hp : AmfHeap) :
    let expMacro : UInt32 := if (mask &&& 4) == 0 then macroCap else 256
    let expLeaf : UInt32 := if (mask &&& 8) == 0 then leafCap else 1024
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30
        HashLifeAlgorithm_MetroFactory_Companion_newInstance_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dispId)), (2, .ext (.tracer tracerId)),
           (3, .i32 macroCap), (4, .i32 leafCap), (5, .i32 mask), (6, .null)]
          hp (amfMkCompanionHeap clsHashFactory clsHashCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.i32 expMacro) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.i32 expLeaf) := by
  dsimp only
  dsimp only [amfMkCompanionHeap]
  cases h4 : ((mask &&& (4 : UInt32)) == 0) <;> cases h8 : ((mask &&& (8 : UInt32)) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 5
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 5
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_create_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 HashLifeAlgorithm_MetroFactory_create_prog
        (amfInitState
          [(0, .ext (.providerDisp dispId)), (1, .ext (.providerTracer tracerId)),
           (2, .ext (.providerInt macroCap)), (3, .ext (.providerInt leafCap))]
          hp (amfMkCompanionHeap clsHashFactory clsHashCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_newInstance_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 HashLifeAlgorithm_MetroFactory_newInstance_prog
        (amfInitState
          [(0, .ext (.dispatchers dispId)), (1, .ext (.tracer tracerId)),
           (2, .i32 macroCap), (3, .i32 leafCap)]
          hp (amfMkCompanionHeap clsHashFactory clsHashCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_invoke_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := ((amfMkCompanionHeap clsHashFactory clsHashCompanion).allocFast
      (.instance clsHashFactory
        [("dispatchers", .ext (.providerDisp dispId)),
         ("tracer", .ext (.providerTracer tracerId)),
         ("generationsToCacheInMacroCellMaps", .ext (.providerInt macroCap)),
         ("generationsToCacheInLeafNodeMap", .ext (.providerInt leafCap))])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 HashLifeAlgorithm_MetroFactory_invoke_prog
        (amfInitState [(0, .heapRef 1)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem hashLifeAlgorithm_metroFactory_invokeBridge_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := ((amfMkCompanionHeap clsHashFactory clsHashCompanion).allocFast
      (.instance clsHashFactory
        [("dispatchers", .ext (.providerDisp dispId)),
         ("tracer", .ext (.providerTracer tracerId)),
         ("generationsToCacheInMacroCellMaps", .ext (.providerInt macroCap)),
         ("generationsToCacheInLeafNodeMap", .ext (.providerInt leafCap))])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 HashLifeAlgorithm_MetroFactory_invoke_1_prog
        (amfInitState [(0, .heapRef 1)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- End-to-end lifecycle for `HashLifeAlgorithm$MetroFactory`:
`<clinit>` → `Companion.create$default(..., mask = 12)` → `invoke()` executes the real lifted
default lambdas (`256`, `1024`) and constructs `HashLifeAlgorithm(disp, tracer, 256, 1024)`. -/
theorem hashLifeAlgorithm_metroFactory_end_to_end_default_sound
    (dispId tracerId : Nat) (hp : AmfHeap) :
    ∃ s1 s2 s3,
      Jvm.runJvmRes amfDispatchHooks 20 HashLifeAlgorithm_MetroFactory_clinit_prog
        (amfInitState [] hp {}) = some (.unit, s1) ∧
      Jvm.runJvmRes amfDispatchHooks 60
        HashLifeAlgorithm_MetroFactory_Companion_create_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .null), (4, .null), (5, .i32 12), (6, .null)]
          s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      Jvm.runJvmRes amfDispatchHooks 30 HashLifeAlgorithm_MetroFactory_invoke_prog
        (amfInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" = some (.i32 256) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" = some (.i32 1024) := by
  have h1 : ∃ s1, Jvm.runJvmRes amfDispatchHooks 20
      HashLifeAlgorithm_MetroFactory_clinit_prog
      (amfInitState [] hp {}) = some (.unit, s1) ∧
      s1.jvmHeap = amfMkCompanionHeap clsHashFactory clsHashCompanion ∧ s1.heap = hp := by
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h1 with ⟨s1, hs1, hjh1, hhp1⟩
  have h2 : ∃ s2, Jvm.runJvmRes amfDispatchHooks 60
      HashLifeAlgorithm_MetroFactory_Companion_create_default_prog
      (amfInitState
        [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
         (3, .null), (4, .null), (5, .i32 12), (6, .null)]
        s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      s2.jvmHeap = ((amfMkCompanionHeap clsHashFactory clsHashCompanion).allocFast
        (.instance clsHashFactory
          [("generationsToCacheInLeafNodeMap", .ext (.lambdaProvider hashLambda1Target)),
           ("generationsToCacheInMacroCellMaps", .ext (.lambdaProvider hashLambda0Target)),
           ("tracer", .ext (.providerTracer tracerId)),
           ("dispatchers", .ext (.providerDisp dispId))])).2 ∧
      s2.heap = hp := by
    rw [hjh1, hhp1]
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h2 with ⟨s2, hs2, hjh2, hhp2⟩
  have h3 : ∃ s3, Jvm.runJvmRes amfDispatchHooks 30
      HashLifeAlgorithm_MetroFactory_invoke_prog
      (amfInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" = some (.i32 256) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" = some (.i32 1024) := by
    rw [hjh2, hhp2]
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  rcases h3 with ⟨s3, hs3, hD, hT, hM, hL⟩
  exact ⟨s1, s2, s3, hs1, hs2, hs3, hD, hT, hM, hL⟩

/-! ### 3. `LeanHashLifeAlgorithm$MetroFactory` & `$Companion` (15 methods) -/

theorem leanHashLifeAlgorithm_metroFactory_companion_init_equiv (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsLeanCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10 LeanHashLifeAlgorithm_MetroFactory_Companion_init_prog
        (amfInitState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem leanHashLifeAlgorithm_metroFactory_companion_init_marker_equiv (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsLeanCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 15 LeanHashLifeAlgorithm_MetroFactory_Companion_init_1_prog
        (amfInitState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem leanHashLifeAlgorithm_metroFactory_companion_create_lambda_0_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10
        LeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_0_prog
        (amfInitState [] hp {}) = some (.i32 256, endSt) := by
  jvm_prove

theorem leanHashLifeAlgorithm_metroFactory_companion_create_lambda_1_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 10
        LeanHashLifeAlgorithm_MetroFactory_Companion_create_lambda_1_prog
        (amfInitState [] hp {}) = some (.i32 1024, endSt) := by
  jvm_prove

theorem leanHashLifeAlgorithm_metroFactory_init_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsLeanFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes amfBaseHooks 20 LeanHashLifeAlgorithm_MetroFactory_init_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_init_marker_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := (({} : Jvm.JvmHeap AmfExt).allocFast (.instance clsLeanFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 LeanHashLifeAlgorithm_MetroFactory_init_1_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap)), (5, .null)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_clinit_equiv (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 LeanHashLifeAlgorithm_MetroFactory_clinit_prog
        (amfInitState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLeanFactory "Companion" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem leanHashLifeAlgorithm_metroFactory_companion_create_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 LeanHashLifeAlgorithm_MetroFactory_Companion_create_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap))]
          hp (amfMkCompanionHeap clsLeanFactory clsLeanCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_companion_create_default_equiv
    (dispId tracerId : Nat) (macroCap leafCap mask : UInt32) (hp : AmfHeap) :
    let expMacro : AmfVal :=
      if (mask &&& 4) == 0 then .ext (.providerInt macroCap)
      else .ext (.lambdaProvider leanLambda0Target)
    let expLeaf : AmfVal :=
      if (mask &&& 8) == 0 then .ext (.providerInt leafCap)
      else .ext (.lambdaProvider leanLambda1Target)
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 60
        LeanHashLifeAlgorithm_MetroFactory_Companion_create_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .ext (.providerInt macroCap)), (4, .ext (.providerInt leafCap)),
           (5, .i32 mask), (6, .null)]
          hp (amfMkCompanionHeap clsLeanFactory clsLeanCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" = some expMacro ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" = some expLeaf := by
  dsimp only
  dsimp only [amfMkCompanionHeap]
  cases h4 : ((mask &&& (4 : UInt32)) == 0) <;> cases h8 : ((mask &&& (8 : UInt32)) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 15
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 15
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_companion_newInstance_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 25
        LeanHashLifeAlgorithm_MetroFactory_Companion_newInstance_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dispId)), (2, .ext (.tracer tracerId)),
           (3, .i32 macroCap), (4, .i32 leafCap)]
          hp (amfMkCompanionHeap clsLeanFactory clsLeanCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_companion_newInstance_default_equiv
    (dispId tracerId : Nat) (macroCap leafCap mask : UInt32) (hp : AmfHeap) :
    let expMacro : UInt32 := if (mask &&& 4) == 0 then macroCap else 256
    let expLeaf : UInt32 := if (mask &&& 8) == 0 then leafCap else 1024
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30
        LeanHashLifeAlgorithm_MetroFactory_Companion_newInstance_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dispId)), (2, .ext (.tracer tracerId)),
           (3, .i32 macroCap), (4, .i32 leafCap), (5, .i32 mask), (6, .null)]
          hp (amfMkCompanionHeap clsLeanFactory clsLeanCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.i32 expMacro) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.i32 expLeaf) := by
  dsimp only
  dsimp only [amfMkCompanionHeap]
  cases h4 : ((mask &&& (4 : UInt32)) == 0) <;> cases h8 : ((mask &&& (8 : UInt32)) == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 5
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, Bool.false_eq_true, ↓reduceIte]
      jvm_step_n 5
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h4, ↓reduceIte]
      jvm_step_n 3
      rw [amfRunJvmResFast_ifeq_i32]; simp only [h8, ↓reduceIte]
      jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_create_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 LeanHashLifeAlgorithm_MetroFactory_create_prog
        (amfInitState
          [(0, .ext (.providerDisp dispId)), (1, .ext (.providerTracer tracerId)),
           (2, .ext (.providerInt macroCap)), (3, .ext (.providerInt leafCap))]
          hp (amfMkCompanionHeap clsLeanFactory clsLeanCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.providerDisp dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.providerTracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.ext (.providerInt macroCap)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.ext (.providerInt leafCap)) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_newInstance_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 20 LeanHashLifeAlgorithm_MetroFactory_newInstance_prog
        (amfInitState
          [(0, .ext (.dispatchers dispId)), (1, .ext (.tracer tracerId)),
           (2, .i32 macroCap), (3, .i32 leafCap)]
          hp (amfMkCompanionHeap clsLeanFactory clsLeanCompanion)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_invoke_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := ((amfMkCompanionHeap clsLeanFactory clsLeanCompanion).allocFast
      (.instance clsLeanFactory
        [("dispatchers", .ext (.providerDisp dispId)),
         ("tracer", .ext (.providerTracer tracerId)),
         ("generationsToCacheInMacroCellMaps", .ext (.providerInt macroCap)),
         ("generationsToCacheInLeafNodeMap", .ext (.providerInt leafCap))])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 LeanHashLifeAlgorithm_MetroFactory_invoke_prog
        (amfInitState [(0, .heapRef 1)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem leanHashLifeAlgorithm_metroFactory_invokeBridge_equiv
    (dispId tracerId : Nat) (macroCap leafCap : UInt32) (hp : AmfHeap) :
    let jh0 := ((amfMkCompanionHeap clsLeanFactory clsLeanCompanion).allocFast
      (.instance clsLeanFactory
        [("dispatchers", .ext (.providerDisp dispId)),
         ("tracer", .ext (.providerTracer tracerId)),
         ("generationsToCacheInMacroCellMaps", .ext (.providerInt macroCap)),
         ("generationsToCacheInLeafNodeMap", .ext (.providerInt leafCap))])).2
    ∃ endSt,
      Jvm.runJvmRes amfDispatchHooks 30 LeanHashLifeAlgorithm_MetroFactory_invoke_1_prog
        (amfInitState [(0, .heapRef 1)] hp jh0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" =
        some (.i32 macroCap) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" =
        some (.i32 leafCap) := by
  dsimp only [amfMkCompanionHeap]
  jvm_to_fast
  · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- End-to-end lifecycle for `LeanHashLifeAlgorithm$MetroFactory`:
`<clinit>` → `Companion.create$default(..., mask = 12)` → `invoke()` executes the real lifted
default lambdas (`256`, `1024`) and constructs `LeanHashLifeAlgorithm(disp, tracer, 256, 1024)`. -/
theorem leanHashLifeAlgorithm_metroFactory_end_to_end_default_sound
    (dispId tracerId : Nat) (hp : AmfHeap) :
    ∃ s1 s2 s3,
      Jvm.runJvmRes amfDispatchHooks 20 LeanHashLifeAlgorithm_MetroFactory_clinit_prog
        (amfInitState [] hp {}) = some (.unit, s1) ∧
      Jvm.runJvmRes amfDispatchHooks 60
        LeanHashLifeAlgorithm_MetroFactory_Companion_create_default_prog
        (amfInitState
          [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
           (3, .null), (4, .null), (5, .i32 12), (6, .null)]
          s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      Jvm.runJvmRes amfDispatchHooks 30 LeanHashLifeAlgorithm_MetroFactory_invoke_prog
        (amfInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" = some (.i32 256) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" = some (.i32 1024) := by
  have h1 : ∃ s1, Jvm.runJvmRes amfDispatchHooks 20
      LeanHashLifeAlgorithm_MetroFactory_clinit_prog
      (amfInitState [] hp {}) = some (.unit, s1) ∧
      s1.jvmHeap = amfMkCompanionHeap clsLeanFactory clsLeanCompanion ∧ s1.heap = hp := by
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h1 with ⟨s1, hs1, hjh1, hhp1⟩
  have h2 : ∃ s2, Jvm.runJvmRes amfDispatchHooks 60
      LeanHashLifeAlgorithm_MetroFactory_Companion_create_default_prog
      (amfInitState
        [(0, .heapRef 0), (1, .ext (.providerDisp dispId)), (2, .ext (.providerTracer tracerId)),
         (3, .null), (4, .null), (5, .i32 12), (6, .null)]
        s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      s2.jvmHeap = ((amfMkCompanionHeap clsLeanFactory clsLeanCompanion).allocFast
        (.instance clsLeanFactory
          [("generationsToCacheInLeafNodeMap", .ext (.lambdaProvider leanLambda1Target)),
           ("generationsToCacheInMacroCellMaps", .ext (.lambdaProvider leanLambda0Target)),
           ("tracer", .ext (.providerTracer tracerId)),
           ("dispatchers", .ext (.providerDisp dispId))])).2 ∧
      s2.heap = hp := by
    rw [hjh1, hhp1]
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h2 with ⟨s2, hs2, hjh2, hhp2⟩
  have h3 : ∃ s3, Jvm.runJvmRes amfDispatchHooks 30
      LeanHashLifeAlgorithm_MetroFactory_invoke_prog
      (amfInitState [(0, .heapRef 1)] s2.heap s2.jvmHeap) = some (.heapRef 2, s3) ∧
      s3.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers dispId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "tracer" = some (.ext (.tracer tracerId)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInMacroCellMaps" = some (.i32 256) ∧
      s3.jvmHeap.readField? (.heapRef 2) "generationsToCacheInLeafNodeMap" = some (.i32 1024) := by
    rw [hjh2, hhp2]
    dsimp only [amfMkCompanionHeap]
    jvm_to_fast
    · dsimp only [amfInitState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl, rfl, rfl⟩
  rcases h3 with ⟨s3, hs3, hD, hT, hM, hL⟩
  exact ⟨s1, s2, s3, hs1, hs2, hs3, hD, hT, hM, hL⟩

end Algorithm.KotlinJvmVerification
