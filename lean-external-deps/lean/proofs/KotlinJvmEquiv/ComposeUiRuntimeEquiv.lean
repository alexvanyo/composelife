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

import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode
import ComposeLife.ExternalDeps.Model

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Compose Runtime & UI Core JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 81 lifted methods across:
- `androidx/compose/runtime/Composer$Companion` (6 methods)
- `androidx/compose/runtime/RecomposeScopeImplKt` (1 method)
- `androidx/compose/runtime/Updater` (21 methods)
- `androidx/compose/ui/Alignment$Companion` (32 methods)
- `androidx/compose/ui/node/ComposeUiNode$Companion` (21 methods)
-/

/-- Domain extension values for Compose runtime & UI core JVM bytecode verification. -/
inductive UiRtExt where
  | composer (id : Nat) (hash : UInt32) (strRepr : String)
  | opaqueVal (id : Nat)
  | fn0 (name : String)
  | fn1 (name : String)
  | fn2 (name : String)
  | updaterInitLambda (fn1Name : String)
  | updaterReconcileLambda (fn1Name : String)
  | composeStackTraceModeCompanion
  | layoutNodeCompanion
  deriving DecidableEq, Repr, Inhabited

/-- Structural equality on `UiRtExt` values (explicit matcher for fast kernel reduction). -/
def uiRtBeqExt : UiRtExt → UiRtExt → Bool
  | .composer i1 h1 r1, .composer i2 h2 r2 => i1 == i2 && h1 == h2 && r1 == r2
  | .opaqueVal a, .opaqueVal b => a == b
  | .fn0 a, .fn0 b => a == b
  | .fn1 a, .fn1 b => a == b
  | .fn2 a, .fn2 b => a == b
  | .updaterInitLambda a, .updaterInitLambda b => a == b
  | .updaterReconcileLambda a, .updaterReconcileLambda b => a == b
  | .composeStackTraceModeCompanion, .composeStackTraceModeCompanion => true
  | .layoutNodeCompanion, .layoutNodeCompanion => true
  | _, _ => false

/-- Mutable runtime side-effect state modeled alongside the JVM heap. -/
structure UiRtHeap where
  compositionTracer : Option (JvmVal UiRtExt) := none
  stackTraceMode : Option UInt32 := none
  sourceInfoMode : UInt32 := 1
  noneMode : UInt32 := 0
  composerInserting : Bool := false
  composerRemembered : JvmVal UiRtExt := .null
  composerUpdatedValues : List (JvmVal UiRtExt) := []
  composerApplied : List (JvmVal UiRtExt × JvmVal UiRtExt) := []
  fn1InvokedWith : List (JvmVal UiRtExt × JvmVal UiRtExt) := []
  fn1ReturnVal : JvmVal UiRtExt := .unit
  layoutNodeConstructor : JvmVal UiRtExt := .ext (.fn0 "LayoutNode.Constructor")
  layoutNodeToString : String := "LayoutNode"
  nodeModifier : Option (JvmVal UiRtExt) := none
  nodeDensity : Option (JvmVal UiRtExt) := none
  nodeCompositionLocalMap : Option (JvmVal UiRtExt) := none
  nodeMeasurePolicy : Option (JvmVal UiRtExt) := none
  nodeLayoutDirection : Option (JvmVal UiRtExt) := none
  nodeViewConfiguration : Option (JvmVal UiRtExt) := none
  nodeCompositeKeyHash : Option UInt32 := none
  deriving Inhabited

/-- Initial JVM state helper for Compose runtime & UI core bytecode verification. -/
def uiRtInitState (slots : List (Nat × JvmVal UiRtExt))
    (jvmHeap : JvmHeap UiRtExt := {}) (heap : UiRtHeap := {}) : JvmState UiRtExt UiRtHeap :=
  Jvm.initJvmState slots (.i32 0) heap jvmHeap

/-- Pure specification of `RecomposeScopeImplKt.updateChangedFlags(int)`.
Converts 3-bit parameter-stability groups: `00 -> 00`, `01 -> 01`, `10 -> 01`, `11 -> 11`
(clearing "changed" `10` back to "same" `01` while keeping "uncertain" `00` and "static" `11`). -/
def uiRtUpdateChangedFlags (flags : UInt32) : UInt32 :=
  let lowBits : UInt32 := flags &&& (0x12492492 : UInt32)
  let highBits : UInt32 := flags &&& (0x24924924 : UInt32)
  (flags &&& (0xC9249249 : UInt32)) ||| (lowBits ||| (highBits >>> 1)) ||| ((lowBits <<< 1) &&& highBits)

private def uiRtCheckRefIsInstance (h : JvmHeap UiRtExt) (cls : String) (v : JvmVal UiRtExt) : Bool :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

private def uiRtReadField (h : JvmHeap UiRtExt) (cls field : String) (v : JvmVal UiRtExt) :
    Option (JvmVal UiRtExt) :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls fields) =>
      if objCls == cls then
        (fields.find? (fun (f, _) => f == field)).map Prod.snd
      else none
    | _ => none
  | _ => none

private def uiRtUpdaterEqualsImpl (h : JvmHeap UiRtExt) (c1 other : JvmVal UiRtExt) :
    Option UInt32 :=
  match other with
  | .null => some 0
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls fields) =>
      if objCls == "androidx/compose/runtime/Updater" then
        match (fields.find? (fun (f, _) => f == "composer")).map Prod.snd with
        | some c2 => some (if JvmVal.beqVal uiRtBeqExt c1 c2 then 1 else 0)
        | none => none
      else some 0
    | some _ => some 0
    | none => none
  | .boxedBool _ | .boxedByte _ | .boxedInt _ | .boxedLong _
  | .boxedUByte _ | .boxedUInt _ | .boxedULong _
  | .pair _ _ | .str _ | .classRef _ | .strArr _ | .ext _ => some 0
  | _ => none

/-- Self-contained JVM hooks for Compose runtime & UI core bytecode verification. -/
def uiRtHooks : JvmHooks UiRtExt UiRtHeap where
  beqExt := uiRtBeqExt
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "androidx/compose/ui/BiasAlignment", "androidx/compose/ui/Alignment" => true
    | "androidx/compose/ui/BiasAlignment$Vertical", "androidx/compose/ui/Alignment$Vertical" => true
    | "androidx/compose/ui/BiasAlignment$Horizontal", "androidx/compose/ui/Alignment$Horizontal" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
  resolveStatic _st cls field desc :=
    match cls, field, desc with
    | "kotlin/Unit", "INSTANCE", "Lkotlin/Unit;" => some .unit
    | "androidx/compose/runtime/tooling/ComposeStackTraceMode", "Companion",
        "Landroidx/compose/runtime/tooling/ComposeStackTraceMode$Companion;" =>
      some (.ext .composeStackTraceModeCompanion)
    | "androidx/compose/ui/node/LayoutNode", "Companion",
        "Landroidx/compose/ui/node/LayoutNode$Companion;" =>
      some (.ext .layoutNodeCompanion)
    | _, _, _ => none
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/runtime/Composer$Companion$Empty$1" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/runtime/Updater" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("composer", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/Alignment$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/BiasAlignment" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [("horizontalBias", .f32 0.0), ("verticalBias", .f32 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/BiasAlignment$Vertical" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("bias", .f32 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/BiasAlignment$Horizontal" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("bias", .f32 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/node/ComposeUiNode$Companion" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/ui/node/LayoutNode" =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance cls [("isVirtual", .i32 0), ("isDeactivated", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/Composer$Companion", "<init>", "()V", .heapRef addr :: rest =>
      if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/runtime/Composer$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/runtime/Composer$Companion$Empty$1", "<init>", "()V", .heapRef addr :: rest =>
      if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/runtime/Composer$Companion$Empty$1" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/runtime/Updater", "<init>", "(Landroidx/compose/runtime/Composer;)V",
        c :: .heapRef addr :: rest =>
      if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/runtime/Updater" (.heapRef addr) then
        let h' := st.jvmHeap.writeField addr "composer" c
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "androidx/compose/ui/Alignment$Companion", "<init>", "()V", .heapRef addr :: rest =>
      if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/ui/Alignment$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/ui/BiasAlignment", "<init>", "(FF)V",
        vBias :: hBias :: .heapRef addr :: rest =>
      match hBias.asF32?, vBias.asF32? with
      | some hb, some vb =>
        if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/ui/BiasAlignment" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/BiasAlignment"
              [("horizontalBias", .f32 hb), ("verticalBias", .f32 vb)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _ => .inr none
    | "androidx/compose/ui/BiasAlignment$Vertical", "<init>", "(F)V",
        bias :: .heapRef addr :: rest =>
      match bias.asF32? with
      | some b =>
        if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/ui/BiasAlignment$Vertical" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/BiasAlignment$Vertical" [("bias", .f32 b)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | none => .inr none
    | "androidx/compose/ui/BiasAlignment$Horizontal", "<init>", "(F)V",
        bias :: .heapRef addr :: rest =>
      match bias.asF32? with
      | some b =>
        if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/ui/BiasAlignment$Horizontal" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/BiasAlignment$Horizontal" [("bias", .f32 b)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | none => .inr none
    | "androidx/compose/ui/node/ComposeUiNode$Companion", "<init>", "()V", .heapRef addr :: rest =>
      if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/ui/node/ComposeUiNode$Companion" (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/ui/node/LayoutNode", "<init>",
        "(ZIILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _marker :: _mask :: _semId :: isVirt :: .heapRef addr :: rest =>
      match isVirt.asI32? with
      | some v =>
        if uiRtCheckRefIsInstance st.jvmHeap "androidx/compose/ui/node/LayoutNode" (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr
            (.instance "androidx/compose/ui/node/LayoutNode"
              [("isVirtual", .i32 (v &&& 1)), ("isDeactivated", .i32 0)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Updater", "unbox-impl", "()Landroidx/compose/runtime/Composer;",
        recv :: rest =>
      match uiRtReadField st.jvmHeap "androidx/compose/runtime/Updater" "composer" recv with
      | some c => .inl (some { st with pc := st.pc + 1, stack := c :: rest })
      | none => .inr none
    | "androidx/compose/runtime/tooling/ComposeStackTraceMode$Companion",
        "getSourceInformation-MD5MrJc", "()I", .ext .composeStackTraceModeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.sourceInfoMode :: rest })
    | "androidx/compose/runtime/tooling/ComposeStackTraceMode$Companion",
        "getNone-MD5MrJc", "()I", .ext .composeStackTraceModeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.noneMode :: rest })
    | "androidx/compose/ui/node/LayoutNode", "isDeactivated", "()Z", recv :: rest =>
      match uiRtReadField st.jvmHeap "androidx/compose/ui/node/LayoutNode" "isDeactivated" recv with
      | some v =>
        match v.asI32? with
        | some d => .inl (some { st with pc := st.pc + 1, stack := .i32 (d &&& 1) :: rest })
        | none => .inr none
      | none => .inr none
    | "androidx/compose/ui/node/LayoutNode$Companion",
        "getConstructor$org_jetbrains_compose_ui_ui", "()Lkotlin/jvm/functions/Function0;",
        .ext .layoutNodeCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.layoutNodeConstructor :: rest })
    | "java/lang/Object", "hashCode", "()I", .ext (.composer _ h _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/ComposerKt", "access$setCompositionTracer$p",
        "(Landroidx/compose/runtime/CompositionTracer;)V", tracer :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with compositionTracer := some tracer } })
    | "androidx/compose/runtime/ComposerKt", "setComposeStackTraceMode-76WK1J0", "(I)V", v :: rest =>
      match v.asI32? with
      | some mode =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with stackTraceMode := some mode } })
      | none => .inr none
    | "androidx/compose/runtime/Updater", "toString-impl",
        "(Landroidx/compose/runtime/Composer;)Ljava/lang/String;",
        .ext (.composer _ _ repr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str ("Updater(composer=" ++ repr ++ ")") :: rest })
    | "androidx/compose/runtime/Updater", "hashCode-impl",
        "(Landroidx/compose/runtime/Composer;)I", .ext (.composer _ h _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | "androidx/compose/runtime/Updater", "equals-impl",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/Object;)Z", other :: c1 :: rest =>
      match uiRtUpdaterEqualsImpl st.jvmHeap c1 other with
      | some res => .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | none => .inr none
    | "androidx/compose/ui/internal/InlineClassHelperKt", "throwIllegalStateException",
        "(Ljava/lang/String;)V", .str _ :: _ =>
      .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer", "getInserting", "()Z",
        .ext (.composer _ _ _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.composerInserting then 1 else 0) :: rest })
    | "androidx/compose/runtime/Composer", "rememberedValue", "()Ljava/lang/Object;",
        .ext (.composer _ _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := st.heap.composerRemembered :: rest })
    | "androidx/compose/runtime/Composer", "updateRememberedValue", "(Ljava/lang/Object;)V",
        v :: .ext (.composer _ _ _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          composerRemembered := v
          composerUpdatedValues := st.heap.composerUpdatedValues ++ [v] } })
    | "androidx/compose/runtime/Composer", "apply",
        "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;)V",
        block :: v :: .ext (.composer _ _ _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with composerApplied := st.heap.composerApplied ++ [(v, block)] } })
    | "androidx/compose/ui/node/ComposeUiNode", "setModifier", "(Landroidx/compose/ui/Modifier;)V",
        m :: node :: rest =>
      if node.isNull then .inr none
      else .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with nodeModifier := some m } })
    | "androidx/compose/ui/node/ComposeUiNode", "setDensity", "(Landroidx/compose/ui/unit/Density;)V",
        d :: node :: rest =>
      if node.isNull then .inr none
      else .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with nodeDensity := some d } })
    | "androidx/compose/ui/node/ComposeUiNode", "setCompositionLocalMap",
        "(Landroidx/compose/runtime/CompositionLocalMap;)V", m :: node :: rest =>
      if node.isNull then .inr none
      else .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with nodeCompositionLocalMap := some m } })
    | "androidx/compose/ui/node/ComposeUiNode", "setMeasurePolicy",
        "(Landroidx/compose/ui/layout/MeasurePolicy;)V", p :: node :: rest =>
      if node.isNull then .inr none
      else .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with nodeMeasurePolicy := some p } })
    | "androidx/compose/ui/node/ComposeUiNode", "setLayoutDirection",
        "(Landroidx/compose/ui/unit/LayoutDirection;)V", ld :: node :: rest =>
      if node.isNull then .inr none
      else .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with nodeLayoutDirection := some ld } })
    | "androidx/compose/ui/node/ComposeUiNode", "setViewConfiguration",
        "(Landroidx/compose/ui/platform/ViewConfiguration;)V", vc :: node :: rest =>
      if node.isNull then .inr none
      else .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with nodeViewConfiguration := some vc } })
    | "androidx/compose/ui/node/ComposeUiNode", "setCompositeKeyHash", "(I)V",
        h :: node :: rest =>
      if node.isNull then .inr none
      else match h.asI32? with
        | some hv =>
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with nodeCompositeKeyHash := some hv } })
        | none => .inr none
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        arg :: fn1 :: rest =>
      if fn1.isNull then .inr none
      else .inl (some { st with
        pc := st.pc + 1
        stack := st.heap.fn1ReturnVal :: rest
        heap := { st.heap with fn1InvokedWith := st.heap.fn1InvokedWith ++ [(fn1, arg)] } })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, bsmArg, desc, st.stack with
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/runtime/Updater.init_impl$lambda$0:(Lkotlin/jvm/functions/Function1;Ljava/lang/Object;Lkotlin/Unit;)Lkotlin/Unit;",
        "(Lkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function2;",
        .ext (.fn1 name) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.updaterInitLambda name) :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/runtime/Updater.reconcile_impl$lambda$0:(Lkotlin/jvm/functions/Function1;Ljava/lang/Object;Lkotlin/Unit;)Lkotlin/Unit;",
        "(Lkotlin/jvm/functions/Function1;)Lkotlin/jvm/functions/Function2;",
        .ext (.fn1 name) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.updaterReconcileLambda name) :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.VirtualConstructor$lambda$0:()Landroidx/compose/ui/node/LayoutNode;",
        "()Lkotlin/jvm/functions/Function0;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 "VirtualConstructor") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.SetModifier$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;Landroidx/compose/ui/Modifier;)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function2;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "SetModifier") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.SetDensity$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;Landroidx/compose/ui/unit/Density;)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function2;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "SetDensity") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.SetResolvedCompositionLocals$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;Landroidx/compose/runtime/CompositionLocalMap;)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function2;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "SetResolvedCompositionLocals") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.SetMeasurePolicy$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;Landroidx/compose/ui/layout/MeasurePolicy;)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function2;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "SetMeasurePolicy") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.SetLayoutDirection$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;Landroidx/compose/ui/unit/LayoutDirection;)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function2;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "SetLayoutDirection") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.SetViewConfiguration$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;Landroidx/compose/ui/platform/ViewConfiguration;)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function2;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "SetViewConfiguration") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.SetCompositeKeyHash$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;I)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function2;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn2 "SetCompositeKeyHash") :: rest })
    | "LambdaMetafactory",
        "REF_invokeStatic androidx/compose/ui/node/ComposeUiNode$Companion.ApplyOnDeactivatedNodeAssertion$lambda$0:(Landroidx/compose/ui/node/ComposeUiNode;)Lkotlin/Unit;",
        "()Lkotlin/jvm/functions/Function1;", rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.fn1 "ApplyOnDeactivatedNodeAssertion") :: rest })
    | _, _, _, _ => .inr none
  formatConcatArgExt jh hp v :=
    match v with
    | .ext (.composer _ _ repr) => some repr
    | .heapRef addr =>
      match jh.objects.toList[addr]? with
      | some (.instance "androidx/compose/ui/node/LayoutNode" _) => some hp.layoutNodeToString
      | _ => none
    | _ => none

private instance : Jvm.HasDefaultIsZero uiRtHooks := ⟨rfl⟩

/-! ### Helper Lemmas -/

private theorem uiRt_exists_of_proj2 {α β : Type}
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState UiRtExt UiRtHeap)
    (v : JvmVal UiRtExt) (p1 : JvmState UiRtExt UiRtHeap → α) (p2 : JvmState UiRtExt UiRtHeap → β)
    (e1 : α) (e2 : β) (hpc : st.pc = 0)
    (h : (Jvm.runJvmResFast uiRtHooks fuel prog 0 prog st).map
        (fun r => (r.1, (p1 r.2, p2 r.2))) = some (v, (e1, e2))) :
    ∃ endSt, Jvm.runJvmRes uiRtHooks fuel prog st = some (v, endSt) ∧
      p1 endSt = e1 ∧ p2 endSt = e2 := by
  rcases Jvm.runJvmRes_exists_of_proj uiRtHooks fuel prog st v
      (fun s => (p1 s, p2 s)) (e1, e2) hpc h with ⟨endSt, hrun, hp⟩
  exact ⟨endSt, hrun, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

private theorem uiRt_beqExt_self (e : UiRtExt) : uiRtBeqExt e e = true := by
  cases e <;> simp [uiRtBeqExt]

private theorem uiRt_areEqual_step {f pc : Nat} {prog rest : List JvmInstr}
    {a b : JvmVal UiRtExt} {srest : List (JvmVal UiRtExt)}
    {locs : Nat → JvmVal UiRtExt} {jh : JvmHeap UiRtExt} {hp : UiRtHeap}
    (ha : a.equalsModeled jh (fun e => uiRtHooks.beqExt e e) = true)
    (hb : b.equalsModeled jh (fun e => uiRtHooks.beqExt e e) = true) :
    Jvm.runJvmResFast uiRtHooks (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
        ⟨pc, b :: a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast uiRtHooks f prog (pc + 1) rest
        ⟨pc + 1, .bool (JvmVal.beqVal uiRtBeqExt a b) :: srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uiRtHooks rfl (by simp)
    (Jvm.stepInstr_areEqual uiRtHooks ha hb) rfl

private theorem uiRt_evalConcat_updater (jh : JvmHeap UiRtExt) (hp : UiRtHeap)
    (id : Nat) (h : UInt32) (repr : String) :
    Jvm.evalMakeConcatWithConstants (Ext := UiRtExt)
      "Updater(composer=\x01)" "(Landroidx/compose/runtime/Composer;)Ljava/lang/String;"
      [.ext (.composer id h repr)] (uiRtHooks.formatConcatArgExt jh hp) =
      some ("Updater(composer=" ++ repr ++ ")", []) := by
  have hlist : "Updater(composer=\x01)".toList =
      ['U', 'p', 'd', 'a', 't', 'e', 'r', '(', 'c', 'o', 'm', 'p', 'o', 's', 'e', 'r', '=',
        Char.ofNat 1, ')'] := by decide
  have htags : Jvm.parseMethodParamTags "(Landroidx/compose/runtime/Composer;)Ljava/lang/String;" =
      ['L'] := by decide
  unfold Jvm.evalMakeConcatWithConstants
  rw [htags, hlist]
  change some ("U" ++ ("p" ++ ("d" ++ ("a" ++ ("t" ++ ("e" ++ ("r" ++ ("(" ++ ("c" ++ ("o" ++
    ("m" ++ ("p" ++ ("o" ++ ("s" ++ ("e" ++ ("r" ++ ("=" ++ (repr ++ (")" ++ "")))))))))))))))))), []) = _
  have hpre :
      "U" ++ "p" ++ "d" ++ "a" ++ "t" ++ "e" ++ "r" ++ "(" ++ "c" ++ "o" ++
        "m" ++ "p" ++ "o" ++ "s" ++ "e" ++ "r" ++ "=" = "Updater(composer=" := rfl
  simp only [String.append_empty, ← String.append_assoc, hpre]

private theorem uiRt_runJvmResFast_concatUpdater {f pc : Nat} {prog rest : List JvmInstr}
    {id : Nat} {h : UInt32} {repr : String}
    {locs : Nat → JvmVal UiRtExt} {jh : JvmHeap UiRtExt} {hp : UiRtHeap} :
    Jvm.runJvmResFast uiRtHooks (f + 1) prog pc
        (.invokedynamic "makeConcatWithConstants" "Updater(composer=\x01)"
          "(Landroidx/compose/runtime/Composer;)Ljava/lang/String;" :: rest)
        ⟨pc, [.ext (.composer id h repr)], locs, jh, hp⟩ =
      Jvm.runJvmResFast uiRtHooks f prog (pc + 1) rest
        ⟨pc + 1, [.str ("Updater(composer=" ++ repr ++ ")")], locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr uiRtHooks rfl (by simp)
    (by
      change (match Jvm.evalMakeConcatWithConstants (Ext := UiRtExt)
          "Updater(composer=\x01)" "(Landroidx/compose/runtime/Composer;)Ljava/lang/String;"
          [.ext (.composer id h repr)] (uiRtHooks.formatConcatArgExt jh hp) with
        | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.str s :: stk') locs jh hp))
        | none => Sum.inr none) = _
      rw [uiRt_evalConcat_updater]) rfl

private theorem uiRt_evalConcat_deactivated (hp : UiRtHeap) (isVirt : UInt32) :
    let jh : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/ui/node/LayoutNode"
          [("isVirtual", .i32 isVirt), ("isDeactivated", .i32 1)]] }
    Jvm.evalMakeConcatWithConstants (Ext := UiRtExt)
      "Apply is called on deactivated node \x01"
      "(Landroidx/compose/ui/node/ComposeUiNode;)Ljava/lang/String;"
      [.heapRef 0] (uiRtHooks.formatConcatArgExt jh hp) =
      some ("Apply is called on deactivated node " ++ hp.layoutNodeToString, []) := by
  intro jh
  have hlist : "Apply is called on deactivated node \x01".toList =
      ['A', 'p', 'p', 'l', 'y', ' ', 'i', 's', ' ', 'c', 'a', 'l', 'l', 'e', 'd', ' ',
       'o', 'n', ' ', 'd', 'e', 'a', 'c', 't', 'i', 'v', 'a', 't', 'e', 'd', ' ',
       'n', 'o', 'd', 'e', ' ', Char.ofNat 1] := by decide
  have htags : Jvm.parseMethodParamTags
      "(Landroidx/compose/ui/node/ComposeUiNode;)Ljava/lang/String;" = ['L'] := by decide
  unfold Jvm.evalMakeConcatWithConstants
  rw [htags, hlist]
  change some ("A" ++ ("p" ++ ("p" ++ ("l" ++ ("y" ++ (" " ++ ("i" ++ ("s" ++ (" " ++
    ("c" ++ ("a" ++ ("l" ++ ("l" ++ ("e" ++ ("d" ++ (" " ++ ("o" ++ ("n" ++ (" " ++
    ("d" ++ ("e" ++ ("a" ++ ("c" ++ ("t" ++ ("i" ++ ("v" ++ ("a" ++ ("t" ++ ("e" ++
    ("d" ++ (" " ++ ("n" ++ ("o" ++ ("d" ++ ("e" ++ (" " ++ (hp.layoutNodeToString ++ "")))))))))))))))))))))))))))))))))))), []) = _
  have hpre :
      "A" ++ "p" ++ "p" ++ "l" ++ "y" ++ " " ++ "i" ++ "s" ++ " " ++
      "c" ++ "a" ++ "l" ++ "l" ++ "e" ++ "d" ++ " " ++ "o" ++ "n" ++ " " ++
      "d" ++ "e" ++ "a" ++ "c" ++ "t" ++ "i" ++ "v" ++ "a" ++ "t" ++ "e" ++
      "d" ++ " " ++ "n" ++ "o" ++ "d" ++ "e" ++ " " =
      "Apply is called on deactivated node " := rfl
  simp only [String.append_empty, ← String.append_assoc, hpre]

private theorem uiRt_updateChangedFlags_shift (flags : UInt32) :
    UInt32.ofBitVec ((flags &&& 613566756).toBitVec.sshiftRight ((1 : UInt32) &&& 31).toNat) =
      (flags &&& 0x24924924) >>> 1 := by
  apply UInt32.eq_of_toBitVec_eq
  have h1 : (UInt32.ofBitVec ((flags &&& 613566756).toBitVec.sshiftRight ((1 : UInt32) &&& 31).toNat)).toBitVec =
      (flags.toBitVec &&& (613566756#32)).sshiftRight 1 := by rfl
  have h2 : ((flags &&& 0x24924924) >>> 1).toBitVec =
      (flags.toBitVec &&& (613566756#32)) >>> (1 : Nat) := by rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : 1 + i < 32
  · simp [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight, hlt]
  · have hi31 : i = 31 := by omega
    subst hi31
    simp [BitVec.getElem_sshiftRight, BitVec.getElem_ushiftRight, BitVec.msb_eq_getLsbD_last]

/-! ### Part 1: `androidx/compose/runtime/Composer$Companion` (6 methods) -/

/-- 1/81: `Composer$Companion.<init>()V` delegates to `Object.<init>()V`. -/
theorem composer_companion_init_equiv :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/runtime/Composer$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Composer_Companion_init_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 2/81: `Composer$Companion.getEmpty()Ljava/lang/Object;` reads static field `Empty`. -/
theorem composer_companion_getEmpty_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/runtime/Composer$Companion", "Empty", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Composer_Companion_getEmpty_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 3/81: `Composer$Companion.setTracer(CompositionTracer)V` delegates to
`ComposerKt.access$setCompositionTracer$p`. -/
theorem composer_companion_setTracer_equiv (tracer : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Composer_Companion_setTracer_prog
        (uiRtInitState [(0, .heapRef 0), (1, tracer)]) = some (.unit, endSt) ∧
      endSt.heap.compositionTracer = some tracer := by
  jvm_prove

/-- 4/81: `Composer$Companion.setDiagnosticStackTraceMode-76WK1J0(I)V` forwards `mode` to
`ComposerKt.setComposeStackTraceMode-76WK1J0`. -/
theorem composer_companion_setDiagnosticStackTraceMode_equiv (mode : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Composer_Companion_setDiagnosticStackTraceMode_prog
        (uiRtInitState [(0, .heapRef 0), (1, .i32 mode)]) = some (.unit, endSt) ∧
      endSt.heap.stackTraceMode = some mode := by
  jvm_prove

/-- 5/81: `Composer$Companion.setDiagnosticStackTraceEnabled(Z)V` selects
`ComposeStackTraceMode.SourceInformation` when `flag ≠ 0` and `ComposeStackTraceMode.None` when `flag = 0`. -/
theorem composer_companion_setDiagnosticStackTraceEnabled_equiv
    (flag sourceMode noneMode : UInt32) :
    let hp0 : UiRtHeap := { sourceInfoMode := sourceMode, noneMode := noneMode }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 20 Composer_Companion_setDiagnosticStackTraceEnabled_prog
        (uiRtInitState [(0, .heapRef 0), (1, .i32 flag)] {} hp0) = some (.unit, endSt) ∧
      endSt.heap.stackTraceMode = some (if flag == 0 then noneMode else sourceMode) := by
  intro hp0
  let loc0 : Nat → JvmVal UiRtExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0)
      [(0, .heapRef 0), (1, .i32 flag)]
  have hstep1 :
      Jvm.runJvmResFast uiRtHooks 20 Composer_Companion_setDiagnosticStackTraceEnabled_prog 0
        Composer_Companion_setDiagnosticStackTraceEnabled_prog
        (uiRtInitState [(0, .heapRef 0), (1, .i32 flag)] {} hp0) =
      Jvm.runJvmResFast uiRtHooks 19 Composer_Companion_setDiagnosticStackTraceEnabled_prog 1
        (.ifeq 5 :: Composer_Companion_setDiagnosticStackTraceEnabled_prog.drop 2)
        ⟨1, [.i32 flag], loc0, {}, hp0⟩ :=
    Jvm.runJvmResFast_of_stepFastN uiRtHooks 1 20
      Composer_Companion_setDiagnosticStackTraceEnabled_prog 0
      Composer_Companion_setDiagnosticStackTraceEnabled_prog
      (uiRtInitState [(0, .heapRef 0), (1, .i32 flag)] {} hp0)
      19 1 (.ifeq 5 :: Composer_Companion_setDiagnosticStackTraceEnabled_prog.drop 2)
      ⟨1, [.i32 flag], loc0, {}, hp0⟩ (by jvm_rfl)
  cases hflag : (flag == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine Jvm.runJvmRes_exists_of_proj uiRtHooks 20
      Composer_Companion_setDiagnosticStackTraceEnabled_prog
      (uiRtInitState [(0, .heapRef 0), (1, .i32 flag)] {} hp0)
      .unit (fun s => s.heap.stackTraceMode) (some sourceMode) rfl ?_
    rw [hstep1, Jvm.runJvmResFast_ifeq_fallthrough uiRtHooks hflag]
    jvm_rfl
  · simp only [↓reduceIte]
    refine Jvm.runJvmRes_exists_of_proj uiRtHooks 20
      Composer_Companion_setDiagnosticStackTraceEnabled_prog
      (uiRtInitState [(0, .heapRef 0), (1, .i32 flag)] {} hp0)
      .unit (fun s => s.heap.stackTraceMode) (some noneMode) rfl ?_
    rw [hstep1, Jvm.runJvmResFast_ifeq_branch uiRtHooks (beq_iff_eq.mp hflag)]
    jvm_rfl

/-- 6/81: `Composer$Companion.<clinit>()V` initializes static fields `$$INSTANCE` and `Empty`. -/
theorem composer_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 20 Composer_Companion_clinit_prog (uiRtInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/runtime/Composer$Companion" "$$INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/runtime/Composer$Companion" "Empty" =
        some (.heapRef 1) := by
  jvm_prove

/-! ### Part 2: `androidx/compose/runtime/RecomposeScopeImplKt` (1 method) -/

/-- 7/81: `RecomposeScopeImplKt.updateChangedFlags(I)I` matches `uiRtUpdateChangedFlags`
for all 32-bit flag words. -/
theorem recomposeScopeImplKt_updateChangedFlags_equiv (flags : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 40 RecomposeScopeImplKt_updateChangedFlags_prog
        (uiRtInitState [(0, .i32 flags)]) = some (.i32 (uiRtUpdateChangedFlags flags), endSt) := by
  have hres :
      (((flags &&& 3374617161) |||
        ((flags &&& 306783378) |||
          UInt32.ofBitVec ((flags &&& 613566756).toBitVec.sshiftRight ((1 : UInt32) &&& 31).toNat))) |||
        (((flags &&& 306783378) <<< ((1 : UInt32) &&& 31)) &&& (flags &&& 613566756))) =
      uiRtUpdateChangedFlags flags := by
    rw [uiRt_updateChangedFlags_shift]
    rfl
  rw [← hres]
  jvm_prove

/-- Algebraic sanity check: `uiRtUpdateChangedFlags` is idempotent. -/
theorem uiRtUpdateChangedFlags_idempotent (flags : UInt32) :
    uiRtUpdateChangedFlags (uiRtUpdateChangedFlags flags) = uiRtUpdateChangedFlags flags := by
  unfold uiRtUpdateChangedFlags
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hshr : ∀ (x : BitVec 32), (x >>> (UInt32.toBitVec 1 % 32)) = x >>> (1 : Nat) := fun _ => rfl
  have hshl : ∀ (x : BitVec 32), (x <<< (UInt32.toBitVec 1 % 32)) = x <<< (1 : Nat) := fun _ => rfl
  have hmc : UInt32.toBitVec 0xC9249249 = 0xC9249249#32 := rfl
  have hml : UInt32.toBitVec 0x12492492 = 0x12492492#32 := rfl
  have hmh : UInt32.toBitVec 0x24924924 = 0x24924924#32 := rfl
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
    UInt32.toBitVec_shiftLeft, hshr, hshl, hmc, hml, hmh,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  have hspec : ∀ (k : Fin 32) (bm2 bm1 b0 bp1 bp2 : Bool),
      let step (j : Nat) (x xm1 xp1 : Bool) : Bool :=
        (x && (0xC9249249#32).getLsbD j) ||
        ((x && (0x12492492#32).getLsbD j) || (xp1 && (0x24924924#32).getLsbD (1 + j))) ||
        ((decide (j < 32) && !decide (j < 1)) && (xm1 && (0x12492492#32).getLsbD (j - 1)) &&
          (x && (0x24924924#32).getLsbD j))
      step k.val (step k.val b0 bm1 bp1) (step (k.val - 1) bm1 bm2 b0) (step (1 + k.val) bp1 b0 bp2) =
        step k.val b0 bm1 bp1 := by
    decide
  have hinst := hspec ⟨i, hi⟩
    (flags.toBitVec.getLsbD (i - 1 - 1))
    (flags.toBitVec.getLsbD (i - 1))
    (flags.toBitVec.getLsbD i)
    (flags.toBitVec.getLsbD (1 + i))
    (flags.toBitVec.getLsbD (1 + (1 + i)))
  dsimp only at hinst
  have h1 : 1 + i - 1 = i := by omega
  by_cases h0 : i = 0
  · subst h0
    simp only [show (0 : Nat) < 32 by omega, show (0 : Nat) < 1 by omega,
      decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, h1] at hinst ⊢
    exact hinst
  · have h2 : 1 + (i - 1) = i := by omega
    simpa only [h1, h2] using hinst

/-! ### Part 3: `androidx/compose/runtime/Updater` (21 methods) -/

/-- 8/81: `Updater.getComposer$annotations()V` is an empty annotation holder. -/
theorem updater_getComposer_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Updater_getComposer_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 9/81: `Updater.set-impl(Composer, I, Function2)V` updates the remembered boxed `Int` and applies
`block` iff `inserting` is true or `remembered ≠ Integer.valueOf(value)`. -/
theorem updater_set_impl_equiv (cid : Nat) (chash : UInt32) (crepr : String)
    (inserting : Bool) (prev value : UInt32) (blockName : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let blk : JvmVal UiRtExt := .ext (.fn2 blockName)
    let hp0 : UiRtHeap :=
      { composerInserting := inserting, composerRemembered := .boxedInt prev }
    let shouldApply : Bool := inserting || !(prev == value)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 40 Updater_set_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) = some (.unit, endSt) ∧
      endSt.heap.composerRemembered = (if shouldApply then .boxedInt value else .boxedInt prev) ∧
      endSt.heap.composerApplied = (if shouldApply then [(.boxedInt value, blk)] else []) := by
  intro comp blk hp0 shouldApply
  cases inserting with
  | true =>
    simp only [shouldApply, Bool.true_or, ↓reduceIte]
    jvm_prove
  | false =>
    let loc0 : Nat → JvmVal UiRtExt :=
      List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0)
        [(0, comp), (1, .i32 value), (2, blk)]
    let loc1 : Nat → JvmVal UiRtExt :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc0 3 (.i32 0)) 4 comp) 5 (.i32 0)
    have hstep1 :
        Jvm.runJvmResFast uiRtHooks 40 Updater_set_impl_prog 0 Updater_set_impl_prog
          (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) =
        Jvm.runJvmResFast uiRtHooks 27 Updater_set_impl_prog 13
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
            "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_set_impl_prog.drop 14)
          ⟨13, [.boxedInt value, .boxedInt prev], loc1, {}, hp0⟩ :=
      Jvm.runJvmResFast_of_stepFastN uiRtHooks 13 40 Updater_set_impl_prog 0 Updater_set_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0)
        27 13
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_set_impl_prog.drop 14)
        ⟨13, [.boxedInt value, .boxedInt prev], loc1, {}, hp0⟩ (by jvm_rfl)
    cases heq : (prev == value) with
    | true =>
      simp only [shouldApply, heq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      refine uiRt_exists_of_proj2 40 Updater_set_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        (.boxedInt prev) [] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := rfl) (hb := rfl)]
      change Option.map _ (Jvm.runJvmResFast uiRtHooks _ _ _ _
        ⟨_, .bool (prev == value) :: _, _, _, _⟩) = _
      rw [heq]
      jvm_rfl
    | false =>
      simp only [shouldApply, heq, Bool.not_false, Bool.false_or, ↓reduceIte]
      refine uiRt_exists_of_proj2 40 Updater_set_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        (.boxedInt value) [(.boxedInt value, blk)] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := rfl) (hb := rfl)]
      change Option.map _ (Jvm.runJvmResFast uiRtHooks _ _ _ _
        ⟨_, .bool (prev == value) :: _, _, _, _⟩) = _
      rw [heq]
      jvm_rfl

/-- 10/81: `Updater.set-impl(Composer, Object, Function2)V` updates the remembered value and applies
`block` iff `inserting` is true or `!Intrinsics.areEqual(remembered, value)`. -/
theorem updater_set_impl_1_equiv (cid : Nat) (chash : UInt32) (crepr : String)
    (inserting : Bool) (prevId valId : Nat) (blockName : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let prev : JvmVal UiRtExt := .ext (.opaqueVal prevId)
    let value : JvmVal UiRtExt := .ext (.opaqueVal valId)
    let blk : JvmVal UiRtExt := .ext (.fn2 blockName)
    let hp0 : UiRtHeap :=
      { composerInserting := inserting, composerRemembered := prev }
    let shouldApply : Bool := inserting || !(prevId == valId)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 40 Updater_set_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) = some (.unit, endSt) ∧
      endSt.heap.composerRemembered = (if shouldApply then value else prev) ∧
      endSt.heap.composerApplied = (if shouldApply then [(value, blk)] else []) := by
  intro comp prev value blk hp0 shouldApply
  have hprevMod : prev.equalsModeled {} (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.opaqueVal prevId)
  have hvalMod : value.equalsModeled {} (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.opaqueVal valId)
  have hbeq : JvmVal.beqVal uiRtBeqExt prev value = (prevId == valId) := rfl
  cases inserting with
  | true =>
    simp only [shouldApply, Bool.true_or, ↓reduceIte]
    jvm_prove
  | false =>
    let loc0 : Nat → JvmVal UiRtExt :=
      List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0)
        [(0, comp), (1, value), (2, blk)]
    let loc1 : Nat → JvmVal UiRtExt :=
      Jvm.setLocal (Jvm.setLocal loc0 3 comp) 4 (.i32 0)
    have hstep1 :
        Jvm.runJvmResFast uiRtHooks 40 Updater_set_impl_1_prog 0 Updater_set_impl_1_prog
          (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) =
        Jvm.runJvmResFast uiRtHooks 30 Updater_set_impl_1_prog 10
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
            "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_set_impl_1_prog.drop 11)
          ⟨10, [value, prev], loc1, {}, hp0⟩ :=
      Jvm.runJvmResFast_of_stepFastN uiRtHooks 10 40 Updater_set_impl_1_prog 0 Updater_set_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0)
        30 10
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_set_impl_1_prog.drop 11)
        ⟨10, [value, prev], loc1, {}, hp0⟩ (by jvm_rfl)
    cases heq : (prevId == valId) with
    | true =>
      simp only [shouldApply, heq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      refine uiRt_exists_of_proj2 40 Updater_set_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        prev [] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := hprevMod) (hb := hvalMod), hbeq, heq]
      jvm_rfl
    | false =>
      simp only [shouldApply, heq, Bool.not_false, Bool.false_or, ↓reduceIte]
      refine uiRt_exists_of_proj2 40 Updater_set_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        value [(value, blk)] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := hprevMod) (hb := hvalMod), hbeq, heq]
      jvm_rfl

/-- 11/81: `Updater.update-impl(Composer, I, Function2)V` remembers `value` on insert without applying,
and updates + applies on recomposition iff `remembered ≠ Integer.valueOf(value)`. -/
theorem updater_update_impl_equiv (cid : Nat) (chash : UInt32) (crepr : String)
    (inserting : Bool) (prev value : UInt32) (blockName : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let blk : JvmVal UiRtExt := .ext (.fn2 blockName)
    let hp0 : UiRtHeap :=
      { composerInserting := inserting, composerRemembered := .boxedInt prev }
    let shouldRemember : Bool := inserting || !(prev == value)
    let shouldApply : Bool := !inserting && !(prev == value)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 50 Updater_update_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) = some (.unit, endSt) ∧
      endSt.heap.composerRemembered = (if shouldRemember then .boxedInt value else .boxedInt prev) ∧
      endSt.heap.composerApplied = (if shouldApply then [(.boxedInt value, blk)] else []) := by
  intro comp blk hp0 shouldRemember shouldApply
  cases inserting with
  | true =>
    simp only [shouldRemember, shouldApply, Bool.true_or, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    jvm_prove
  | false =>
    let loc0 : Nat → JvmVal UiRtExt :=
      List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0)
        [(0, comp), (1, .i32 value), (2, blk)]
    let loc1 : Nat → JvmVal UiRtExt :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc0 3 (.i32 0)) 4 comp) 5 (.i32 0))
        6 (.i32 0)
    have hstep1 :
        Jvm.runJvmResFast uiRtHooks 50 Updater_update_impl_prog 0 Updater_update_impl_prog
          (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) =
        Jvm.runJvmResFast uiRtHooks 35 Updater_update_impl_prog 15
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
            "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_update_impl_prog.drop 16)
          ⟨15, [.boxedInt value, .boxedInt prev], loc1, {}, hp0⟩ :=
      Jvm.runJvmResFast_of_stepFastN uiRtHooks 15 50 Updater_update_impl_prog 0
        Updater_update_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0)
        35 15
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_update_impl_prog.drop 16)
        ⟨15, [.boxedInt value, .boxedInt prev], loc1, {}, hp0⟩ (by jvm_rfl)
    cases heq : (prev == value) with
    | true =>
      simp only [shouldRemember, shouldApply, heq, Bool.not_true, Bool.not_false,
        Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine uiRt_exists_of_proj2 50 Updater_update_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        (.boxedInt prev) [] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := rfl) (hb := rfl)]
      change Option.map _ (Jvm.runJvmResFast uiRtHooks _ _ _ _
        ⟨_, .bool (prev == value) :: _, _, _, _⟩) = _
      rw [heq]
      jvm_rfl
    | false =>
      simp only [shouldRemember, shouldApply, heq, Bool.not_false, Bool.false_or,
        Bool.true_and, ↓reduceIte]
      refine uiRt_exists_of_proj2 50 Updater_update_impl_prog
        (uiRtInitState [(0, comp), (1, .i32 value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        (.boxedInt value) [(.boxedInt value, blk)] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := rfl) (hb := rfl)]
      change Option.map _ (Jvm.runJvmResFast uiRtHooks _ _ _ _
        ⟨_, .bool (prev == value) :: _, _, _, _⟩) = _
      rw [heq]
      jvm_rfl

/-- 12/81: `Updater.update-impl(Composer, Object, Function2)V` remembers `value` on insert without
applying, and updates + applies on recomposition iff `!Intrinsics.areEqual(remembered, value)`. -/
theorem updater_update_impl_1_equiv (cid : Nat) (chash : UInt32) (crepr : String)
    (inserting : Bool) (prevId valId : Nat) (blockName : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let prev : JvmVal UiRtExt := .ext (.opaqueVal prevId)
    let value : JvmVal UiRtExt := .ext (.opaqueVal valId)
    let blk : JvmVal UiRtExt := .ext (.fn2 blockName)
    let hp0 : UiRtHeap :=
      { composerInserting := inserting, composerRemembered := prev }
    let shouldRemember : Bool := inserting || !(prevId == valId)
    let shouldApply : Bool := !inserting && !(prevId == valId)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 50 Updater_update_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) = some (.unit, endSt) ∧
      endSt.heap.composerRemembered = (if shouldRemember then value else prev) ∧
      endSt.heap.composerApplied = (if shouldApply then [(value, blk)] else []) := by
  intro comp prev value blk hp0 shouldRemember shouldApply
  have hprevMod : prev.equalsModeled {} (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.opaqueVal prevId)
  have hvalMod : value.equalsModeled {} (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.opaqueVal valId)
  have hbeq : JvmVal.beqVal uiRtBeqExt prev value = (prevId == valId) := rfl
  cases inserting with
  | true =>
    simp only [shouldRemember, shouldApply, Bool.true_or, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    jvm_prove
  | false =>
    let loc0 : Nat → JvmVal UiRtExt :=
      List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0)
        [(0, comp), (1, value), (2, blk)]
    let loc1 : Nat → JvmVal UiRtExt :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc0 3 comp) 4 (.i32 0)) 5 (.i32 0)
    have hstep1 :
        Jvm.runJvmResFast uiRtHooks 50 Updater_update_impl_1_prog 0 Updater_update_impl_1_prog
          (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) =
        Jvm.runJvmResFast uiRtHooks 38 Updater_update_impl_1_prog 12
          (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
            "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_update_impl_1_prog.drop 13)
          ⟨12, [value, prev], loc1, {}, hp0⟩ :=
      Jvm.runJvmResFast_of_stepFastN uiRtHooks 12 50 Updater_update_impl_1_prog 0
        Updater_update_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0)
        38 12
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_update_impl_1_prog.drop 13)
        ⟨12, [value, prev], loc1, {}, hp0⟩ (by jvm_rfl)
    cases heq : (prevId == valId) with
    | true =>
      simp only [shouldRemember, shouldApply, heq, Bool.not_true, Bool.not_false,
        Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      refine uiRt_exists_of_proj2 50 Updater_update_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        prev [] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := hprevMod) (hb := hvalMod), hbeq, heq]
      jvm_rfl
    | false =>
      simp only [shouldRemember, shouldApply, heq, Bool.not_false, Bool.false_or,
        Bool.true_and, ↓reduceIte]
      refine uiRt_exists_of_proj2 50 Updater_update_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) .unit
        (fun s => s.heap.composerRemembered) (fun s => s.heap.composerApplied)
        value [(value, blk)] rfl ?_
      rw [hstep1, uiRt_areEqual_step (ha := hprevMod) (hb := hvalMod), hbeq, heq]
      jvm_rfl

/-- 13/81: `Updater.init-impl(Composer, Function1)V` applies the wrapped `Function1` with
`Unit.INSTANCE` iff `composer.inserting` is true. -/
theorem updater_init_impl_equiv (cid : Nat) (chash : UInt32) (crepr : String)
    (inserting : Bool) (fn1Name : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let hp0 : UiRtHeap := { composerInserting := inserting }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 20 Updater_init_impl_prog
        (uiRtInitState [(0, comp), (1, .ext (.fn1 fn1Name))] {} hp0) = some (.unit, endSt) ∧
      endSt.heap.composerApplied =
        (if inserting then [(.unit, .ext (.updaterInitLambda fn1Name))] else []) := by
  intro comp hp0
  cases inserting <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> jvm_prove

/-- 14/81: `Updater.init-impl(Composer, Object, Function2)V` applies `(value, block)` iff
`composer.inserting` is true. -/
theorem updater_init_impl_1_equiv (cid : Nat) (chash : UInt32) (crepr : String)
    (inserting : Bool) (value : JvmVal UiRtExt) (blockName : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let blk : JvmVal UiRtExt := .ext (.fn2 blockName)
    let hp0 : UiRtHeap := { composerInserting := inserting }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 20 Updater_init_impl_1_prog
        (uiRtInitState [(0, comp), (1, value), (2, blk)] {} hp0) = some (.unit, endSt) ∧
      endSt.heap.composerApplied = (if inserting then [(value, blk)] else []) := by
  intro comp blk hp0
  cases inserting <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> jvm_prove

/-- 15/81: `Updater.reconcile-impl(Composer, Function1)V` unconditionally applies the wrapped
`Function1` with `Unit.INSTANCE`. -/
theorem updater_reconcile_impl_equiv (cid : Nat) (chash : UInt32) (crepr : String)
    (fn1Name : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 20 Updater_reconcile_impl_prog
        (uiRtInitState [(0, comp), (1, .ext (.fn1 fn1Name))]) = some (.unit, endSt) ∧
      endSt.heap.composerApplied = [(.unit, .ext (.updaterReconcileLambda fn1Name))] := by
  intro comp
  jvm_prove

/-- 16/81: `Updater.toString-impl(Composer)String` formats `"Updater(composer=" ++ repr ++ ")"`. -/
theorem updater_toString_impl_equiv (cid : Nat) (chash : UInt32) (crepr : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Updater_toString_impl_prog
        (uiRtInitState [(0, comp)]) =
        some (.str ("Updater(composer=" ++ crepr ++ ")"), endSt) := by
  intro comp
  let loc0 : Nat → JvmVal UiRtExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0) [(0, comp)]
  have hstep1 :
      Jvm.runJvmResFast uiRtHooks 10 Updater_toString_impl_prog 0 Updater_toString_impl_prog
        (uiRtInitState [(0, comp)]) =
      Jvm.runJvmResFast uiRtHooks 9 Updater_toString_impl_prog 1
        (.invokedynamic "makeConcatWithConstants" "Updater(composer=\x01)"
          "(Landroidx/compose/runtime/Composer;)Ljava/lang/String;" ::
          Updater_toString_impl_prog.drop 2)
        ⟨1, [comp], loc0, {}, {}⟩ :=
    Jvm.runJvmResFast_of_stepFastN uiRtHooks 1 10 Updater_toString_impl_prog 0
      Updater_toString_impl_prog (uiRtInitState [(0, comp)])
      9 1
      (.invokedynamic "makeConcatWithConstants" "Updater(composer=\x01)"
        "(Landroidx/compose/runtime/Composer;)Ljava/lang/String;" ::
        Updater_toString_impl_prog.drop 2)
      ⟨1, [comp], loc0, {}, {}⟩ (by jvm_rfl)
  refine Jvm.runJvmRes_exists_of_fast uiRtHooks 10 Updater_toString_impl_prog
    (uiRtInitState [(0, comp)]) (.str ("Updater(composer=" ++ crepr ++ ")")) rfl ?_
  rw [hstep1, uiRt_runJvmResFast_concatUpdater]
  jvm_rfl

/-- 17/81: `Updater.toString()String` reads `this.composer` and delegates to `toString-impl`. -/
theorem updater_toString_equiv (cid : Nat) (chash : UInt32) (crepr : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/runtime/Updater" [("composer", comp)]] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Updater_toString_prog
        (uiRtInitState [(0, .heapRef 0)] h0) =
        some (.str ("Updater(composer=" ++ crepr ++ ")"), endSt) := by
  intro comp h0
  jvm_prove

/-- 18/81: `Updater.hashCode-impl(Composer)I` delegates to `Object.hashCode()`. -/
theorem updater_hashCode_impl_equiv (cid : Nat) (chash : UInt32) (crepr : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Updater_hashCode_impl_prog
        (uiRtInitState [(0, comp)]) = some (.i32 chash, endSt) := by
  intro comp
  jvm_prove

/-- 19/81: `Updater.hashCode()I` reads `this.composer` and delegates to `hashCode-impl`. -/
theorem updater_hashCode_equiv (cid : Nat) (chash : UInt32) (crepr : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/runtime/Updater" [("composer", comp)]] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Updater_hashCode_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (.i32 chash, endSt) := by
  intro comp h0
  jvm_prove

/-- 20/81 (Updater branch): `Updater.equals-impl(Composer, Object)Z` compares composers when `other`
is a boxed `Updater`. -/
theorem updater_equals_impl_updater_equiv
    (id1 : Nat) (h1 : UInt32) (r1 : String)
    (id2 : Nat) (h2 : UInt32) (r2 : String) :
    let c1 : JvmVal UiRtExt := .ext (.composer id1 h1 r1)
    let c2 : JvmVal UiRtExt := .ext (.composer id2 h2 r2)
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/runtime/Updater" [("composer", c2)]] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 30 Updater_equals_impl_prog
        (uiRtInitState [(0, c1), (1, .heapRef 0)] h0) =
        some (.i32 (if JvmVal.beqVal uiRtBeqExt c1 c2 then 1 else 0), endSt) := by
  intro c1 c2 h0
  have hc1Mod : c1.equalsModeled h0 (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.composer id1 h1 r1)
  have hc2Mod : c2.equalsModeled h0 (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.composer id2 h2 r2)
  let loc0 : Nat → JvmVal UiRtExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0) [(0, c1), (1, .heapRef 0)]
  have hstep1 :
      Jvm.runJvmResFast uiRtHooks 30 Updater_equals_impl_prog 0 Updater_equals_impl_prog
        (uiRtInitState [(0, c1), (1, .heapRef 0)] h0) =
      Jvm.runJvmResFast uiRtHooks 22 Updater_equals_impl_prog 10
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_equals_impl_prog.drop 11)
        ⟨10, [c2, c1], loc0, h0, {}⟩ :=
    Jvm.runJvmResFast_of_stepFastN uiRtHooks 8 30 Updater_equals_impl_prog 0
      Updater_equals_impl_prog (uiRtInitState [(0, c1), (1, .heapRef 0)] h0)
      22 10
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_equals_impl_prog.drop 11)
      ⟨10, [c2, c1], loc0, h0, {}⟩ (by jvm_rfl)
  cases heq : JvmVal.beqVal uiRtBeqExt c1 c2 with
  | true =>
    simp only [↓reduceIte]
    refine Jvm.runJvmRes_exists_of_fast uiRtHooks 30 Updater_equals_impl_prog
      (uiRtInitState [(0, c1), (1, .heapRef 0)] h0) (.i32 1) rfl ?_
    rw [hstep1, uiRt_areEqual_step (ha := hc1Mod) (hb := hc2Mod), heq]
    jvm_rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Jvm.runJvmRes_exists_of_fast uiRtHooks 30 Updater_equals_impl_prog
      (uiRtInitState [(0, c1), (1, .heapRef 0)] h0) (.i32 0) rfl ?_
    rw [hstep1, uiRt_areEqual_step (ha := hc1Mod) (hb := hc2Mod), heq]
    jvm_rfl

/-- 20/81 (non-Updater branch): `Updater.equals-impl(Composer, null)` returns `0`. -/
theorem updater_equals_impl_null_equiv (cid : Nat) (chash : UInt32) (crepr : String) :
    let comp : JvmVal UiRtExt := .ext (.composer cid chash crepr)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 15 Updater_equals_impl_prog
        (uiRtInitState [(0, comp), (1, .null)]) = some (.i32 0, endSt) := by
  intro comp
  jvm_prove

/-- 21/81: `Updater.equals(Object)Z` reads `this.composer` and delegates to `equals-impl`. -/
theorem updater_equals_equiv
    (id1 : Nat) (h1 : UInt32) (r1 : String)
    (id2 : Nat) (h2 : UInt32) (r2 : String) :
    let c1 : JvmVal UiRtExt := .ext (.composer id1 h1 r1)
    let c2 : JvmVal UiRtExt := .ext (.composer id2 h2 r2)
    let h0 : JvmHeap UiRtExt :=
      { objects := #[
          .instance "androidx/compose/runtime/Updater" [("composer", c1)],
          .instance "androidx/compose/runtime/Updater" [("composer", c2)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 15 Updater_equals_prog
        (uiRtInitState [(0, .heapRef 0), (1, .heapRef 1)] h0) =
        some (.i32 (if JvmVal.beqVal uiRtBeqExt c1 c2 then 1 else 0), endSt) := by
  intro c1 c2 h0
  jvm_prove

/-- 22/81: `Updater.<init>(Composer)V` initializes `this.composer` to `composer`. -/
theorem updater_init_equiv (c : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/runtime/Updater" [("composer", .null)]] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 15 Updater_init_prog
        (uiRtInitState [(0, .heapRef 0), (1, c)] h0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "composer" = some c := by
  intro h0
  jvm_prove

/-- 23/81: `Updater.constructor-impl(Composer)Composer` is the value-class identity. -/
theorem updater_constructor_impl_equiv (c : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Updater_constructor_impl_prog
        (uiRtInitState [(0, c)]) = some (c, endSt) := by
  jvm_prove

/-- 24/81: `Updater.box-impl(Composer)Updater` allocates a boxed `Updater` storing `composer`. -/
theorem updater_box_impl_equiv (c : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 15 Updater_box_impl_prog
        (uiRtInitState [(0, c)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "composer" = some c := by
  jvm_prove

/-- 25/81: `Updater.unbox-impl()Composer` reads `this.composer`. -/
theorem updater_unbox_impl_equiv (c : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/runtime/Updater" [("composer", c)]] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Updater_unbox_impl_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (c, endSt) := by
  intro h0
  jvm_prove

/-- 26/81: `Updater.equals-impl0(Composer, Composer)Z` delegates to `Intrinsics.areEqual`. -/
theorem updater_equals_impl0_equiv
    (id1 : Nat) (h1 : UInt32) (r1 : String)
    (id2 : Nat) (h2 : UInt32) (r2 : String) :
    let c1 : JvmVal UiRtExt := .ext (.composer id1 h1 r1)
    let c2 : JvmVal UiRtExt := .ext (.composer id2 h2 r2)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Updater_equals_impl0_prog
        (uiRtInitState [(0, c1), (1, c2)]) =
        some (.bool (JvmVal.beqVal uiRtBeqExt c1 c2), endSt) := by
  intro c1 c2
  have hc1Mod : c1.equalsModeled {} (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.composer id1 h1 r1)
  have hc2Mod : c2.equalsModeled {} (fun e => uiRtHooks.beqExt e e) = true :=
    uiRt_beqExt_self (.composer id2 h2 r2)
  let loc0 : Nat → JvmVal UiRtExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0) [(0, c1), (1, c2)]
  have hstep1 :
      Jvm.runJvmResFast uiRtHooks 10 Updater_equals_impl0_prog 0 Updater_equals_impl0_prog
        (uiRtInitState [(0, c1), (1, c2)]) =
      Jvm.runJvmResFast uiRtHooks 8 Updater_equals_impl0_prog 2
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_equals_impl0_prog.drop 3)
        ⟨2, [c2, c1], loc0, {}, {}⟩ :=
    Jvm.runJvmResFast_of_stepFastN uiRtHooks 2 10 Updater_equals_impl0_prog 0
      Updater_equals_impl0_prog (uiRtInitState [(0, c1), (1, c2)])
      8 2
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
        "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: Updater_equals_impl0_prog.drop 3)
      ⟨2, [c2, c1], loc0, {}, {}⟩ (by jvm_rfl)
  refine Jvm.runJvmRes_exists_of_fast uiRtHooks 10 Updater_equals_impl0_prog
    (uiRtInitState [(0, c1), (1, c2)]) (.bool (JvmVal.beqVal uiRtBeqExt c1 c2)) rfl ?_
  rw [hstep1, uiRt_areEqual_step (ha := hc1Mod) (hb := hc2Mod)]
  jvm_rfl

/-- 27/81: `Updater.init_impl$lambda$0(Function1, Object, Unit)Unit` invokes `fn1(receiver)`
and returns `Unit.INSTANCE`. -/
theorem updater_init_impl_lambda_0_equiv (fn1Name : String) (recv : JvmVal UiRtExt) :
    let fn1 : JvmVal UiRtExt := .ext (.fn1 fn1Name)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 15 Updater_init_impl_lambda_0_prog
        (uiRtInitState [(0, fn1), (1, recv), (2, .unit)]) = some (.unit, endSt) ∧
      endSt.heap.fn1InvokedWith = [(fn1, recv)] := by
  intro fn1
  jvm_prove

/-- 28/81: `Updater.reconcile_impl$lambda$0(Function1, Object, Unit)Unit` invokes `fn1(receiver)`
and returns `Unit.INSTANCE`. -/
theorem updater_reconcile_impl_lambda_0_equiv (fn1Name : String) (recv : JvmVal UiRtExt) :
    let fn1 : JvmVal UiRtExt := .ext (.fn1 fn1Name)
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 15 Updater_reconcile_impl_lambda_0_prog
        (uiRtInitState [(0, fn1), (1, recv), (2, .unit)]) = some (.unit, endSt) ∧
      endSt.heap.fn1InvokedWith = [(fn1, recv)] := by
  intro fn1
  jvm_prove

/-! ### Part 4: `androidx/compose/ui/Alignment$Companion` (32 methods) -/

/-- 29/81: `Alignment$Companion.<init>()V` delegates to `Object.<init>()V`. -/
theorem alignment_companion_init_equiv :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/ui/Alignment$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_init_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 30/81: `Alignment$Companion.getTopStart()Alignment` reads static field `TopStart`. -/
theorem alignment_companion_getTopStart_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "TopStart", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getTopStart_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 31/81: `Alignment$Companion.getTopStart$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getTopStart_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getTopStart_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 32/81: `Alignment$Companion.getTopCenter()Alignment` reads static field `TopCenter`. -/
theorem alignment_companion_getTopCenter_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "TopCenter", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getTopCenter_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 33/81: `Alignment$Companion.getTopCenter$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getTopCenter_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getTopCenter_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 34/81: `Alignment$Companion.getTopEnd()Alignment` reads static field `TopEnd`. -/
theorem alignment_companion_getTopEnd_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "TopEnd", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getTopEnd_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 35/81: `Alignment$Companion.getTopEnd$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getTopEnd_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getTopEnd_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 36/81: `Alignment$Companion.getCenterStart()Alignment` reads static field `CenterStart`. -/
theorem alignment_companion_getCenterStart_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "CenterStart", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getCenterStart_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 37/81: `Alignment$Companion.getCenterStart$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getCenterStart_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getCenterStart_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 38/81: `Alignment$Companion.getCenter()Alignment` reads static field `Center`. -/
theorem alignment_companion_getCenter_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "Center", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getCenter_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 39/81: `Alignment$Companion.getCenter$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getCenter_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getCenter_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 40/81: `Alignment$Companion.getCenterEnd()Alignment` reads static field `CenterEnd`. -/
theorem alignment_companion_getCenterEnd_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "CenterEnd", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getCenterEnd_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 41/81: `Alignment$Companion.getCenterEnd$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getCenterEnd_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getCenterEnd_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 42/81: `Alignment$Companion.getBottomStart()Alignment` reads static field `BottomStart`. -/
theorem alignment_companion_getBottomStart_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "BottomStart", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getBottomStart_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 43/81: `Alignment$Companion.getBottomStart$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getBottomStart_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getBottomStart_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 44/81: `Alignment$Companion.getBottomCenter()Alignment` reads static field `BottomCenter`. -/
theorem alignment_companion_getBottomCenter_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "BottomCenter", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getBottomCenter_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 45/81: `Alignment$Companion.getBottomCenter$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getBottomCenter_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getBottomCenter_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 46/81: `Alignment$Companion.getBottomEnd()Alignment` reads static field `BottomEnd`. -/
theorem alignment_companion_getBottomEnd_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "BottomEnd", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getBottomEnd_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 47/81: `Alignment$Companion.getBottomEnd$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getBottomEnd_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getBottomEnd_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 48/81: `Alignment$Companion.getTop()Alignment$Vertical` reads static field `Top`. -/
theorem alignment_companion_getTop_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "Top", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getTop_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 49/81: `Alignment$Companion.getTop$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getTop_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getTop_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 50/81: `Alignment$Companion.getCenterVertically()Alignment$Vertical` reads static field
`CenterVertically`. -/
theorem alignment_companion_getCenterVertically_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "CenterVertically", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getCenterVertically_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 51/81: `Alignment$Companion.getCenterVertically$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getCenterVertically_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getCenterVertically_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 52/81: `Alignment$Companion.getBottom()Alignment$Vertical` reads static field `Bottom`. -/
theorem alignment_companion_getBottom_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "Bottom", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getBottom_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 53/81: `Alignment$Companion.getBottom$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getBottom_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getBottom_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 54/81: `Alignment$Companion.getStart()Alignment$Horizontal` reads static field `Start`. -/
theorem alignment_companion_getStart_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "Start", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getStart_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 55/81: `Alignment$Companion.getStart$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getStart_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getStart_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 56/81: `Alignment$Companion.getCenterHorizontally()Alignment$Horizontal` reads static field
`CenterHorizontally`. -/
theorem alignment_companion_getCenterHorizontally_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "CenterHorizontally", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getCenterHorizontally_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 57/81: `Alignment$Companion.getCenterHorizontally$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getCenterHorizontally_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getCenterHorizontally_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 58/81: `Alignment$Companion.getEnd()Alignment$Horizontal` reads static field `End`. -/
theorem alignment_companion_getEnd_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/Alignment$Companion", "End", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 Alignment_Companion_getEnd_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 59/81: `Alignment$Companion.getEnd$annotations()V` is an empty annotation holder. -/
theorem alignment_companion_getEnd_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 5 Alignment_Companion_getEnd_annotations_prog
        (uiRtInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 60/81: `Alignment$Companion.<clinit>()V` initializes `$$INSTANCE` and all 15 `BiasAlignment`
constants (`TopStart`..`BottomEnd`, `Top`..`Bottom`, `Start`..`End`) with exact biases `{-1, 0, +1}`. -/
theorem alignment_companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 120 Alignment_Companion_clinit_prog (uiRtInitState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "$$INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "TopStart" = some (.heapRef 1) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "TopCenter" = some (.heapRef 2) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "TopEnd" = some (.heapRef 3) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "CenterStart" = some (.heapRef 4) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "Center" = some (.heapRef 5) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "CenterEnd" = some (.heapRef 6) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "BottomStart" = some (.heapRef 7) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "BottomCenter" = some (.heapRef 8) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "BottomEnd" = some (.heapRef 9) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "Top" = some (.heapRef 10) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "CenterVertically" = some (.heapRef 11) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "Bottom" = some (.heapRef 12) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "Start" = some (.heapRef 13) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "CenterHorizontally" = some (.heapRef 14) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/Alignment$Companion" "End" = some (.heapRef 15) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "horizontalBias" = some (.f32 (Float32.ofBits 3212836864)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "verticalBias" = some (.f32 (Float32.ofBits 3212836864)) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "horizontalBias" = some (.f32 (Float32.ofBits 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "verticalBias" = some (.f32 (Float32.ofBits 0)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "horizontalBias" = some (.f32 (Float32.ofBits 1065353216)) ∧
      endSt.jvmHeap.readField? (.heapRef 9) "verticalBias" = some (.f32 (Float32.ofBits 1065353216)) ∧
      endSt.jvmHeap.readField? (.heapRef 10) "bias" = some (.f32 (Float32.ofBits 3212836864)) ∧
      endSt.jvmHeap.readField? (.heapRef 15) "bias" = some (.f32 (Float32.ofBits 1065353216)) := by
  jvm_prove

/-! ### Part 5: `androidx/compose/ui/node/ComposeUiNode$Companion` (21 methods) -/

/-- 61/81: `ComposeUiNode$Companion.<init>()V` delegates to `Object.<init>()V`. -/
theorem composeUiNode_companion_init_equiv :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/ui/node/ComposeUiNode$Companion" []] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_init_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 62/81: `ComposeUiNode$Companion.getConstructor()Function0` reads static field `Constructor`. -/
theorem composeUiNode_companion_getConstructor_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "Constructor", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getConstructor_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 63/81: `ComposeUiNode$Companion.getVirtualConstructor()Function0` reads static field
`VirtualConstructor`. -/
theorem composeUiNode_companion_getVirtualConstructor_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "VirtualConstructor", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getVirtualConstructor_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 64/81: `ComposeUiNode$Companion.getSetModifier()Function2` reads static field `SetModifier`. -/
theorem composeUiNode_companion_getSetModifier_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "SetModifier", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getSetModifier_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 65/81: `ComposeUiNode$Companion.getSetDensity()Function2` reads static field `SetDensity`. -/
theorem composeUiNode_companion_getSetDensity_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "SetDensity", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getSetDensity_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 66/81: `ComposeUiNode$Companion.getSetResolvedCompositionLocals()Function2` reads static field
`SetResolvedCompositionLocals`. -/
theorem composeUiNode_companion_getSetResolvedCompositionLocals_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "SetResolvedCompositionLocals", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getSetResolvedCompositionLocals_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 67/81: `ComposeUiNode$Companion.getSetMeasurePolicy()Function2` reads static field
`SetMeasurePolicy`. -/
theorem composeUiNode_companion_getSetMeasurePolicy_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "SetMeasurePolicy", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getSetMeasurePolicy_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 68/81: `ComposeUiNode$Companion.getSetLayoutDirection()Function2` reads static field
`SetLayoutDirection`. -/
theorem composeUiNode_companion_getSetLayoutDirection_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "SetLayoutDirection", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getSetLayoutDirection_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 69/81: `ComposeUiNode$Companion.getSetViewConfiguration()Function2` reads static field
`SetViewConfiguration`. -/
theorem composeUiNode_companion_getSetViewConfiguration_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "SetViewConfiguration", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getSetViewConfiguration_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 70/81: `ComposeUiNode$Companion.getSetCompositeKeyHash()Function2` reads static field
`SetCompositeKeyHash`. -/
theorem composeUiNode_companion_getSetCompositeKeyHash_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion", "SetCompositeKeyHash", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getSetCompositeKeyHash_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 71/81: `ComposeUiNode$Companion.getApplyOnDeactivatedNodeAssertion()Function1` reads static field
`ApplyOnDeactivatedNodeAssertion`. -/
theorem composeUiNode_companion_getApplyOnDeactivatedNodeAssertion_equiv (v : JvmVal UiRtExt) :
    let h0 : JvmHeap UiRtExt :=
      { statics := [("androidx/compose/ui/node/ComposeUiNode$Companion",
          "ApplyOnDeactivatedNodeAssertion", v)] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_getApplyOnDeactivatedNodeAssertion_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (v, endSt) := by
  intro h0
  jvm_prove

/-- 72/81: `ComposeUiNode$Companion.VirtualConstructor$lambda$0()LayoutNode` constructs a virtual,
non-deactivated `LayoutNode`. -/
theorem composeUiNode_companion_virtualConstructor_lambda_0_equiv :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 15 ComposeUiNode_Companion_VirtualConstructor_lambda_0_prog
        (uiRtInitState []) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isVirtual" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "isDeactivated" = some (.i32 0) := by
  jvm_prove

/-- 73/81: `ComposeUiNode$Companion.SetModifier$lambda$0` invokes `node.setModifier(m)` and
returns `Unit.INSTANCE`. -/
theorem composeUiNode_companion_setModifier_lambda_0_equiv (m : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_SetModifier_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0), (1, m)]) = some (.unit, endSt) ∧
      endSt.heap.nodeModifier = some m := by
  jvm_prove

/-- 74/81: `ComposeUiNode$Companion.SetDensity$lambda$0` invokes `node.setDensity(d)` and
returns `Unit.INSTANCE`. -/
theorem composeUiNode_companion_setDensity_lambda_0_equiv (d : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_SetDensity_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0), (1, d)]) = some (.unit, endSt) ∧
      endSt.heap.nodeDensity = some d := by
  jvm_prove

/-- 75/81: `ComposeUiNode$Companion.SetResolvedCompositionLocals$lambda$0` invokes
`node.setCompositionLocalMap(map)` and returns `Unit.INSTANCE`. -/
theorem composeUiNode_companion_setResolvedCompositionLocals_lambda_0_equiv
    (cmap : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_SetResolvedCompositionLocals_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0), (1, cmap)]) = some (.unit, endSt) ∧
      endSt.heap.nodeCompositionLocalMap = some cmap := by
  jvm_prove

/-- 76/81: `ComposeUiNode$Companion.SetMeasurePolicy$lambda$0` invokes `node.setMeasurePolicy(p)`
and returns `Unit.INSTANCE`. -/
theorem composeUiNode_companion_setMeasurePolicy_lambda_0_equiv (policy : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_SetMeasurePolicy_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0), (1, policy)]) = some (.unit, endSt) ∧
      endSt.heap.nodeMeasurePolicy = some policy := by
  jvm_prove

/-- 77/81: `ComposeUiNode$Companion.SetLayoutDirection$lambda$0` invokes `node.setLayoutDirection(ld)`
and returns `Unit.INSTANCE`. -/
theorem composeUiNode_companion_setLayoutDirection_lambda_0_equiv (ld : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_SetLayoutDirection_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0), (1, ld)]) = some (.unit, endSt) ∧
      endSt.heap.nodeLayoutDirection = some ld := by
  jvm_prove

/-- 78/81: `ComposeUiNode$Companion.SetViewConfiguration$lambda$0` invokes
`node.setViewConfiguration(vc)` and returns `Unit.INSTANCE`. -/
theorem composeUiNode_companion_setViewConfiguration_lambda_0_equiv (vc : JvmVal UiRtExt) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_SetViewConfiguration_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0), (1, vc)]) = some (.unit, endSt) ∧
      endSt.heap.nodeViewConfiguration = some vc := by
  jvm_prove

/-- 79/81: `ComposeUiNode$Companion.SetCompositeKeyHash$lambda$0` invokes
`node.setCompositeKeyHash(hash)` and returns `Unit.INSTANCE`. -/
theorem composeUiNode_companion_setCompositeKeyHash_lambda_0_equiv (hash : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 10 ComposeUiNode_Companion_SetCompositeKeyHash_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0), (1, .i32 hash)]) = some (.unit, endSt) ∧
      endSt.heap.nodeCompositeKeyHash = some hash := by
  jvm_prove

/-- 80/81 (active `LayoutNode`): `ApplyOnDeactivatedNodeAssertion$lambda$0` succeeds and returns
`Unit.INSTANCE` when `node` is an active (`isDeactivated = 0`) `LayoutNode`. -/
theorem composeUiNode_companion_applyOnDeactivatedNodeAssertion_active_equiv (isVirt : UInt32) :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/ui/node/LayoutNode"
          [("isVirtual", .i32 isVirt), ("isDeactivated", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 50
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 80/81 (non-`LayoutNode`): `ApplyOnDeactivatedNodeAssertion$lambda$0` succeeds and returns
`Unit.INSTANCE` when `node` is not a `LayoutNode`. -/
theorem composeUiNode_companion_applyOnDeactivatedNodeAssertion_nonLayoutNode_equiv :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "java/lang/Object" []] }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 50
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 80/81 (deactivated `LayoutNode`): `ApplyOnDeactivatedNodeAssertion$lambda$0` formats the
deactivated-node message and traps in `InlineClassHelperKt.throwIllegalStateException`. -/
theorem composeUiNode_companion_applyOnDeactivatedNodeAssertion_deactivated_traps
    (isVirt : UInt32) (nodeLabel : String) :
    let h0 : JvmHeap UiRtExt :=
      { objects := #[.instance "androidx/compose/ui/node/LayoutNode"
          [("isVirtual", .i32 isVirt), ("isDeactivated", .i32 1)]] }
    let hp0 : UiRtHeap := { layoutNodeToString := nodeLabel }
    Jvm.runJvmResFast uiRtHooks 50
      ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog 0
      ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog
      (uiRtInitState [(0, .heapRef 0)] h0 hp0) = none := by
  intro h0 hp0
  let loc0 : Nat → JvmVal UiRtExt :=
    List.foldl (fun loc x => Jvm.setLocal loc x.1 x.2) (fun _ => .i32 0) [(0, .heapRef 0)]
  let loc1 : Nat → JvmVal UiRtExt :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal loc0 1 (.i32 0)) 2 (.i32 0)) 3 (.i32 0)
  have hstep1 :
      Jvm.runJvmResFast uiRtHooks 50
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog 0
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog
        (uiRtInitState [(0, .heapRef 0)] h0 hp0) =
      Jvm.runJvmResFast uiRtHooks 27
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog 30
        (.invokedynamic "makeConcatWithConstants" "Apply is called on deactivated node \x01"
          "(Landroidx/compose/ui/node/ComposeUiNode;)Ljava/lang/String;" ::
          ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog.drop 31)
        ⟨30, [.heapRef 0], loc1, h0, hp0⟩ :=
    Jvm.runJvmResFast_of_stepFastN uiRtHooks 23 50
      ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog 0
      ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog
      (uiRtInitState [(0, .heapRef 0)] h0 hp0)
      27 30
      (.invokedynamic "makeConcatWithConstants" "Apply is called on deactivated node \x01"
        "(Landroidx/compose/ui/node/ComposeUiNode;)Ljava/lang/String;" ::
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog.drop 31)
      ⟨30, [.heapRef 0], loc1, h0, hp0⟩ (by jvm_rfl)
  have hconcat :
      Jvm.runJvmResFast uiRtHooks 27
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog 30
        (.invokedynamic "makeConcatWithConstants" "Apply is called on deactivated node \x01"
          "(Landroidx/compose/ui/node/ComposeUiNode;)Ljava/lang/String;" ::
          ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog.drop 31)
        ⟨30, [.heapRef 0], loc1, h0, hp0⟩ =
      Jvm.runJvmResFast uiRtHooks 26
        ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog 31
        (ComposeUiNode_Companion_ApplyOnDeactivatedNodeAssertion_lambda_0_prog.drop 31)
        ⟨31, [.str ("Apply is called on deactivated node " ++ nodeLabel)], loc1, h0, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr uiRtHooks rfl (by simp)
      (by
        change (match Jvm.evalMakeConcatWithConstants (Ext := UiRtExt)
            "Apply is called on deactivated node \x01"
            "(Landroidx/compose/ui/node/ComposeUiNode;)Ljava/lang/String;"
            [.heapRef 0] (uiRtHooks.formatConcatArgExt h0 hp0) with
          | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk 31 (.str s :: stk') loc1 h0 hp0))
          | none => Sum.inr none) = _
        rw [uiRt_evalConcat_deactivated hp0 isVirt]) rfl
  rw [hstep1, hconcat]
  jvm_rfl

/-- 81/81: `ComposeUiNode$Companion.<clinit>()V` initializes `$$INSTANCE`, `Constructor` (from
`LayoutNode.Companion`), and all 9 lambda static fields. -/
theorem composeUiNode_companion_clinit_equiv (ctor : JvmVal UiRtExt) :
    let hp0 : UiRtHeap := { layoutNodeConstructor := ctor }
    ∃ endSt,
      Jvm.runJvmRes uiRtHooks 40 ComposeUiNode_Companion_clinit_prog
        (uiRtInitState [] {} hp0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "$$INSTANCE" =
        some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "Constructor" =
        some ctor ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "VirtualConstructor" =
        some (.ext (.fn0 "VirtualConstructor")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "SetModifier" =
        some (.ext (.fn2 "SetModifier")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "SetDensity" =
        some (.ext (.fn2 "SetDensity")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "SetResolvedCompositionLocals" =
        some (.ext (.fn2 "SetResolvedCompositionLocals")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "SetMeasurePolicy" =
        some (.ext (.fn2 "SetMeasurePolicy")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "SetLayoutDirection" =
        some (.ext (.fn2 "SetLayoutDirection")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "SetViewConfiguration" =
        some (.ext (.fn2 "SetViewConfiguration")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "SetCompositeKeyHash" =
        some (.ext (.fn2 "SetCompositeKeyHash")) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/node/ComposeUiNode$Companion" "ApplyOnDeactivatedNodeAssertion" =
        some (.ext (.fn1 "ApplyOnDeactivatedNodeAssertion")) := by
  intro hp0
  jvm_prove

end ExternalDeps.KotlinJvmVerification
