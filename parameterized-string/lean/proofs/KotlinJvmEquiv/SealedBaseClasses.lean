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
import JvmSemantics
import KotlinJvmBytecode

namespace ParameterizedString.KotlinJvmVerification

open ParameterizedString.KotlinJvmBytecode

private def psClsBase : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedString"

private def psClsArgComp : String :=
  "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$Companion"

private def psClsSealedSer : String :=
  "kotlinx/serialization/SealedClassSerializer"

private inductive PsBaseExt where
  | kclass (cls : String)
  | serializer (cls : String)
  | lazyMode (name : String)
  | lazyFn
  | lazyVal
  deriving DecidableEq, Repr, Inhabited

private abbrev PsBaseVal := Jvm.JvmVal PsBaseExt
private abbrev PsBaseState := Jvm.JvmState PsBaseExt Unit

private def psBaseInit (locals : List (Nat × PsBaseVal)) (jh : Jvm.JvmHeap PsBaseExt := {}) : PsBaseState :=
  Jvm.initJvmState locals .null () jh

private def psBaseIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "kotlinx/serialization/SealedClassSerializer", "kotlinx/serialization/KSerializer" => true
  | _, "java/lang/Object" => true
  | _, _ => sub == sup

private def psBaseExtInstanceOf (cls : String) (ext : PsBaseExt) : Bool :=
  match cls, ext with
  | "java/lang/Object", _ => true
  | "kotlin/reflect/KClass", .kclass _ => true
  | "kotlinx/serialization/KSerializer", .serializer _ => true
  | "kotlin/LazyThreadSafetyMode", .lazyMode _ => true
  | "kotlin/jvm/functions/Function0", .lazyFn => true
  | "kotlin/Lazy", .lazyVal => true
  | _, _ => false

private def psBaseExtCheckCast (cls : String) (ext : PsBaseExt) : Option PsBaseVal :=
  if psBaseExtInstanceOf cls ext then some (.ext ext) else none

private def psBaseHooks : Jvm.JvmHooks PsBaseExt Unit where
  isSubtypeOf := psBaseIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf psBaseExtInstanceOf
  checkCast := Jvm.defaultCheckCast psBaseExtCheckCast
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" => some (.ext (.lazyMode "PUBLICATION"))
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$cachedSerializer$delegate" =>
      some (.ext .lazyVal)
    | clsName, "INSTANCE" => some (.ext (.serializer clsName))
    | _, _ => none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext .lazyFn)
    else .inr none
  stepInvokeSpecial st cls method _desc :=
    match cls, method, st.stack with
    | "java/lang/Object", "<init>", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "<init>", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$Companion", "<init>",
      _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$Companion", "<init>",
      _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlinx/serialization/SealedClassSerializer", "<init>",
      _annots :: sersArr :: kclsArr :: baseKcls :: .str serialName :: .heapRef selfAddr :: rest =>
      let jh1 := st.jvmHeap.writeField selfAddr "serialName" (.str serialName)
      let jh2 := jh1.writeField selfAddr "baseClass" baseKcls
      let jh3 := jh2.writeField selfAddr "subclasses" kclsArr
      let jh4 := jh3.writeField selfAddr "subclassSerializers" sersArr
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh4 })
    | _, _, _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match cls, method, st.stack with
    | "kotlin/jvm/internal/Reflection", "getOrCreateKotlinClass", .classRef c :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.kclass c) :: rest })
    | "kotlin/LazyKt", "lazy", .ext .lazyFn :: .ext (.lazyMode "PUBLICATION") :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .lazyVal :: rest })
    | _, _, _ => .inr none

local instance : Jvm.HasDefaultIsZero psBaseHooks := ⟨rfl⟩

theorem ps_base_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PsBaseExt).allocFast (.instance psClsBase [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedString_init_prog
        (psBaseInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ps_base_writeSelf_equiv :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 10 ParameterizedString_write_Self_prog (psBaseInit []) =
        some (.unit, endSt) := by
  jvm_prove

theorem ps_base_init_1_equiv :
    let jh0 := (({} : Jvm.JvmHeap PsBaseExt).allocFast (.instance psClsBase [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedString_init_1_prog
        (psBaseInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ps_base_init_2_equiv :
    let jh0 := (({} : Jvm.JvmHeap PsBaseExt).allocFast (.instance psClsBase [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedString_init_2_prog
        (psBaseInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ps_base_access_cachedSerializer_equiv :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedString_access_get_cachedSerializer_delegate_cp_prog
        (psBaseInit []) = some (.ext .lazyVal, endSt) := by
  jvm_prove

theorem ps_base_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 25 ParameterizedString_clinit_prog (psBaseInit []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? psClsBase "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? psClsBase "$stable" = some (.i32 8) ∧
      endSt.jvmHeap.getStatic? psClsBase "$cachedSerializer$delegate" = some (.ext .lazyVal) := by
  jvm_prove

theorem ps_base_anonymous_serializer_equiv :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 60 ParameterizedString__init___anonymous__prog (psBaseInit []) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "serialName" =
        some (.str "com.alexvanyo.composelife.parameterizedstring.ParameterizedString") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "baseClass" =
        some (.ext (.kclass psClsBase)) := by
  jvm_prove

theorem ps_argCompanion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap PsBaseExt).allocFast (.instance psClsArgComp [])).2
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 15 ParameterizedStringArgument_Companion_init_prog
        (psBaseInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

theorem ps_argCompanion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 20 ParameterizedStringArgument_Companion_clinit_prog (psBaseInit []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? psClsArgComp "$$INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem ps_argCompanion_serializer_equiv :
    ∃ endSt,
      Jvm.runJvmRes psBaseHooks 120 ParameterizedStringArgument_Companion_serializer_prog (psBaseInit []) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "serialName" =
        some (.str "com.alexvanyo.composelife.parameterizedstring.ParameterizedStringArgument") ∧
      endSt.jvmHeap.readField? (.heapRef 0) "baseClass" =
        some (.ext (.kclass "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument")) := by
  jvm_prove

end ParameterizedString.KotlinJvmVerification
