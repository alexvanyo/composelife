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

namespace Serialization.KotlinJvmVerification

open Serialization.KotlinJvmBytecode

private def uuidSaver2Cls : String :=
  "com/alexvanyo/composelife/serialization/UuidSaverKt$uuidSaver$2"

private inductive Us2Ext where
  | uuidCompanion
  | parsedUuid (s : String)
  deriving DecidableEq, Repr, Inhabited

private abbrev Us2Val := Jvm.JvmVal Us2Ext
private abbrev Us2State := Jvm.JvmState Us2Ext Unit

private def us2Init (locals : List (Nat × Us2Val)) (jh : Jvm.JvmHeap Us2Ext := {}) : Us2State :=
  Jvm.initJvmState locals .null () jh

private def us2ExtCheckCast (cls : String) (ext : Us2Ext) : Option Us2Val :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "kotlin/uuid/Uuid$Companion", .uuidCompanion => some (.ext .uuidCompanion)
  | "kotlin/uuid/Uuid", .parsedUuid _ => some (.ext ext)
  | _, _ => none

private def us2Hooks : Jvm.JvmHooks Us2Ext Unit where
  checkCast := Jvm.defaultCheckCast us2ExtCheckCast
  stepInvokeSpecial st cls method _desc :=
    match cls, method, st.stack with
    | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
      .i32 _ :: .str _ :: .str _ :: .classRef _ :: recv :: .i32 _ :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "receiver" recv
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls, method, st.stack with
    | "kotlin/uuid/Uuid$Companion", "parse", .str s :: .ext .uuidCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.parsedUuid s) :: rest })
    | "com/alexvanyo/composelife/serialization/UuidSaverKt$uuidSaver$2", "invoke",
      .str s :: selfRef :: rest =>
      match st.jvmHeap.readField? selfRef "receiver" with
      | some (.ext .uuidCompanion) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.parsedUuid s) :: rest })
      | _ => .inl none
    | _, _, _ => .inr none

local instance : Jvm.HasDefaultIsZero us2Hooks := ⟨rfl⟩

/-- `UuidSaverKt$uuidSaver$2.<init>` stores `Uuid.Companion` as the callable reference receiver. -/
theorem uuidSaver2_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap Us2Ext).allocFast (.instance uuidSaver2Cls [])).2
    ∃ endSt,
      Jvm.runJvmRes us2Hooks 20 UuidSaverKt_uuidSaver_2_init_prog
        (us2Init [(0, .heapRef 0), (1, .ext .uuidCompanion)] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext .uuidCompanion) := by
  jvm_prove

/-- `UuidSaverKt$uuidSaver$2.invoke(String)` checks non-null and delegates to `Uuid.Companion.parse`. -/
theorem uuidSaver2_invoke_equiv (s : String) :
    let jh0 := (({} : Jvm.JvmHeap Us2Ext).allocFast
      (.instance uuidSaver2Cls [("receiver", .ext .uuidCompanion)])).2
    ∃ endSt,
      Jvm.runJvmRes us2Hooks 20 UuidSaverKt_uuidSaver_2_invoke_prog
        (us2Init [(0, .heapRef 0), (1, .str s)] jh0) =
        some (.ext (.parsedUuid s), endSt) := by
  jvm_prove

/-- Bridge `Function1.invoke(Object)` casts to `String` and delegates to `invoke(String)`. -/
theorem uuidSaver2_invoke_1_equiv (s : String) :
    let jh0 := (({} : Jvm.JvmHeap Us2Ext).allocFast
      (.instance uuidSaver2Cls [("receiver", .ext .uuidCompanion)])).2
    ∃ endSt,
      Jvm.runJvmRes us2Hooks 20 UuidSaverKt_uuidSaver_2_invoke_1_prog
        (us2Init [(0, .heapRef 0), (1, .str s)] jh0) =
        some (.ext (.parsedUuid s), endSt) := by
  jvm_prove

end Serialization.KotlinJvmVerification
