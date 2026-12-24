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

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 4000

private def rmrClsMacrocellResult : String :=
  "com/alexvanyo/composelife/model/MacrocellResult"
private def rmrClsMacrocellStatus : String :=
  "com/alexvanyo/composelife/model/MacrocellStatus"
private def rmrClsMacrocellStatusInvalidHeader : String :=
  "com/alexvanyo/composelife/model/MacrocellStatus$InvalidHeader"
private def rmrClsMacrocellStatusUnexpectedInput : String :=
  "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedInput"
private def rmrClsMacrocellStatusUnexpectedNodeId : String :=
  "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId"
private def rmrClsMacrocellWarning : String :=
  "com/alexvanyo/composelife/model/MacrocellWarning"
private def rmrClsMacrocellWarningBlankLine : String :=
  "com/alexvanyo/composelife/model/MacrocellWarning$BlankLine"
private def rmrClsMacrocellWarningUnexpectedInput : String :=
  "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput"

private def rmrClsRLEResult : String :=
  "com/alexvanyo/composelife/model/RLEResult"
private def rmrClsRLEStatus : String :=
  "com/alexvanyo/composelife/model/RLEStatus"
private def rmrClsRLEStatusInvalidHeader : String :=
  "com/alexvanyo/composelife/model/RLEStatus$InvalidHeader"
private def rmrClsRLEStatusUnexpectedInput : String :=
  "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput"
private def rmrClsRLEWarning : String :=
  "com/alexvanyo/composelife/model/RLEWarning"
private def rmrClsRLEWarningCharAfterEnd : String :=
  "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd"
private def rmrClsRLEWarningDuplicateOffset : String :=
  "com/alexvanyo/composelife/model/RLEWarning$DuplicateOffset"
private def rmrClsRLEWarningUnexpectedChar : String :=
  "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar"
private def rmrClsRLEWarningUnexpectedInput : String :=
  "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput"

private def rmrClsSerMsgs : String :=
  "com/alexvanyo/composelife/model/SerializationMessages_jbNonAndroidMainKt"

private inductive RmrParamArg where
  | str (s : String)
  | int (n : UInt32)
  | char (c : UInt32)
  deriving Repr, Inhabited

private inductive RmrExt where
  | rleStatus (tag : Nat)
  | macrocellStatus (tag : Nat)
  | macroCell (tag : Nat)
  | warningsArr (tag : Nat)
  | cellsArr (tag : Nat)
  | intRange (first last : UInt32)
  | paramArg (arg : RmrParamArg)
  | paramStr (fmt : String) (args : List RmrParamArg)
  deriving Repr, Inhabited

private abbrev RmrVal := Jvm.JvmVal RmrExt
private abbrev RmrState := Jvm.JvmState RmrExt Unit

private def rmrInit (slots : List (Nat × RmrVal)) (jh : Jvm.JvmHeap RmrExt := {}) : RmrState :=
  Jvm.initJvmState slots .null () jh

private def rmrObjHeap (cls : String) (fields : List (String × RmrVal) := []) :
    Jvm.JvmHeap RmrExt :=
  (({} : Jvm.JvmHeap RmrExt).allocFast (.instance cls fields)).2

private def rmrStaticHeap (cls field : String) (v : RmrVal) : Jvm.JvmHeap RmrExt :=
  ({} : Jvm.JvmHeap RmrExt).setStatic cls field v

private def rmrExtractParamArgs : List RmrVal → Option (List RmrParamArg)
  | [] => some []
  | .ext (.paramArg a) :: rest => (rmrExtractParamArgs rest).map (a :: ·)
  | _ :: _ => none

private def rmrIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/model/MacrocellStatus$InvalidHeader",
    "com/alexvanyo/composelife/model/MacrocellStatus" => true
  | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedInput",
    "com/alexvanyo/composelife/model/MacrocellStatus" => true
  | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId",
    "com/alexvanyo/composelife/model/MacrocellStatus" => true
  | "com/alexvanyo/composelife/model/MacrocellWarning$BlankLine",
    "com/alexvanyo/composelife/model/MacrocellWarning" => true
  | "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput",
    "com/alexvanyo/composelife/model/MacrocellWarning" => true
  | "com/alexvanyo/composelife/model/RLEStatus$InvalidHeader",
    "com/alexvanyo/composelife/model/RLEStatus" => true
  | "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput",
    "com/alexvanyo/composelife/model/RLEStatus" => true
  | "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd",
    "com/alexvanyo/composelife/model/RLEWarning" => true
  | "com/alexvanyo/composelife/model/RLEWarning$DuplicateOffset",
    "com/alexvanyo/composelife/model/RLEWarning" => true
  | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar",
    "com/alexvanyo/composelife/model/RLEWarning" => true
  | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput",
    "com/alexvanyo/composelife/model/RLEWarning" => true
  | _, "java/lang/Object" => true
  | _, _ => sub == sup

private def rmrExtInstanceOf (cls : String) (e : RmrExt) : Bool :=
  match cls, e with
  | "java/lang/Object", _ => true
  | "com/alexvanyo/composelife/model/RLEStatus", .rleStatus _ => true
  | "com/alexvanyo/composelife/model/MacrocellStatus", .macrocellStatus _ => true
  | "com/alexvanyo/composelife/model/MacroCell", .macroCell _ => true
  | "kotlin/ranges/IntRange", .intRange _ _ => true
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument", .paramArg _ => true
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", .paramStr _ _ => true
  | _, _ => false

private def rmrExtCheckCast (cls : String) (e : RmrExt) : Option RmrVal :=
  if rmrExtInstanceOf cls e then some (.ext e) else none

private def rmrStepInvokeVirtual (st : RmrState) (cls method desc : String) :
    Option RmrState ⊕ Option RmrVal :=
  match cls, method, desc, st.stack with
  | "kotlin/ranges/IntRange", "getFirst", "()I", .ext (.intRange first _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 first :: rest })
  | "kotlin/ranges/IntRange", "getLast", "()I", .ext (.intRange _ last) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 last :: rest })
  | _, _, _, _ => .inr none

private def rmrStepInvokeStatic (st : RmrState) (cls method desc : String) :
    Option RmrState ⊕ Option RmrVal :=
  match cls, method, desc, st.stack with
  | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", .i64 packed :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (packed >>> 32).toUInt32 :: rest })
  | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", .i64 packed :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 packed.toUInt32 :: rest })
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
    "ParameterizedStringArgument",
    "(Ljava/lang/String;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
    .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.str s)) :: rest })
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
    "ParameterizedStringArgument",
    "(I)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
    .i32 n :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.int n)) :: rest })
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbKt",
    "ParameterizedStringArgument",
    "(C)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;",
    .i32 c :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.paramArg (.char c)) :: rest })
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_jbNonAndroidKt",
    "ParameterizedString",
    "(Ljava/lang/String;[Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;",
    .heapRef arrAddr :: .str fmt :: rest =>
    match st.jvmHeap.get? arrAddr with
    | some (.objArray "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument" elems) =>
      match rmrExtractParamArgs elems.toList with
      | some args =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr fmt args) :: rest })
      | none => .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

private def rmrRunSubInit (subHooks : Jvm.JvmHooks RmrExt Unit) (st : RmrState)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × RmrVal)) (rest : List RmrVal) :
    Option RmrState ⊕ Option RmrVal :=
  match Jvm.runJvmResFast subHooks 25 prog 0 prog (rmrInit slots st.jvmHeap) with
  | some (.unit, subSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := subSt.jvmHeap })
  | _ => .inr none

private def rmrStepInvokeSpecial (subHooks : Option (Jvm.JvmHooks RmrExt Unit))
    (st : RmrState) (cls method desc : String) : Option RmrState ⊕ Option RmrVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | _, _, _, _ =>
    match subHooks with
    | none => .inr none
    | some sh =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/model/MacrocellStatus", "<init>", "()V",
        .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellStatus_init_prog [(0, .heapRef selfAddr)] rest
      | "com/alexvanyo/composelife/model/MacrocellStatus", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellStatus_init_1_prog
          [(0, .heapRef selfAddr), (1, marker)] rest
      | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedInput", "<init>",
        "(Ljava/lang/String;I)V",
        .i32 lineIndex :: .str line :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellStatus_UnexpectedInput_init_prog
          [(0, .heapRef selfAddr), (1, .str line), (2, .i32 lineIndex)] rest
      | "com/alexvanyo/composelife/model/MacrocellStatus$UnexpectedNodeId", "<init>",
        "(Ljava/lang/String;III)V",
        .i32 rangeEnd :: .i32 rangeStart :: .i32 lineIndex :: .str line :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellStatus_UnexpectedNodeId_init_prog
          [(0, .heapRef selfAddr), (1, .str line), (2, .i32 lineIndex),
           (3, .i32 rangeStart), (4, .i32 rangeEnd)] rest
      | "com/alexvanyo/composelife/model/MacrocellWarning", "<init>", "()V",
        .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellWarning_init_prog [(0, .heapRef selfAddr)] rest
      | "com/alexvanyo/composelife/model/MacrocellWarning", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellWarning_init_1_prog
          [(0, .heapRef selfAddr), (1, marker)] rest
      | "com/alexvanyo/composelife/model/MacrocellWarning$BlankLine", "<init>", "(I)V",
        .i32 lineIndex :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellWarning_BlankLine_init_prog
          [(0, .heapRef selfAddr), (1, .i32 lineIndex)] rest
      | "com/alexvanyo/composelife/model/MacrocellWarning$UnexpectedInput", "<init>",
        "(IILjava/lang/String;)V",
        .str input :: .i32 columnIndex :: .i32 lineIndex :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st MacrocellWarning_UnexpectedInput_init_prog
          [(0, .heapRef selfAddr), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .str input)] rest
      | "com/alexvanyo/composelife/model/RLEResult", "<init>",
        "(Lcom/alexvanyo/composelife/model/RLEStatus;[Ljava/lang/Object;[J)V",
        cells :: warnings :: status :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEResult_init_prog
          [(0, .heapRef selfAddr), (1, status), (2, warnings), (3, cells)] rest
      | "com/alexvanyo/composelife/model/RLEStatus", "<init>", "()V",
        .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEStatus_init_prog [(0, .heapRef selfAddr)] rest
      | "com/alexvanyo/composelife/model/RLEStatus", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEStatus_init_1_prog
          [(0, .heapRef selfAddr), (1, marker)] rest
      | "com/alexvanyo/composelife/model/RLEStatus$UnexpectedInput", "<init>",
        "(Ljava/lang/String;II)V",
        .i32 columnIndex :: .i32 lineIndex :: .str input :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEStatus_UnexpectedInput_init_prog
          [(0, .heapRef selfAddr), (1, .str input), (2, .i32 lineIndex), (3, .i32 columnIndex)] rest
      | "com/alexvanyo/composelife/model/RLEWarning", "<init>", "()V",
        .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEWarning_init_prog [(0, .heapRef selfAddr)] rest
      | "com/alexvanyo/composelife/model/RLEWarning", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEWarning_init_1_prog
          [(0, .heapRef selfAddr), (1, marker)] rest
      | "com/alexvanyo/composelife/model/RLEWarning$CharAfterEnd", "<init>", "(III)V",
        .i32 codePoint :: .i32 columnIndex :: .i32 lineIndex :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEWarning_CharAfterEnd_init_prog
          [(0, .heapRef selfAddr), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .i32 codePoint)] rest
      | "com/alexvanyo/composelife/model/RLEWarning$DuplicateOffset", "<init>", "(III)V",
        .i32 y :: .i32 x :: .i32 lineIndex :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEWarning_DuplicateOffset_init_prog
          [(0, .heapRef selfAddr), (1, .i32 lineIndex), (2, .i32 x), (3, .i32 y)] rest
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedChar", "<init>", "(III)V",
        .i32 codePoint :: .i32 columnIndex :: .i32 lineIndex :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEWarning_UnexpectedChar_init_prog
          [(0, .heapRef selfAddr), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .i32 codePoint)] rest
      | "com/alexvanyo/composelife/model/RLEWarning$UnexpectedInput", "<init>",
        "(IILjava/lang/String;)V",
        .str input :: .i32 columnIndex :: .i32 lineIndex :: .heapRef selfAddr :: rest =>
        rmrRunSubInit sh st RLEWarning_UnexpectedInput_init_prog
          [(0, .heapRef selfAddr), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .str input)] rest
      | _, _, _, _ => .inr none

private def rmrMkHooks (subHooks : Option (Jvm.JvmHooks RmrExt Unit)) : Jvm.JvmHooks RmrExt Unit where
  isSubtypeOf := rmrIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf rmrExtInstanceOf
  checkCast := Jvm.defaultCheckCast rmrExtCheckCast
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeSpecial := rmrStepInvokeSpecial subHooks
  stepInvokeVirtual := rmrStepInvokeVirtual
  stepInvokeStatic := rmrStepInvokeStatic

private def rmrHooks0 : Jvm.JvmHooks RmrExt Unit := rmrMkHooks none
private def rmrHooks1 : Jvm.JvmHooks RmrExt Unit := rmrMkHooks (some rmrHooks0)
private def rmrHooks2 : Jvm.JvmHooks RmrExt Unit := rmrMkHooks (some rmrHooks1)
private def rmrHooks : Jvm.JvmHooks RmrExt Unit := rmrMkHooks (some rmrHooks2)

local instance : Jvm.HasDefaultIsZero rmrHooks := ⟨rfl⟩

/-! ### `MacrocellResult` (5 programs) -/

theorem rmr_macrocellResult_init_equiv (statusTag warningsTag macroCellTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 30 MacrocellResult_init_prog
        (rmrInit
          [(0, .heapRef 0),
           (1, .ext (.macrocellStatus statusTag)),
           (2, .ext (.warningsArr warningsTag)),
           (3, .ext (.macroCell macroCellTag))]
          (rmrObjHeap rmrClsMacrocellResult)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "status" = some (.ext (.macrocellStatus statusTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.warningsArr warningsTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "macroCell" = some (.ext (.macroCell macroCellTag)) := by
  jvm_prove

theorem rmr_macrocellResult_getStatus_equiv (statusTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellResult_getStatus_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellResult [("status", .ext (.macrocellStatus statusTag))])) =
        some (.ext (.macrocellStatus statusTag), endSt) := by
  jvm_prove

theorem rmr_macrocellResult_getWarnings_equiv (warningsTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellResult_getWarnings_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellResult [("warnings", .ext (.warningsArr warningsTag))])) =
        some (.ext (.warningsArr warningsTag), endSt) := by
  jvm_prove

theorem rmr_macrocellResult_getMacroCell_equiv (macroCellTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellResult_getMacroCell_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellResult [("macroCell", .ext (.macroCell macroCellTag))])) =
        some (.ext (.macroCell macroCellTag), endSt) := by
  jvm_prove

theorem rmr_macrocellResult_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellResult_clinit_prog (rmrInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rmrClsMacrocellResult "$stable" = some (.i32 8) := by
  jvm_prove

/-! ### `MacrocellStatus` (3 programs) -/

theorem rmr_macrocellStatus_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_init_prog
        (rmrInit [(0, .heapRef 0)] (rmrObjHeap rmrClsMacrocellStatus)) = some (.unit, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_init_1_prog
        (rmrInit [(0, .heapRef 0), (1, .null)] (rmrObjHeap rmrClsMacrocellStatus)) =
        some (.unit, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_clinit_prog (rmrInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rmrClsMacrocellStatus "$stable" = some (.i32 8) := by
  jvm_prove

/-! ### `MacrocellStatus$InvalidHeader` (3 programs) -/

theorem rmr_macrocellStatus_invalidHeader_init_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 20 MacrocellStatus_InvalidHeader_init_prog
        (rmrInit [(0, .heapRef 0), (1, .str line)]
          (rmrObjHeap rmrClsMacrocellStatusInvalidHeader)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) := by
  jvm_prove

theorem rmr_macrocellStatus_invalidHeader_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_InvalidHeader_getLine_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellStatusInvalidHeader [("line", .str line)])) =
        some (.str line, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_invalidHeader_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_InvalidHeader_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `MacrocellStatus$UnexpectedInput` (5 programs) -/

theorem rmr_macrocellStatus_unexpectedInput_init_equiv (line : String) (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 MacrocellStatus_UnexpectedInput_init_prog
        (rmrInit [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedInput_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedInput_getLine_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedInput [("line", .str line)])) =
        some (.str line, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedInput_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedInput_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedInput [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedInput_init_1_equiv (line : String) (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 MacrocellStatus_UnexpectedInput_init_1_prog
        (rmrInit [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex), (3, .null)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedInput_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedInput_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `MacrocellStatus$UnexpectedNodeId` (7 programs) -/

theorem rmr_macrocellStatus_unexpectedNodeId_init_equiv
    (line : String) (lineIndex rangeStart rangeEnd : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 30 MacrocellStatus_UnexpectedNodeId_init_prog
        (rmrInit
          [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex),
           (3, .i32 rangeStart), (4, .i32 rangeEnd)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedNodeId)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "rangeStart" = some (.i32 rangeStart) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "rangeEnd" = some (.i32 rangeEnd) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedNodeId_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedNodeId_getLine_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedNodeId [("line", .str line)])) =
        some (.str line, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedNodeId_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedNodeId_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedNodeId [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedNodeId_getRangeStart_equiv (rangeStart : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedNodeId_getRangeStart_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedNodeId [("rangeStart", .i32 rangeStart)])) =
        some (.i32 rangeStart, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedNodeId_getRangeEnd_equiv (rangeEnd : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedNodeId_getRangeEnd_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedNodeId [("rangeEnd", .i32 rangeEnd)])) =
        some (.i32 rangeEnd, endSt) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedNodeId_init_1_equiv
    (line : String) (lineIndex rangeStart rangeEnd : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 MacrocellStatus_UnexpectedNodeId_init_1_prog
        (rmrInit
          [(0, .heapRef 0), (1, .str line), (2, .i32 lineIndex),
           (3, .i32 rangeStart), (4, .i32 rangeEnd), (5, .null)]
          (rmrObjHeap rmrClsMacrocellStatusUnexpectedNodeId)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "rangeStart" = some (.i32 rangeStart) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "rangeEnd" = some (.i32 rangeEnd) := by
  jvm_prove

theorem rmr_macrocellStatus_unexpectedNodeId_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellStatus_UnexpectedNodeId_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `MacrocellWarning` (3 programs) -/

theorem rmr_macrocellWarning_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_init_prog
        (rmrInit [(0, .heapRef 0)] (rmrObjHeap rmrClsMacrocellWarning)) = some (.unit, endSt) := by
  jvm_prove

theorem rmr_macrocellWarning_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_init_1_prog
        (rmrInit [(0, .heapRef 0), (1, .null)] (rmrObjHeap rmrClsMacrocellWarning)) =
        some (.unit, endSt) := by
  jvm_prove

theorem rmr_macrocellWarning_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_clinit_prog (rmrInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rmrClsMacrocellWarning "$stable" = some (.i32 8) := by
  jvm_prove

/-! ### `MacrocellWarning$BlankLine` (4 programs) -/

theorem rmr_macrocellWarning_blankLine_init_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 MacrocellWarning_BlankLine_init_prog
        (rmrInit [(0, .heapRef 0), (1, .i32 lineIndex)]
          (rmrObjHeap rmrClsMacrocellWarningBlankLine)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  jvm_prove

theorem rmr_macrocellWarning_blankLine_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_BlankLine_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellWarningBlankLine [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_macrocellWarning_blankLine_init_1_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 MacrocellWarning_BlankLine_init_1_prog
        (rmrInit [(0, .heapRef 0), (1, .i32 lineIndex), (2, .null)]
          (rmrObjHeap rmrClsMacrocellWarningBlankLine)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) := by
  jvm_prove

theorem rmr_macrocellWarning_blankLine_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_BlankLine_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `MacrocellWarning$UnexpectedInput` (6 programs) -/

theorem rmr_macrocellWarning_unexpectedInput_init_equiv
    (lineIndex columnIndex : UInt32) (input : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 MacrocellWarning_UnexpectedInput_init_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .str input)]
          (rmrObjHeap rmrClsMacrocellWarningUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "input" = some (.str input) := by
  jvm_prove

theorem rmr_macrocellWarning_unexpectedInput_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_UnexpectedInput_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellWarningUnexpectedInput [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_macrocellWarning_unexpectedInput_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_UnexpectedInput_getColumnIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellWarningUnexpectedInput [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  jvm_prove

theorem rmr_macrocellWarning_unexpectedInput_getInput_equiv (input : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_UnexpectedInput_getInput_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsMacrocellWarningUnexpectedInput [("input", .str input)])) =
        some (.str input, endSt) := by
  jvm_prove

theorem rmr_macrocellWarning_unexpectedInput_init_1_equiv
    (lineIndex columnIndex : UInt32) (input : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 MacrocellWarning_UnexpectedInput_init_1_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .str input), (4, .null)]
          (rmrObjHeap rmrClsMacrocellWarningUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "input" = some (.str input) := by
  jvm_prove

theorem rmr_macrocellWarning_unexpectedInput_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 MacrocellWarning_UnexpectedInput_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `RLEResult` (6 programs) -/

theorem rmr_rleResult_init_equiv (statusTag warningsTag cellsTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 30 RLEResult_init_prog
        (rmrInit
          [(0, .heapRef 0),
           (1, .ext (.rleStatus statusTag)),
           (2, .ext (.warningsArr warningsTag)),
           (3, .ext (.cellsArr cellsTag))]
          (rmrObjHeap rmrClsRLEResult)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "status" = some (.ext (.rleStatus statusTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.warningsArr warningsTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.ext (.cellsArr cellsTag)) := by
  jvm_prove

theorem rmr_rleResult_getStatus_equiv (statusTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEResult_getStatus_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEResult [("status", .ext (.rleStatus statusTag))])) =
        some (.ext (.rleStatus statusTag), endSt) := by
  jvm_prove

theorem rmr_rleResult_getWarnings_equiv (warningsTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEResult_getWarnings_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEResult [("warnings", .ext (.warningsArr warningsTag))])) =
        some (.ext (.warningsArr warningsTag), endSt) := by
  jvm_prove

theorem rmr_rleResult_getCells_equiv (cellsTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEResult_getCells_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEResult [("cells", .ext (.cellsArr cellsTag))])) =
        some (.ext (.cellsArr cellsTag), endSt) := by
  jvm_prove

theorem rmr_rleResult_init_1_equiv (statusTag warningsTag cellsTag : Nat) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 RLEResult_init_1_prog
        (rmrInit
          [(0, .heapRef 0),
           (1, .ext (.rleStatus statusTag)),
           (2, .ext (.warningsArr warningsTag)),
           (3, .ext (.cellsArr cellsTag)),
           (4, .null)]
          (rmrObjHeap rmrClsRLEResult)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "status" = some (.ext (.rleStatus statusTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "warnings" = some (.ext (.warningsArr warningsTag)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cells" = some (.ext (.cellsArr cellsTag)) := by
  jvm_prove

theorem rmr_rleResult_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEResult_clinit_prog (rmrInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rmrClsRLEResult "$stable" = some (.i32 8) := by
  jvm_prove

/-! ### `RLEStatus` (3 programs) -/

theorem rmr_rleStatus_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_init_prog
        (rmrInit [(0, .heapRef 0)] (rmrObjHeap rmrClsRLEStatus)) = some (.unit, endSt) := by
  jvm_prove

theorem rmr_rleStatus_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_init_1_prog
        (rmrInit [(0, .heapRef 0), (1, .null)] (rmrObjHeap rmrClsRLEStatus)) =
        some (.unit, endSt) := by
  jvm_prove

theorem rmr_rleStatus_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_clinit_prog (rmrInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rmrClsRLEStatus "$stable" = some (.i32 8) := by
  jvm_prove

/-! ### `RLEStatus$InvalidHeader` (3 programs) -/

theorem rmr_rleStatus_invalidHeader_init_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 20 RLEStatus_InvalidHeader_init_prog
        (rmrInit [(0, .heapRef 0), (1, .str line)]
          (rmrObjHeap rmrClsRLEStatusInvalidHeader)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "line" = some (.str line) := by
  jvm_prove

theorem rmr_rleStatus_invalidHeader_getLine_equiv (line : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_InvalidHeader_getLine_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEStatusInvalidHeader [("line", .str line)])) =
        some (.str line, endSt) := by
  jvm_prove

theorem rmr_rleStatus_invalidHeader_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_InvalidHeader_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `RLEStatus$UnexpectedInput` (6 programs) -/

theorem rmr_rleStatus_unexpectedInput_init_equiv
    (input : String) (lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 RLEStatus_UnexpectedInput_init_prog
        (rmrInit
          [(0, .heapRef 0), (1, .str input), (2, .i32 lineIndex), (3, .i32 columnIndex)]
          (rmrObjHeap rmrClsRLEStatusUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "input" = some (.str input) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) := by
  jvm_prove

theorem rmr_rleStatus_unexpectedInput_getInput_equiv (input : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_UnexpectedInput_getInput_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEStatusUnexpectedInput [("input", .str input)])) =
        some (.str input, endSt) := by
  jvm_prove

theorem rmr_rleStatus_unexpectedInput_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_UnexpectedInput_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEStatusUnexpectedInput [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_rleStatus_unexpectedInput_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_UnexpectedInput_getColumnIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEStatusUnexpectedInput [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  jvm_prove

theorem rmr_rleStatus_unexpectedInput_init_1_equiv
    (input : String) (lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 RLEStatus_UnexpectedInput_init_1_prog
        (rmrInit
          [(0, .heapRef 0), (1, .str input), (2, .i32 lineIndex), (3, .i32 columnIndex), (4, .null)]
          (rmrObjHeap rmrClsRLEStatusUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "input" = some (.str input) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) := by
  jvm_prove

theorem rmr_rleStatus_unexpectedInput_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEStatus_UnexpectedInput_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `RLEWarning` (3 programs) -/

theorem rmr_rleWarning_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_init_prog
        (rmrInit [(0, .heapRef 0)] (rmrObjHeap rmrClsRLEWarning)) = some (.unit, endSt) := by
  jvm_prove

theorem rmr_rleWarning_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_init_1_prog
        (rmrInit [(0, .heapRef 0), (1, .null)] (rmrObjHeap rmrClsRLEWarning)) =
        some (.unit, endSt) := by
  jvm_prove

theorem rmr_rleWarning_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_clinit_prog (rmrInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rmrClsRLEWarning "$stable" = some (.i32 8) := by
  jvm_prove

/-! ### `RLEWarning$CharAfterEnd` (6 programs) -/

theorem rmr_rleWarning_charAfterEnd_init_equiv (lineIndex columnIndex codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 RLEWarning_CharAfterEnd_init_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .i32 codePoint)]
          (rmrObjHeap rmrClsRLEWarningCharAfterEnd)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "codePoint" = some (.i32 codePoint) := by
  jvm_prove

theorem rmr_rleWarning_charAfterEnd_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_CharAfterEnd_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningCharAfterEnd [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_rleWarning_charAfterEnd_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_CharAfterEnd_getColumnIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningCharAfterEnd [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  jvm_prove

theorem rmr_rleWarning_charAfterEnd_getCodePoint_equiv (codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_CharAfterEnd_getCodePoint_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningCharAfterEnd [("codePoint", .i32 codePoint)])) =
        some (.i32 codePoint, endSt) := by
  jvm_prove

theorem rmr_rleWarning_charAfterEnd_init_1_equiv (lineIndex columnIndex codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 RLEWarning_CharAfterEnd_init_1_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex),
           (3, .i32 codePoint), (4, .null)]
          (rmrObjHeap rmrClsRLEWarningCharAfterEnd)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "codePoint" = some (.i32 codePoint) := by
  jvm_prove

theorem rmr_rleWarning_charAfterEnd_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_CharAfterEnd_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `RLEWarning$DuplicateOffset` (6 programs) -/

theorem rmr_rleWarning_duplicateOffset_init_equiv (lineIndex x y : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 RLEWarning_DuplicateOffset_init_prog
        (rmrInit [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 x), (3, .i32 y)]
          (rmrObjHeap rmrClsRLEWarningDuplicateOffset)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "x" = some (.i32 x) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "y" = some (.i32 y) := by
  jvm_prove

theorem rmr_rleWarning_duplicateOffset_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_DuplicateOffset_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningDuplicateOffset [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_rleWarning_duplicateOffset_getX_equiv (x : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_DuplicateOffset_getX_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningDuplicateOffset [("x", .i32 x)])) =
        some (.i32 x, endSt) := by
  jvm_prove

theorem rmr_rleWarning_duplicateOffset_getY_equiv (y : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_DuplicateOffset_getY_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningDuplicateOffset [("y", .i32 y)])) =
        some (.i32 y, endSt) := by
  jvm_prove

theorem rmr_rleWarning_duplicateOffset_init_1_equiv (lineIndex x y : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 RLEWarning_DuplicateOffset_init_1_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 x), (3, .i32 y), (4, .null)]
          (rmrObjHeap rmrClsRLEWarningDuplicateOffset)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "x" = some (.i32 x) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "y" = some (.i32 y) := by
  jvm_prove

theorem rmr_rleWarning_duplicateOffset_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_DuplicateOffset_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `RLEWarning$UnexpectedChar` (6 programs) -/

theorem rmr_rleWarning_unexpectedChar_init_equiv (lineIndex columnIndex codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 RLEWarning_UnexpectedChar_init_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .i32 codePoint)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedChar)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "codePoint" = some (.i32 codePoint) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedChar_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedChar_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedChar [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedChar_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedChar_getColumnIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedChar [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedChar_getCodePoint_equiv (codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedChar_getCodePoint_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedChar [("codePoint", .i32 codePoint)])) =
        some (.i32 codePoint, endSt) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedChar_init_1_equiv (lineIndex columnIndex codePoint : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 RLEWarning_UnexpectedChar_init_1_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex),
           (3, .i32 codePoint), (4, .null)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedChar)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "codePoint" = some (.i32 codePoint) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedChar_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedChar_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `RLEWarning$UnexpectedInput` (6 programs) -/

theorem rmr_rleWarning_unexpectedInput_init_equiv
    (lineIndex columnIndex : UInt32) (input : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 RLEWarning_UnexpectedInput_init_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .str input)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "input" = some (.str input) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedInput_getLineIndex_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedInput_getLineIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedInput [("lineIndex", .i32 lineIndex)])) =
        some (.i32 lineIndex, endSt) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedInput_getColumnIndex_equiv (columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedInput_getColumnIndex_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedInput [("columnIndex", .i32 columnIndex)])) =
        some (.i32 columnIndex, endSt) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedInput_getInput_equiv (input : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedInput_getInput_prog
        (rmrInit [(0, .heapRef 0)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedInput [("input", .str input)])) =
        some (.str input, endSt) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedInput_init_1_equiv
    (lineIndex columnIndex : UInt32) (input : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 15 RLEWarning_UnexpectedInput_init_1_prog
        (rmrInit
          [(0, .heapRef 0), (1, .i32 lineIndex), (2, .i32 columnIndex), (3, .str input), (4, .null)]
          (rmrObjHeap rmrClsRLEWarningUnexpectedInput)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "lineIndex" = some (.i32 lineIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "columnIndex" = some (.i32 columnIndex) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "input" = some (.str input) := by
  jvm_prove

theorem rmr_rleWarning_unexpectedInput_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 RLEWarning_UnexpectedInput_clinit_prog (rmrInit []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### `SerializationMessages_jbNonAndroidMainKt` (11 programs) -/

theorem rmr_serMsgs_unexpectedInputMessage_equiv
    (input : String) (lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 35 SerializationMessages_jbNonAndroidMainKt_UnexpectedInputMessage_prog
        (rmrInit [(0, .str input), (1, .i32 lineIndex), (2, .i32 columnIndex)]) =
        some (.ext (.paramStr
          "Unexpected input \"%s\" starting on line %d, character %d"
          [.str input, .int lineIndex, .int columnIndex]), endSt) := by
  jvm_prove

theorem rmr_serMsgs_unexpectedCharacterMessage_equiv
    (ch lineIndex columnIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 30 SerializationMessages_jbNonAndroidMainKt_UnexpectedCharacterMessage_prog
        (rmrInit [(0, .i32 ch), (1, .i32 lineIndex), (2, .i32 columnIndex)]) =
        some (.ext (.paramStr
          "Unexpected character %c on line %d, offset %d interpreted as on"
          [.char ch, .int lineIndex, .int columnIndex]), endSt) := by
  jvm_prove

theorem rmr_serMsgs_unexpectedHeaderMessage_equiv (header : String) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 25 SerializationMessages_jbNonAndroidMainKt_UnexpectedHeaderMessage_prog
        (rmrInit [(0, .str header)]) =
        some (.ext (.paramStr "Unexpected header, found %s" [.str header]), endSt) := by
  jvm_prove

theorem rmr_serMsgs_unexpectedShortLineMessage_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 20 SerializationMessages_jbNonAndroidMainKt_UnexpectedShortLineMessage_prog
        (rmrInit [(0, .i32 lineIndex)]) =
        some (.ext (.paramStr "Line %dx is unexpectedly short" [.int lineIndex]), endSt) := by
  jvm_prove

theorem rmr_serMsgs_unexpectedBlankLineMessage_equiv (lineIndex : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 20 SerializationMessages_jbNonAndroidMainKt_UnexpectedBlankLineMessage_prog
        (rmrInit [(0, .i32 lineIndex)]) =
        some (.ext (.paramStr "Unexpected blank line at line %d" [.int lineIndex]), endSt) := by
  jvm_prove

theorem rmr_serMsgs_getUnexpectedEmptyFileMessage_equiv (fmt : String) (args : List RmrParamArg) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 SerializationMessages_jbNonAndroidMainKt_getUnexpectedEmptyFileMessage_prog
        (rmrInit []
          (rmrStaticHeap rmrClsSerMsgs "UnexpectedEmptyFileMessage" (.ext (.paramStr fmt args)))) =
        some (.ext (.paramStr fmt args), endSt) := by
  jvm_prove

theorem rmr_serMsgs_getRuleNotSupportedMessage_equiv (fmt : String) (args : List RmrParamArg) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 SerializationMessages_jbNonAndroidMainKt_getRuleNotSupportedMessage_prog
        (rmrInit []
          (rmrStaticHeap rmrClsSerMsgs "RuleNotSupportedMessage" (.ext (.paramStr fmt args)))) =
        some (.ext (.paramStr fmt args), endSt) := by
  jvm_prove

theorem rmr_serMsgs_duplicateTopLeftCoordinateMessage_equiv (packedOffset : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 30 SerializationMessages_jbNonAndroidMainKt_DuplicateTopLeftCoordinateMessage_prog
        (rmrInit [(0, .i64 packedOffset)]) =
        some (.ext (.paramStr
          "Duplicate top-left coordinate instruction, overwriting with (%d, %d)"
          [.int (packedOffset >>> 32).toUInt32, .int packedOffset.toUInt32]), endSt) := by
  jvm_prove

theorem rmr_serMsgs_getEmptyInput_equiv (fmt : String) (args : List RmrParamArg) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 10 SerializationMessages_jbNonAndroidMainKt_getEmptyInput_prog
        (rmrInit []
          (rmrStaticHeap rmrClsSerMsgs "EmptyInput" (.ext (.paramStr fmt args)))) =
        some (.ext (.paramStr fmt args), endSt) := by
  jvm_prove

theorem rmr_serMsgs_unexpectedNodeIdMessage_equiv (lineIndex first last : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 35 SerializationMessages_jbNonAndroidMainKt_UnexpectedNodeIdMessage_prog
        (rmrInit [(0, .i32 lineIndex), (1, .ext (.intRange first last))]) =
        some (.ext (.paramStr
          "Invalid node id on line %d, characters %d-%d"
          [.int lineIndex, .int first, .int last]), endSt) := by
  jvm_prove

theorem rmr_serMsgs_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes rmrHooks 30 SerializationMessages_jbNonAndroidMainKt_clinit_prog
        (rmrInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? rmrClsSerMsgs "UnexpectedEmptyFileMessage" =
        some (.ext (.paramStr "Unexpected empty file, assuming blank pattern" [])) ∧
      endSt.jvmHeap.getStatic? rmrClsSerMsgs "RuleNotSupportedMessage" =
        some (.ext (.paramStr "Ruleset not supported" [])) ∧
      endSt.jvmHeap.getStatic? rmrClsSerMsgs "EmptyInput" =
        some (.ext (.paramStr "Input was empty, could not parse" [])) := by
  jvm_prove

end Algorithm.KotlinJvmVerification
