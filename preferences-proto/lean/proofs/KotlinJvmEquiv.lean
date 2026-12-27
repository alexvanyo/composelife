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

import Jvm.Audit
import ComposeLife.PreferencesProto.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ProtoEnums
import proofs.KotlinJvmEquiv.ProtoValueMessages
import proofs.KotlinJvmEquiv.PreferencesProtoMessage

/-!
# Root JVM Bytecode Equivalence Audit for `:preferences-proto`

Aggregates all JVM bytecode formal verification theorems across all 27 `:preferences-proto`
desktop JVM `.class` files (193 methods, 4969 JVM instructions), discharges the cross-module
`ComposeLife.PreferencesProto.Contract` contracts for downstream modules (`:preferences`), and
verifies zero custom axioms and 100% lifted-program coverage via `#audit_jvm_equiv_axioms`.
-/

namespace PreferencesProto.KotlinJvmVerification

open PreferencesProto.KotlinJvmBytecode
open ComposeLife.PreferencesProto.Contract
open Jvm

private theorem mkProtoEnumContract
    (cls : String) (names : List String)
    (fromValueProg adapterFromValueProg getValueProg : List JvmInstr)
    (hFromValue : ∀ v : UInt32,
      ∃ endSt,
        runJvmRes peHooks1 20 fromValueProg
          (peInitState [(0, .i32 v)] (peEnumInitHeap cls names)) =
          some (peFromValueRes names.length v, endSt) ∧
        endSt.jvmHeap = peEnumInitHeap cls names)
    (hAdapter : ∀ v : UInt32,
      ∃ endSt,
        runJvmRes peHooks 25 adapterFromValueProg
          (peInitState [(0, .heapRef (names.length + 2)), (1, .i32 v)] (peEnumInitHeap cls names)) =
          some (peFromValueRes names.length v, endSt) ∧
        endSt.jvmHeap = peEnumInitHeap cls names)
    (hGetValue : ∀ v : UInt32,
      let jh0 := (({} : JvmHeap PeExt).alloc
        (.instance cls [("value", .i32 v), ("ordinal", .i32 0), ("name", .str "")])).2
      ∃ endSt,
        runJvmRes peBaseHooks 10 getValueProg (peInitState [(0, .heapRef 0)] jh0) =
          some (.i32 v, endSt)) :
    ProtoEnumCalleeContract names.length (fun i => .heapRef i)
      (fun v => (runJvmRes peHooks1 20 fromValueProg
        (peInitState [(0, .i32 v)] (peEnumInitHeap cls names))).map Prod.fst)
      (fun v => (runJvmRes peHooks 25 adapterFromValueProg
        (peInitState [(0, .heapRef (names.length + 2)), (1, .i32 v)] (peEnumInitHeap cls names))).map Prod.fst)
      (fun v =>
        let jh0 := (({} : JvmHeap PeExt).alloc
          (.instance cls [("value", .i32 v), ("ordinal", .i32 0), ("name", .str "")])).2
        (runJvmRes peBaseHooks 10 getValueProg (peInitState [(0, .heapRef 0)] jh0)).map Prod.fst) where
  fromValueInRange v hlt := by
    obtain ⟨_, h, _⟩ := hFromValue v
    simp [h, peFromValueRes, hlt]
  fromValueOutOfRange v hge := by
    obtain ⟨_, h, _⟩ := hFromValue v
    simp [h, peFromValueRes, Nat.not_lt.mpr hge]
  adapterFromValueMatches v := by
    obtain ⟨_, h1, _⟩ := hFromValue v
    obtain ⟨_, h2, _⟩ := hAdapter v
    simp [h1, h2]
  getValueMatches v := by
    obtain ⟨_, h⟩ := hGetValue v
    simp [h]

private def pvmExtractStrVal? : Option (PvmVal × PvmState) → Option String
  | some (.str s, _) => some s
  | _ => none

private def pvmExtractFloatVal? : Option (PvmVal × PvmState) → Option Float32
  | some (.f32 f, _) => some f
  | _ => none

private def pvmExtractNewObj? : Option (PvmVal × PvmState) → Option (HeapObj PvmExt)
  | some (.heapRef addr, endSt) => endSt.jvmHeap.get? addr
  | _ => none

private def pvmExtractWriteLog? (wAddr : Nat) : Option (PvmVal × PvmState) → Option (List PvmWriteEvent)
  | some (.unit, endSt) =>
    match endSt.jvmHeap.get? wAddr with
    | some (.instance _ [("events", .ext (.writeLog evs))]) => some evs
    | _ => none
  | _ => none

private def mkStrMsgHeap (cls : String) (kind : PvmAdapterKind) (s : String) (u : List UInt8) :
    JvmHeap PvmExt :=
  ⟨#[.instance cls (pvmMkStrProtoFields (.str s) (.ext (.byteString u)) kind)], []⟩

private def mkStrEncodeHeap (cls : String) (kind : PvmAdapterKind) (s : String) (u : List UInt8) :
    JvmHeap PvmExt :=
  ⟨#[.instance pvmClsProtoWriter [("events", .ext (.writeLog []))],
     .instance cls (pvmMkStrProtoFields (.str s) (.ext (.byteString u)) kind)], []⟩

private def mkStrDecodeHeap (entries : List PvmReadEntry) (u : List UInt8) : JvmHeap PvmExt :=
  ⟨#[.instance pvmClsProtoReader [("state", .ext (.readerState ⟨0, entries, none, [], u⟩))]], []⟩

abbrev ValidStrReadStream := { entries : List PvmReadEntry // ∀ e ∈ entries, pvmStrEntryValid e }

abbrev ValidRrReadStream := { entries : List PvmReadEntry // ∀ e ∈ entries, pvmRrEntryValid e }

private def mkRrMsgHeap (sf cf : Float32) (u : List UInt8) : JvmHeap PvmExt :=
  ⟨#[.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u)))], []⟩

private def mkRrEncodeHeap (sf cf : Float32) (u : List UInt8) : JvmHeap PvmExt :=
  ⟨#[.instance pvmClsProtoWriter [("events", .ext (.writeLog []))],
     .instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u)))], []⟩

theorem dateTimePeriodProto_satisfies_contract :
    StringValueProtoCalleeContract
      (fun s u => (if s == "" then [] else [PvmWriteEvent.strTag 1 s]) ++ [PvmWriteEvent.rawBytes u])
      (fun (stream : ValidStrReadStream) u =>
        HeapObj.instance pvmClsDtp
          (pvmMkStrProtoFields (.str (pvmFoldStrEntries "" [] stream.val).1) (.ext (.byteString u)) .dateTimePeriod))
      (fun s u => HeapObj.instance pvmClsDtp (pvmMkStrProtoFields (.str s) (.ext (.byteString u)) .dateTimePeriod))
      (fun s u => pvmExtractStrVal? (runJvmRes pvmDtpHooks 10 DateTimePeriodProto_getValue__prog
        (initPvmState [(0, .heapRef 0)] (mkStrMsgHeap pvmClsDtp .dateTimePeriod s u))))
      (fun s u => pvmExtractNewObj? (runJvmRes pvmDtpHooks 20 DateTimePeriodProto_copy_prog
        (initPvmState [(0, .null), (1, .str s), (2, .ext (.byteString u))] {})))
      (fun s u => pvmExtractNewObj? (runJvmRes pvmDtpHooks 15 DateTimePeriodProto_Companion_ADAPTER_1_redact_prog
        (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrMsgHeap pvmClsDtp .dateTimePeriod s u))))
      (fun s u => pvmExtractWriteLog? 0 (runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encode_prog
        (initPvmState [(0, .null), (1, .heapRef 0), (2, .heapRef 1)]
          (mkStrEncodeHeap pvmClsDtp .dateTimePeriod s u))))
      (fun stream u => pvmExtractNewObj? (runJvmRes pvmDtpHooks (stream.val.length * 24 + 40)
        DateTimePeriodProto_Companion_ADAPTER_1_decode_prog
        (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrDecodeHeap stream.val u)))) where
  getValueMatches s u := by
    obtain ⟨_, h⟩ := dateTimePeriodProto_getValue__equiv 0 s u 0
      (mkStrMsgHeap pvmClsDtp .dateTimePeriod s u) rfl
    simp [h, pvmExtractStrVal?]
  copyUpdatesValue s u := by
    obtain ⟨_, h, hObj⟩ := dateTimePeriodProto_copy_equiv .null s u {}
    simp [h, pvmExtractNewObj?]
    exact hObj
  redactClearsUnknownFields s u := by
    obtain ⟨_, h, hObj⟩ := dateTimePeriodProto_adapter_redact_equiv .null 0 s u 0
      (mkStrMsgHeap pvmClsDtp .dateTimePeriod s u) rfl rfl
    simp [h, pvmExtractNewObj?, hObj]
  encodeOmitsDefault s u := by
    obtain ⟨_, h, hW⟩ := dateTimePeriodProto_adapter_encode_equiv .null 0 1 (by decide) [] s u 0
      (mkStrEncodeHeap pvmClsDtp .dateTimePeriod s u) rfl rfl rfl
    simp [h, pvmExtractWriteLog?, hW]
  decodeFoldsStream stream u := by
    obtain ⟨_, h, hObj, _⟩ := dateTimePeriodProto_adapter_decode_equiv .null 0 0 stream.val stream.property u
      (mkStrDecodeHeap stream.val u) rfl rfl
    simp [h, pvmExtractNewObj?, hObj]

theorem uuidProto_satisfies_contract :
    StringValueProtoCalleeContract
      (fun s u => (if s == "" then [] else [PvmWriteEvent.strTag 1 s]) ++ [PvmWriteEvent.rawBytes u])
      (fun (stream : ValidStrReadStream) u =>
        HeapObj.instance pvmClsUuid
          (pvmMkStrProtoFields (.str (pvmFoldStrEntries "" [] stream.val).1) (.ext (.byteString u)) .uuid))
      (fun s u => HeapObj.instance pvmClsUuid (pvmMkStrProtoFields (.str s) (.ext (.byteString u)) .uuid))
      (fun s u => pvmExtractStrVal? (runJvmRes pvmUuidHooks 10 UUIDProto_getValue__prog
        (initPvmState [(0, .heapRef 0)] (mkStrMsgHeap pvmClsUuid .uuid s u))))
      (fun s u => pvmExtractNewObj? (runJvmRes pvmUuidHooks 20 UUIDProto_copy_prog
        (initPvmState [(0, .null), (1, .str s), (2, .ext (.byteString u))] {})))
      (fun s u => pvmExtractNewObj? (runJvmRes pvmUuidHooks 15 UUIDProto_Companion_ADAPTER_1_redact_prog
        (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrMsgHeap pvmClsUuid .uuid s u))))
      (fun s u => pvmExtractWriteLog? 0 (runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encode_prog
        (initPvmState [(0, .null), (1, .heapRef 0), (2, .heapRef 1)]
          (mkStrEncodeHeap pvmClsUuid .uuid s u))))
      (fun stream u => pvmExtractNewObj? (runJvmRes pvmUuidHooks (stream.val.length * 24 + 40)
        UUIDProto_Companion_ADAPTER_1_decode_prog
        (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrDecodeHeap stream.val u)))) where
  getValueMatches s u := by
    obtain ⟨_, h⟩ := uuidProto_getValue__equiv 0 s u 0
      (mkStrMsgHeap pvmClsUuid .uuid s u) rfl
    simp [h, pvmExtractStrVal?]
  copyUpdatesValue s u := by
    obtain ⟨_, h, hObj⟩ := uuidProto_copy_equiv .null s u {}
    simp [h, pvmExtractNewObj?]
    exact hObj
  redactClearsUnknownFields s u := by
    obtain ⟨_, h, hObj⟩ := uuidProto_adapter_redact_equiv .null 0 s u 0
      (mkStrMsgHeap pvmClsUuid .uuid s u) rfl rfl
    simp [h, pvmExtractNewObj?, hObj]
  encodeOmitsDefault s u := by
    obtain ⟨_, h, hW⟩ := uuidProto_adapter_encode_equiv .null 0 1 (by decide) [] s u 0
      (mkStrEncodeHeap pvmClsUuid .uuid s u) rfl rfl rfl
    simp [h, pvmExtractWriteLog?, hW]
  decodeFoldsStream stream u := by
    obtain ⟨_, h, hObj, _⟩ := uuidProto_adapter_decode_equiv .null 0 0 stream.val stream.property u
      (mkStrDecodeHeap stream.val u) rfl rfl
    simp [h, pvmExtractNewObj?, hObj]

theorem roundRectangleProto_satisfies_contract :
    RoundRectangleProtoCalleeContract
      (fun sf cf u =>
        (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [PvmWriteEvent.floatTag 1 sf]) ++
        (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [PvmWriteEvent.floatTag 2 cf]) ++
        [PvmWriteEvent.rawBytes u])
      (fun (stream : ValidRrReadStream) u =>
        let r := pvmFoldRrEntries (Float32.ofBits 0) (Float32.ofBits 0) [] stream.val
        HeapObj.instance pvmClsRr (pvmMkRrProtoFields r.1 r.2.1 (.ext (.byteString u))))
      (fun sf cf u => HeapObj.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u))))
      (fun sf cf u => pvmExtractFloatVal? (runJvmRes pvmRrHooks 10 RoundRectangleProto_getSize_fraction_prog
        (initPvmState [(0, .heapRef 0)] (mkRrMsgHeap sf cf u))))
      (fun sf cf u => pvmExtractFloatVal? (runJvmRes pvmRrHooks 10 RoundRectangleProto_getCorner_fraction_prog
        (initPvmState [(0, .heapRef 0)] (mkRrMsgHeap sf cf u))))
      (fun sf cf u => pvmExtractNewObj? (runJvmRes pvmRrHooks 15 RoundRectangleProto_copy_prog
        (initPvmState [(0, .null), (1, .f32 sf), (2, .f32 cf), (3, .ext (.byteString u))] {})))
      (fun sf cf u => pvmExtractNewObj? (runJvmRes pvmRrHooks 15 RoundRectangleProto_Companion_ADAPTER_1_redact_prog
        (initPvmState [(0, .null), (1, .heapRef 0)] (mkRrMsgHeap sf cf u))))
      (fun sf cf u => pvmExtractWriteLog? 0 (runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_prog
        (initPvmState [(0, .null), (1, .heapRef 0), (2, .heapRef 1)] (mkRrEncodeHeap sf cf u))))
      (fun stream u => pvmExtractNewObj? (runJvmRes pvmRrHooks (stream.val.length * 32 + 40)
        RoundRectangleProto_Companion_ADAPTER_1_decode_prog
        (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrDecodeHeap stream.val u)))) where
  getSizeFractionMatches sf cf u := by
    obtain ⟨_, h⟩ := roundRectangleProto_getSize_fraction_equiv 0 sf cf u 0 (mkRrMsgHeap sf cf u) rfl
    simp [h, pvmExtractFloatVal?]
  getCornerFractionMatches sf cf u := by
    obtain ⟨_, h⟩ := roundRectangleProto_getCorner_fraction_equiv 0 sf cf u 0 (mkRrMsgHeap sf cf u) rfl
    simp [h, pvmExtractFloatVal?]
  copyUpdatesFields sf cf u := by
    obtain ⟨_, h, hObj⟩ := roundRectangleProto_copy_equiv .null sf cf u {}
    simp [h, pvmExtractNewObj?]
    exact hObj
  redactClearsUnknownFields sf cf u := by
    obtain ⟨_, h, hObj⟩ := roundRectangleProto_adapter_redact_equiv .null 0 sf cf u 0
      (mkRrMsgHeap sf cf u) rfl rfl
    simp [h, pvmExtractNewObj?, hObj]
  encodeOmitsDefault sf cf u := by
    obtain ⟨_, h, hW⟩ := roundRectangleProto_adapter_encode_equiv .null 0 1 (by decide) [] sf cf u 0
      (mkRrEncodeHeap sf cf u) rfl rfl rfl
    simp [h, pvmExtractWriteLog?, hW]
  decodeFoldsStream stream u := by
    obtain ⟨_, h, hObj, _⟩ := roundRectangleProto_adapter_decode_equiv .null 0 0 stream.val stream.property u
      (mkStrDecodeHeap stream.val u) rfl rfl rfl
    simp [h, pvmExtractNewObj?, hObj]

private def mkPpmHeap (m : PpmModel) : JvmHeap PpmExt :=
  ⟨#[.instance ppmClsProto (ppmFields m 0)], []⟩

private def ppmExtractNewObj? : Option (PpmVal × PpmState) → Option (HeapObj PpmExt)
  | some (.heapRef addr, endSt) => endSt.jvmHeap.get? addr
  | _ => none

private def ppmExtractI32? : Option (PpmVal × PpmState) → Option UInt32
  | some (.i32 v, _) => some v
  | _ => none

private def ppmExtractLog? : Option (PpmVal × PpmState) → Option (List PpmEncodedEntry)
  | some (.unit, endSt) => some endSt.heap.writerLog
  | _ => none

theorem preferencesProtoMessage_satisfies_contract (oracle : PpmOracle) :
    PreferencesProtoMessageCalleeContract
      (fun m => HeapObj.instance ppmClsProto (ppmFields m 0))
      (fun base ovr mask => ppmApplyCopyDefault base ovr mask)
      (fun m => ppmRedact oracle m)
      (fun m => ppmEncodedSize oracle m)
      (fun m => ppmEncodeEntries m)
      (fun (hp : PpmHeap) => (ppmDecodeModel oracle hp).model)
      (fun m => ppmExtractNewObj? (runJvmRes (ppmL1Hooks oracle) 60 PreferencesProto_copy_prog
        (ppmInitState (ppmModelSlots (.heapRef 0) m) {} {})))
      (fun base ovr mask => ppmExtractNewObj? (runJvmRes (ppmL2Hooks oracle) 210 PreferencesProto_copy_default_prog
        (ppmInitState (ppmModelSlots (.heapRef 0) ovr ++ [(25, .i32 mask), (26, .null)]) (mkPpmHeap base) {})))
      (fun m => ppmExtractNewObj? (runJvmRes (ppmL3Hooks oracle) 500 PreferencesProto_Companion_ADAPTER_1_redact_prog
        (ppmInitState [(0, .null), (1, .heapRef 0)] (mkPpmHeap m) {})))
      (fun m => ppmExtractI32? (runJvmRes (ppmBaseHooks oracle) 280 PreferencesProto_Companion_ADAPTER_1_encodedSize_prog
        (ppmInitState [(0, .null), (1, .heapRef 0)] (mkPpmHeap m) {})))
      (fun m => ppmExtractLog? (runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_prog
        (ppmInitState [(0, .null), (1, .ext .protoWriter), (2, .heapRef 0)] (mkPpmHeap m) {})))
      (fun hp => ppmExtractNewObj? (runJvmRes (ppmDecodeBridgeHooks oracle (220 + 40 * hp.readerEvents.length)) 15
        PreferencesProto_Companion_ADAPTER_1_decode_1_prog
        (ppmInitState [(0, .null), (1, .ext .protoReader)] {} hp))) where
  copyMatches m := by
    obtain ⟨_, h, hObj⟩ := preferencesProto_copy_equiv oracle 0 m {} {} rfl
    rw [h]; exact hObj
  copyDefaultMatches base ovr mask := by
    obtain ⟨_, h, hObj⟩ := preferencesProto_copy_default_equiv oracle 0 base ovr 0 mask (mkPpmHeap base) {} rfl rfl
    rw [h]; exact hObj
  redactMatches m := by
    obtain ⟨_, h, hObj⟩ := preferencesProto_companion_adapter_redact_equiv oracle .null 0 m 0
      (mkPpmHeap m) {} rfl (fun _ _ => rfl)
    rw [h]; exact hObj
  encodedSizeMatches m := by
    obtain ⟨_, h, _⟩ := preferencesProto_companion_adapter_encodedSize_equiv oracle .null 0 m 0
      (mkPpmHeap m) {} rfl (fun _ _ => rfl)
    rw [h]; rfl
  encodeMatches m := by
    obtain ⟨_, h, hLog⟩ := preferencesProto_companion_adapter_encode_equiv oracle .null 0 m 0
      (mkPpmHeap m) {} rfl (fun _ _ => rfl)
    rw [h]
    change some _ = some (ppmEncodeEntries m)
    rw [hLog]
    exact congrArg some (List.nil_append _)
  decodeMatches hp := by
    obtain ⟨_, _, h, hObj, _, _, _, _⟩ :=
      preferencesProto_companion_adapter_decode_1_equiv oracle .null {} hp (fun _ _ => rfl)
    rw [h]; exact hObj

/-- Bundled cross-module contract discharge for `:preferences-proto` covering all 5 Wire proto
    enums, all 3 value messages (`DateTimePeriodProto`, `UUIDProto`, `RoundRectangleProto`), and
    `PreferencesProto` across all 27 desktop JVM `.class` files. -/
theorem preferencesProto_satisfies_contract (oracle : PpmOracle) :
    PreferencesProtoCalleeContract
      (ProtoEnumCalleeContract peAlgorithmNames.length (fun i => .heapRef i)
        (fun v => (runJvmRes peHooks1 20 AlgorithmProto_fromValue_prog
          (peInitState [(0, .i32 v)] (peEnumInitHeap algorithmProtoClass peAlgorithmNames))).map Prod.fst)
        (fun v => (runJvmRes peHooks 25 AlgorithmProto_Companion_ADAPTER_1_fromValue_1_prog
          (peInitState [(0, .heapRef (peAlgorithmNames.length + 2)), (1, .i32 v)]
            (peEnumInitHeap algorithmProtoClass peAlgorithmNames))).map Prod.fst)
        (fun v =>
          let jh0 := (({} : JvmHeap PeExt).alloc
            (.instance algorithmProtoClass [("value", .i32 v), ("ordinal", .i32 0), ("name", .str "")])).2
          (runJvmRes peBaseHooks 10 AlgorithmProto_getValue_prog (peInitState [(0, .heapRef 0)] jh0)).map Prod.fst))
      (ProtoEnumCalleeContract peCurrentShapeTypeNames.length (fun i => .heapRef i)
        (fun v => (runJvmRes peHooks1 20 CurrentShapeTypeProto_fromValue_prog
          (peInitState [(0, .i32 v)] (peEnumInitHeap currentShapeTypeProtoClass peCurrentShapeTypeNames))).map Prod.fst)
        (fun v => (runJvmRes peHooks 25 CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_1_prog
          (peInitState [(0, .heapRef (peCurrentShapeTypeNames.length + 2)), (1, .i32 v)]
            (peEnumInitHeap currentShapeTypeProtoClass peCurrentShapeTypeNames))).map Prod.fst)
        (fun v =>
          let jh0 := (({} : JvmHeap PeExt).alloc
            (.instance currentShapeTypeProtoClass [("value", .i32 v), ("ordinal", .i32 0), ("name", .str "")])).2
          (runJvmRes peBaseHooks 10 CurrentShapeTypeProto_getValue_prog (peInitState [(0, .heapRef 0)] jh0)).map Prod.fst))
      (ProtoEnumCalleeContract peDarkThemeConfigNames.length (fun i => .heapRef i)
        (fun v => (runJvmRes peHooks1 20 DarkThemeConfigProto_fromValue_prog
          (peInitState [(0, .i32 v)] (peEnumInitHeap darkThemeConfigProtoClass peDarkThemeConfigNames))).map Prod.fst)
        (fun v => (runJvmRes peHooks 25 DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_1_prog
          (peInitState [(0, .heapRef (peDarkThemeConfigNames.length + 2)), (1, .i32 v)]
            (peEnumInitHeap darkThemeConfigProtoClass peDarkThemeConfigNames))).map Prod.fst)
        (fun v =>
          let jh0 := (({} : JvmHeap PeExt).alloc
            (.instance darkThemeConfigProtoClass [("value", .i32 v), ("ordinal", .i32 0), ("name", .str "")])).2
          (runJvmRes peBaseHooks 10 DarkThemeConfigProto_getValue_prog (peInitState [(0, .heapRef 0)] jh0)).map Prod.fst))
      (ProtoEnumCalleeContract peQuickAccessSettingNames.length (fun i => .heapRef i)
        (fun v => (runJvmRes peHooks1 20 QuickAccessSettingProto_fromValue_prog
          (peInitState [(0, .i32 v)] (peEnumInitHeap quickAccessSettingProtoClass peQuickAccessSettingNames))).map Prod.fst)
        (fun v => (runJvmRes peHooks 25 QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_1_prog
          (peInitState [(0, .heapRef (peQuickAccessSettingNames.length + 2)), (1, .i32 v)]
            (peEnumInitHeap quickAccessSettingProtoClass peQuickAccessSettingNames))).map Prod.fst)
        (fun v =>
          let jh0 := (({} : JvmHeap PeExt).alloc
            (.instance quickAccessSettingProtoClass [("value", .i32 v), ("ordinal", .i32 0), ("name", .str "")])).2
          (runJvmRes peBaseHooks 10 QuickAccessSettingProto_getValue_prog (peInitState [(0, .heapRef 0)] jh0)).map Prod.fst))
      (ProtoEnumCalleeContract peToolConfigNames.length (fun i => .heapRef i)
        (fun v => (runJvmRes peHooks1 20 ToolConfigProto_fromValue_prog
          (peInitState [(0, .i32 v)] (peEnumInitHeap toolConfigProtoClass peToolConfigNames))).map Prod.fst)
        (fun v => (runJvmRes peHooks 25 ToolConfigProto_Companion_ADAPTER_1_fromValue_1_prog
          (peInitState [(0, .heapRef (peToolConfigNames.length + 2)), (1, .i32 v)]
            (peEnumInitHeap toolConfigProtoClass peToolConfigNames))).map Prod.fst)
        (fun v =>
          let jh0 := (({} : JvmHeap PeExt).alloc
            (.instance toolConfigProtoClass [("value", .i32 v), ("ordinal", .i32 0), ("name", .str "")])).2
          (runJvmRes peBaseHooks 10 ToolConfigProto_getValue_prog (peInitState [(0, .heapRef 0)] jh0)).map Prod.fst))
      (StringValueProtoCalleeContract
        (fun s u => (if s == "" then [] else [PvmWriteEvent.strTag 1 s]) ++ [PvmWriteEvent.rawBytes u])
        (fun (stream : ValidStrReadStream) u =>
          HeapObj.instance pvmClsDtp
            (pvmMkStrProtoFields (.str (pvmFoldStrEntries "" [] stream.val).1) (.ext (.byteString u)) .dateTimePeriod))
        (fun s u => HeapObj.instance pvmClsDtp (pvmMkStrProtoFields (.str s) (.ext (.byteString u)) .dateTimePeriod))
        (fun s u => pvmExtractStrVal? (runJvmRes pvmDtpHooks 10 DateTimePeriodProto_getValue__prog
          (initPvmState [(0, .heapRef 0)] (mkStrMsgHeap pvmClsDtp .dateTimePeriod s u))))
        (fun s u => pvmExtractNewObj? (runJvmRes pvmDtpHooks 20 DateTimePeriodProto_copy_prog
          (initPvmState [(0, .null), (1, .str s), (2, .ext (.byteString u))] {})))
        (fun s u => pvmExtractNewObj? (runJvmRes pvmDtpHooks 15 DateTimePeriodProto_Companion_ADAPTER_1_redact_prog
          (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrMsgHeap pvmClsDtp .dateTimePeriod s u))))
        (fun s u => pvmExtractWriteLog? 0 (runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encode_prog
          (initPvmState [(0, .null), (1, .heapRef 0), (2, .heapRef 1)]
            (mkStrEncodeHeap pvmClsDtp .dateTimePeriod s u))))
        (fun stream u => pvmExtractNewObj? (runJvmRes pvmDtpHooks (stream.val.length * 24 + 40)
          DateTimePeriodProto_Companion_ADAPTER_1_decode_prog
          (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrDecodeHeap stream.val u)))))
      (StringValueProtoCalleeContract
        (fun s u => (if s == "" then [] else [PvmWriteEvent.strTag 1 s]) ++ [PvmWriteEvent.rawBytes u])
        (fun (stream : ValidStrReadStream) u =>
          HeapObj.instance pvmClsUuid
            (pvmMkStrProtoFields (.str (pvmFoldStrEntries "" [] stream.val).1) (.ext (.byteString u)) .uuid))
        (fun s u => HeapObj.instance pvmClsUuid (pvmMkStrProtoFields (.str s) (.ext (.byteString u)) .uuid))
        (fun s u => pvmExtractStrVal? (runJvmRes pvmUuidHooks 10 UUIDProto_getValue__prog
          (initPvmState [(0, .heapRef 0)] (mkStrMsgHeap pvmClsUuid .uuid s u))))
        (fun s u => pvmExtractNewObj? (runJvmRes pvmUuidHooks 20 UUIDProto_copy_prog
          (initPvmState [(0, .null), (1, .str s), (2, .ext (.byteString u))] {})))
        (fun s u => pvmExtractNewObj? (runJvmRes pvmUuidHooks 15 UUIDProto_Companion_ADAPTER_1_redact_prog
          (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrMsgHeap pvmClsUuid .uuid s u))))
        (fun s u => pvmExtractWriteLog? 0 (runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encode_prog
          (initPvmState [(0, .null), (1, .heapRef 0), (2, .heapRef 1)]
            (mkStrEncodeHeap pvmClsUuid .uuid s u))))
        (fun stream u => pvmExtractNewObj? (runJvmRes pvmUuidHooks (stream.val.length * 24 + 40)
          UUIDProto_Companion_ADAPTER_1_decode_prog
          (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrDecodeHeap stream.val u)))))
      (RoundRectangleProtoCalleeContract
        (fun sf cf u =>
          (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [PvmWriteEvent.floatTag 1 sf]) ++
          (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [PvmWriteEvent.floatTag 2 cf]) ++
          [PvmWriteEvent.rawBytes u])
        (fun (stream : ValidRrReadStream) u =>
          let r := pvmFoldRrEntries (Float32.ofBits 0) (Float32.ofBits 0) [] stream.val
          HeapObj.instance pvmClsRr (pvmMkRrProtoFields r.1 r.2.1 (.ext (.byteString u))))
        (fun sf cf u => HeapObj.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u))))
        (fun sf cf u => pvmExtractFloatVal? (runJvmRes pvmRrHooks 10 RoundRectangleProto_getSize_fraction_prog
          (initPvmState [(0, .heapRef 0)] (mkRrMsgHeap sf cf u))))
        (fun sf cf u => pvmExtractFloatVal? (runJvmRes pvmRrHooks 10 RoundRectangleProto_getCorner_fraction_prog
          (initPvmState [(0, .heapRef 0)] (mkRrMsgHeap sf cf u))))
        (fun sf cf u => pvmExtractNewObj? (runJvmRes pvmRrHooks 15 RoundRectangleProto_copy_prog
          (initPvmState [(0, .null), (1, .f32 sf), (2, .f32 cf), (3, .ext (.byteString u))] {})))
        (fun sf cf u => pvmExtractNewObj? (runJvmRes pvmRrHooks 15 RoundRectangleProto_Companion_ADAPTER_1_redact_prog
          (initPvmState [(0, .null), (1, .heapRef 0)] (mkRrMsgHeap sf cf u))))
        (fun sf cf u => pvmExtractWriteLog? 0 (runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_prog
          (initPvmState [(0, .null), (1, .heapRef 0), (2, .heapRef 1)] (mkRrEncodeHeap sf cf u))))
        (fun stream u => pvmExtractNewObj? (runJvmRes pvmRrHooks (stream.val.length * 32 + 40)
          RoundRectangleProto_Companion_ADAPTER_1_decode_prog
          (initPvmState [(0, .null), (1, .heapRef 0)] (mkStrDecodeHeap stream.val u)))))
      (PreferencesProtoMessageCalleeContract
        (fun m => HeapObj.instance ppmClsProto (ppmFields m 0))
        (fun base ovr mask => ppmApplyCopyDefault base ovr mask)
        (fun m => ppmRedact oracle m)
        (fun m => ppmEncodedSize oracle m)
        (fun m => ppmEncodeEntries m)
        (fun (hp : PpmHeap) => (ppmDecodeModel oracle hp).model)
        (fun m => ppmExtractNewObj? (runJvmRes (ppmL1Hooks oracle) 60 PreferencesProto_copy_prog
          (ppmInitState (ppmModelSlots (.heapRef 0) m) {} {})))
        (fun base ovr mask => ppmExtractNewObj? (runJvmRes (ppmL2Hooks oracle) 210 PreferencesProto_copy_default_prog
          (ppmInitState (ppmModelSlots (.heapRef 0) ovr ++ [(25, .i32 mask), (26, .null)]) (mkPpmHeap base) {})))
        (fun m => ppmExtractNewObj? (runJvmRes (ppmL3Hooks oracle) 500 PreferencesProto_Companion_ADAPTER_1_redact_prog
          (ppmInitState [(0, .null), (1, .heapRef 0)] (mkPpmHeap m) {})))
        (fun m => ppmExtractI32? (runJvmRes (ppmBaseHooks oracle) 280 PreferencesProto_Companion_ADAPTER_1_encodedSize_prog
          (ppmInitState [(0, .null), (1, .heapRef 0)] (mkPpmHeap m) {})))
        (fun m => ppmExtractLog? (runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_prog
          (ppmInitState [(0, .null), (1, .ext .protoWriter), (2, .heapRef 0)] (mkPpmHeap m) {})))
        (fun hp => ppmExtractNewObj? (runJvmRes (ppmDecodeBridgeHooks oracle (220 + 40 * hp.readerEvents.length)) 15
          PreferencesProto_Companion_ADAPTER_1_decode_1_prog
          (ppmInitState [(0, .null), (1, .ext .protoReader)] {} hp)))) :=
  ⟨ mkProtoEnumContract algorithmProtoClass peAlgorithmNames
      AlgorithmProto_fromValue_prog AlgorithmProto_Companion_ADAPTER_1_fromValue_1_prog AlgorithmProto_getValue_prog
      algorithmProto_fromValue_equiv algorithmProto_adapter_fromValue_wireEnum_equiv
      (fun v => algorithmProto_getValue_equiv "" 0 v)
  , mkProtoEnumContract currentShapeTypeProtoClass peCurrentShapeTypeNames
      CurrentShapeTypeProto_fromValue_prog CurrentShapeTypeProto_Companion_ADAPTER_1_fromValue_1_prog
      CurrentShapeTypeProto_getValue_prog
      currentShapeTypeProto_fromValue_equiv currentShapeTypeProto_adapter_fromValue_wireEnum_equiv
      (fun v => currentShapeTypeProto_getValue_equiv "" 0 v)
  , mkProtoEnumContract darkThemeConfigProtoClass peDarkThemeConfigNames
      DarkThemeConfigProto_fromValue_prog DarkThemeConfigProto_Companion_ADAPTER_1_fromValue_1_prog
      DarkThemeConfigProto_getValue_prog
      darkThemeConfigProto_fromValue_equiv darkThemeConfigProto_adapter_fromValue_wireEnum_equiv
      (fun v => darkThemeConfigProto_getValue_equiv "" 0 v)
  , mkProtoEnumContract quickAccessSettingProtoClass peQuickAccessSettingNames
      QuickAccessSettingProto_fromValue_prog QuickAccessSettingProto_Companion_ADAPTER_1_fromValue_1_prog
      QuickAccessSettingProto_getValue_prog
      quickAccessSettingProto_fromValue_equiv quickAccessSettingProto_adapter_fromValue_wireEnum_equiv
      (fun v => quickAccessSettingProto_getValue_equiv "" 0 v)
  , mkProtoEnumContract toolConfigProtoClass peToolConfigNames
      ToolConfigProto_fromValue_prog ToolConfigProto_Companion_ADAPTER_1_fromValue_1_prog ToolConfigProto_getValue_prog
      toolConfigProto_fromValue_equiv toolConfigProto_adapter_fromValue_wireEnum_equiv
      (fun v => toolConfigProto_getValue_equiv "" 0 v)
  , dateTimePeriodProto_satisfies_contract
  , uuidProto_satisfies_contract
  , roundRectangleProto_satisfies_contract
  , preferencesProtoMessage_satisfies_contract oracle ⟩

end PreferencesProto.KotlinJvmVerification

#audit_jvm_equiv_axioms PreferencesProto.KotlinJvmVerification PreferencesProto.KotlinJvmBytecode
