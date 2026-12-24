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

namespace Preferences.KotlinJvmVerification

open Preferences.KotlinJvmBytecode
open Jvm

set_option maxRecDepth 8000

/-! ### Class Name Constants -/

private abbrev pvmClsDtp : String :=
  "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto"
private abbrev pvmClsDtpComp : String :=
  "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto$Companion"
private abbrev pvmClsDtpAdapter : String :=
  "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto$Companion$ADAPTER$1"
private abbrev pvmClsUuid : String :=
  "com/alexvanyo/composelife/preferences/proto/UUIDProto"
private abbrev pvmClsUuidComp : String :=
  "com/alexvanyo/composelife/preferences/proto/UUIDProto$Companion"
private abbrev pvmClsUuidAdapter : String :=
  "com/alexvanyo/composelife/preferences/proto/UUIDProto$Companion$ADAPTER$1"
private abbrev pvmClsRr : String :=
  "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto"
private abbrev pvmClsRrComp : String :=
  "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto$Companion"
private abbrev pvmClsRrAdapter : String :=
  "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto$Companion$ADAPTER$1"
private abbrev pvmClsMessage : String :=
  "com/squareup/wire/Message"
private abbrev pvmClsProtoAdapter : String :=
  "com/squareup/wire/ProtoAdapter"
private abbrev pvmClsProtoWriter : String :=
  "com/squareup/wire/ProtoWriter"
private abbrev pvmClsRevProtoWriter : String :=
  "com/squareup/wire/ReverseProtoWriter"
private abbrev pvmClsProtoReader : String :=
  "com/squareup/wire/ProtoReader"
private abbrev pvmClsAssertionError : String :=
  "java/lang/AssertionError"

private abbrev pvmNewBuilderMsg : String :=
  "Builders are deprecated and only available in a javaInterop build; see https://square.github.io/wire/wire_compiler/#kotlin"

/-! ### Pure Wire / Okio / Float Models and Extension Values -/

inductive PvmAdapterKind where
  | string
  | float
  | dateTimePeriod
  | uuid
  | roundRectangle
  deriving DecidableEq, Repr, Inhabited

inductive PvmFieldEncoding where
  | lengthDelimited
  | fixed32
  | varint
  | fixed64
  deriving DecidableEq, Repr, Inhabited

inductive PvmSyntax where
  | proto3
  deriving DecidableEq, Repr, Inhabited

inductive PvmWriteEvent where
  | strTag (tag : UInt32) (val : String)
  | floatTag (tag : UInt32) (val : Float32)
  | rawBytes (bs : List UInt8)
  deriving DecidableEq, Repr, Inhabited

inductive PvmReadPayload where
  | str (s : String)
  | f32 (f : Float32)
  | raw
  deriving DecidableEq, Repr, Inhabited

structure PvmReadEntry where
  tag : UInt32
  encoding : PvmFieldEncoding
  payload : PvmReadPayload
  deriving DecidableEq, Repr, Inhabited

structure PvmReaderState where
  token : UInt64
  entries : List PvmReadEntry
  current : Option PvmReadEntry
  unknownTags : List UInt32
  unknownFields : List UInt8
  deriving DecidableEq, Repr, Inhabited

inductive PvmExt where
  | byteString (bs : List UInt8)
  | boxedFloat (f : Float32)
  | fieldEncoding (enc : PvmFieldEncoding)
  | protoSyntax (syn : PvmSyntax)
  | kClass (cls : String)
  | protoAdapter (kind : PvmAdapterKind)
  | writeLog (events : List PvmWriteEvent)
  | readerState (rs : PvmReaderState)
  deriving DecidableEq, Repr, Inhabited

abbrev PvmVal := JvmVal PvmExt
abbrev PvmState := JvmState PvmExt Unit

def initPvmState (slots : List (Nat × PvmVal)) (jh : JvmHeap PvmExt := {}) : PvmState :=
  initJvmState slots (.i32 0) () jh

/-- Exact `java.lang.Float.hashCode(f)` (`Float.floatToIntBits(f)`). -/
def pvmFloatHash (f : Float32) : UInt32 :=
  if f.isNaN then 0x7FC00000 else f.toBits

/-- Exact `java.lang.Float.equals` (`Float.floatToIntBits(a) == Float.floatToIntBits(b)`). -/
def pvmFloat32Eq (a b : Float32) : Bool :=
  (a.isNaN && b.isNaN) || a.toBits == b.toBits

/-- Exact JVM `fcmpg` result. -/
def pvmFcmpg (a b : Float32) : UInt32 :=
  if a < b then 4294967295 else if a == b then 0 else 1

private theorem pvmFcmpg_eq_zero_iff (a b : Float32) :
    (pvmFcmpg a b == 0) = (a == b) := by
  unfold pvmFcmpg
  have hlt : decide (a < b) = a.toModel.lt b.toModel := by
    cases hb : a.toModel.lt b.toModel with
    | true => exact decide_eq_true (show a.lt b = true from decide_eq_true hb)
    | false =>
      apply decide_eq_false
      intro h
      have h' : decide (a.toModel.lt b.toModel = true) = true := h
      rw [hb] at h'
      contradiction
  have hbeq : (a == b) = a.toModel.beq b.toModel := rfl
  have hcmplt : a.toModel.lt b.toModel = (a.toModel.unpack.compare b.toModel.unpack == some .lt) := rfl
  have hcmpeq : a.toModel.beq b.toModel = (a.toModel.unpack.compare b.toModel.unpack == some .eq) := rfl
  cases hc : a.toModel.unpack.compare b.toModel.unpack with
  | none =>
    have h1 : ¬ (a < b) := by
      intro h; have h' := decide_eq_true h; rw [hlt, hcmplt, hc] at h'; contradiction
    have h2 : (a == b) = false := by rw [hbeq, hcmpeq, hc]; rfl
    simp [h1, h2]
  | some o =>
    cases o with
    | lt =>
      have h1 : a < b := by apply of_decide_eq_true; rw [hlt, hcmplt, hc]; rfl
      have h2 : (a == b) = false := by rw [hbeq, hcmpeq, hc]; rfl
      simp [h1, h2]
    | eq =>
      have h1 : ¬ (a < b) := by
        intro h; have h' := decide_eq_true h; rw [hlt, hcmplt, hc] at h'; contradiction
      have h2 : (a == b) = true := by rw [hbeq, hcmpeq, hc]; rfl
      simp [h1, h2]
    | gt =>
      have h1 : ¬ (a < b) := by
        intro h; have h' := decide_eq_true h; rw [hlt, hcmplt, hc] at h'; contradiction
      have h2 : (a == b) = false := by rw [hbeq, hcmpeq, hc]; rfl
      simp [h1, h2]

/-- Pure `java.lang.String.hashCode()` polynomial hash. -/
def pvmStringHash (s : String) : UInt32 :=
  s.toList.foldl (fun h c => h * 31 + UInt32.ofNat c.toNat) 0

/-- Pure `okio.ByteString.hashCode()` (`Arrays.hashCode(byte[])`). -/
def pvmByteStringHash (bs : List UInt8) : UInt32 :=
  bs.foldl (fun h b => h * 31 + UInt32.ofBitVec (b.toBitVec.signExtend 32)) 1

/-- Pure `com.squareup.wire.internal.Internal.sanitize(String)`. -/
def pvmSanitize (s : String) : String :=
  String.ofList (s.toList.flatMap fun c =>
    if c == ',' || c == '{' || c == '}' || c == '[' || c == ']' || c == '\\' then ['\\', c] else [c])

/-- Exact protobuf varint byte-length for an unsigned 32-bit integer. -/
def pvmVarint32Size (v : UInt32) : UInt32 :=
  if (v &&& ((0xFFFFFFFF : UInt32) <<< 7)) == 0 then 1
  else if (v &&& ((0xFFFFFFFF : UInt32) <<< 14)) == 0 then 2
  else if (v &&& ((0xFFFFFFFF : UInt32) <<< 21)) == 0 then 3
  else if (v &&& ((0xFFFFFFFF : UInt32) <<< 28)) == 0 then 4
  else 5

/-- Wire `ProtoAdapter.STRING.encodedSizeWithTag(tag, s)` (tag varint + length varint + UTF-8 bytes). -/
def pvmStringSizeWithTag (tag : UInt32) (s : String) : UInt32 :=
  let n : UInt32 := UInt32.ofNat s.toUTF8.size
  pvmVarint32Size (tag <<< 3) + pvmVarint32Size n + n

/-- Wire `ProtoAdapter.FLOAT.encodedSizeWithTag(tag, f)` (tag varint + 4 fixed32 bytes). -/
def pvmFloatSizeWithTag (tag : UInt32) (_f : Float32) : UInt32 :=
  pvmVarint32Size (tag <<< 3) + 4

/-- Pure list intercalation for `CollectionsKt.joinToString$default` (reduces by `rfl`). -/
def pvmIntercalate (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ pvmIntercalate sep xs

/-- Join string elements from a `java/util/List` / `ArrayList` with separator, prefix, and postfix. -/
def pvmJoinStrings? (elems : List PvmVal) (sep pre post : String) : Option String :=
  let rec go : List PvmVal → Option (List String)
    | [] => some []
    | .str s :: rest => (go rest).map (s :: ·)
    | _ :: _ => none
  (go elems).map fun ss => pre ++ pvmIntercalate sep ss ++ post

/-- Pure model of the `DateTimePeriodProto` / `UUIDProto` Wire decode loop over `entries`. -/
def pvmFoldStrEntries (valAcc : String) (unkAcc : List UInt32) :
    List PvmReadEntry → String × List UInt32
  | [] => (valAcc, unkAcc)
  | e :: rest =>
    if e.tag == 1 then
      match e.payload with
      | .str s => pvmFoldStrEntries s unkAcc rest
      | _ => pvmFoldStrEntries valAcc unkAcc rest
    else
      pvmFoldStrEntries valAcc (unkAcc ++ [e.tag]) rest

/-- Well-formedness predicate for `DateTimePeriodProto` / `UUIDProto` decode stream entries. -/
def pvmStrEntryValid (e : PvmReadEntry) : Prop :=
  e.tag ≠ 4294967295 ∧ (e.tag = 1 → ∃ s, e.payload = .str s)

/-- Pure model of the `RoundRectangleProto` Wire decode loop over `entries`. -/
def pvmFoldRrEntries (sfAcc cfAcc : Float32) (unkAcc : List UInt32) :
    List PvmReadEntry → Float32 × Float32 × List UInt32
  | [] => (sfAcc, cfAcc, unkAcc)
  | e :: rest =>
    if e.encoding == .lengthDelimited && (e.tag == 1 || e.tag == 2) then
      pvmFoldRrEntries sfAcc cfAcc (unkAcc ++ [e.tag]) rest
    else if e.tag == 1 then
      match e.payload with
      | .f32 f => pvmFoldRrEntries f cfAcc unkAcc rest
      | _ => pvmFoldRrEntries sfAcc cfAcc unkAcc rest
    else if e.tag == 2 then
      match e.payload with
      | .f32 f => pvmFoldRrEntries sfAcc f unkAcc rest
      | _ => pvmFoldRrEntries sfAcc cfAcc unkAcc rest
    else
      pvmFoldRrEntries sfAcc cfAcc (unkAcc ++ [e.tag]) rest

/-- Well-formedness predicate for `RoundRectangleProto` decode stream entries. -/
def pvmRrEntryValid (e : PvmReadEntry) : Prop :=
  e.tag ≠ 4294967295 ∧
  (e.encoding ≠ .lengthDelimited → e.tag = 1 ∨ e.tag = 2 → ∃ f, e.payload = .f32 f)

/-! ### Local Subtype Relation and Modular Hooks -/

private def pvmBeqExt : PvmExt → PvmExt → Bool
  | .byteString a, .byteString b => a == b
  | .boxedFloat a, .boxedFloat b => pvmFloat32Eq a b
  | .fieldEncoding a, .fieldEncoding b => a == b
  | .protoSyntax a, .protoSyntax b => a == b
  | .kClass a, .kClass b => a == b
  | _, _ => false

private def pvmBeqRefExt : PvmExt → PvmExt → Option Bool
  | .fieldEncoding a, .fieldEncoding b => some (a == b)
  | .protoSyntax a, .protoSyntax b => some (a == b)
  | .protoAdapter a, .protoAdapter b => some (a == b)
  | _, _ => none

private def pvmIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto",
      "com/squareup/wire/Message" => true
  | "com/alexvanyo/composelife/preferences/proto/UUIDProto",
      "com/squareup/wire/Message" => true
  | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto",
      "com/squareup/wire/Message" => true
  | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/UUIDProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "java/lang/Float", "java/lang/Number" => true
  | _, _ => defaultIsSubtypeOf subCls supCls

private def pvmExtInstanceOf (cls : String) (e : PvmExt) : Bool :=
  match e with
  | .boxedFloat _ => pvmIsSubtypeOf "java/lang/Float" cls
  | .byteString _ => cls == "okio/ByteString" || cls == "java/lang/Object"
  | .fieldEncoding _ => cls == "com/squareup/wire/FieldEncoding" || cls == "java/lang/Object"
  | .protoSyntax _ => cls == "com/squareup/wire/Syntax" || cls == "java/lang/Object"
  | .kClass _ => cls == "kotlin/reflect/KClass" || cls == "java/lang/Object"
  | .protoAdapter _ => cls == "com/squareup/wire/ProtoAdapter" || cls == "java/lang/Object"
  | .writeLog _ => false
  | .readerState _ => false

private def pvmExtCheckCast (cls : String) (e : PvmExt) : Option PvmVal :=
  if pvmExtInstanceOf cls e then some (.ext e) else none

private def pvmGetField? (jh : JvmHeap PvmExt) (addr : Nat) (fname : String) : Option PvmVal :=
  match jh.get? addr with
  | some (.instance _ fs) => (fs.find? (fun (f, _) => f == fname)).map Prod.snd
  | _ => none

private def pvmAppendWriteEvent (jh : JvmHeap PvmExt) (addr : Nat) (expectedCls : String)
    (ev : PvmWriteEvent) : Option (JvmHeap PvmExt) :=
  match jh.get? addr with
  | some (.instance c fs) =>
    if c == expectedCls then
      match (fs.find? (fun (f, _) => f == "events")).map Prod.snd with
      | some (.ext (.writeLog evs)) =>
        some (jh.set addr (.instance c [("events", .ext (.writeLog (evs ++ [ev])))]))
      | _ => none
    else none
  | _ => none

private def pvmGetReaderState? (jh : JvmHeap PvmExt) (addr : Nat) : Option PvmReaderState :=
  match jh.get? addr with
  | some (.instance c fs) =>
    if c == pvmClsProtoReader then
      match (fs.find? (fun (f, _) => f == "state")).map Prod.snd with
      | some (.ext (.readerState rs)) => some rs
      | _ => none
    else none
  | _ => none

private def pvmSetReaderState (jh : JvmHeap PvmExt) (addr : Nat) (rs : PvmReaderState) :
    JvmHeap PvmExt :=
  jh.set addr (.instance pvmClsProtoReader [("state", .ext (.readerState rs))])

private def pvmMkStrProtoFields (val : PvmVal) (unk : PvmVal) (kind : PvmAdapterKind) :
    List (String × PvmVal) :=
  [("value_", val), ("unknownFields", unk), ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 0)]

private def pvmMkRrProtoFields (sf cf : Float32) (unk : PvmVal) : List (String × PvmVal) :=
  [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
   ("unknownFields", unk), ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)]

noncomputable section PvmHooksSection

/-- Shared Wire / Okio / Java / Kotlin runtime hooks for proto value messages. -/
private def pvmBaseHooks (fmtFloat : Float32 → String := fun _ => "") : JvmHooks PvmExt Unit where
  beqExt := pvmBeqExt
  beqRefExt := pvmBeqRefExt
  isSubtypeOf := pvmIsSubtypeOf
  checkInstanceOf := defaultCheckInstanceOf pvmExtInstanceOf
  checkCast := defaultCheckCast pvmExtCheckCast
  formatConcatArgExt := fun _ _ v =>
    match v with
    | .f32 f => some (fmtFloat f)
    | _ => none
  stepNewClass := fun st cls =>
    if cls == "java/util/ArrayList" then
      .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
    else
      let (addr, h') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "com/squareup/wire/FieldEncoding", "LENGTH_DELIMITED" =>
      some (.ext (.fieldEncoding .lengthDelimited))
    | "com/squareup/wire/ProtoAdapter", "FLOAT" =>
      some (.ext (.protoAdapter .float))
    | "com/squareup/wire/ProtoAdapter", "STRING" =>
      some (.ext (.protoAdapter .string))
    | "com/squareup/wire/Syntax", "PROTO_3" =>
      some (.ext (.protoSyntax .proto3))
    | "okio/ByteString", "EMPTY" =>
      some (.ext (.byteString []))
    | _, _ => none
  stepInvokeSpecial := fun st cls method _ =>
    match cls with
    | "java/lang/Object" =>
      match method, st.stack with
      | "<init>", .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      | _, _ => .inr none
    | "java/lang/AssertionError" =>
      match method, st.stack with
      | "<init>", msg :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if c == pvmClsAssertionError then
            let h' := st.jvmHeap.set addr (.instance pvmClsAssertionError [("detailMessage", msg)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _ => .inr none
      | _, _ => .inr none
    | "com/squareup/wire/Message" =>
      match method, st.stack with
      | "<init>", unk :: adapter :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if pvmIsSubtypeOf c pvmClsMessage then
            let h' := st.jvmHeap.set addr
              (.instance c [("unknownFields", unk), ("adapter", adapter), ("hashCode", .i32 0)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _ => .inr none
      | _, _ => .inr none
    | "com/squareup/wire/ProtoAdapter" =>
      match method, st.stack with
      | "<init>", srcFile :: ident :: syn :: typeUrl :: kCls :: enc :: .heapRef addr :: rest =>
        match st.jvmHeap.get? addr with
        | some (.instance c _) =>
          if pvmIsSubtypeOf c pvmClsProtoAdapter then
            let h' := st.jvmHeap.set addr
              (.instance c [("fieldEncoding", enc), ("type", kCls), ("typeUrl", typeUrl),
                ("syntax", syn), ("identity", ident), ("sourceFile", srcFile)])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _ => .inr none
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic := fun st cls method _ =>
    match cls with
    | "java/lang/Float" =>
      match method, st.stack with
      | "hashCode", v :: rest =>
        match v.asF32? with
        | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (pvmFloatHash f) :: rest })
        | none => .inr none
      | "valueOf", v :: rest =>
        match v.asF32? with
        | some f => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "com/squareup/wire/internal/Internal" =>
      match method, st.stack with
      | "sanitize", .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str (pvmSanitize s) :: rest })
      | _, _ => .inr none
    | "kotlin/jvm/internal/Reflection" =>
      match method, st.stack with
      | "getOrCreateKotlinClass", .classRef c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.kClass c) :: rest })
      | _, _ => .inr none
    | "kotlin/collections/CollectionsKt" =>
      match method, st.stack with
      | "joinToString$default",
          .null :: maskVal :: _trans :: _trunc :: _lim :: .str post :: .str pre :: .str sep :: .heapRef colAddr :: rest =>
        match maskVal.asI32?, extractListArray? st.jvmHeap colAddr with
        | some mask, some elems =>
          if mask == 56 then
            match pvmJoinStrings? elems.toList sep pre post with
            | some joined => .inl (some { st with pc := st.pc + 1, stack := .str joined :: rest })
            | none => .inr none
          else .inr none
        | _, _ => .inr none
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls with
    | "okio/ByteString" =>
      match method, st.stack with
      | "hashCode", .ext (.byteString bs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (pvmByteStringHash bs) :: rest })
      | "size", .ext (.byteString bs) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat bs.length) :: rest })
      | _, _ => .inr none
    | "java/lang/String" =>
      match method, st.stack with
      | "hashCode", .str s :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (pvmStringHash s) :: rest })
      | _, _ => .inr none
    | "java/lang/Number" =>
      match method, st.stack with
      | "floatValue", .ext (.boxedFloat f) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
      | _, _ => .inr none
    | "java/lang/Object" =>
      match method, st.stack with
      | "equals", .ext (.boxedFloat fb) :: .ext (.boxedFloat fa) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (pvmFloat32Eq fa fb) :: rest })
      | _, _ => .inr none
    | "com/squareup/wire/ProtoAdapter" =>
      match method, desc, st.stack with
      | "encodedSizeWithTag", _, val :: tagVal :: .ext (.protoAdapter kind) :: rest =>
        match kind, tagVal.asI32?, val with
        | .string, some tag, .str s =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (pvmStringSizeWithTag tag s) :: rest })
        | .float, some tag, .ext (.boxedFloat f) =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (pvmFloatSizeWithTag tag f) :: rest })
        | _, _, _ => .inr none
      | "encodeWithTag", "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V",
          val :: tagVal :: .heapRef wAddr :: .ext (.protoAdapter kind) :: rest =>
        match kind, tagVal.asI32?, val with
        | .string, some tag, .str s =>
          match pvmAppendWriteEvent st.jvmHeap wAddr pvmClsProtoWriter (.strTag tag s) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        | .float, some tag, .ext (.boxedFloat f) =>
          match pvmAppendWriteEvent st.jvmHeap wAddr pvmClsProtoWriter (.floatTag tag f) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        | _, _, _ => .inr none
      | "encodeWithTag", "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V",
          val :: tagVal :: .heapRef wAddr :: .ext (.protoAdapter kind) :: rest =>
        match kind, tagVal.asI32?, val with
        | .string, some tag, .str s =>
          match pvmAppendWriteEvent st.jvmHeap wAddr pvmClsRevProtoWriter (.strTag tag s) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        | .float, some tag, .ext (.boxedFloat f) =>
          match pvmAppendWriteEvent st.jvmHeap wAddr pvmClsRevProtoWriter (.floatTag tag f) with
          | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        | _, _, _ => .inr none
      | "decode", _, .heapRef rAddr :: .ext (.protoAdapter kind) :: rest =>
        match kind, pvmGetReaderState? st.jvmHeap rAddr with
        | .string, some rs =>
          match rs.current with
          | some ⟨_, _, .str s⟩ => .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
          | _ => .inr none
        | .float, some rs =>
          match rs.current with
          | some ⟨_, _, .f32 f⟩ => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
          | _ => .inr none
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "com/squareup/wire/ProtoWriter" =>
      match method, st.stack with
      | "writeBytes", .ext (.byteString bs) :: .heapRef wAddr :: rest =>
        match pvmAppendWriteEvent st.jvmHeap wAddr pvmClsProtoWriter (.rawBytes bs) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | _, _ => .inr none
    | "com/squareup/wire/ReverseProtoWriter" =>
      match method, st.stack with
      | "writeBytes", .ext (.byteString bs) :: .heapRef wAddr :: rest =>
        match pvmAppendWriteEvent st.jvmHeap wAddr pvmClsRevProtoWriter (.rawBytes bs) with
        | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | _, _ => .inr none
    | "com/squareup/wire/ProtoReader" =>
      match method, st.stack with
      | "beginMessage", .heapRef rAddr :: rest =>
        match pvmGetReaderState? st.jvmHeap rAddr with
        | some rs => .inl (some { st with pc := st.pc + 1, stack := .i64 rs.token :: rest })
        | none => .inr none
      | "nextTag", .heapRef rAddr :: rest =>
        match pvmGetReaderState? st.jvmHeap rAddr with
        | some rs =>
          match rs.entries with
          | e :: rem =>
            let h' := pvmSetReaderState st.jvmHeap rAddr { rs with entries := rem, current := some e }
            .inl (some { st with pc := st.pc + 1, stack := .i32 e.tag :: rest, jvmHeap := h' })
          | [] =>
            let h' := pvmSetReaderState st.jvmHeap rAddr { rs with current := none }
            .inl (some { st with pc := st.pc + 1, stack := .i32 4294967295 :: rest, jvmHeap := h' })
        | none => .inr none
      | "peekFieldEncoding", .heapRef rAddr :: rest =>
        match pvmGetReaderState? st.jvmHeap rAddr with
        | some rs =>
          match rs.current with
          | some e => .inl (some { st with pc := st.pc + 1, stack := .ext (.fieldEncoding e.encoding) :: rest })
          | none => .inr none
        | none => .inr none
      | "readUnknownField", tagVal :: .heapRef rAddr :: rest =>
        match tagVal.asI32?, pvmGetReaderState? st.jvmHeap rAddr with
        | some t, some rs =>
          let h' := pvmSetReaderState st.jvmHeap rAddr { rs with unknownTags := rs.unknownTags ++ [t] }
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      | "endMessageAndGetUnknownFields", tokVal :: .heapRef rAddr :: rest =>
        match tokVal.asI64?, pvmGetReaderState? st.jvmHeap rAddr with
        | some tok, some rs =>
          if tok == rs.token then
            .inl (some { st with pc := st.pc + 1, stack := .ext (.byteString rs.unknownFields) :: rest })
          else .inr none
        | _, _ => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def pvmDtpHooks : JvmHooks PvmExt Unit :=
  let base := pvmBaseHooks
  { base with
    resolveStatic := fun st cls field desc =>
      match cls, field with
      | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto", "ADAPTER" =>
        some (.ext (.protoAdapter .dateTimePeriod))
      | _, _ => base.resolveStatic st cls field desc
    stepInvokeSpecial := fun st cls method desc =>
      let isHeapInst (addr : Nat) (expected : String) : Bool :=
        match st.jvmHeap.get? addr with
        | some (.instance c _) => c == expected
        | _ => false
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" =>
        match method, st.stack with
        | "<init>", unk :: val :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsDtp && !val.isNull && !unk.isNull then
            let h' := st.jvmHeap.set addr (.instance pvmClsDtp (pvmMkStrProtoFields val unk .dateTimePeriod))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | "<init>", .null :: maskVal :: unk :: val :: .heapRef addr :: rest =>
          match maskVal.asI32? with
          | some mask =>
            let v := if (mask &&& 1) != 0 then .str "" else val
            let u := if (mask &&& 2) != 0 then .ext (.byteString []) else unk
            if isHeapInst addr pvmClsDtp && !v.isNull && !u.isNull then
              let h' := st.jvmHeap.set addr (.instance pvmClsDtp (pvmMkStrProtoFields v u .dateTimePeriod))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto$Companion" =>
        match method, st.stack with
        | "<init>", .heapRef addr :: rest =>
          if isHeapInst addr pvmClsDtpComp then .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | "<init>", .null :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsDtpComp then .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto$Companion$ADAPTER$1" =>
        match method, st.stack with
        | "<init>", syn :: kCls :: enc :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsDtpAdapter then
            let h' := st.jvmHeap.set addr
              (.instance pvmClsDtpAdapter
                [("fieldEncoding", enc), ("type", kCls),
                 ("typeUrl", .str "type.googleapis.com/DateTimePeriodProto"),
                 ("syntax", syn), ("identity", .null),
                 ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/date_time_period.proto")])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | _ => base.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" =>
        match method, st.stack with
        | "copy$default", .null :: maskVal :: unkArg :: valArg :: .heapRef selfAddr :: rest =>
          match maskVal.asI32?, pvmGetField? st.jvmHeap selfAddr "value_", pvmGetField? st.jvmHeap selfAddr "unknownFields" with
          | some mask, some origVal, some origUnk =>
            let v := if (mask &&& 1) != 0 then origVal else valArg
            let u := if (mask &&& 2) != 0 then origUnk else unkArg
            if !v.isNull && !u.isNull then
              let (newAddr, h') := st.jvmHeap.alloc (.instance pvmClsDtp (pvmMkStrProtoFields v u .dateTimePeriod))
              .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
            else .inr none
          | _, _, _ => .inr none
        | _, _ => base.stepInvokeStatic st cls method desc
      | _ => base.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" =>
        match method, st.stack with
        | "unknownFields", .heapRef addr :: rest =>
          match pvmGetField? st.jvmHeap addr "unknownFields" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getValue_", .heapRef addr :: rest =>
          match pvmGetField? st.jvmHeap addr "value_" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "copy", unk :: val :: .heapRef _ :: rest =>
          if !val.isNull && !unk.isNull then
            let (newAddr, h') := st.jvmHeap.alloc (.instance pvmClsDtp (pvmMkStrProtoFields val unk .dateTimePeriod))
            .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
          else .inr none
        | _, _ => base.stepInvokeVirtual st cls method desc
      | _ => base.stepInvokeVirtual st cls method desc }

private def pvmDtpBridgeHooks (subFuel : Nat) : JvmHooks PvmExt Unit :=
  { pvmDtpHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto$Companion$ADAPTER$1" =>
        match method, desc, st.stack with
        | "encodedSize", _, v :: self :: rest =>
          match runJvmRes pvmDtpHooks subFuel DateTimePeriodProto_Companion_ADAPTER_1_encodedSize_prog
              (initPvmState [(0, self), (1, v)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "encode", "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)V",
            v :: w :: self :: rest =>
          match runJvmRes pvmDtpHooks subFuel DateTimePeriodProto_Companion_ADAPTER_1_encode_prog
              (initPvmState [(0, self), (1, w), (2, v)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "encode", "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)V",
            v :: w :: self :: rest =>
          match runJvmRes pvmDtpHooks subFuel DateTimePeriodProto_Companion_ADAPTER_1_encode_1_prog
              (initPvmState [(0, self), (1, w), (2, v)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "decode", _, r :: self :: rest =>
          match runJvmRes pvmDtpHooks subFuel DateTimePeriodProto_Companion_ADAPTER_1_decode_prog
              (initPvmState [(0, self), (1, r)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "redact", _, v :: self :: rest =>
          match runJvmRes pvmDtpHooks subFuel DateTimePeriodProto_Companion_ADAPTER_1_redact_prog
              (initPvmState [(0, self), (1, v)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _ => pvmDtpHooks.stepInvokeVirtual st cls method desc
      | _ => pvmDtpHooks.stepInvokeVirtual st cls method desc }

private def pvmUuidHooks : JvmHooks PvmExt Unit :=
  let base := pvmBaseHooks
  { base with
    resolveStatic := fun st cls field desc =>
      match cls, field with
      | "com/alexvanyo/composelife/preferences/proto/UUIDProto", "ADAPTER" =>
        some (.ext (.protoAdapter .uuid))
      | _, _ => base.resolveStatic st cls field desc
    stepInvokeSpecial := fun st cls method desc =>
      let isHeapInst (addr : Nat) (expected : String) : Bool :=
        match st.jvmHeap.get? addr with
        | some (.instance c _) => c == expected
        | _ => false
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/UUIDProto" =>
        match method, st.stack with
        | "<init>", unk :: val :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsUuid && !val.isNull && !unk.isNull then
            let h' := st.jvmHeap.set addr (.instance pvmClsUuid (pvmMkStrProtoFields val unk .uuid))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | "<init>", .null :: maskVal :: unk :: val :: .heapRef addr :: rest =>
          match maskVal.asI32? with
          | some mask =>
            let v := if (mask &&& 1) != 0 then .str "" else val
            let u := if (mask &&& 2) != 0 then .ext (.byteString []) else unk
            if isHeapInst addr pvmClsUuid && !v.isNull && !u.isNull then
              let h' := st.jvmHeap.set addr (.instance pvmClsUuid (pvmMkStrProtoFields v u .uuid))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | none => .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/proto/UUIDProto$Companion" =>
        match method, st.stack with
        | "<init>", .heapRef addr :: rest =>
          if isHeapInst addr pvmClsUuidComp then .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | "<init>", .null :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsUuidComp then .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/proto/UUIDProto$Companion$ADAPTER$1" =>
        match method, st.stack with
        | "<init>", syn :: kCls :: enc :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsUuidAdapter then
            let h' := st.jvmHeap.set addr
              (.instance pvmClsUuidAdapter
                [("fieldEncoding", enc), ("type", kCls),
                 ("typeUrl", .str "type.googleapis.com/UUIDProto"),
                 ("syntax", syn), ("identity", .null),
                 ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/uuid.proto")])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | _ => base.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/UUIDProto" =>
        match method, st.stack with
        | "copy$default", .null :: maskVal :: unkArg :: valArg :: .heapRef selfAddr :: rest =>
          match maskVal.asI32?, pvmGetField? st.jvmHeap selfAddr "value_", pvmGetField? st.jvmHeap selfAddr "unknownFields" with
          | some mask, some origVal, some origUnk =>
            let v := if (mask &&& 1) != 0 then origVal else valArg
            let u := if (mask &&& 2) != 0 then origUnk else unkArg
            if !v.isNull && !u.isNull then
              let (newAddr, h') := st.jvmHeap.alloc (.instance pvmClsUuid (pvmMkStrProtoFields v u .uuid))
              .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
            else .inr none
          | _, _, _ => .inr none
        | _, _ => base.stepInvokeStatic st cls method desc
      | _ => base.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/UUIDProto" =>
        match method, st.stack with
        | "unknownFields", .heapRef addr :: rest =>
          match pvmGetField? st.jvmHeap addr "unknownFields" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getValue_", .heapRef addr :: rest =>
          match pvmGetField? st.jvmHeap addr "value_" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "copy", unk :: val :: .heapRef _ :: rest =>
          if !val.isNull && !unk.isNull then
            let (newAddr, h') := st.jvmHeap.alloc (.instance pvmClsUuid (pvmMkStrProtoFields val unk .uuid))
            .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
          else .inr none
        | _, _ => base.stepInvokeVirtual st cls method desc
      | _ => base.stepInvokeVirtual st cls method desc }

private def pvmUuidBridgeHooks (subFuel : Nat) : JvmHooks PvmExt Unit :=
  { pvmUuidHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/UUIDProto$Companion$ADAPTER$1" =>
        match method, desc, st.stack with
        | "encodedSize", _, v :: self :: rest =>
          match runJvmRes pvmUuidHooks subFuel UUIDProto_Companion_ADAPTER_1_encodedSize_prog
              (initPvmState [(0, self), (1, v)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "encode", "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)V",
            v :: w :: self :: rest =>
          match runJvmRes pvmUuidHooks subFuel UUIDProto_Companion_ADAPTER_1_encode_prog
              (initPvmState [(0, self), (1, w), (2, v)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "encode", "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)V",
            v :: w :: self :: rest =>
          match runJvmRes pvmUuidHooks subFuel UUIDProto_Companion_ADAPTER_1_encode_1_prog
              (initPvmState [(0, self), (1, w), (2, v)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "decode", _, r :: self :: rest =>
          match runJvmRes pvmUuidHooks subFuel UUIDProto_Companion_ADAPTER_1_decode_prog
              (initPvmState [(0, self), (1, r)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "redact", _, v :: self :: rest =>
          match runJvmRes pvmUuidHooks subFuel UUIDProto_Companion_ADAPTER_1_redact_prog
              (initPvmState [(0, self), (1, v)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _ => pvmUuidHooks.stepInvokeVirtual st cls method desc
      | _ => pvmUuidHooks.stepInvokeVirtual st cls method desc }

private def pvmRrHooks (fmtFloat : Float32 → String := fun _ => "") : JvmHooks PvmExt Unit :=
  let base := pvmBaseHooks fmtFloat
  { base with
    resolveStatic := fun st cls field desc =>
      match cls, field with
      | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", "ADAPTER" =>
        some (.ext (.protoAdapter .roundRectangle))
      | _, _ => base.resolveStatic st cls field desc
    stepInvokeSpecial := fun st cls method desc =>
      let isHeapInst (addr : Nat) (expected : String) : Bool :=
        match st.jvmHeap.get? addr with
        | some (.instance c _) => c == expected
        | _ => false
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" =>
        match method, st.stack with
        | "<init>", unk :: cfVal :: sfVal :: .heapRef addr :: rest =>
          match sfVal.asF32?, cfVal.asF32? with
          | some sf, some cf =>
            if isHeapInst addr pvmClsRr && !unk.isNull then
              let h' := st.jvmHeap.set addr (.instance pvmClsRr (pvmMkRrProtoFields sf cf unk))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | _, _ => .inr none
        | "<init>", .null :: maskVal :: unk :: cfVal :: sfVal :: .heapRef addr :: rest =>
          match maskVal.asI32?, sfVal.asF32?, cfVal.asF32? with
          | some mask, some sf0, some cf0 =>
            let sf := if (mask &&& 1) != 0 then Float32.ofBits 0 else sf0
            let cf := if (mask &&& 2) != 0 then Float32.ofBits 0 else cf0
            let u := if (mask &&& 4) != 0 then .ext (.byteString []) else unk
            if isHeapInst addr pvmClsRr && !u.isNull then
              let h' := st.jvmHeap.set addr (.instance pvmClsRr (pvmMkRrProtoFields sf cf u))
              .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
            else .inr none
          | _, _, _ => .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto$Companion" =>
        match method, st.stack with
        | "<init>", .heapRef addr :: rest =>
          if isHeapInst addr pvmClsRrComp then .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | "<init>", .null :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsRrComp then .inl (some { st with pc := st.pc + 1, stack := rest })
          else .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto$Companion$ADAPTER$1" =>
        match method, st.stack with
        | "<init>", syn :: kCls :: enc :: .heapRef addr :: rest =>
          if isHeapInst addr pvmClsRrAdapter then
            let h' := st.jvmHeap.set addr
              (.instance pvmClsRrAdapter
                [("fieldEncoding", enc), ("type", kCls),
                 ("typeUrl", .str "type.googleapis.com/RoundRectangleProto"),
                 ("syntax", syn), ("identity", .null),
                 ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/shapes.proto")])
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => base.stepInvokeSpecial st cls method desc
      | _ => base.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" =>
        match method, st.stack with
        | "copy$default", .null :: maskVal :: unkArg :: cfArg :: sfArg :: .heapRef selfAddr :: rest =>
          match maskVal.asI32?, sfArg.asF32?, cfArg.asF32?,
              pvmGetField? st.jvmHeap selfAddr "size_fraction",
              pvmGetField? st.jvmHeap selfAddr "corner_fraction",
              pvmGetField? st.jvmHeap selfAddr "unknownFields" with
          | some mask, some sf0, some cf0, some (.f32 origSf), some (.f32 origCf), some origUnk =>
            let sf := if (mask &&& 1) != 0 then origSf else sf0
            let cf := if (mask &&& 2) != 0 then origCf else cf0
            let u := if (mask &&& 4) != 0 then origUnk else unkArg
            if !u.isNull then
              let (newAddr, h') := st.jvmHeap.alloc (.instance pvmClsRr (pvmMkRrProtoFields sf cf u))
              .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
            else .inr none
          | _, _, _, _, _, _ => .inr none
        | _, _ => base.stepInvokeStatic st cls method desc
      | _ => base.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" =>
        match method, st.stack with
        | "unknownFields", .heapRef addr :: rest =>
          match pvmGetField? st.jvmHeap addr "unknownFields" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getSize_fraction", .heapRef addr :: rest =>
          match pvmGetField? st.jvmHeap addr "size_fraction" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "getCorner_fraction", .heapRef addr :: rest =>
          match pvmGetField? st.jvmHeap addr "corner_fraction" with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | "copy", unk :: cfVal :: sfVal :: .heapRef _ :: rest =>
          match sfVal.asF32?, cfVal.asF32? with
          | some sf, some cf =>
            if !unk.isNull then
              let (newAddr, h') := st.jvmHeap.alloc (.instance pvmClsRr (pvmMkRrProtoFields sf cf unk))
              .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
            else .inr none
          | _, _ => .inr none
        | _, _ => base.stepInvokeVirtual st cls method desc
      | _ => base.stepInvokeVirtual st cls method desc }

private def pvmRrBridgeHooks (subFuel : Nat) : JvmHooks PvmExt Unit :=
  let base := pvmRrHooks
  { base with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto$Companion$ADAPTER$1" =>
        match method, desc, st.stack with
        | "encodedSize", _, v :: self :: rest =>
          match runJvmRes base subFuel RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog
              (initPvmState [(0, self), (1, v)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "encode", "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)V",
            v :: w :: self :: rest =>
          match runJvmRes base subFuel RoundRectangleProto_Companion_ADAPTER_1_encode_prog
              (initPvmState [(0, self), (1, w), (2, v)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "encode", "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)V",
            v :: w :: self :: rest =>
          match runJvmRes base subFuel RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog
              (initPvmState [(0, self), (1, w), (2, v)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "decode", _, r :: self :: rest =>
          match runJvmRes base subFuel RoundRectangleProto_Companion_ADAPTER_1_decode_prog
              (initPvmState [(0, self), (1, r)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | "redact", _, v :: self :: rest =>
          match runJvmRes base subFuel RoundRectangleProto_Companion_ADAPTER_1_redact_prog
              (initPvmState [(0, self), (1, v)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _ => base.stepInvokeVirtual st cls method desc
      | _ => base.stepInvokeVirtual st cls method desc }

/-- Throw hook for synthetic `newBuilder()Ljava/lang/Void;` bridge calls, delegating to the
    lifted `*_newBuilder_prog` bytecode and propagating its thrown `AssertionError`. -/
private def pvmNewBuilderThrowHook : JvmThrowHook PvmExt Unit := fun st instr =>
  match instr, st.stack with
  | .invokevirtual "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto"
      "newBuilder" "()Ljava/lang/Void;", self :: _ =>
    match runJvmResWithHandlers pvmDtpHooks [] (fun _ _ => none) 10
        DateTimePeriodProto_newBuilder_prog (initPvmState [(0, self)] st.jvmHeap) with
    | some (.thrown ex, endSt) => some (ex, endSt.jvmHeap, endSt.heap)
    | _ => none
  | .invokevirtual "com/alexvanyo/composelife/preferences/proto/UUIDProto"
      "newBuilder" "()Ljava/lang/Void;", self :: _ =>
    match runJvmResWithHandlers pvmUuidHooks [] (fun _ _ => none) 10
        UUIDProto_newBuilder_prog (initPvmState [(0, self)] st.jvmHeap) with
    | some (.thrown ex, endSt) => some (ex, endSt.jvmHeap, endSt.heap)
    | _ => none
  | .invokevirtual "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto"
      "newBuilder" "()Ljava/lang/Void;", self :: _ =>
    match runJvmResWithHandlers pvmRrHooks [] (fun _ _ => none) 10
        RoundRectangleProto_newBuilder_prog (initPvmState [(0, self)] st.jvmHeap) with
    | some (.thrown ex, endSt) => some (ex, endSt.jvmHeap, endSt.heap)
    | _ => none
  | _, _ => none

end PvmHooksSection

local instance (fmt : Float32 → String) : HasDefaultIsZero (pvmBaseHooks fmt) := ⟨rfl⟩
local instance : HasDefaultIsZero pvmBaseHooks := ⟨rfl⟩
local instance : HasDefaultIsZero pvmDtpHooks := ⟨rfl⟩
local instance (f : Nat) : HasDefaultIsZero (pvmDtpBridgeHooks f) := ⟨rfl⟩
local instance : HasDefaultIsZero pvmUuidHooks := ⟨rfl⟩
local instance (f : Nat) : HasDefaultIsZero (pvmUuidBridgeHooks f) := ⟨rfl⟩
local instance (fmt : Float32 → String) : HasDefaultIsZero (pvmRrHooks fmt) := ⟨rfl⟩
local instance : HasDefaultIsZero pvmRrHooks := ⟨rfl⟩
local instance (f : Nat) : HasDefaultIsZero (pvmRrBridgeHooks f) := ⟨rfl⟩

/-! ### Reusable Heap & Step Lemmas -/

private theorem pvm_getStatic_setStatic_same (jh : JvmHeap PvmExt) (cls field : String) (v : PvmVal) :
    (jh.setStatic cls field v).getStatic? cls field = some v := by
  simp [JvmHeap.setStatic, JvmHeap.getStatic?]

private theorem pvm_getStatic_setStatic_ne (jh : JvmHeap PvmExt)
    (cls1 field1 cls2 field2 : String) (v : PvmVal)
    (hne : (cls1 == cls2 && field1 == field2) = false) :
    (jh.setStatic cls2 field2 v).getStatic? cls1 field1 = jh.getStatic? cls1 field1 := by
  unfold JvmHeap.setStatic JvmHeap.getStatic?
  simp only [List.find?_cons]
  have hneq : (cls2 == cls1 && field2 == field1) = false := by
    by_cases hc : cls1 = cls2
    · subst hc
      simp only [beq_self_eq_true, Bool.true_and] at hne ⊢
      by_cases hf : field1 = field2
      · subst hf; simp at hne
      · exact beq_false_of_ne (Ne.symm hf)
    · simp [beq_false_of_ne (Ne.symm hc)]
  simp only [hneq]
  induction jh.statics with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c, f, val⟩
    dsimp only [List.filter]
    by_cases hkill : (!(c == cls2 && f == field2)) = true
    · simp only [hkill, List.find?_cons]
      split
      · rfl
      · exact ih
    · simp only [hkill, List.find?_cons]
      have hmatch : (c == cls2 && f == field2) = true := by
        cases hb : (c == cls2 && f == field2) <;> simp_all
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      rcases hmatch with ⟨rfl, rfl⟩
      simp only [hneq]
      exact ih

private theorem pvm_getStatic_set (jh : JvmHeap PvmExt) (a : Nat) (obj : HeapObj PvmExt)
    (cls field : String) :
    (jh.set a obj).getStatic? cls field = jh.getStatic? cls field := by
  simp only [JvmHeap.set, JvmHeap.getStatic?]
  split <;> rfl

private theorem pvm_getStatic_alloc (jh : JvmHeap PvmExt) (obj : HeapObj PvmExt)
    (cls field : String) :
    (jh.alloc obj).2.getStatic? cls field = jh.getStatic? cls field := by
  simp [JvmHeap.alloc, JvmHeap.getStatic?]

private theorem pvm_step_getstatic_resolve (hooks : JvmHooks PvmExt Unit)
    {pc : Nat} {cls field desc : String} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hnone : jh.getStatic? cls field = none)
    (hres : hooks.resolveStatic ⟨pc, rest, locs, jh, ()⟩ cls field desc = some v) :
    stepInstr hooks (.getstatic cls field desc) ⟨pc, rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  unfold stepInstr; dsimp only; rw [hnone, hres]

private theorem pvm_step_getfield_exact (hooks : JvmHooks PvmExt Unit)
    {pc addr : Nat} {cls field desc : String} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    stepInstr hooks (.getfield cls field desc) ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  unfold stepInstr; dsimp only; rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfind]

private theorem pvm_step_checkcast_inst (hooks : JvmHooks PvmExt Unit)
    {pc addr : Nat} {objCls cls : String} {fields : List (String × PvmVal)}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = true) :
    stepInstr hooks (.checkcast cls) ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, ()⟩) := by
  unfold stepInstr evalCheckCast JvmHeap.checkCast JvmHeap.checkInstanceOf
  dsimp only; rw [hget]; dsimp only [HeapObj.matchesType]; simp only [hsub, ↓reduceIte]

private theorem pvm_step_instanceof_inst (hooks : JvmHooks PvmExt Unit)
    {pc addr : Nat} {objCls cls : String} {fields : List (String × PvmVal)}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {b : Bool}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = b) :
    stepInstr hooks (.instanceof cls) ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (if b then 1 else 0) :: rest, locs, jh, ()⟩) := by
  unfold stepInstr evalInstanceOf?; dsimp only; rw [hget]
  dsimp only [Option.map, HeapObj.matchesType]; rw [hsub]

private theorem pvm_step_object_init (hooks : JvmHooks PvmExt Unit)
    (hsp : ∀ st, hooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V" =
      pvmBaseHooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V")
    {pc addr : Nat} {cls : String} {fields : List (String × PvmVal)}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance cls fields)) :
    stepInstr hooks (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeSpecial ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ "java/lang/Object" "<init>" "()V" := rfl
  rw [h1, hsp]
  have h2 : pvmBaseHooks.stepInvokeSpecial ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ "java/lang/Object" "<init>" "()V" =
      (match jh.get? addr with
        | some (.instance _ _) => .inl (some ⟨pc + 1, rest, locs, jh, ()⟩)
        | _ => .inr none) := rfl
  rw [h2, hget]

private theorem pvm_step_message_init (hooks : JvmHooks PvmExt Unit)
    (hsp : ∀ st, hooks.stepInvokeSpecial st pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V" =
      pvmBaseHooks.stepInvokeSpecial st pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V")
    {pc addr : Nat} {cls : String} {fields : List (String × PvmVal)} {adapter unk : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance cls fields))
    (hsub : pvmIsSubtypeOf cls pvmClsMessage = true) :
    stepInstr hooks
      (.invokespecial pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V")
      ⟨pc, unk :: adapter :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance cls [("unknownFields", unk), ("adapter", adapter), ("hashCode", .i32 0)]), ()⟩) := by
  have h1 : stepInstr hooks
      (.invokespecial pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V")
      ⟨pc, unk :: adapter :: .heapRef addr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeSpecial ⟨pc, unk :: adapter :: .heapRef addr :: rest, locs, jh, ()⟩
        pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V" := rfl
  rw [h1, hsp]
  have h2 : pvmBaseHooks.stepInvokeSpecial ⟨pc, unk :: adapter :: .heapRef addr :: rest, locs, jh, ()⟩
      pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V" =
      (match jh.get? addr with
        | some (.instance c _) =>
          if pvmIsSubtypeOf c pvmClsMessage then
            .inl (some ⟨pc + 1, rest, locs,
              jh.set addr (.instance c [("unknownFields", unk), ("adapter", adapter), ("hashCode", .i32 0)]), ()⟩)
          else .inr none
        | _ => .inr none) := rfl
  rw [h2, hget]; dsimp only; rw [hsub]; rfl

private theorem pvm_step_protoAdapter_init (hooks : JvmHooks PvmExt Unit)
    (hsp : ∀ st, hooks.stepInvokeSpecial st pvmClsProtoAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V" =
      pvmBaseHooks.stepInvokeSpecial st pvmClsProtoAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V")
    {pc addr : Nat} {cls : String} {fields : List (String × PvmVal)}
    {enc kCls typeUrl syn ident srcFile : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance cls fields))
    (hsub : pvmIsSubtypeOf cls pvmClsProtoAdapter = true) :
    stepInstr hooks
      (.invokespecial pvmClsProtoAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc, srcFile :: ident :: syn :: typeUrl :: kCls :: enc :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance cls
          [("fieldEncoding", enc), ("type", kCls), ("typeUrl", typeUrl),
           ("syntax", syn), ("identity", ident), ("sourceFile", srcFile)]), ()⟩) := by
  have h1 : stepInstr hooks
      (.invokespecial pvmClsProtoAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc, srcFile :: ident :: syn :: typeUrl :: kCls :: enc :: .heapRef addr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeSpecial ⟨pc, srcFile :: ident :: syn :: typeUrl :: kCls :: enc :: .heapRef addr :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V" := rfl
  rw [h1, hsp]
  have h2 : pvmBaseHooks.stepInvokeSpecial
      ⟨pc, srcFile :: ident :: syn :: typeUrl :: kCls :: enc :: .heapRef addr :: rest, locs, jh, ()⟩
      pvmClsProtoAdapter "<init>"
      "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V" =
      (match jh.get? addr with
        | some (.instance c _) =>
          if pvmIsSubtypeOf c pvmClsProtoAdapter then
            .inl (some ⟨pc + 1, rest, locs,
              jh.set addr (.instance c
                [("fieldEncoding", enc), ("type", kCls), ("typeUrl", typeUrl),
                 ("syntax", syn), ("identity", ident), ("sourceFile", srcFile)]), ()⟩)
          else .inr none
        | _ => .inr none) := rfl
  rw [h2, hget]; dsimp only; rw [hsub]; rfl

private theorem pvm_step_assertionError_init (hooks : JvmHooks PvmExt Unit)
    (hsp : ∀ st, hooks.stepInvokeSpecial st pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeSpecial st pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V")
    {pc addr : Nat} {fields : List (String × PvmVal)} {msg : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsAssertionError fields)) :
    stepInstr hooks (.invokespecial pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V")
      ⟨pc, msg :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance pvmClsAssertionError [("detailMessage", msg)]), ()⟩) := by
  have h1 : stepInstr hooks (.invokespecial pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V")
      ⟨pc, msg :: .heapRef addr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeSpecial ⟨pc, msg :: .heapRef addr :: rest, locs, jh, ()⟩
        pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V" := rfl
  rw [h1, hsp]
  have h2 : pvmBaseHooks.stepInvokeSpecial ⟨pc, msg :: .heapRef addr :: rest, locs, jh, ()⟩
      pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V" =
      (match jh.get? addr with
        | some (.instance c _) =>
          if c == pvmClsAssertionError then
            .inl (some ⟨pc + 1, rest, locs,
              jh.set addr (.instance pvmClsAssertionError [("detailMessage", msg)]), ()⟩)
          else .inr none
        | _ => .inr none) := rfl
  rw [h2, hget]; rfl

private theorem pvm_step_areEqual_bs (hooks : JvmHooks PvmExt Unit)
    (hbeq : hooks.beqExt = pvmBeqExt)
    {pc : Nat} {u1 u2 : List UInt8}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .ext (.byteString u2) :: .ext (.byteString u1) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .bool (u1 == u2) :: rest, locs, jh, ()⟩) := by
  have ha : (JvmVal.ext (.byteString u1)).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    simp [JvmVal.equalsModeled, hbeq, pvmBeqExt]
  have hb : (JvmVal.ext (.byteString u2)).equalsModeled jh (fun e => hooks.beqExt e e) = true := by
    simp [JvmVal.equalsModeled, hbeq, pvmBeqExt]
  have h := stepInstr_areEqual hooks (pc := pc) (stkRest := rest) (locs := locs) (jh := jh) (hp := ())
    (a := .ext (.byteString u1)) (b := .ext (.byteString u2)) ha hb
  simpa [JvmVal.beqVal, hbeq, pvmBeqExt] using h

private theorem pvm_step_areEqual_str (hooks : JvmHooks PvmExt Unit)
    {pc : Nat} {s1 s2 : String}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, .str s2 :: .str s1 :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .bool (s1 == s2) :: rest, locs, jh, ()⟩) := by
  have h := stepInstr_areEqual hooks (pc := pc) (stkRest := rest) (locs := locs) (jh := jh) (hp := ())
    (a := .str s1) (b := .str s2) rfl rfl
  simpa [JvmVal.beqVal] using h

private theorem pvm_runFast_ifeq_branch (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    {f1 pc target : Nat} {prog rest : List JvmInstr} {v : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hz : (v == 0) = true) :
    runJvmResFast hooks (f1 + 1) prog pc (.ifeq target :: rest)
        ⟨pc0, .i32 v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, HasDefaultIsZero.isZero?_eq (hooks := hooks), hz]

private theorem pvm_runFast_ifeq_fallthrough (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    {f1 pc target : Nat} {prog rest : List JvmInstr} {v : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hz : (v == 0) = false) :
    runJvmResFast hooks (f1 + 1) prog pc (.ifeq target :: rest)
        ⟨pc0, .i32 v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, HasDefaultIsZero.isZero?_eq (hooks := hooks), hz]

private theorem pvm_runFast_ifne_branch (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    {f1 pc target : Nat} {prog rest : List JvmInstr} {v : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hz : (v == 0) = false) :
    runJvmResFast hooks (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc0, .i32 v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, HasDefaultIsZero.isZero?_eq (hooks := hooks), hz]

private theorem pvm_runFast_ifne_fallthrough (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    {f1 pc target : Nat} {prog rest : List JvmInstr} {v : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hz : (v == 0) = true) :
    runJvmResFast hooks (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc0, .i32 v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, HasDefaultIsZero.isZero?_eq (hooks := hooks), hz]

private theorem pvm_runFast_ifne_bool_branch (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    {f1 pc target : Nat} {prog rest : List JvmInstr} {b : Bool} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hb : b = true) :
    runJvmResFast hooks (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc0, .bool b :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  subst hb
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, HasDefaultIsZero.isZero?_eq (hooks := hooks)]

private theorem pvm_runFast_ifne_bool_fallthrough (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    {f1 pc target : Nat} {prog rest : List JvmInstr} {b : Bool} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hb : b = false) :
    runJvmResFast hooks (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc0, .bool b :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  subst hb
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, HasDefaultIsZero.isZero?_eq (hooks := hooks)]

private theorem pvm_runFast_if_acmpne_branch (hooks : JvmHooks PvmExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : PvmVal} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (heq : JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    runJvmResFast hooks (f1 + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc0, b :: a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, heq]

private theorem pvm_runFast_if_acmpne_fallthrough (hooks : JvmHooks PvmExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : PvmVal} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (heq : JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some true) :
    runJvmResFast hooks (f1 + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc0, b :: a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, heq]

private theorem pvm_runFast_if_icmpeq_branch (hooks : JvmHooks PvmExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (heq : (a == b) = true) :
    runJvmResFast hooks (f1 + 1) prog pc (.if_icmpeq target :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, heq]

private theorem pvm_runFast_if_icmpeq_fallthrough (hooks : JvmHooks PvmExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (heq : (a == b) = false) :
    runJvmResFast hooks (f1 + 1) prog pc (.if_icmpeq target :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, heq]

private theorem pvm_runFast_if_icmpne_branch (hooks : JvmHooks PvmExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hne : (a == b) = false) :
    runJvmResFast hooks (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, hne]

private theorem pvm_runFast_if_icmpne_fallthrough (hooks : JvmHooks PvmExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {a b : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (heq : (a == b) = true) :
    runJvmResFast hooks (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, heq]

private theorem pvm_runFast_goto (hooks : JvmHooks PvmExt Unit)
    {f1 pc target : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.goto target :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch]

private theorem pvm_runFast_tableswitch (hooks : JvmHooks PvmExt Unit)
    {f1 pc dflt tgt : Nat} {low : Int32} {targets : List Nat}
    {prog rest : List JvmInstr} {key : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (htgt : tableswitchTarget key low targets dflt = tgt) :
    runJvmResFast hooks (f1 + 1) prog pc (.tableswitch low targets dflt :: rest)
        ⟨pc0, .i32 key :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog tgt (prog.drop tgt) ⟨tgt, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold runJvmResFast
  simp [isBranchInstr, dispatchBranch, htgt]

private theorem pvm_runFast_nop (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.nop :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_aload (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.aload idx :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_iload (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.iload idx :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_lload (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.lload idx :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_fload (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.fload idx :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_astore (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {v : PvmVal} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.astore idx :: rest) ⟨pc0, v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_istore (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {v : PvmVal} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.istore idx :: rest) ⟨pc0, v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_fstore (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {v : PvmVal} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.fstore idx :: rest) ⟨pc0, v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_iconst (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {c : UInt32} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.iconst c :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .i32 c :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_fconst (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {bits : UInt32} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.fconst bits :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .f32 (Float32.ofBits bits) :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_iand (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {a b : UInt32} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.iand :: rest) ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .i32 (a &&& b) :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_fcmpg (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {a b : Float32} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.fcmpg :: rest) ⟨pc0, .f32 b :: .f32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .i32 (pvmFcmpg a b) :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_dup_ref (hooks : JvmHooks PvmExt Unit)
    {f1 pc addr : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.dup :: rest) ⟨pc0, .heapRef addr :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .heapRef addr :: .heapRef addr :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_newClass_inst (hooks : JvmHooks PvmExt Unit)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    {f1 pc : Nat} {cls : String} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hne : (cls == "java/util/ArrayList") = false)
    (hneSB : (cls == "java/lang/StringBuilder") = false) :
    runJvmResFast hooks (f1 + 1) prog pc (.newClass cls :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest
        ⟨pc + 1, .heapRef jh.objects.size :: stk, locs, (jh.alloc (.instance cls [])).2, ()⟩ := by
  refine runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) ?_ rfl
  unfold stepInstr; dsimp only; rw [hneSB, hnc]; dsimp only [pvmBaseHooks]; rw [hne]; rfl

private theorem pvm_runFast_checkcast_str (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {s : String} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hcc : hooks.checkCast "java/lang/String" (.str s) = some (.str s)) :
    runJvmResFast hooks (f1 + 1) prog pc (.checkcast "java/lang/String" :: rest) ⟨pc0, .str s :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .str s :: stk, locs, jh, ()⟩ := by
  refine runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) ?_ rfl
  unfold stepInstr evalCheckCast; dsimp only; rw [hcc]

private theorem pvm_runFast_checkcast_number (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {f : Float32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hcc : hooks.checkCast "java/lang/Number" (.ext (.boxedFloat f)) = some (.ext (.boxedFloat f))) :
    runJvmResFast hooks (f1 + 1) prog pc (.checkcast "java/lang/Number" :: rest)
        ⟨pc0, .ext (.boxedFloat f) :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .ext (.boxedFloat f) :: stk, locs, jh, ()⟩ := by
  refine runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) ?_ rfl
  unfold stepInstr evalCheckCast; dsimp only; rw [hcc]

private theorem pvm_runFast_areturn (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {v : PvmVal} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.areturn :: rest) ⟨pc0, v :: stk, locs, jh, ()⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, ()⟩) := by
  conv => lhs; unfold runJvmResFast
  rfl

private theorem pvm_runFast_vreturn (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.vreturn :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      some (.unit, ⟨pc, stk, locs, jh, ()⟩) := by
  conv => lhs; unfold runJvmResFast
  rfl

private def pvmFoldCharsAppend : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ pvmFoldCharsAppend cs tail

private theorem pvmFoldCharsAppend_eq (cs : List Char) (tail : String) :
    pvmFoldCharsAppend cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [pvmFoldCharsAppend]
  | cons c cs ih =>
    simp only [pvmFoldCharsAppend, ih]
    rw [← String.append_assoc]
    congr 1
    apply String.toList_inj.mp
    simp [String.toList_append]

private theorem pvm_runWithHandlersFast_step {hooks : JvmHooks PvmExt Unit}
    {f pc : Nat} {instr : JvmInstr} {prog rest : List JvmInstr} {st st' : PvmState}
    (hnb : isBranchInstr instr = false)
    (hs : stepInstr hooks instr { st with pc := pc } = .inl (some st'))
    (hpc : st'.pc = pc + 1)
    (hna : (match instr with | .athrow => false | _ => true) = true := by rfl) :
    runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc (instr :: rest) st =
      runJvmResWithHandlersFast hooks [] (fun _ _ => none) f prog (pc + 1) rest st' := by
  cases instr <;> simp_all [runJvmResWithHandlersFast]

private theorem pvm_runWithHandlersFast_athrow {hooks : JvmHooks PvmExt Unit}
    {f pc pc0 exAddr : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {obj : HeapObj PvmExt}
    (hget : jh.get? exAddr = some obj) :
    runJvmResWithHandlersFast hooks [] (fun _ _ => none) (f + 1) prog pc (.athrow :: rest)
        ⟨pc0, .heapRef exAddr :: stk, locs, jh, ()⟩ =
      some (.thrown (.heapRef exAddr), ⟨pc, .heapRef exAddr :: stk, locs, jh, ()⟩) := by
  conv => lhs; unfold runJvmResWithHandlersFast
  simp [dispatchException, dispatchException.go, isValidThrowableRef, hget]

private theorem pvm_runWithHandlersFast_throwHook {hooks : JvmHooks PvmExt Unit}
    {th : JvmThrowHook PvmExt Unit}
    {f pc exAddr : Nat} {instr : JvmInstr} {prog rest : List JvmInstr} {st : PvmState}
    {jh' : JvmHeap PvmExt} {obj : HeapObj PvmExt}
    (hnb : isBranchInstr instr = false)
    (hna : (match instr with | .athrow => false | _ => true) = true := by rfl)
    (hct : canThrowInstr instr = true := by rfl)
    (hth : th { st with pc := pc } instr = some (.heapRef exAddr, jh', ()))
    (hget : jh'.get? exAddr = some obj) :
    runJvmResWithHandlersFast hooks [] th (f + 1) prog pc (instr :: rest) st =
      some (.thrown (.heapRef exAddr), { st with pc := pc, jvmHeap := jh', heap := () }) := by
  cases instr <;> simp_all [runJvmResWithHandlersFast, dispatchException, dispatchException.go, isValidThrowableRef]

private theorem pvm_step_arrayList_add (hooks : JvmHooks PvmExt Unit)
    {pc listAddr arrAddr : Nat} {elems : Array PvmVal} {s : String}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    stepInstr hooks (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z")
      ⟨pc, .str s :: .heapRef listAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs,
        jh.set arrAddr (.objArray "java/lang/Object" (elems.push (.str s))), ()⟩) := by
  unfold stepInstr stepInvokeInterfaceGeneric
  simp [hlist, harr, isArrayElemCompat, JvmVal.isRef]

private theorem pvm_step_joinToString (hooks : JvmHooks PvmExt Unit)
    (hst : ∀ st, hooks.stepInvokeStatic st "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;" =
      pvmBaseHooks.stepInvokeStatic st "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;")
    {pc colAddr arrAddr : Nat} {elems : Array PvmVal} {sep pre post joined : String}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hlist : jh.get? colAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hjoin : pvmJoinStrings? elems.toList sep pre post = some joined) :
    stepInstr hooks
      (.invokestatic "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;")
      ⟨pc, .null :: .i32 56 :: .null :: .null :: .i32 0 :: .str post :: .str pre :: .str sep :: .heapRef colAddr :: rest,
       locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .str joined :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks
      (.invokestatic "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;")
      ⟨pc, .null :: .i32 56 :: .null :: .null :: .i32 0 :: .str post :: .str pre :: .str sep :: .heapRef colAddr :: rest,
       locs, jh, ()⟩ =
      hooks.stepInvokeStatic
        ⟨pc, .null :: .i32 56 :: .null :: .null :: .i32 0 :: .str post :: .str pre :: .str sep :: .heapRef colAddr :: rest,
         locs, jh, ()⟩
        "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;" := rfl
  rw [h1, hst]
  have h2 : pvmBaseHooks.stepInvokeStatic
      ⟨pc, .null :: .i32 56 :: .null :: .null :: .i32 0 :: .str post :: .str pre :: .str sep :: .heapRef colAddr :: rest,
       locs, jh, ()⟩
      "kotlin/collections/CollectionsKt" "joinToString$default"
      "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;" =
      (match some (56 : UInt32), extractListArray? jh colAddr with
        | some mask, some es =>
          if mask == 56 then
            match pvmJoinStrings? es.toList sep pre post with
            | some j => .inl (some ⟨pc + 1, .str j :: rest, locs, jh, ()⟩)
            | none => .inr none
          else .inr none
        | _, _ => .inr none) := rfl
  rw [h2]
  have hex : extractListArray? jh colAddr = some elems := by simp [extractListArray?, hlist, harr]
  rw [hex]; dsimp only; rw [hjoin]; rfl

private theorem pvm_step_writer_writeBytes (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V")
    {pc wAddr : Nat} {evs : List PvmWriteEvent}
    {bs : List UInt8} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))])) :
    stepInstr hooks (.invokevirtual pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set wAddr (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs ++ [.rawBytes bs])))]), ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩
        pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩
      pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V" =
      (match pvmAppendWriteEvent jh wAddr pvmClsProtoWriter (.rawBytes bs) with
        | some h' => .inl (some ⟨pc + 1, rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]; unfold pvmAppendWriteEvent; rw [hget]; rfl

private theorem pvm_step_revWriter_writeBytes (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V")
    {pc wAddr : Nat} {evs : List PvmWriteEvent}
    {bs : List UInt8} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))])) :
    stepInstr hooks (.invokevirtual pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set wAddr (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog (evs ++ [.rawBytes bs])))]), ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩
        pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .ext (.byteString bs) :: .heapRef wAddr :: rest, locs, jh, ()⟩
      pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V" =
      (match pvmAppendWriteEvent jh wAddr pvmClsRevProtoWriter (.rawBytes bs) with
        | some h' => .inl (some ⟨pc + 1, rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]; unfold pvmAppendWriteEvent; rw [hget]; rfl

private theorem pvm_step_adapter_encodeStr (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
    {pc wAddr : Nat} {evs : List PvmWriteEvent}
    {tag : UInt32} {s : String} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))])) :
    stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set wAddr (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs ++ [.strTag tag s])))]), ()⟩) := by
  have h1 : stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual
      ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩
      pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V" =
      (match pvmAppendWriteEvent jh wAddr pvmClsProtoWriter (.strTag tag s) with
        | some h' => .inl (some ⟨pc + 1, rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]; unfold pvmAppendWriteEvent; rw [hget]; rfl

private theorem pvm_step_adapter_revEncodeStr (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
    {pc wAddr : Nat} {evs : List PvmWriteEvent}
    {tag : UInt32} {s : String} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))])) :
    stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set wAddr (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog (evs ++ [.strTag tag s])))]), ()⟩) := by
  have h1 : stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual
      ⟨pc, .str s :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩
      pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V" =
      (match pvmAppendWriteEvent jh wAddr pvmClsRevProtoWriter (.strTag tag s) with
        | some h' => .inl (some ⟨pc + 1, rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]; unfold pvmAppendWriteEvent; rw [hget]; rfl

private theorem pvm_step_adapter_encodeFloat (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
    {pc wAddr : Nat} {evs : List PvmWriteEvent}
    {tag : UInt32} {f : Float32} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))])) :
    stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set wAddr (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs ++ [.floatTag tag f])))]), ()⟩) := by
  have h1 : stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩
      pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V" =
      (match pvmAppendWriteEvent jh wAddr pvmClsProtoWriter (.floatTag tag f) with
        | some h' => .inl (some ⟨pc + 1, rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]; unfold pvmAppendWriteEvent; rw [hget]; rfl

private theorem pvm_step_adapter_revEncodeFloat (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
    {pc wAddr : Nat} {evs : List PvmWriteEvent}
    {tag : UInt32} {f : Float32} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))])) :
    stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set wAddr (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog (evs ++ [.floatTag tag f])))]), ()⟩) := by
  have h1 : stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .heapRef wAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩
      pvmClsProtoAdapter "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V" =
      (match pvmAppendWriteEvent jh wAddr pvmClsRevProtoWriter (.floatTag tag f) with
        | some h' => .inl (some ⟨pc + 1, rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]; unfold pvmAppendWriteEvent; rw [hget]; rfl

private theorem pvm_step_reader_beginMessage (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "beginMessage" "()J" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "beginMessage" "()J")
    {pc rAddr : Nat} {rs : PvmReaderState}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))])) :
    stepInstr hooks (.invokevirtual pvmClsProtoReader "beginMessage" "()J")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i64 rs.token :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoReader "beginMessage" "()J")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
        pvmClsProtoReader "beginMessage" "()J" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
      pvmClsProtoReader "beginMessage" "()J" =
      (match pvmGetReaderState? jh rAddr with
        | some r => .inl (some ⟨pc + 1, .i64 r.token :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]

private theorem pvm_step_reader_nextTag_cons (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I")
    {pc rAddr : Nat} {rs : PvmReaderState} {e : PvmReadEntry} {rem : List PvmReadEntry}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))]))
    (hent : rs.entries = e :: rem) :
    stepInstr hooks (.invokevirtual pvmClsProtoReader "nextTag" "()I")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 e.tag :: rest, locs,
        pvmSetReaderState jh rAddr { rs with entries := rem, current := some e }, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoReader "nextTag" "()I")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
        pvmClsProtoReader "nextTag" "()I" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
      pvmClsProtoReader "nextTag" "()I" =
      (match pvmGetReaderState? jh rAddr with
        | some r =>
          match r.entries with
          | e0 :: rem0 =>
            let h' := pvmSetReaderState jh rAddr { r with entries := rem0, current := some e0 }
            .inl (some ⟨pc + 1, .i32 e0.tag :: rest, locs, h', ()⟩)
          | [] =>
            let h' := pvmSetReaderState jh rAddr { r with current := none }
            .inl (some ⟨pc + 1, .i32 4294967295 :: rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]; dsimp only; rw [hent]

private theorem pvm_step_reader_nextTag_nil (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I")
    {pc rAddr : Nat} {rs : PvmReaderState}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))]))
    (hent : rs.entries = []) :
    stepInstr hooks (.invokevirtual pvmClsProtoReader "nextTag" "()I")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 4294967295 :: rest, locs,
        pvmSetReaderState jh rAddr { rs with current := none }, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoReader "nextTag" "()I")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
        pvmClsProtoReader "nextTag" "()I" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
      pvmClsProtoReader "nextTag" "()I" =
      (match pvmGetReaderState? jh rAddr with
        | some r =>
          match r.entries with
          | e0 :: rem0 =>
            let h' := pvmSetReaderState jh rAddr { r with entries := rem0, current := some e0 }
            .inl (some ⟨pc + 1, .i32 e0.tag :: rest, locs, h', ()⟩)
          | [] =>
            let h' := pvmSetReaderState jh rAddr { r with current := none }
            .inl (some ⟨pc + 1, .i32 4294967295 :: rest, locs, h', ()⟩)
        | none => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]; dsimp only; rw [hent]

private theorem pvm_step_reader_peekEncoding (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "peekFieldEncoding" "()Lcom/squareup/wire/FieldEncoding;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "peekFieldEncoding" "()Lcom/squareup/wire/FieldEncoding;")
    {pc rAddr : Nat} {rs : PvmReaderState} {e : PvmReadEntry}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))]))
    (hcur : rs.current = some e) :
    stepInstr hooks (.invokevirtual pvmClsProtoReader "peekFieldEncoding" "()Lcom/squareup/wire/FieldEncoding;")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .ext (.fieldEncoding e.encoding) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoReader "peekFieldEncoding" "()Lcom/squareup/wire/FieldEncoding;")
      ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
        pvmClsProtoReader "peekFieldEncoding" "()Lcom/squareup/wire/FieldEncoding;" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .heapRef rAddr :: rest, locs, jh, ()⟩
      pvmClsProtoReader "peekFieldEncoding" "()Lcom/squareup/wire/FieldEncoding;" =
      (match pvmGetReaderState? jh rAddr with
        | some r =>
          match r.current with
          | some e0 => .inl (some ⟨pc + 1, .ext (.fieldEncoding e0.encoding) :: rest, locs, jh, ()⟩)
          | none => .inr none
        | none => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]; dsimp only; rw [hcur]

private theorem pvm_step_reader_decodeStr (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
    {pc rAddr : Nat} {rs : PvmReaderState} {tag : UInt32} {enc : PvmFieldEncoding} {s : String}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))]))
    (hcur : rs.current = some ⟨tag, enc, .str s⟩) :
    stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
      ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .str s :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
      ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual
      ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩
      pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" =
      (match PvmAdapterKind.string, pvmGetReaderState? jh rAddr with
        | .string, some r =>
          match r.current with
          | some ⟨_, _, .str s0⟩ => .inl (some ⟨pc + 1, .str s0 :: rest, locs, jh, ()⟩)
          | _ => .inr none
        | .float, some r =>
          match r.current with
          | some ⟨_, _, .f32 f0⟩ => .inl (some ⟨pc + 1, .ext (.boxedFloat f0) :: rest, locs, jh, ()⟩)
          | _ => .inr none
        | _, _ => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]; dsimp only; rw [hcur]

private theorem pvm_step_reader_decodeFloat (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
    {pc rAddr : Nat} {rs : PvmReaderState} {tag : UInt32} {enc : PvmFieldEncoding} {f : Float32}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))]))
    (hcur : rs.current = some ⟨tag, enc, .f32 f⟩) :
    stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
      ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .ext (.boxedFloat f) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks
      (.invokevirtual pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
      ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual
      ⟨pc, .heapRef rAddr :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩
      pvmClsProtoAdapter "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" =
      (match PvmAdapterKind.float, pvmGetReaderState? jh rAddr with
        | .string, some r =>
          match r.current with
          | some ⟨_, _, .str s0⟩ => .inl (some ⟨pc + 1, .str s0 :: rest, locs, jh, ()⟩)
          | _ => .inr none
        | .float, some r =>
          match r.current with
          | some ⟨_, _, .f32 f0⟩ => .inl (some ⟨pc + 1, .ext (.boxedFloat f0) :: rest, locs, jh, ()⟩)
          | _ => .inr none
        | _, _ => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]; dsimp only; rw [hcur]

private theorem pvm_step_reader_readUnknownField (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "readUnknownField" "(I)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "readUnknownField" "(I)V")
    {pc rAddr : Nat} {rs : PvmReaderState} {t : UInt32}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))])) :
    stepInstr hooks (.invokevirtual pvmClsProtoReader "readUnknownField" "(I)V")
      ⟨pc, .i32 t :: .heapRef rAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        pvmSetReaderState jh rAddr { rs with unknownTags := rs.unknownTags ++ [t] }, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoReader "readUnknownField" "(I)V")
      ⟨pc, .i32 t :: .heapRef rAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .i32 t :: .heapRef rAddr :: rest, locs, jh, ()⟩
        pvmClsProtoReader "readUnknownField" "(I)V" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .i32 t :: .heapRef rAddr :: rest, locs, jh, ()⟩
      pvmClsProtoReader "readUnknownField" "(I)V" =
      (match some t, pvmGetReaderState? jh rAddr with
        | some t0, some r =>
          let h' := pvmSetReaderState jh rAddr { r with unknownTags := r.unknownTags ++ [t0] }
          .inl (some ⟨pc + 1, rest, locs, h', ()⟩)
        | _, _ => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]

private theorem pvm_step_reader_endMessage (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;")
    {pc rAddr : Nat} {rs : PvmReaderState}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader [("state", .ext (.readerState rs))])) :
    stepInstr hooks
      (.invokevirtual pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;")
      ⟨pc, .i64 rs.token :: .heapRef rAddr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .ext (.byteString rs.unknownFields) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks
      (.invokevirtual pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;")
      ⟨pc, .i64 rs.token :: .heapRef rAddr :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .i64 rs.token :: .heapRef rAddr :: rest, locs, jh, ()⟩
        pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;" := rfl
  rw [h1, hv]
  have h2 : pvmBaseHooks.stepInvokeVirtual ⟨pc, .i64 rs.token :: .heapRef rAddr :: rest, locs, jh, ()⟩
      pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;" =
      (match some rs.token, pvmGetReaderState? jh rAddr with
        | some tok, some r =>
          if tok == r.token then
            .inl (some ⟨pc + 1, .ext (.byteString r.unknownFields) :: rest, locs, jh, ()⟩)
          else .inr none
        | _, _ => .inr none) := rfl
  rw [h2]
  have hr : pvmGetReaderState? jh rAddr = some rs := by unfold pvmGetReaderState?; rw [hget]; rfl
  rw [hr]; simp

private theorem pvm_step_floatValue (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st "java/lang/Number" "floatValue" "()F" =
      pvmBaseHooks.stepInvokeVirtual st "java/lang/Number" "floatValue" "()F")
    {pc : Nat} {f : Float32} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokevirtual "java/lang/Number" "floatValue" "()F")
      ⟨pc, .ext (.boxedFloat f) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .f32 f :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual "java/lang/Number" "floatValue" "()F")
      ⟨pc, .ext (.boxedFloat f) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .ext (.boxedFloat f) :: rest, locs, jh, ()⟩
        "java/lang/Number" "floatValue" "()F" := rfl
  rw [h1, hv]; rfl

private theorem pvm_step_float_equals (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st "java/lang/Object" "equals" "(Ljava/lang/Object;)Z" =
      pvmBaseHooks.stepInvokeVirtual st "java/lang/Object" "equals" "(Ljava/lang/Object;)Z")
    {pc : Nat} {fa fb : Float32} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokevirtual "java/lang/Object" "equals" "(Ljava/lang/Object;)Z")
      ⟨pc, .ext (.boxedFloat fb) :: .ext (.boxedFloat fa) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .bool (pvmFloat32Eq fa fb) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual "java/lang/Object" "equals" "(Ljava/lang/Object;)Z")
      ⟨pc, .ext (.boxedFloat fb) :: .ext (.boxedFloat fa) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .ext (.boxedFloat fb) :: .ext (.boxedFloat fa) :: rest, locs, jh, ()⟩
        "java/lang/Object" "equals" "(Ljava/lang/Object;)Z" := rfl
  rw [h1, hv]; rfl

private theorem pvm_step_float_valueOf (hooks : JvmHooks PvmExt Unit)
    (hst : ∀ st, hooks.stepInvokeStatic st "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;" =
      pvmBaseHooks.stepInvokeStatic st "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;")
    {pc : Nat} {f : Float32} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokestatic "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;")
      ⟨pc, .f32 f :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .ext (.boxedFloat f) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokestatic "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;")
      ⟨pc, .f32 f :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeStatic ⟨pc, .f32 f :: rest, locs, jh, ()⟩
        "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;" := rfl
  rw [h1, hst]; rfl

private theorem pvm_step_adapter_encodedSizeFloat (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I")
    {pc : Nat} {tag : UInt32} {f : Float32} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokevirtual pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I")
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (pvmFloatSizeWithTag tag f) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I")
      ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .ext (.boxedFloat f) :: .i32 tag :: .ext (.protoAdapter .float) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I" := rfl
  rw [h1, hv]; rfl





private theorem pvm_runFast_step (hooks : JvmHooks PvmExt Unit)
    {f1 pc pc0 : Nat} {instr : JvmInstr} {prog rest : List JvmInstr}
    {stk : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {st' : PvmState}
    (hnb : isBranchInstr instr = false := by rfl)
    (hni : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r') := by intro h; cases h.1)
    (hs : stepInstr hooks instr ⟨pc, stk, locs, jh, ()⟩ = .inl (some st'))
    (hpc : st'.pc = pc + 1 := by rfl) :
    runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest st' :=
  runJvmResFast_step_of_stepInstr hooks hnb hni hs hpc

private theorem pvm_runFast_ldcStr (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {s : String} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.ldcStr s :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .str s :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_ldcClass (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {c : String} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.ldcClass c :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .classRef c :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_aconstNull (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.aconstNull :: rest) ⟨pc0, stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .null :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_lstore (hooks : JvmHooks PvmExt Unit)
    {f1 pc idx : Nat} {prog rest : List JvmInstr} {v : PvmVal} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.lstore idx :: rest) ⟨pc0, v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, setLocal locs idx v, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_pop_i32 (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {v : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.pop :: rest) ⟨pc0, .i32 v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_iadd (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {a b : UInt32} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.iadd :: rest) ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_imul (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {a b : UInt32} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.imul :: rest) ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .i32 (a * b) :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_ireturn (hooks : JvmHooks PvmExt Unit)
    (hir : hooks.ireturnVal = id)
    {f1 pc : Nat} {prog rest : List JvmInstr} {v : UInt32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.ireturn :: rest) ⟨pc0, .i32 v :: stk, locs, jh, ()⟩ =
      some (.i32 v, ⟨pc, .i32 v :: stk, locs, jh, ()⟩) := by
  have hs : stepInstr hooks .ireturn ⟨pc, .i32 v :: stk, locs, jh, ()⟩ = .inr (some (.i32 v)) := by
    unfold stepInstr; dsimp only; rw [hir]; rfl
  conv => lhs; unfold runJvmResFast
  dsimp only [isBranchInstr]
  rw [hs]; rfl

private theorem pvm_runFast_freturn (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {prog rest : List JvmInstr} {v : Float32} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.freturn :: rest) ⟨pc0, .f32 v :: stk, locs, jh, ()⟩ =
      some (.f32 v, ⟨pc, .f32 v :: stk, locs, jh, ()⟩) := by
  conv => lhs; unfold runJvmResFast
  rfl

private theorem pvm_runFast_putstatic_ref (hooks : JvmHooks PvmExt Unit)
    (hps : hooks.stepPutStatic = fun _ _ _ _ => none)
    {f1 pc addr : Nat} {cls field desc : String} {prog rest : List JvmInstr}
    {stk : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.putstatic cls field desc :: rest) ⟨pc0, .heapRef addr :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh.setStatic cls field (.heapRef addr), ()⟩ := by
  refine runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) ?_ rfl
  unfold stepInstr; dsimp only; rw [hps]; dsimp only
  unfold narrowForFieldDesc; split <;> rfl

private theorem pvm_runFast_dup_allocRef (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {cls : String} {prog rest : List JvmInstr} {stk : List PvmVal}
    {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat} :
    runJvmResFast hooks (f1 + 1) prog pc (.dup :: rest) ⟨pc0, .allocRef cls :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .allocRef cls :: .allocRef cls :: stk, locs, jh, ()⟩ :=
  runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) rfl rfl

private theorem pvm_runFast_checkNotNullParam (hooks : JvmHooks PvmExt Unit)
    {f1 pc : Nat} {msg : String} {prog rest : List JvmInstr} {v : PvmVal}
    {stk : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hnn : v.isNull = false) :
    runJvmResFast hooks (f1 + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
          "(Ljava/lang/Object;Ljava/lang/String;)V" :: rest)
        ⟨pc0, .str msg :: v :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  refine runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) ?_ rfl
  have h1 : stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc, .str msg :: v :: stk, locs, jh, ()⟩ =
      (if v.isNull then .inr none else .inl (some ⟨pc + 1, stk, locs, jh, ()⟩)) := rfl
  rw [h1, hnn]; rfl

private theorem pvm_runFast_checkcast_str_val (hooks : JvmHooks PvmExt Unit)
    (hcc : hooks.checkCast = defaultCheckCast pvmExtCheckCast)
    {f1 pc : Nat} {cls : String} {prog rest : List JvmInstr} {s : String}
    {stk : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} {pc0 : Nat}
    (hmatch : defaultIsSubtypeOf "java/lang/String" cls = true) :
    runJvmResFast hooks (f1 + 1) prog pc (.checkcast cls :: rest) ⟨pc0, .str s :: stk, locs, jh, ()⟩ =
      runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, .str s :: stk, locs, jh, ()⟩ := by
  refine runJvmResFast_step_of_stepInstr hooks rfl (by intro h; cases h.1) ?_ rfl
  unfold stepInstr evalCheckCast; dsimp only; rw [hcc]
  unfold defaultCheckCast defaultCheckInstanceOf; dsimp only; rw [hmatch]; rfl

private theorem pvm_step_reflection_kclass (hooks : JvmHooks PvmExt Unit)
    (hst : ∀ st, hooks.stepInvokeStatic st "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;" =
      pvmBaseHooks.stepInvokeStatic st "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;")
    {pc : Nat} {c : String} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;")
      ⟨pc, .classRef c :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .ext (.kClass c) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;")
      ⟨pc, .classRef c :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeStatic ⟨pc, .classRef c :: rest, locs, jh, ()⟩
        "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;" := rfl
  rw [h1, hst]; rfl

private theorem pvm_step_byteString_size (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st "okio/ByteString" "size" "()I" =
      pvmBaseHooks.stepInvokeVirtual st "okio/ByteString" "size" "()I")
    {pc : Nat} {bs : List UInt8} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokevirtual "okio/ByteString" "size" "()I")
      ⟨pc, .ext (.byteString bs) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (UInt32.ofNat bs.length) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual "okio/ByteString" "size" "()I")
      ⟨pc, .ext (.byteString bs) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .ext (.byteString bs) :: rest, locs, jh, ()⟩
        "okio/ByteString" "size" "()I" := rfl
  rw [h1, hv]; rfl

private theorem pvm_step_byteString_hashCode (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st "okio/ByteString" "hashCode" "()I" =
      pvmBaseHooks.stepInvokeVirtual st "okio/ByteString" "hashCode" "()I")
    {pc : Nat} {bs : List UInt8} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokevirtual "okio/ByteString" "hashCode" "()I")
      ⟨pc, .ext (.byteString bs) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (pvmByteStringHash bs) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual "okio/ByteString" "hashCode" "()I")
      ⟨pc, .ext (.byteString bs) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .ext (.byteString bs) :: rest, locs, jh, ()⟩
        "okio/ByteString" "hashCode" "()I" := rfl
  rw [h1, hv]; rfl

private theorem pvm_step_string_hashCode (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st "java/lang/String" "hashCode" "()I" =
      pvmBaseHooks.stepInvokeVirtual st "java/lang/String" "hashCode" "()I")
    {pc : Nat} {s : String} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokevirtual "java/lang/String" "hashCode" "()I")
      ⟨pc, .str s :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (pvmStringHash s) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual "java/lang/String" "hashCode" "()I")
      ⟨pc, .str s :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual ⟨pc, .str s :: rest, locs, jh, ()⟩
        "java/lang/String" "hashCode" "()I" := rfl
  rw [h1, hv]; rfl

private theorem pvm_step_float_hashCode (hooks : JvmHooks PvmExt Unit)
    (hst : ∀ st, hooks.stepInvokeStatic st "java/lang/Float" "hashCode" "(F)I" =
      pvmBaseHooks.stepInvokeStatic st "java/lang/Float" "hashCode" "(F)I")
    {pc : Nat} {f : Float32} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokestatic "java/lang/Float" "hashCode" "(F)I")
      ⟨pc, .f32 f :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (pvmFloatHash f) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokestatic "java/lang/Float" "hashCode" "(F)I")
      ⟨pc, .f32 f :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeStatic ⟨pc, .f32 f :: rest, locs, jh, ()⟩
        "java/lang/Float" "hashCode" "(F)I" := rfl
  rw [h1, hst]; rfl

private theorem pvm_step_internal_sanitize (hooks : JvmHooks PvmExt Unit)
    (hst : ∀ st, hooks.stepInvokeStatic st "com/squareup/wire/internal/Internal" "sanitize"
        "(Ljava/lang/String;)Ljava/lang/String;" =
      pvmBaseHooks.stepInvokeStatic st "com/squareup/wire/internal/Internal" "sanitize"
        "(Ljava/lang/String;)Ljava/lang/String;")
    {pc : Nat} {s : String} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks
      (.invokestatic "com/squareup/wire/internal/Internal" "sanitize" "(Ljava/lang/String;)Ljava/lang/String;")
      ⟨pc, .str s :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .str (pvmSanitize s) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks
      (.invokestatic "com/squareup/wire/internal/Internal" "sanitize" "(Ljava/lang/String;)Ljava/lang/String;")
      ⟨pc, .str s :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeStatic ⟨pc, .str s :: rest, locs, jh, ()⟩
        "com/squareup/wire/internal/Internal" "sanitize" "(Ljava/lang/String;)Ljava/lang/String;" := rfl
  rw [h1, hst]; rfl

private theorem pvm_step_adapter_encodedSizeStr (hooks : JvmHooks PvmExt Unit)
    (hv : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I")
    {pc : Nat} {tag : UInt32} {s : String} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokevirtual pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I")
      ⟨pc, .str s :: .i32 tag :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (pvmStringSizeWithTag tag s) :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr hooks (.invokevirtual pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I")
      ⟨pc, .str s :: .i32 tag :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩ =
      hooks.stepInvokeVirtual
        ⟨pc, .str s :: .i32 tag :: .ext (.protoAdapter .string) :: rest, locs, jh, ()⟩
        pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I" := rfl
  rw [h1, hv]; rfl

private theorem pvm_step_newArrayList (hooks : JvmHooks PvmExt Unit)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.newClass "java/util/ArrayList") ⟨pc, rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .allocRef "java/util/ArrayList" :: rest, locs, jh, ()⟩) := by
  unfold stepInstr; dsimp only; rw [hnc]; rfl

private theorem pvm_step_arrayList_init (hooks : JvmHooks PvmExt Unit)
    {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.invokespecial "java/util/ArrayList" "<init>" "()V")
      ⟨pc, .allocRef "java/util/ArrayList" :: .allocRef "java/util/ArrayList" :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef (jh.alloc (.objArray "java/lang/Object" #[])).2.objects.size :: rest, locs,
        ((jh.alloc (.objArray "java/lang/Object" #[])).2.alloc
          (.instance "java/util/ArrayList" [("arr", .heapRef jh.objects.size)])).2, ()⟩) := rfl

private theorem pvm_step_instanceof_null (hooks : JvmHooks PvmExt Unit)
    {pc : Nat} {cls : String} {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt} :
    stepInstr hooks (.instanceof cls) ⟨pc, .null :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 0 :: rest, locs, jh, ()⟩) := rfl

/-! ### Shared Generic Bytecode Schemas (Common across Proto Value Messages) -/

private abbrev pvmNewBuilderProg : List JvmInstr :=
  [.newClass "java/lang/AssertionError", .dup, .ldcStr pvmNewBuilderMsg,
   .invokespecial "java/lang/AssertionError" "<init>" "(Ljava/lang/Object;)V", .athrow]

private abbrev pvmNewBuilder1Prog (cls : String) : List JvmInstr :=
  [.aload 0, .invokevirtual cls "newBuilder" "()Ljava/lang/Void;",
   .checkcast "com/squareup/wire/Message$Builder", .areturn]

private abbrev pvmClinitProg (cls compCls adCls : String) : List JvmInstr :=
  [.newClass compCls, .dup, .aconstNull,
   .invokespecial compCls "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
   .putstatic cls "Companion" ("L" ++ compCls ++ ";"),
   .getstatic "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" "Lcom/squareup/wire/FieldEncoding;",
   .astore 0, .ldcClass cls,
   .invokestatic "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass" "(Ljava/lang/Class;)Lkotlin/reflect/KClass;",
   .astore 1, .getstatic "com/squareup/wire/Syntax" "PROTO_3" "Lcom/squareup/wire/Syntax;", .astore 2,
   .newClass adCls, .dup, .aload 0, .aload 1, .aload 2,
   .invokespecial adCls "<init>" "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V",
   .checkcast "com/squareup/wire/ProtoAdapter",
   .putstatic cls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;", .vreturn]

private abbrev pvmCompInitProg : List JvmInstr :=
  [.aload 0, .invokespecial "java/lang/Object" "<init>" "()V", .vreturn]

private abbrev pvmCompInit1Prog (compCls : String) : List JvmInstr :=
  [.aload 0, .invokespecial compCls "<init>" "()V", .vreturn]

private abbrev pvmAdapterInitProg (typeUrl srcFile : String) : List JvmInstr :=
  [.aload 0, .aload 1, .aload 2, .ldcStr typeUrl, .aload 3, .aconstNull, .ldcStr srcFile,
   .invokespecial "com/squareup/wire/ProtoAdapter" "<init>"
     "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V",
   .vreturn]

private abbrev pvmBridgeEncodedSize1Prog (cls adCls : String) : List JvmInstr :=
  [.aload 0, .aload 1, .checkcast cls,
   .invokevirtual adCls "encodedSize" ("(L" ++ cls ++ ";)I"), .ireturn]

private abbrev pvmBridgeEncode2Prog (cls adCls : String) : List JvmInstr :=
  [.aload 0, .aload 1, .aload 2, .checkcast cls,
   .invokevirtual adCls "encode" ("(Lcom/squareup/wire/ProtoWriter;L" ++ cls ++ ";)V"), .vreturn]

private abbrev pvmBridgeEncode3Prog (cls adCls : String) : List JvmInstr :=
  [.aload 0, .aload 1, .aload 2, .checkcast cls,
   .invokevirtual adCls "encode" ("(Lcom/squareup/wire/ReverseProtoWriter;L" ++ cls ++ ";)V"), .vreturn]

private abbrev pvmBridgeDecode1Prog (cls adCls : String) : List JvmInstr :=
  [.aload 0, .aload 1,
   .invokevirtual adCls "decode" ("(Lcom/squareup/wire/ProtoReader;)L" ++ cls ++ ";"), .areturn]

private abbrev pvmBridgeRedact1Prog (cls adCls : String) : List JvmInstr :=
  [.aload 0, .aload 1, .checkcast cls,
   .invokevirtual adCls "redact" ("(L" ++ cls ++ ";)L" ++ cls ++ ";"), .areturn]

private theorem pvm_newBuilder_equiv (hooks : JvmHooks PvmExt Unit)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    (hsp : ∀ st, hooks.stepInvokeSpecial st pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeSpecial st pvmClsAssertionError "<init>" "(Ljava/lang/Object;)V")
    (self : PvmVal) (jh : JvmHeap PvmExt) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers hooks [] (fun _ _ => none) 10 pvmNewBuilderProg
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) := by
  dsimp only
  let exAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance pvmClsAssertionError [])).2
  have hget0 : jh0.get? exAddr = some (.instance pvmClsAssertionError []) :=
    jvmHeap_get?_alloc_self jh (.instance pvmClsAssertionError [])
  let jh1 := jh0.set exAddr (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)])
  have hget1 : jh1.get? exAddr =
      some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) :=
    jvmHeap_get?_set_self hget0
  have hNew : stepInstr hooks (.newClass pvmClsAssertionError)
      ⟨0, [], (initPvmState [(0, self)] jh).locals, jh, ()⟩ =
      .inl (some ⟨1, [.heapRef exAddr], (initPvmState [(0, self)] jh).locals, jh0, ()⟩) := by
    unfold stepInstr; dsimp only; rw [hnc]; rfl
  refine ⟨⟨4, [.heapRef exAddr], (initPvmState [(0, self)] jh).locals, jh1, ()⟩, ?_, hget1⟩
  refine runJvmResWithHandlers_of_fast hooks [] (fun _ _ => none) 10 pvmNewBuilderProg
    0 pvmNewBuilderProg _ _ rfl rfl ?_
  dsimp only [initPvmState, initJvmState, List.foldl, pvmNewBuilderProg]
  rw [pvm_runWithHandlersFast_step rfl hNew rfl]
  rw [pvm_runWithHandlersFast_step rfl rfl rfl]
  rw [pvm_runWithHandlersFast_step rfl rfl rfl]
  rw [pvm_runWithHandlersFast_step rfl (pvm_step_assertionError_init hooks hsp hget0) rfl]
  exact pvm_runWithHandlersFast_athrow hget1

private theorem pvm_newBuilder_1_equiv (hooks : JvmHooks PvmExt Unit) (cls : String)
    (self : PvmVal) (jh : JvmHeap PvmExt) (endInner : PvmState)
    (hEx : endInner.jvmHeap.get? jh.objects.size =
      some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]))
    (hth : pvmNewBuilderThrowHook
      ⟨1, [self], (initPvmState [(0, self)] jh).locals, jh, ()⟩
      (.invokevirtual cls "newBuilder" "()Ljava/lang/Void;") =
      some (.heapRef jh.objects.size, endInner.jvmHeap, ())) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers hooks [] pvmNewBuilderThrowHook 10 (pvmNewBuilder1Prog cls)
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) := by
  dsimp only
  let locs := (initPvmState [(0, self)] jh).locals
  refine ⟨⟨1, [self], locs, endInner.jvmHeap, ()⟩, ?_, hEx⟩
  refine runJvmResWithHandlers_of_fast hooks [] pvmNewBuilderThrowHook 10 (pvmNewBuilder1Prog cls)
    0 (pvmNewBuilder1Prog cls) _ _ rfl rfl ?_
  dsimp only [pvmNewBuilder1Prog]
  have hstep0 : runJvmResWithHandlersFast hooks [] pvmNewBuilderThrowHook 10 (pvmNewBuilder1Prog cls) 0
      (pvmNewBuilder1Prog cls) (initPvmState [(0, self)] jh) =
      runJvmResWithHandlersFast hooks [] pvmNewBuilderThrowHook 9 (pvmNewBuilder1Prog cls) 1
        ((pvmNewBuilder1Prog cls).drop 1) ⟨1, [self], locs, jh, ()⟩ := by
    have hs : stepInstr hooks (.aload 0) { initPvmState [(0, self)] jh with pc := 0 } =
        .inl (some ⟨1, [self], locs, jh, ()⟩) := by
      have hl : locs 0 = self := by simp [locs, initPvmState, initJvmState, setLocal]
      change Sum.inl (some (⟨1, [locs 0], locs, jh, ()⟩ : PvmState)) = _
      rw [hl]
    conv => lhs; unfold runJvmResWithHandlersFast
    dsimp only [pvmNewBuilder1Prog, isBranchInstr, canThrowInstr, List.drop]
    rw [hs]; rfl
  rw [hstep0]
  dsimp only [pvmNewBuilder1Prog, List.drop]
  exact pvm_runWithHandlersFast_throwHook rfl rfl rfl hth hEx

private def pvmNewBuilder1BridgeHooks (cls : String) : JvmHooks PvmExt Unit :=
  let base := pvmBaseHooks
  { base with
    stepInvokeVirtual := fun st c m d =>
      if c == cls && m == "newBuilder" && d == "()Ljava/lang/Void;" then
        match st.stack with
        | _self :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        | _ => .inr none
      else
        base.stepInvokeVirtual st c m d }

private theorem pvm_newBuilder_1_bridge_equiv (cls : String) (self : PvmVal) (jh : JvmHeap PvmExt)
    (hs1 : stepInstr (pvmNewBuilder1BridgeHooks cls)
      (.invokevirtual cls "newBuilder" "()Ljava/lang/Void;")
      ⟨1, [self], (initPvmState [(0, self)] jh).locals, jh, ()⟩ =
      .inl (some ⟨2, [.null], (initPvmState [(0, self)] jh).locals, jh, ()⟩)) :
    ∃ endSt,
      runJvmRes (pvmNewBuilder1BridgeHooks cls) 10 (pvmNewBuilder1Prog cls)
        (initPvmState [(0, self)] jh) = some (.null, endSt) := by
  let locs := (initPvmState [(0, self)] jh).locals
  refine ⟨⟨3, [.null], locs, jh, ()⟩, ?_⟩
  jvm_to_fast
  dsimp only [pvmNewBuilder1Prog, initPvmState, initJvmState, List.foldl]
  rw [pvm_runFast_aload (pvmNewBuilder1BridgeHooks cls)]
  have hl0 : (initPvmState [(0, self)] jh).locals 0 = self := by
    simp [initPvmState, initJvmState, setLocal]
  change runJvmResFast (pvmNewBuilder1BridgeHooks cls) 9 _ 1 _ ⟨1, [(initPvmState [(0, self)] jh).locals 0], locs, jh, ()⟩ = _
  rw [hl0]
  rw [pvm_runFast_step (pvmNewBuilder1BridgeHooks cls) (hs := hs1)]
  rw [pvm_runFast_step (pvmNewBuilder1BridgeHooks cls) (hs := rfl)]
  exact pvm_runFast_areturn (pvmNewBuilder1BridgeHooks cls)

private theorem pvm_clinit_equiv (hooks : JvmHooks PvmExt Unit)
    (cls compCls adCls typeUrl srcFile : String)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    (hps : hooks.stepPutStatic = fun _ _ _ _ => none)
    (hCompNeAL : (compCls == "java/util/ArrayList") = false)
    (hCompNeSB : (compCls == "java/lang/StringBuilder") = false)
    (hAdNeAL : (adCls == "java/util/ArrayList") = false)
    (hAdNeSB : (adCls == "java/lang/StringBuilder") = false)
    (hResEnc : ∀ st, hooks.resolveStatic st "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED"
        "Lcom/squareup/wire/FieldEncoding;" = some (.ext (.fieldEncoding .lengthDelimited)))
    (hResSyn : ∀ st, hooks.resolveStatic st "com/squareup/wire/Syntax" "PROTO_3"
        "Lcom/squareup/wire/Syntax;" = some (.ext (.protoSyntax .proto3)))
    (hRefl : ∀ st, hooks.stepInvokeStatic st "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;" =
      pvmBaseHooks.stepInvokeStatic st "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass"
        "(Ljava/lang/Class;)Lkotlin/reflect/KClass;")
    (hSubAd : (pvmClsProtoAdapter == adCls || pvmClsProtoAdapter == "java/lang/Object" ||
      hooks.isSubtypeOf adCls pvmClsProtoAdapter) = true)
    (jh : JvmHeap PvmExt)
    (hEnc : jh.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none)
    (hSyn : jh.getStatic? "com/squareup/wire/Syntax" "PROTO_3" = none)
    (hspComp : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks (.invokespecial compCls "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance compCls [])).2, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance compCls [])).2, ()⟩))
    (hspAd : let jh1 := (jh.alloc (.instance compCls [])).2
      let jh2 := jh1.setStatic cls "Companion" (.heapRef jh.objects.size)
      let adAddr := jh2.objects.size
      let jh3 := (jh2.alloc (.instance adCls [])).2
      let adObj : HeapObj PvmExt := .instance adCls
        [("fieldEncoding", .ext (.fieldEncoding .lengthDelimited)),
         ("type", .ext (.kClass cls)), ("typeUrl", .str typeUrl),
         ("syntax", .ext (.protoSyntax .proto3)), ("identity", .null), ("sourceFile", .str srcFile)]
      ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
        stepInstr hooks
          (.invokespecial adCls "<init>" "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V")
          ⟨pc, .ext (.protoSyntax .proto3) :: .ext (.kClass cls) :: .ext (.fieldEncoding .lengthDelimited) ::
            .heapRef adAddr :: rest, locs, jh3, ()⟩ =
          .inl (some ⟨pc + 1, rest, locs, jh3.set adAddr adObj, ()⟩))
    (hNeEnc : ("com/squareup/wire/FieldEncoding" == cls && "LENGTH_DELIMITED" == "Companion") = false)
    (hNeSyn : ("com/squareup/wire/Syntax" == cls && "PROTO_3" == "Companion") = false) :
    let compAddr := jh.objects.size
    let adapterAddr := jh.objects.size + 1
    ∃ endSt,
      runJvmRes hooks 30 (pvmClinitProg cls compCls adCls) (initPvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cls "Companion" = some (.heapRef compAddr) ∧
      endSt.jvmHeap.getStatic? cls "ADAPTER" = some (.heapRef adapterAddr) ∧
      endSt.jvmHeap.get? adapterAddr =
        some (.instance adCls
          [("fieldEncoding", .ext (.fieldEncoding .lengthDelimited)),
           ("type", .ext (.kClass cls)), ("typeUrl", .str typeUrl),
           ("syntax", .ext (.protoSyntax .proto3)), ("identity", .null), ("sourceFile", .str srcFile)]) := by
  dsimp only
  let compAddr := jh.objects.size
  let jh1 := (jh.alloc (.instance compCls [])).2
  let jh2 := jh1.setStatic cls "Companion" (.heapRef compAddr)
  have hEnc2 : jh2.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none := by
    rw [pvm_getStatic_setStatic_ne _ _ _ _ _ _ hNeEnc, pvm_getStatic_alloc]; exact hEnc
  have hSyn2 : jh2.getStatic? "com/squareup/wire/Syntax" "PROTO_3" = none := by
    rw [pvm_getStatic_setStatic_ne _ _ _ _ _ _ hNeSyn, pvm_getStatic_alloc]; exact hSyn
  let adAddr := jh2.objects.size
  have hadEq : adAddr = jh.objects.size + 1 := by simp [adAddr, jh2, jh1, JvmHeap.setStatic, JvmHeap.alloc]
  let jh3 := (jh2.alloc (.instance adCls [])).2
  have hgetAd3 : jh3.get? adAddr = some (.instance adCls []) := jvmHeap_get?_alloc_self jh2 _
  let adObj : HeapObj PvmExt := .instance adCls
    [("fieldEncoding", .ext (.fieldEncoding .lengthDelimited)),
     ("type", .ext (.kClass cls)), ("typeUrl", .str typeUrl),
     ("syntax", .ext (.protoSyntax .proto3)), ("identity", .null), ("sourceFile", .str srcFile)]
  let jh4 := jh3.set adAddr adObj
  have hgetAd4 : jh4.get? adAddr = some adObj := jvmHeap_get?_set_self hgetAd3
  let locs0 : Nat → PvmVal := fun _ => .i32 0
  let locs1 := setLocal locs0 0 (.ext (.fieldEncoding .lengthDelimited))
  let locs2 := setLocal locs1 1 (.ext (.kClass cls))
  let locs3 := setLocal locs2 2 (.ext (.protoSyntax .proto3))
  have hl0 : locs3 0 = .ext (.fieldEncoding .lengthDelimited) := by simp [locs3, locs2, locs1, setLocal]
  have hl1 : locs3 1 = .ext (.kClass cls) := by simp [locs3, locs2, setLocal]
  have hl2 : locs3 2 = .ext (.protoSyntax .proto3) := by simp [locs3, setLocal]
  have hRun : runJvmResFast hooks 30 (pvmClinitProg cls compCls adCls) 0 (pvmClinitProg cls compCls adCls)
      (initPvmState [] jh) = some (.unit, ⟨20, [], locs3, jh4.setStatic cls "ADAPTER" (.heapRef adAddr), ()⟩) := by
    dsimp only [initPvmState, initJvmState, List.foldl, pvmClinitProg]
    rw [pvm_runFast_newClass_inst hooks hnc hCompNeAL hCompNeSB]
    rw [pvm_runFast_dup_ref hooks, pvm_runFast_aconstNull hooks]
    rw [pvm_runFast_step hooks (hs := hspComp), pvm_runFast_putstatic_ref hooks hps]
    rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hEnc2 (hResEnc _))]
    rw [pvm_runFast_astore hooks, show setLocal (fun _ => .i32 0) 0 (.ext (.fieldEncoding .lengthDelimited)) = locs1 from rfl]
    rw [pvm_runFast_ldcClass hooks, pvm_runFast_step hooks (hs := pvm_step_reflection_kclass hooks hRefl)]
    rw [pvm_runFast_astore hooks, show setLocal locs1 1 (.ext (.kClass cls)) = locs2 from rfl]
    rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hSyn2 (hResSyn _))]
    rw [pvm_runFast_astore hooks, show setLocal locs2 2 (.ext (.protoSyntax .proto3)) = locs3 from rfl]
    rw [pvm_runFast_newClass_inst hooks hnc hAdNeAL hAdNeSB, pvm_runFast_dup_ref hooks]
    rw [pvm_runFast_aload hooks, hl0, pvm_runFast_aload hooks, hl1, pvm_runFast_aload hooks, hl2]
    rw [pvm_runFast_step hooks (hs := hspAd)]
    rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hgetAd4 hSubAd)]
    rw [pvm_runFast_putstatic_ref hooks hps]
    exact pvm_runFast_vreturn hooks
  jvm_to_fast
  · exact hRun
  · refine ⟨?_, ?_, ?_⟩
    · rw [pvm_getStatic_setStatic_ne _ _ _ _ _ _ (by simp), pvm_getStatic_set, pvm_getStatic_alloc]
      exact pvm_getStatic_setStatic_same jh1 cls "Companion" (.heapRef compAddr)
    · rw [hadEq]; exact pvm_getStatic_setStatic_same _ cls "ADAPTER" (.heapRef (jh.objects.size + 1))
    · rw [← hadEq]; exact hgetAd4

private theorem pvm_companion_init_equiv (hooks : JvmHooks PvmExt Unit) (compCls : String)
    (hsp : ∀ st, hooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V" =
      pvmBaseHooks.stepInvokeSpecial st "java/lang/Object" "<init>" "()V")
    (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes hooks 10 pvmCompInitProg
        (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance compCls [])).2
  have hget0 : jh0.get? selfAddr = some (.instance compCls []) := jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, pvmCompInitProg]
  rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := pvm_step_object_init hooks hsp hget0)]
  exact pvm_runFast_vreturn hooks

private theorem pvm_companion_init_1_equiv (hooks : JvmHooks PvmExt Unit) (compCls : String)
    (jh : JvmHeap PvmExt)
    (hsp : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks (.invokespecial compCls "<init>" "()V")
        ⟨pc, .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance compCls [])).2, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance compCls [])).2, ()⟩)) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance compCls [])).2
    ∃ endSt,
      runJvmRes hooks 10 (pvmCompInit1Prog compCls)
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, pvmCompInit1Prog]
  rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := hsp)]
  exact pvm_runFast_vreturn hooks

private theorem pvm_adapter_init_equiv (hooks : JvmHooks PvmExt Unit)
    (adCls typeUrl srcFile : String)
    (hsp : ∀ st, hooks.stepInvokeSpecial st pvmClsProtoAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V" =
      pvmBaseHooks.stepInvokeSpecial st pvmClsProtoAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V")
    (hsub : pvmIsSubtypeOf adCls pvmClsProtoAdapter = true)
    (enc : PvmFieldEncoding) (kCls : String) (syn : PvmSyntax) (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance adCls [])).2
    ∃ endSt,
      runJvmRes hooks 15 (pvmAdapterInitProg typeUrl srcFile)
        (initPvmState [(0, .heapRef selfAddr), (1, .ext (.fieldEncoding enc)),
          (2, .ext (.kClass kCls)), (3, .ext (.protoSyntax syn))] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance adCls
          [("fieldEncoding", .ext (.fieldEncoding enc)), ("type", .ext (.kClass kCls)),
           ("typeUrl", .str typeUrl), ("syntax", .ext (.protoSyntax syn)),
           ("identity", .null), ("sourceFile", .str srcFile)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance adCls [])).2
  have hget0 : jh0.get? selfAddr = some (.instance adCls []) := jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmAdapterInitProg]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks, pvm_runFast_aload hooks]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_aload hooks, pvm_runFast_aconstNull hooks, pvm_runFast_ldcStr hooks]
    conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_protoAdapter_init hooks hsp hget0 hsub)]
    exact pvm_runFast_vreturn hooks
  · exact jvmHeap_get?_set_self hget0

private theorem pvm_bridge_encodedSize_1_equiv (hooks : JvmHooks PvmExt Unit) (hir : hooks.ireturnVal = id) (cls adCls : String)
    (self : PvmVal) (msgAddr : Nat) (fields : List (String × PvmVal))
    (expected : UInt32) (jh : JvmHeap PvmExt) (endInner : PvmState)
    (hget : jh.get? msgAddr = some (.instance cls fields))
    (hcall : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks (.invokevirtual adCls "encodedSize" ("(L" ++ cls ++ ";)I"))
        ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .i32 expected :: rest, locs, endInner.jvmHeap, ()⟩)) :
    ∃ endSt,
      runJvmRes hooks 10 (pvmBridgeEncodedSize1Prog cls adCls)
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, pvmBridgeEncodedSize1Prog]
  rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hget (by simp))]
  rw [pvm_runFast_step hooks (hs := hcall)]
  exact pvm_runFast_ireturn hooks hir

private theorem pvm_bridge_encode_2_equiv (hooks : JvmHooks PvmExt Unit) (cls adCls : String)
    (self : PvmVal) (wAddr msgAddr : Nat) (fields : List (String × PvmVal))
    (expectedEvs : List PvmWriteEvent) (jh : JvmHeap PvmExt) (endInner : PvmState)
    (hmsg : jh.get? msgAddr = some (.instance cls fields))
    (hEvs : endInner.jvmHeap.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]))
    (hcall : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks (.invokevirtual adCls "encode" ("(Lcom/squareup/wire/ProtoWriter;L" ++ cls ++ ";)V"))
        ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, endInner.jvmHeap, ()⟩)) :
    ∃ endSt,
      runJvmRes hooks 10 (pvmBridgeEncode2Prog cls adCls)
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmBridgeEncode2Prog]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hmsg (by simp))]
    rw [pvm_runFast_step hooks (hs := hcall)]
    exact pvm_runFast_vreturn hooks
  · exact hEvs

private theorem pvm_bridge_encode_3_equiv (hooks : JvmHooks PvmExt Unit) (cls adCls : String)
    (self : PvmVal) (wAddr msgAddr : Nat) (fields : List (String × PvmVal))
    (expectedEvs : List PvmWriteEvent) (jh : JvmHeap PvmExt) (endInner : PvmState)
    (hmsg : jh.get? msgAddr = some (.instance cls fields))
    (hEvs : endInner.jvmHeap.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]))
    (hcall : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks (.invokevirtual adCls "encode" ("(Lcom/squareup/wire/ReverseProtoWriter;L" ++ cls ++ ";)V"))
        ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs, endInner.jvmHeap, ()⟩)) :
    ∃ endSt,
      runJvmRes hooks 10 (pvmBridgeEncode3Prog cls adCls)
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmBridgeEncode3Prog]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hmsg (by simp))]
    rw [pvm_runFast_step hooks (hs := hcall)]
    exact pvm_runFast_vreturn hooks
  · exact hEvs

private theorem pvm_bridge_decode_1_equiv (hooks : JvmHooks PvmExt Unit) (cls adCls : String)
    (self : PvmVal) (rAddr : Nat) (resFields : List (String × PvmVal))
    (jh : JvmHeap PvmExt) (endInner : PvmState)
    (hNew : endInner.jvmHeap.get? jh.objects.size = some (.instance cls resFields))
    (hcall : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks (.invokevirtual adCls "decode" ("(Lcom/squareup/wire/ProtoReader;)L" ++ cls ++ ";"))
        ⟨pc, .heapRef rAddr :: self :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .heapRef jh.objects.size :: rest, locs, endInner.jvmHeap, ()⟩)) :
    ∃ endSt,
      runJvmRes hooks 10 (pvmBridgeDecode1Prog cls adCls)
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance cls resFields) := by
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmBridgeDecode1Prog]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hcall)]
    exact pvm_runFast_areturn hooks
  · exact hNew

private theorem pvm_bridge_redact_1_equiv (hooks : JvmHooks PvmExt Unit) (cls adCls : String)
    (self : PvmVal) (msgAddr : Nat) (fields resFields : List (String × PvmVal))
    (jh : JvmHeap PvmExt) (endInner : PvmState)
    (hget : jh.get? msgAddr = some (.instance cls fields))
    (hNew : endInner.jvmHeap.get? jh.objects.size = some (.instance cls resFields))
    (hcall : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks (.invokevirtual adCls "redact" ("(L" ++ cls ++ ";)L" ++ cls ++ ";"))
        ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .heapRef jh.objects.size :: rest, locs, endInner.jvmHeap, ()⟩)) :
    ∃ endSt,
      runJvmRes hooks 10 (pvmBridgeRedact1Prog cls adCls)
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance cls resFields) := by
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmBridgeRedact1Prog]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hget (by simp))]
    rw [pvm_runFast_step hooks (hs := hcall)]
    exact pvm_runFast_areturn hooks
  · exact hNew

/-! ### Shared Generic Bytecode Schemas for Single-String Protos (`DateTimePeriodProto` & `UUIDProto`) -/

private abbrev pvmStrInitProg (cls : String) : List JvmInstr :=
  [.aload 1, .ldcStr "value_",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 2, .ldcStr "unknownFields",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 0, .getstatic cls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;", .aload 2,
   .invokespecial "com/squareup/wire/Message" "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V",
   .aload 0, .aload 1, .putfield cls "value_" "Ljava/lang/String;", .vreturn]

private abbrev pvmStrInit1Prog (cls : String) : List JvmInstr :=
  [.iload 3, .iconst 1, .iand, .ifeq 6, .ldcStr "", .astore 1,
   .iload 3, .iconst 2, .iand, .ifeq 12, .getstatic "okio/ByteString" "EMPTY" "Lokio/ByteString;", .astore 2,
   .aload 0, .aload 1, .aload 2, .invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;)V", .vreturn]

private abbrev pvmStrInit2Prog (cls : String) : List JvmInstr :=
  [.aload 0, .aconstNull, .aconstNull, .iconst 3, .aconstNull,
   .invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
   .vreturn]

private abbrev pvmStrGetValueProg (cls : String) : List JvmInstr :=
  [.aload 0, .getfield cls "value_" "Ljava/lang/String;", .areturn]

private abbrev pvmStrEqualsProg (cls : String) : List JvmInstr :=
  [.aload 1, .aload 0, .if_acmpne 5, .iconst 1, .ireturn,
   .aload 1, .instanceof cls, .ifne 10, .iconst 0, .ireturn,
   .aload 0, .invokevirtual cls "unknownFields" "()Lokio/ByteString;",
   .aload 1, .checkcast cls, .invokevirtual cls "unknownFields" "()Lokio/ByteString;",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z",
   .ifne 19, .iconst 0, .ireturn,
   .aload 0, .getfield cls "value_" "Ljava/lang/String;",
   .aload 1, .checkcast cls, .getfield cls "value_" "Ljava/lang/String;",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z",
   .ifne 28, .iconst 0, .ireturn, .iconst 1, .ireturn]

private abbrev pvmStrHashCodeProg (cls : String) : List JvmInstr :=
  [.aload 0, .getfield cls "hashCode" "I", .istore 1, .iload 1, .ifne 20,
   .aload 0, .invokevirtual cls "unknownFields" "()Lokio/ByteString;",
   .invokevirtual "okio/ByteString" "hashCode" "()I", .istore 1,
   .iload 1, .iconst 37, .imul, .aload 0, .getfield cls "value_" "Ljava/lang/String;",
   .invokevirtual "java/lang/String" "hashCode" "()I", .iadd, .istore 1,
   .aload 0, .iload 1, .putfield cls "hashCode" "I", .iload 1, .ireturn]

private abbrev pvmStrToStringProg (cls preStr : String) : List JvmInstr :=
  [.newClass "java/util/ArrayList", .dup, .invokespecial "java/util/ArrayList" "<init>" "()V",
   .checkcast "java/util/List", .astore 1, .aload 1, .checkcast "java/util/Collection",
   .aload 0, .getfield cls "value_" "Ljava/lang/String;",
   .invokestatic "com/squareup/wire/internal/Internal" "sanitize" "(Ljava/lang/String;)Ljava/lang/String;",
   .invokedynamic "makeConcatWithConstants" "value_=\x01" "(Ljava/lang/String;)Ljava/lang/String;",
   .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z", .pop,
   .aload 1, .checkcast "java/lang/Iterable", .ldcStr ", ", .checkcast "java/lang/CharSequence",
   .ldcStr preStr, .checkcast "java/lang/CharSequence", .ldcStr "}", .checkcast "java/lang/CharSequence",
   .iconst 0, .aconstNull, .aconstNull, .iconst 56, .aconstNull,
   .invokestatic "kotlin/collections/CollectionsKt" "joinToString$default"
     "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;",
   .areturn]

private abbrev pvmStrCopyProg (cls : String) : List JvmInstr :=
  [.aload 1, .ldcStr "value_",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 2, .ldcStr "unknownFields",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .newClass cls, .dup, .aload 1, .aload 2,
   .invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;)V", .areturn]

private abbrev pvmStrCopyDefaultProg (cls : String) : List JvmInstr :=
  [.iload 3, .iconst 1, .iand, .ifeq 7, .aload 0, .getfield cls "value_" "Ljava/lang/String;", .astore 1,
   .iload 3, .iconst 2, .iand, .ifeq 14, .aload 0, .invokevirtual cls "unknownFields" "()Lokio/ByteString;", .astore 2,
   .aload 0, .aload 1, .aload 2,
   .invokevirtual cls "copy" ("(Ljava/lang/String;Lokio/ByteString;)L" ++ cls ++ ";"), .areturn]

private abbrev pvmStrEncodedSizeProg (cls : String) : List JvmInstr :=
  [.aload 1, .ldcStr "value",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 1, .invokevirtual cls "unknownFields" "()Lokio/ByteString;",
   .invokevirtual "okio/ByteString" "size" "()I", .istore 2,
   .aload 1, .invokevirtual cls "getValue_" "()Ljava/lang/String;", .ldcStr "",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z", .ifne 20,
   .iload 2, .getstatic "com/squareup/wire/ProtoAdapter" "STRING" "Lcom/squareup/wire/ProtoAdapter;",
   .iconst 1, .aload 1, .invokevirtual cls "getValue_" "()Ljava/lang/String;",
   .invokevirtual "com/squareup/wire/ProtoAdapter" "encodedSizeWithTag" "(ILjava/lang/Object;)I",
   .iadd, .istore 2, .iload 2, .ireturn]

private abbrev pvmStrEncodeProg (cls : String) : List JvmInstr :=
  [.aload 1, .ldcStr "writer",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 2, .ldcStr "value",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 2, .invokevirtual cls "getValue_" "()Ljava/lang/String;", .ldcStr "",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z", .ifne 17,
   .getstatic "com/squareup/wire/ProtoAdapter" "STRING" "Lcom/squareup/wire/ProtoAdapter;",
   .aload 1, .iconst 1, .aload 2, .invokevirtual cls "getValue_" "()Ljava/lang/String;",
   .invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V",
   .aload 1, .aload 2, .invokevirtual cls "unknownFields" "()Lokio/ByteString;",
   .invokevirtual "com/squareup/wire/ProtoWriter" "writeBytes" "(Lokio/ByteString;)V", .vreturn]

private abbrev pvmStrEncode1Prog (cls : String) : List JvmInstr :=
  [.aload 1, .ldcStr "writer",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 2, .ldcStr "value",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 1, .aload 2, .invokevirtual cls "unknownFields" "()Lokio/ByteString;",
   .invokevirtual "com/squareup/wire/ReverseProtoWriter" "writeBytes" "(Lokio/ByteString;)V",
   .aload 2, .invokevirtual cls "getValue_" "()Ljava/lang/String;", .ldcStr "",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z", .ifne 21,
   .getstatic "com/squareup/wire/ProtoAdapter" "STRING" "Lcom/squareup/wire/ProtoAdapter;",
   .aload 1, .iconst 1, .aload 2, .invokevirtual cls "getValue_" "()Ljava/lang/String;",
   .invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V",
   .vreturn]

private abbrev pvmStrDecodeProg (cls : String) : List JvmInstr :=
  [.aload 1, .ldcStr "reader",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aconstNull, .astore 2, .ldcStr "", .astore 2, .aload 1, .astore 4, .iconst 0, .istore 5,
   .aload 4, .invokevirtual "com/squareup/wire/ProtoReader" "beginMessage" "()J", .lstore 6,
   .nop, .aload 4, .invokevirtual "com/squareup/wire/ProtoReader" "nextTag" "()I", .istore 8,
   .iload 8, .iconst 4294967295, .if_icmpeq 39, .iload 8, .istore 9, .iconst 0, .istore 10,
   .iload 9, .iconst 1, .if_icmpne 33,
   .getstatic "com/squareup/wire/ProtoAdapter" "STRING" "Lcom/squareup/wire/ProtoAdapter;",
   .aload 1, .invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;",
   .astore 2, .goto 36, .aload 1, .iload 9,
   .invokevirtual "com/squareup/wire/ProtoReader" "readUnknownField" "(I)V",
   .nop, .nop, .goto 14, .aload 4, .lload 6,
   .invokevirtual "com/squareup/wire/ProtoReader" "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;",
   .astore 3, .newClass cls, .dup, .aload 2, .checkcast "java/lang/String", .aload 3,
   .invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;)V", .areturn]

private abbrev pvmStrRedactProg (cls : String) : List JvmInstr :=
  [.aload 1, .ldcStr "value",
   .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V",
   .aload 1, .aconstNull, .getstatic "okio/ByteString" "EMPTY" "Lokio/ByteString;",
   .iconst 1, .aconstNull,
   .invokestatic cls "copy$default"
     ("(L" ++ cls ++ ";Ljava/lang/String;Lokio/ByteString;ILjava/lang/Object;)L" ++ cls ++ ";"),
   .areturn]

private theorem pvm_strProto_init_equiv (hooks : JvmHooks PvmExt Unit) (cls : String) (kind : PvmAdapterKind)
    (hRes : ∀ st, hooks.resolveStatic st cls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" =
      some (.ext (.protoAdapter kind)))
    (hMsg : ∀ st, hooks.stepInvokeSpecial st pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V" =
      pvmBaseHooks.stepInvokeSpecial st pvmClsMessage "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V")
    (hSub : pvmIsSubtypeOf cls pvmClsMessage = true)
    (v : String) (u : List UInt8) (jh : JvmHeap PvmExt)
    (hstat : jh.getStatic? cls "ADAPTER" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance cls [])).2
    ∃ endSt,
      runJvmRes hooks 20 (pvmStrInitProg cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance cls (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) kind)) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance cls [])).2
  have hget0 : jh0.get? selfAddr = some (.instance cls []) := jvmHeap_get?_alloc_self jh _
  have hstat0 : jh0.getStatic? cls "ADAPTER" = none := by rw [pvm_getStatic_alloc]; exact hstat
  let jh1 := jh0.set selfAddr
    (.instance cls [("unknownFields", .ext (.byteString u)), ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 0)])
  have hget1 : jh1.get? selfAddr =
      some (.instance cls [("unknownFields", .ext (.byteString u)), ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 0)]) :=
    jvmHeap_get?_set_self hget0
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmStrInitProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hstat0 (hRes _))]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_message_init hooks hMsg hget0 hSub)]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := stepInstr_putfield_instance hooks hget1 (by simp))]
    exact pvm_runFast_vreturn hooks
  · exact jvmHeap_get?_set_self hget1

private theorem pvm_strProto_init_1_equiv (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    (cls : String) (kind : PvmAdapterKind)
    (hResEmpty : ∀ st, hooks.resolveStatic st "okio/ByteString" "EMPTY" "Lokio/ByteString;" =
      some (.ext (.byteString [])))
    (hInit : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {v0 : String} {u0 : List UInt8}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      stepInstr hooks (.invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
        ⟨pc, .ext (.byteString u0) :: .str v0 :: .heapRef addr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs,
          jh.set addr (.instance cls (pvmMkStrProtoFields (.str v0) (.ext (.byteString u0)) kind)), ()⟩))
    (v : String) (u : List UInt8) (mask : UInt32) (jh : JvmHeap PvmExt)
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance cls [])).2
    let v' := if (mask &&& 1) != 0 then "" else v
    let u' := if (mask &&& 2) != 0 then [] else u
    ∃ endSt,
      runJvmRes hooks 25 (pvmStrInit1Prog cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u)),
          (3, .i32 mask), (4, .null)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance cls (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) kind)) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance cls [])).2
  have hget0 : jh0.get? selfAddr = some (.instance cls []) := jvmHeap_get?_alloc_self jh _
  have hEmpty0 : jh0.getStatic? "okio/ByteString" "EMPTY" = none := by rw [pvm_getStatic_alloc]; exact hEmpty
  let v' := if (mask &&& 1) != 0 then "" else v
  let u' := if (mask &&& 2) != 0 then [] else u
  let locs0 := (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u)),
    (3, .i32 mask), (4, .null)] jh0).locals
  have hBit1 : ∃ f1 locs1, f1 ≥ 18 ∧ locs1 0 = .heapRef selfAddr ∧ locs1 1 = .str v' ∧
      locs1 2 = .ext (.byteString u) ∧ locs1 3 = .i32 mask ∧
      runJvmResFast hooks 25 (pvmStrInit1Prog cls) 0 (pvmStrInit1Prog cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u)),
          (3, .i32 mask), (4, .null)] jh0) =
      runJvmResFast hooks f1 (pvmStrInit1Prog cls) 6 ((pvmStrInit1Prog cls).drop 6) ⟨6, [], locs1, jh0, ()⟩ := by
    have hPre0 : runJvmResFast hooks 25 (pvmStrInit1Prog cls) 0 (pvmStrInit1Prog cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u)),
          (3, .i32 mask), (4, .null)] jh0) =
        runJvmResFast hooks 22 (pvmStrInit1Prog cls) 3 ((pvmStrInit1Prog cls).drop 3)
          ⟨3, [.i32 (mask &&& 1)], locs0, jh0, ()⟩ := by
      dsimp only [initPvmState, initJvmState, List.foldl, pvmStrInit1Prog]
      rw [pvm_runFast_iload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
      rw [pvm_runFast_iconst hooks, pvm_runFast_iand hooks]; rfl
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun h1 => ?_) (fun h1 => ?_)
    · have hb1 : ((mask &&& 1) != 0) = true := by simp [bne, h1]
      refine ⟨19, setLocal locs0 1 (.str ""), by omega,
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [v', hb1, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [pvmStrInit1Prog, List.drop]
      rw [pvm_runFast_ifeq_fallthrough hooks h1, pvm_runFast_ldcStr hooks, pvm_runFast_astore hooks]
    · have hb1 : ((mask &&& 1) != 0) = false := by simp [bne, h1]
      refine ⟨21, locs0, by omega, by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [v', hb1, locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [pvmStrInit1Prog, List.drop]
      exact pvm_runFast_ifeq_branch hooks h1
  obtain ⟨f1, locs1, hf1, hl10, hl11, hl12, hl13, hRun1⟩ := hBit1
  have hBit2 : ∃ f2 locs2, f2 ≥ 10 ∧ locs2 0 = .heapRef selfAddr ∧ locs2 1 = .str v' ∧
      locs2 2 = .ext (.byteString u') ∧
      runJvmResFast hooks f1 (pvmStrInit1Prog cls) 6 ((pvmStrInit1Prog cls).drop 6) ⟨6, [], locs1, jh0, ()⟩ =
      runJvmResFast hooks f2 (pvmStrInit1Prog cls) 12 ((pvmStrInit1Prog cls).drop 12) ⟨12, [], locs2, jh0, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 10 := ⟨f1 - 10, by omega⟩
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun h2 => ?_) (fun h2 => ?_)
    · have hb2 : ((mask &&& 2) != 0) = true := by simp [bne, h2]
      refine ⟨g + 4, setLocal locs1 2 (.ext (.byteString [])), by omega,
        by simp [setLocal, hl10], by simp [setLocal, hl11], by simp [u', hb2, setLocal], ?_⟩
      dsimp only [pvmStrInit1Prog, List.drop]
      rw [pvm_runFast_iload hooks, hl13, pvm_runFast_iconst hooks, pvm_runFast_iand hooks]
      rw [pvm_runFast_ifeq_fallthrough hooks h2]
      rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hEmpty0 (hResEmpty _))]
      exact pvm_runFast_astore hooks
    · have hb2 : ((mask &&& 2) != 0) = false := by simp [bne, h2]
      refine ⟨g + 6, locs1, by omega, hl10, hl11, by simp [u', hb2, hl12], ?_⟩
      dsimp only [pvmStrInit1Prog, List.drop]
      rw [pvm_runFast_iload hooks, hl13, pvm_runFast_iconst hooks, pvm_runFast_iand hooks]
      exact pvm_runFast_ifeq_branch hooks h2
  obtain ⟨f2, locs2, hf2, hl20, hl21, hl22, hRun2⟩ := hBit2
  obtain ⟨g2, rfl⟩ : ∃ g2, f2 = g2 + 6 := ⟨f2 - 6, by omega⟩
  have hTail : runJvmResFast hooks (g2 + 6) (pvmStrInit1Prog cls) 12 ((pvmStrInit1Prog cls).drop 12)
      ⟨12, [], locs2, jh0, ()⟩ =
      some (.unit, ⟨16, [], locs2,
        jh0.set selfAddr (.instance cls (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) kind)), ()⟩) := by
    dsimp only [pvmStrInit1Prog, List.drop]
    rw [pvm_runFast_aload hooks, hl20, pvm_runFast_aload hooks, hl21, pvm_runFast_aload hooks, hl22]
    rw [pvm_runFast_step hooks (hs := hInit hget0)]
    exact pvm_runFast_vreturn hooks
  jvm_to_fast
  · exact hRun1.trans (hRun2.trans hTail)
  · exact jvmHeap_get?_set_self hget0

private theorem pvm_strProto_init_2_equiv (hooks : JvmHooks PvmExt Unit) (cls : String) (kind : PvmAdapterKind)
    (jh : JvmHeap PvmExt)
    (hsp : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks
        (.invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .i32 3 :: .null :: .null :: .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance cls [])).2, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs,
          ((jh.alloc (.instance cls [])).2).set jh.objects.size
            (.instance cls (pvmMkStrProtoFields (.str "") (.ext (.byteString [])) kind)), ()⟩)) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance cls [])).2
    ∃ endSt,
      runJvmRes hooks 10 (pvmStrInit2Prog cls) (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance cls (pvmMkStrProtoFields (.str "") (.ext (.byteString [])) kind)) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance cls [])).2
  have hget0 : jh0.get? selfAddr = some (.instance cls []) := jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmStrInit2Prog]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_aconstNull hooks, pvm_runFast_aconstNull hooks, pvm_runFast_iconst hooks, pvm_runFast_aconstNull hooks]
    rw [pvm_runFast_step hooks (hs := hsp)]
    exact pvm_runFast_vreturn hooks
  · exact jvmHeap_get?_set_self hget0

private theorem pvm_strProto_getValue__equiv (hooks : JvmHooks PvmExt Unit) (cls : String) (kind : PvmAdapterKind)
    (selfAddr : Nat) (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes hooks 10 (pvmStrGetValueProg cls) (initPvmState [(0, .heapRef selfAddr)] jh) = some (.str v, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, pvmStrGetValueProg]
  rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hget rfl)]
  exact pvm_runFast_areturn hooks

private theorem pvm_strProto_equals_same_ref (hooks : JvmHooks PvmExt Unit) (hir : hooks.ireturnVal = id) (cls : String)
    (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes hooks 10 (pvmStrEqualsProg cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh) = some (.i32 1, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, pvmStrEqualsProg]
  rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_if_acmpne_fallthrough hooks (by simp [JvmVal.refEq?])]
  rw [pvm_runFast_iconst hooks]
  exact pvm_runFast_ireturn hooks hir

private theorem pvm_strProto_equals_null (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks] (hir : hooks.ireturnVal = id) (cls : String)
    (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes hooks 15 (pvmStrEqualsProg cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh) = some (.i32 0, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, pvmStrEqualsProg]
  rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_if_acmpne_branch hooks rfl]
  dsimp only [pvmStrEqualsProg, List.drop]
  rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := pvm_step_instanceof_null hooks)]
  rw [pvm_runFast_ifne_fallthrough hooks rfl, pvm_runFast_iconst hooks]
  exact pvm_runFast_ireturn hooks hir

private theorem pvm_strProto_equals_distinct (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks] (hir : hooks.ireturnVal = id)
    (cls : String) (kind : PvmAdapterKind)
    (hbeq : hooks.beqExt = pvmBeqExt)
    (hUnk : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "unknownFields" "()Lokio/ByteString;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (a1 a2 : Nat) (hne : a1 ≠ a2)
    (v1 v2 : String) (u1 u2 : List UInt8) (h1 h2 : UInt32) (jh : JvmHeap PvmExt)
    (hget1 : jh.get? a1 =
      some (.instance cls
        [("value_", .str v1), ("unknownFields", .ext (.byteString u1)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h1)]))
    (hget2 : jh.get? a2 =
      some (.instance cls
        [("value_", .str v2), ("unknownFields", .ext (.byteString u2)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h2)])) :
    ∃ endSt,
      runJvmRes hooks 40 (pvmStrEqualsProg cls)
        (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh) =
        some (.i32 (if (u1 == u2) && (v1 == v2) then 1 else 0), endSt) := by
  have hneB : (a2 == a1) = false := beq_false_of_ne (Ne.symm hne)
  let locs := (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh).locals
  have hl0 : locs 0 = .heapRef a1 := by simp [locs, initPvmState, initJvmState, setLocal]
  have hl1 : locs 1 = .heapRef a2 := by simp [locs, initPvmState, initJvmState, setLocal]
  have hPre1 : runJvmResFast hooks 40 (pvmStrEqualsProg cls) 0 (pvmStrEqualsProg cls)
      (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh) =
      runJvmResFast hooks 28 (pvmStrEqualsProg cls) 16 ((pvmStrEqualsProg cls).drop 16)
        ⟨16, [.bool (u1 == u2)], locs, jh, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, pvmStrEqualsProg]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_if_acmpne_branch hooks (by simp [JvmVal.refEq?, hneB])]
    dsimp only [pvmStrEqualsProg, List.drop]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_instanceof_inst hooks (b := true) hget2 (by simp))]
    rw [pvm_runFast_ifne_branch hooks rfl]
    dsimp only [pvmStrEqualsProg, List.drop]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hUnk hget1 rfl)]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hget2 (by simp))]
    rw [pvm_runFast_step hooks (hs := hUnk hget2 rfl)]
    rw [pvm_runFast_step hooks (hs := pvm_step_areEqual_bs hooks hbeq)]; rfl
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (u1 == u2))) (fun hu => ?_) (fun hu => ?_)
  · rw [hu]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast; rw [hPre1]; dsimp only [pvmStrEqualsProg, List.drop]
    rw [pvm_runFast_ifne_bool_fallthrough hooks hu, pvm_runFast_iconst hooks]
    exact pvm_runFast_ireturn hooks hir
  · have hPre2 : runJvmResFast hooks 28 (pvmStrEqualsProg cls) 16 ((pvmStrEqualsProg cls).drop 16)
        ⟨16, [.bool (u1 == u2)], locs, jh, ()⟩ =
        runJvmResFast hooks 21 (pvmStrEqualsProg cls) 25 ((pvmStrEqualsProg cls).drop 25)
          ⟨25, [.bool (v1 == v2)], locs, jh, ()⟩ := by
      dsimp only [pvmStrEqualsProg, List.drop]
      rw [pvm_runFast_ifne_bool_branch hooks hu]
      dsimp only [pvmStrEqualsProg, List.drop]
      rw [pvm_runFast_aload hooks, hl0]
      rw [pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hget1 rfl)]
      rw [pvm_runFast_aload hooks, hl1]
      rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hget2 (by simp))]
      rw [pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hget2 rfl)]
      exact pvm_runFast_step hooks (hs := pvm_step_areEqual_str hooks)
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (v1 == v2))) (fun hv => ?_) (fun hv => ?_)
    · rw [hu, hv]; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast; rw [hPre1, hPre2]; dsimp only [pvmStrEqualsProg, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough hooks hv, pvm_runFast_iconst hooks]
      exact pvm_runFast_ireturn hooks hir
    · rw [hu, hv]; simp only [Bool.and_self, ↓reduceIte]
      jvm_to_fast; rw [hPre1, hPre2]; dsimp only [pvmStrEqualsProg, List.drop]
      rw [pvm_runFast_ifne_bool_branch hooks hv]; dsimp only [pvmStrEqualsProg, List.drop]
      rw [pvm_runFast_iconst hooks]; exact pvm_runFast_ireturn hooks hir

private theorem pvm_strProto_hashCode_cached (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks] (hir : hooks.ireturnVal = id)
    (cls : String) (kind : PvmAdapterKind)
    (selfAddr : Nat) (v : String) (u : List UInt8) (cached : UInt32) (hne : cached ≠ 0) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 cached)])) :
    ∃ endSt,
      runJvmRes hooks 15 (pvmStrHashCodeProg cls) (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 cached, endSt) ∧
      endSt.jvmHeap = jh := by
  have hneB : (cached == 0) = false := beq_false_of_ne hne
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmStrHashCodeProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hget rfl)]
    rw [pvm_runFast_istore hooks, pvm_runFast_iload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ifne_branch hooks hneB]; dsimp only [pvmStrHashCodeProg, List.drop]
    rw [pvm_runFast_iload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    exact pvm_runFast_ireturn hooks hir
  · rfl

private theorem pvm_strProto_hashCode_uncached (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks] (hir : hooks.ireturnVal = id)
    (cls : String) (kind : PvmAdapterKind)
    (hUnk : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "unknownFields" "()Lokio/ByteString;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hBsH : ∀ st, hooks.stepInvokeVirtual st "okio/ByteString" "hashCode" "()I" =
      pvmBaseHooks.stepInvokeVirtual st "okio/ByteString" "hashCode" "()I")
    (hStrH : ∀ st, hooks.stepInvokeVirtual st "java/lang/String" "hashCode" "()I" =
      pvmBaseHooks.stepInvokeVirtual st "java/lang/String" "hashCode" "()I")
    (selfAddr : Nat) (v : String) (u : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 0)])) :
    let expected := pvmByteStringHash u * 37 + pvmStringHash v
    ∃ endSt,
      runJvmRes hooks 30 (pvmStrHashCodeProg cls) (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance cls
          [("hashCode", .i32 expected), ("value_", .str v), ("unknownFields", .ext (.byteString u)),
           ("adapter", .ext (.protoAdapter kind))]) := by
  dsimp only
  let expected := pvmByteStringHash u * 37 + pvmStringHash v
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmStrHashCodeProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hget rfl)]
    rw [pvm_runFast_istore hooks, pvm_runFast_iload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ifne_fallthrough hooks rfl, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hUnk hget rfl)]
    rw [pvm_runFast_step hooks (hs := pvm_step_byteString_hashCode hooks hBsH)]
    rw [pvm_runFast_istore hooks, pvm_runFast_iload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_iconst hooks, pvm_runFast_imul hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hget rfl)]
    rw [pvm_runFast_step hooks (hs := pvm_step_string_hashCode hooks hStrH)]
    rw [pvm_runFast_iadd hooks, pvm_runFast_istore hooks, pvm_runFast_aload hooks, pvm_runFast_iload hooks]
    conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := stepInstr_putfield_instance hooks hget (by simp))]
    rw [pvm_runFast_iload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    exact pvm_runFast_ireturn hooks hir
  · simpa [narrowForFieldDesc, expected] using jvmHeap_get?_set_self hget

private theorem pvm_strProto_toString_equiv (hooks : JvmHooks PvmExt Unit)
    (cls preStr : String) (kind : PvmAdapterKind)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    (hcc : hooks.checkCast = defaultCheckCast pvmExtCheckCast)
    (hsub : hooks.isSubtypeOf = pvmIsSubtypeOf)
    (hSan : ∀ st, hooks.stepInvokeStatic st "com/squareup/wire/internal/Internal" "sanitize"
        "(Ljava/lang/String;)Ljava/lang/String;" =
      pvmBaseHooks.stepInvokeStatic st "com/squareup/wire/internal/Internal" "sanitize"
        "(Ljava/lang/String;)Ljava/lang/String;")
    (hJoin : ∀ st, hooks.stepInvokeStatic st "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;" =
      pvmBaseHooks.stepInvokeStatic st "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;")
    (selfAddr : Nat) (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes hooks 35 (pvmStrToStringProg cls preStr)
        (initPvmState [(0, .heapRef selfAddr)] jh) =
        some (.str (preStr ++ "value_=" ++ pvmSanitize v ++ "}"), endSt) := by
  have hltSelf : selfAddr < jh.objects.size := jvmHeap_get?_some_lt hget
  let arrAddr := jh.objects.size
  let jh1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
  let listAddr := jh1.objects.size
  let jh2 := (jh1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])).2
  have hgetArr1 : jh1.get? arrAddr = some (.objArray "java/lang/Object" #[]) := jvmHeap_get?_alloc_self jh _
  have hgetArr2 : jh2.get? arrAddr = some (.objArray "java/lang/Object" #[]) :=
    jvmHeap_get?_alloc_old jh1 _ (by simp [arrAddr, jh1, JvmHeap.alloc]) |>.trans hgetArr1
  have hgetList2 : jh2.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
    jvmHeap_get?_alloc_self jh1 _
  have hgetSelf1 : jh1.get? selfAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]) :=
    (jvmHeap_get?_alloc_old jh _ hltSelf).trans hget
  have hgetSelf2 : jh2.get? selfAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]) :=
    (jvmHeap_get?_alloc_old jh1 _ (by simp [jh1, JvmHeap.alloc]; omega)).trans hgetSelf1
  let item := "value_=" ++ pvmSanitize v
  let jh3 := jh2.set arrAddr (.objArray "java/lang/Object" #[.str item])
  have hneListArr : listAddr ≠ arrAddr := by simp [listAddr, arrAddr, jh1, JvmHeap.alloc]
  have hgetArr3 : jh3.get? arrAddr = some (.objArray "java/lang/Object" #[.str item]) :=
    jvmHeap_get?_set_self hgetArr2
  have hgetList3 : jh3.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
    (jvmHeap_get?_set_ne jh2 _ hneListArr).trans hgetList2
  have hconcat : ∀ {pc : Nat} {locs : Nat → PvmVal}, stepInstr hooks
      (.invokedynamic "makeConcatWithConstants" "value_=\x01" "(Ljava/lang/String;)Ljava/lang/String;")
      ⟨pc, [.str (pvmSanitize v), .heapRef listAddr], locs, jh2, ()⟩ =
      .inl (some ⟨pc + 1, [.str item, .heapRef listAddr], locs, jh2, ()⟩) := by
    intro pc locs
    have hev : evalMakeConcatWithConstants "value_=\x01" "(Ljava/lang/String;)Ljava/lang/String;"
        [.str (pvmSanitize v), .heapRef listAddr] (hooks.formatConcatArgExt jh2 ()) =
        some (item, [.heapRef listAddr]) := by
      have hraw : evalMakeConcatWithConstants "value_=\x01" "(Ljava/lang/String;)Ljava/lang/String;"
          [.str (pvmSanitize v), .heapRef listAddr] (hooks.formatConcatArgExt jh2 ()) =
          some (pvmFoldCharsAppend "value_=".toList (pvmSanitize v ++ ""), [.heapRef listAddr]) := rfl
      rw [hraw, pvmFoldCharsAppend_eq]
      simp only [String.ofList_toList, String.append_empty, item]
    unfold stepInstr; dsimp only; rw [hev]; rfl
  have hjoin : pvmJoinStrings? #[.str item].toList ", " preStr "}" =
      some (preStr ++ "value_=" ++ pvmSanitize v ++ "}") := by
    change some (preStr ++ ("value_=" ++ pvmSanitize v) ++ "}") = _
    rw [← String.append_assoc]
  have hSubList : ("java/util/List" == "java/util/ArrayList" || "java/util/List" == "java/lang/Object" ||
      hooks.isSubtypeOf "java/util/ArrayList" "java/util/List") = true := by rw [hsub]; rfl
  have hSubCol : ("java/util/Collection" == "java/util/ArrayList" || "java/util/Collection" == "java/lang/Object" ||
      hooks.isSubtypeOf "java/util/ArrayList" "java/util/Collection") = true := by rw [hsub]; rfl
  have hSubIter : ("java/lang/Iterable" == "java/util/ArrayList" || "java/lang/Iterable" == "java/lang/Object" ||
      hooks.isSubtypeOf "java/util/ArrayList" "java/lang/Iterable") = true := by rw [hsub]; rfl
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, pvmStrToStringProg]
  rw [pvm_runFast_step hooks (hs := pvm_step_newArrayList hooks hnc)]
  rw [pvm_runFast_dup_allocRef hooks]
  rw [pvm_runFast_step hooks (hs := pvm_step_arrayList_init hooks)]
  rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hgetList2 hSubList)]
  rw [pvm_runFast_astore hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hgetList2 hSubCol)]
  rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hgetSelf2 rfl)]
  rw [pvm_runFast_step hooks (hs := pvm_step_internal_sanitize hooks hSan)]
  rw [pvm_runFast_step hooks (hs := hconcat)]
  rw [pvm_runFast_step hooks (hs := pvm_step_arrayList_add hooks hgetList2 hgetArr2)]
  rw [show (#[] : Array PvmVal).push (.str item) = #[.str item] from rfl]
  rw [pvm_runFast_pop_i32 hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step hooks (hs := pvm_step_checkcast_inst hooks hgetList3 hSubIter)]
  rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkcast_str_val hooks hcc rfl]
  rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkcast_str_val hooks hcc rfl]
  rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkcast_str_val hooks hcc rfl]
  rw [pvm_runFast_iconst hooks, pvm_runFast_aconstNull hooks, pvm_runFast_aconstNull hooks]
  rw [pvm_runFast_iconst hooks, pvm_runFast_aconstNull hooks]
  rw [pvm_runFast_step hooks (hs := pvm_step_joinToString hooks hJoin hgetList3 hgetArr3 hjoin)]
  exact pvm_runFast_areturn hooks

private theorem pvm_strProto_copy_equiv (hooks : JvmHooks PvmExt Unit) (cls : String) (kind : PvmAdapterKind)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    (hNeAL : (cls == "java/util/ArrayList") = false) (hNeSB : (cls == "java/lang/StringBuilder") = false)
    (hInit : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {v0 : String} {u0 : List UInt8}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      stepInstr hooks (.invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
        ⟨pc, .ext (.byteString u0) :: .str v0 :: .heapRef addr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs,
          jh.set addr (.instance cls (pvmMkStrProtoFields (.str v0) (.ext (.byteString u0)) kind)), ()⟩))
    (self : PvmVal) (v : String) (u : List UInt8) (jh : JvmHeap PvmExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes hooks 20 (pvmStrCopyProg cls)
        (initPvmState [(0, self), (1, .str v), (2, .ext (.byteString u))] jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance cls (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) kind)) := by
  dsimp only
  let newAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance cls [])).2
  have hget0 : jh0.get? newAddr = some (.instance cls []) := jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmStrCopyProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_newClass_inst hooks hnc hNeAL hNeSB, pvm_runFast_dup_ref hooks]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hInit hget0)]
    exact pvm_runFast_areturn hooks
  · exact jvmHeap_get?_set_self hget0

private theorem pvm_strProto_copy_default_equiv (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    (cls : String) (kind : PvmAdapterKind)
    (hUnk : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "unknownFields" "()Lokio/ByteString;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hCopy : ∀ {pc addr : Nat} {v0 : String} {u0 : List UInt8}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      stepInstr hooks (.invokevirtual cls "copy" ("(Ljava/lang/String;Lokio/ByteString;)L" ++ cls ++ ";"))
        ⟨pc, .ext (.byteString u0) :: .str v0 :: .heapRef addr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .heapRef jh.objects.size :: rest, locs,
          (jh.alloc (.instance cls (pvmMkStrProtoFields (.str v0) (.ext (.byteString u0)) kind))).2, ()⟩))
    (selfAddr : Nat) (origV argV : String) (origU argU : List UInt8) (h mask : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance cls
        [("value_", .str origV), ("unknownFields", .ext (.byteString origU)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)])) :
    let newAddr := jh.objects.size
    let v' := if (mask &&& 1) != 0 then origV else argV
    let u' := if (mask &&& 2) != 0 then origU else argU
    ∃ endSt,
      runJvmRes hooks 25 (pvmStrCopyDefaultProg cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .str argV), (2, .ext (.byteString argU)),
          (3, .i32 mask), (4, .null)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance cls (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) kind)) := by
  dsimp only
  let v' := if (mask &&& 1) != 0 then origV else argV
  let u' := if (mask &&& 2) != 0 then origU else argU
  let locs0 := (initPvmState [(0, .heapRef selfAddr), (1, .str argV), (2, .ext (.byteString argU)),
    (3, .i32 mask), (4, .null)] jh).locals
  have hBit1 : ∃ f1 locs1, f1 ≥ 18 ∧ locs1 0 = .heapRef selfAddr ∧ locs1 1 = .str v' ∧
      locs1 2 = .ext (.byteString argU) ∧ locs1 3 = .i32 mask ∧
      runJvmResFast hooks 25 (pvmStrCopyDefaultProg cls) 0 (pvmStrCopyDefaultProg cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .str argV), (2, .ext (.byteString argU)),
          (3, .i32 mask), (4, .null)] jh) =
      runJvmResFast hooks f1 (pvmStrCopyDefaultProg cls) 7 ((pvmStrCopyDefaultProg cls).drop 7)
        ⟨7, [], locs1, jh, ()⟩ := by
    have hPre0 : runJvmResFast hooks 25 (pvmStrCopyDefaultProg cls) 0 (pvmStrCopyDefaultProg cls)
        (initPvmState [(0, .heapRef selfAddr), (1, .str argV), (2, .ext (.byteString argU)),
          (3, .i32 mask), (4, .null)] jh) =
        runJvmResFast hooks 22 (pvmStrCopyDefaultProg cls) 3 ((pvmStrCopyDefaultProg cls).drop 3)
          ⟨3, [.i32 (mask &&& 1)], locs0, jh, ()⟩ := by
      dsimp only [initPvmState, initJvmState, List.foldl, pvmStrCopyDefaultProg]
      rw [pvm_runFast_iload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
      rw [pvm_runFast_iconst hooks, pvm_runFast_iand hooks]; rfl
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun h1 => ?_) (fun h1 => ?_)
    · have hb1 : ((mask &&& 1) != 0) = true := by simp [bne, h1]
      refine ⟨18, setLocal locs0 1 (.str origV), by omega,
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [v', hb1, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [pvmStrCopyDefaultProg, List.drop]
      rw [pvm_runFast_ifeq_fallthrough hooks h1, pvm_runFast_aload hooks]
      have hl0 : locs0 0 = .heapRef selfAddr := by simp [locs0, initPvmState, initJvmState, setLocal]
      rw [hl0, pvm_runFast_step hooks (hs := pvm_step_getfield_exact hooks hget rfl), pvm_runFast_astore hooks]
    · have hb1 : ((mask &&& 1) != 0) = false := by simp [bne, h1]
      refine ⟨21, locs0, by omega, by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [v', hb1, locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [pvmStrCopyDefaultProg, List.drop]
      exact pvm_runFast_ifeq_branch hooks h1
  obtain ⟨f1, locs1, hf1, hl10, hl11, hl12, hl13, hRun1⟩ := hBit1
  have hBit2 : ∃ f2 locs2, f2 ≥ 10 ∧ locs2 0 = .heapRef selfAddr ∧ locs2 1 = .str v' ∧
      locs2 2 = .ext (.byteString u') ∧
      runJvmResFast hooks f1 (pvmStrCopyDefaultProg cls) 7 ((pvmStrCopyDefaultProg cls).drop 7) ⟨7, [], locs1, jh, ()⟩ =
      runJvmResFast hooks f2 (pvmStrCopyDefaultProg cls) 14 ((pvmStrCopyDefaultProg cls).drop 14) ⟨14, [], locs2, jh, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 10 := ⟨f1 - 10, by omega⟩
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun h2 => ?_) (fun h2 => ?_)
    · have hb2 : ((mask &&& 2) != 0) = true := by simp [bne, h2]
      refine ⟨g + 3, setLocal locs1 2 (.ext (.byteString origU)), by omega,
        by simp [setLocal, hl10], by simp [setLocal, hl11], by simp [u', hb2, setLocal], ?_⟩
      dsimp only [pvmStrCopyDefaultProg, List.drop]
      rw [pvm_runFast_iload hooks, hl13, pvm_runFast_iconst hooks, pvm_runFast_iand hooks]
      rw [pvm_runFast_ifeq_fallthrough hooks h2, pvm_runFast_aload hooks, hl10]
      rw [pvm_runFast_step hooks (hs := hUnk hget rfl)]
      exact pvm_runFast_astore hooks
    · have hb2 : ((mask &&& 2) != 0) = false := by simp [bne, h2]
      refine ⟨g + 6, locs1, by omega, hl10, hl11, by simp [u', hb2, hl12], ?_⟩
      dsimp only [pvmStrCopyDefaultProg, List.drop]
      rw [pvm_runFast_iload hooks, hl13, pvm_runFast_iconst hooks, pvm_runFast_iand hooks]
      exact pvm_runFast_ifeq_branch hooks h2
  obtain ⟨f2, locs2, hf2, hl20, hl21, hl22, hRun2⟩ := hBit2
  obtain ⟨g2, rfl⟩ : ∃ g2, f2 = g2 + 6 := ⟨f2 - 6, by omega⟩
  have hTail : runJvmResFast hooks (g2 + 6) (pvmStrCopyDefaultProg cls) 14 ((pvmStrCopyDefaultProg cls).drop 14)
      ⟨14, [], locs2, jh, ()⟩ =
      some (.heapRef jh.objects.size, ⟨18, [.heapRef jh.objects.size], locs2,
        (jh.alloc (.instance cls (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) kind))).2, ()⟩) := by
    dsimp only [pvmStrCopyDefaultProg, List.drop]
    rw [pvm_runFast_aload hooks, hl20, pvm_runFast_aload hooks, hl21, pvm_runFast_aload hooks, hl22]
    rw [pvm_runFast_step hooks (hs := hCopy)]
    exact pvm_runFast_areturn hooks
  jvm_to_fast
  · exact hRun1.trans (hRun2.trans hTail)
  · exact jvmHeap_get?_alloc_self jh _

private theorem pvm_strProto_adapter_encodedSize_equiv (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks] (hir : hooks.ireturnVal = id)
    (cls : String) (kind : PvmAdapterKind)
    (hResStr : ∀ st, hooks.resolveStatic st pvmClsProtoAdapter "STRING" "Lcom/squareup/wire/ProtoAdapter;" =
      some (.ext (.protoAdapter .string)))
    (hUnk : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "unknownFields" "()Lokio/ByteString;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hVal : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "value_")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "getValue_" "()Ljava/lang/String;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hSize : ∀ st, hooks.stepInvokeVirtual st "okio/ByteString" "size" "()I" =
      pvmBaseHooks.stepInvokeVirtual st "okio/ByteString" "size" "()I")
    (hEncSz : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodedSizeWithTag" "(ILjava/lang/Object;)I")
    (self : PvmVal) (msgAddr : Nat) (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expected := UInt32.ofNat u.length + (if v == "" then 0 else pvmStringSizeWithTag 1 v)
    ∃ endSt,
      runJvmRes hooks 30 (pvmStrEncodedSizeProg cls)
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  let locs1 := setLocal (initPvmState [(0, self), (1, .heapRef msgAddr)] jh).locals 2 (.i32 (UInt32.ofNat u.length))
  have hl1 : locs1 1 = .heapRef msgAddr := by simp [locs1, initPvmState, initJvmState, setLocal]
  have hl2 : locs1 2 = .i32 (UInt32.ofNat u.length) := by simp [locs1, setLocal]
  have hPre : runJvmResFast hooks 30 (pvmStrEncodedSizeProg cls) 0 (pvmStrEncodedSizeProg cls)
      (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) =
      runJvmResFast hooks 19 (pvmStrEncodedSizeProg cls) 11 ((pvmStrEncodedSizeProg cls).drop 11)
        ⟨11, [.bool (v == "")], locs1, jh, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, pvmStrEncodedSizeProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hUnk hget rfl)]
    rw [pvm_runFast_step hooks (hs := pvm_step_byteString_size hooks hSize)]
    rw [pvm_runFast_istore hooks, pvm_runFast_aload hooks]
    rw [show setLocal (setLocal (setLocal (fun _ => .i32 0) 0 self) 1 (.heapRef msgAddr)) 2
      (.i32 (UInt32.ofNat u.length)) = locs1 from rfl, hl1]
    rw [pvm_runFast_step hooks (hs := hVal hget rfl), pvm_runFast_ldcStr hooks]
    exact pvm_runFast_step hooks (hs := pvm_step_areEqual_str hooks)
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (v == ""))) (fun hv => ?_) (fun hv => ?_)
  · rw [hv]; simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · rw [hPre]; dsimp only [pvmStrEncodedSizeProg, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough hooks hv, pvm_runFast_iload hooks, hl2]
      rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hStr (hResStr _))]
      rw [pvm_runFast_iconst hooks, pvm_runFast_aload hooks, hl1]
      rw [pvm_runFast_step hooks (hs := hVal hget rfl)]
      rw [pvm_runFast_step hooks (hs := pvm_step_adapter_encodedSizeStr hooks hEncSz)]
      rw [pvm_runFast_iadd hooks, pvm_runFast_istore hooks, pvm_runFast_iload hooks]
      conv => lhs; arg 6; arg 2; simp [setLocal]
      exact pvm_runFast_ireturn hooks hir
    · rfl
  · rw [hv]; simp only [↓reduceIte, UInt32.add_zero]
    jvm_to_fast
    · rw [hPre]; dsimp only [pvmStrEncodedSizeProg, List.drop]
      rw [pvm_runFast_ifne_bool_branch hooks hv]; dsimp only [pvmStrEncodedSizeProg, List.drop]
      rw [pvm_runFast_iload hooks, hl2]; exact pvm_runFast_ireturn hooks hir
    · rfl

private theorem pvm_strProto_adapter_encode_equiv (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    (cls : String) (kind : PvmAdapterKind)
    (hResStr : ∀ st, hooks.resolveStatic st pvmClsProtoAdapter "STRING" "Lcom/squareup/wire/ProtoAdapter;" =
      some (.ext (.protoAdapter .string)))
    (hUnk : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "unknownFields" "()Lokio/ByteString;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hVal : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "value_")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "getValue_" "()Ljava/lang/String;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hEncW : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag"
        "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag"
        "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
    (hWb : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoWriter "writeBytes" "(Lokio/ByteString;)V")
    (self : PvmVal) (wAddr msgAddr : Nat) (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ (if v == "" then [] else [.strTag 1 v]) ++ [.rawBytes u]
    ∃ endSt,
      runJvmRes hooks 30 (pvmStrEncodeProg cls)
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  dsimp only
  let locs := (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh).locals
  have hl1 : locs 1 = .heapRef wAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hl2 : locs 2 = .heapRef msgAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hPre : runJvmResFast hooks 30 (pvmStrEncodeProg cls) 0 (pvmStrEncodeProg cls)
      (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) =
      runJvmResFast hooks 20 (pvmStrEncodeProg cls) 10 ((pvmStrEncodeProg cls).drop 10)
        ⟨10, [.bool (v == "")], locs, jh, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, pvmStrEncodeProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hVal hmsg rfl), pvm_runFast_ldcStr hooks]
    exact pvm_runFast_step hooks (hs := pvm_step_areEqual_str hooks)
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (v == ""))) (fun hv => ?_) (fun hv => ?_)
  · rw [hv]; simp only [Bool.false_eq_true, ↓reduceIte]
    let jh1 := jh.set wAddr (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs ++ [.strTag 1 v])))])
    have hw1 : jh1.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs ++ [.strTag 1 v])))]) :=
      jvmHeap_get?_set_self hw
    have hmsg1 : jh1.get? msgAddr =
        some (.instance cls
          [("value_", .str v), ("unknownFields", .ext (.byteString u)),
           ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]) :=
      (jvmHeap_get?_set_ne jh _ (Ne.symm hne)).trans hmsg
    jvm_to_fast
    · rw [hPre]; dsimp only [pvmStrEncodeProg, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough hooks hv]
      rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hStr (hResStr _))]
      rw [pvm_runFast_aload hooks, hl1, pvm_runFast_iconst hooks, pvm_runFast_aload hooks, hl2]
      rw [pvm_runFast_step hooks (hs := hVal hmsg rfl)]
      rw [pvm_runFast_step hooks (hs := pvm_step_adapter_encodeStr hooks hEncW hw)]
      rw [pvm_runFast_aload hooks, hl1, pvm_runFast_aload hooks, hl2]
      rw [pvm_runFast_step hooks (hs := hUnk hmsg1 rfl)]
      rw [pvm_runFast_step hooks (hs := pvm_step_writer_writeBytes hooks hWb hw1)]
      exact pvm_runFast_vreturn hooks
    · exact jvmHeap_get?_set_self hw1
  · rw [hv]; simp only [↓reduceIte, List.append_nil]
    jvm_to_fast
    · rw [hPre]; dsimp only [pvmStrEncodeProg, List.drop]
      rw [pvm_runFast_ifne_bool_branch hooks hv]; dsimp only [pvmStrEncodeProg, List.drop]
      rw [pvm_runFast_aload hooks, hl1, pvm_runFast_aload hooks, hl2]
      rw [pvm_runFast_step hooks (hs := hUnk hmsg rfl)]
      rw [pvm_runFast_step hooks (hs := pvm_step_writer_writeBytes hooks hWb hw)]
      exact pvm_runFast_vreturn hooks
    · exact jvmHeap_get?_set_self hw

private theorem pvm_strProto_adapter_encode_1_equiv (hooks : JvmHooks PvmExt Unit) [HasDefaultIsZero hooks]
    (cls : String) (kind : PvmAdapterKind)
    (hResStr : ∀ st, hooks.resolveStatic st pvmClsProtoAdapter "STRING" "Lcom/squareup/wire/ProtoAdapter;" =
      some (.ext (.protoAdapter .string)))
    (hUnk : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "unknownFields" "()Lokio/ByteString;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hVal : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {val : PvmVal}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      (fields.find? (fun (f, _) => f == "value_")).map Prod.snd = some val →
      stepInstr hooks (.invokevirtual cls "getValue_" "()Ljava/lang/String;")
        ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ = .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩))
    (hEncW : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag"
        "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "encodeWithTag"
        "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
    (hWb : ∀ st, hooks.stepInvokeVirtual st pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsRevProtoWriter "writeBytes" "(Lokio/ByteString;)V")
    (self : PvmVal) (wAddr msgAddr : Nat) (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ [.rawBytes u] ++ (if v == "" then [] else [.strTag 1 v])
    ∃ endSt,
      runJvmRes hooks 30 (pvmStrEncode1Prog cls)
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  dsimp only
  let jh1 := jh.set wAddr (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog (evs ++ [.rawBytes u])))])
  have hw1 : jh1.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog (evs ++ [.rawBytes u])))]) :=
    jvmHeap_get?_set_self hw
  have hmsg1 : jh1.get? msgAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]) :=
    (jvmHeap_get?_set_ne jh _ (Ne.symm hne)).trans hmsg
  have hStr1 : jh1.getStatic? pvmClsProtoAdapter "STRING" = none := by rw [pvm_getStatic_set]; exact hStr
  let locs := (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh).locals
  have hl1 : locs 1 = .heapRef wAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hl2 : locs 2 = .heapRef msgAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hPre : runJvmResFast hooks 30 (pvmStrEncode1Prog cls) 0 (pvmStrEncode1Prog cls)
      (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) =
      runJvmResFast hooks 16 (pvmStrEncode1Prog cls) 14 ((pvmStrEncode1Prog cls).drop 14)
        ⟨14, [.bool (v == "")], locs, jh1, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, pvmStrEncode1Prog]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks, pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hUnk hmsg rfl)]
    rw [pvm_runFast_step hooks (hs := pvm_step_revWriter_writeBytes hooks hWb hw)]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := hVal hmsg1 rfl), pvm_runFast_ldcStr hooks]
    exact pvm_runFast_step hooks (hs := pvm_step_areEqual_str hooks)
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (v == ""))) (fun hv => ?_) (fun hv => ?_)
  · rw [hv]; simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · rw [hPre]; dsimp only [pvmStrEncode1Prog, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough hooks hv]
      rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hStr1 (hResStr _))]
      rw [pvm_runFast_aload hooks, hl1, pvm_runFast_iconst hooks, pvm_runFast_aload hooks, hl2]
      rw [pvm_runFast_step hooks (hs := hVal hmsg1 rfl)]
      rw [pvm_runFast_step hooks (hs := pvm_step_adapter_revEncodeStr hooks hEncW hw1)]
      exact pvm_runFast_vreturn hooks
    · exact jvmHeap_get?_set_self hw1
  · rw [hv]; simp only [↓reduceIte, List.append_nil]
    jvm_to_fast
    · rw [hPre]; dsimp only [pvmStrEncode1Prog, List.drop]
      rw [pvm_runFast_ifne_bool_branch hooks hv]; dsimp only [pvmStrEncode1Prog, List.drop]
      exact pvm_runFast_vreturn hooks
    · exact hw1

private theorem pvm_strProto_decode_loop (hooks : JvmHooks PvmExt Unit)
    (cls : String) (kind : PvmAdapterKind)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    (hNeAL : (cls == "java/util/ArrayList") = false) (hNeSB : (cls == "java/lang/StringBuilder") = false)
    (hccStr : ∀ s, hooks.checkCast "java/lang/String" (.str s) = some (.str s))
    (hResStr : ∀ st, hooks.resolveStatic st pvmClsProtoAdapter "STRING" "Lcom/squareup/wire/ProtoAdapter;" =
      some (.ext (.protoAdapter .string)))
    (hNext : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I")
    (hDecStr : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
    (hUnkR : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "readUnknownField" "(I)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "readUnknownField" "(I)V")
    (hEnd : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;")
    (hInit : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {v0 : String} {u0 : List UInt8}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      stepInstr hooks (.invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
        ⟨pc, .ext (.byteString u0) :: .str v0 :: .heapRef addr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs,
          jh.set addr (.instance cls (pvmMkStrProtoFields (.str v0) (.ext (.byteString u0)) kind)), ()⟩))
    (rAddr : Nat) (tok : UInt64) (unkBytes : List UInt8)
    (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmStrEntryValid e)
    (valAcc : String) (cur : Option PvmReadEntry) (unkAcc : List UInt32)
    (locs : Nat → PvmVal) (jh : JvmHeap PvmExt)
    (hloc1 : locs 1 = .heapRef rAddr) (hloc2 : locs 2 = .str valAcc)
    (hloc4 : locs 4 = .heapRef rAddr) (hloc6 : locs 6 = .i64 tok)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, cur, unkAcc, unkBytes⟩))]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none)
    (fuel : Nat) (hfuel : fuel ≥ entries.length * 24 + 24) :
    let finalRes := pvmFoldStrEntries valAcc unkAcc entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmResFast hooks fuel (pvmStrDecodeProg cls) 14 ((pvmStrDecodeProg cls).drop 14)
        ⟨14, [], locs, jh, ()⟩ = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance cls (pvmMkStrProtoFields (.str finalRes.1) (.ext (.byteString unkBytes)) kind)) ∧
      endSt.jvmHeap.get? rAddr =
        some (.instance pvmClsProtoReader
          [("state", .ext (.readerState ⟨tok, [], none, finalRes.2, unkBytes⟩))]) := by
  induction entries generalizing valAcc cur unkAcc locs jh fuel with
  | nil =>
    dsimp only [pvmFoldStrEntries, List.length] at hfuel ⊢
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 24 := ⟨fuel - 24, by omega⟩
    let jh1 := pvmSetReaderState jh rAddr ⟨tok, [], none, unkAcc, unkBytes⟩
    have hget1 : jh1.get? rAddr =
        some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, [], none, unkAcc, unkBytes⟩))]) :=
      jvmHeap_get?_set_self hget
    let newAddr := jh1.objects.size
    have hsz : newAddr = jh.objects.size := by simp [newAddr, jh1, pvmSetReaderState, JvmHeap.set]; split <;> simp
    let jh2 := (jh1.alloc (.instance cls [])).2
    have hgetNew2 : jh2.get? newAddr = some (.instance cls []) := jvmHeap_get?_alloc_self jh1 _
    have hltR : rAddr < jh1.objects.size := jvmHeap_get?_some_lt hget1
    have hgetR2 : jh2.get? rAddr =
        some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, [], none, unkAcc, unkBytes⟩))]) :=
      (jvmHeap_get?_alloc_old jh1 _ hltR).trans hget1
    have hneRN : rAddr ≠ newAddr := Nat.ne_of_lt hltR
    let locs1 := setLocal locs 8 (.i32 4294967295)
    let locs2 := setLocal locs1 3 (.ext (.byteString unkBytes))
    have hstep1 : runJvmResFast hooks (f' + 24) (pvmStrDecodeProg cls) 14 ((pvmStrDecodeProg cls).drop 14)
        ⟨14, [], locs, jh, ()⟩ =
        runJvmResFast hooks (f' + 17) (pvmStrDecodeProg cls) 39 ((pvmStrDecodeProg cls).drop 39)
          ⟨39, [], locs1, jh1, ()⟩ := by
      dsimp only [pvmStrDecodeProg, List.drop]
      rw [pvm_runFast_nop hooks, pvm_runFast_aload hooks, hloc4]
      rw [pvm_runFast_step hooks (hs := pvm_step_reader_nextTag_nil hooks hNext hget rfl)]
      rw [pvm_runFast_istore hooks, pvm_runFast_iload hooks]
      have hl8 : locs1 8 = .i32 4294967295 := by simp [locs1, setLocal]
      rw [show setLocal locs 8 (.i32 4294967295) = locs1 from rfl, hl8, pvm_runFast_iconst hooks]
      exact pvm_runFast_if_icmpeq_branch hooks rfl
    have hstep2 : runJvmResFast hooks (f' + 17) (pvmStrDecodeProg cls) 39 ((pvmStrDecodeProg cls).drop 39)
        ⟨39, [], locs1, jh1, ()⟩ =
        some (.heapRef newAddr,
          ⟨49, [.heapRef newAddr], locs2,
            jh2.set newAddr (.instance cls (pvmMkStrProtoFields (.str valAcc) (.ext (.byteString unkBytes)) kind)), ()⟩) := by
      dsimp only [pvmStrDecodeProg, List.drop]
      have hl4 : locs1 4 = .heapRef rAddr := by simp [locs1, setLocal, hloc4]
      have hl6 : locs1 6 = .i64 tok := by simp [locs1, setLocal, hloc6]
      have hl2 : locs2 2 = .str valAcc := by simp [locs2, locs1, setLocal, hloc2]
      have hl3 : locs2 3 = .ext (.byteString unkBytes) := by simp [locs2, setLocal]
      rw [pvm_runFast_aload hooks, hl4, pvm_runFast_lload hooks, hl6]
      rw [pvm_runFast_step hooks (hs := pvm_step_reader_endMessage hooks hEnd hget1)]
      rw [pvm_runFast_astore hooks, show setLocal locs1 3 (.ext (.byteString unkBytes)) = locs2 from rfl]
      rw [pvm_runFast_newClass_inst hooks hnc hNeAL hNeSB, pvm_runFast_dup_ref hooks, pvm_runFast_aload hooks, hl2]
      rw [pvm_runFast_checkcast_str hooks (hccStr valAcc), pvm_runFast_aload hooks, hl3]
      rw [pvm_runFast_step hooks (hs := hInit hgetNew2)]
      exact pvm_runFast_areturn hooks
    refine ⟨⟨49, [.heapRef newAddr], locs2,
        jh2.set newAddr (.instance cls (pvmMkStrProtoFields (.str valAcc) (.ext (.byteString unkBytes)) kind)), ()⟩,
      ?_, ?_, ?_⟩
    · rw [hstep1, hstep2, hsz]
    · rw [← hsz]; exact jvmHeap_get?_set_self hgetNew2
    · exact (jvmHeap_get?_set_ne jh2 _ hneRN).trans hgetR2
  | cons e rest ih =>
    have hVe : pvmStrEntryValid e := hValid e List.mem_cons_self
    have hVrest : ∀ e' ∈ rest, pvmStrEntryValid e' := fun e' hm => hValid e' (List.mem_cons_of_mem e hm)
    have hneEnd : (e.tag == 4294967295) = false := beq_false_of_ne hVe.1
    dsimp only [List.length] at hfuel
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 24 := ⟨fuel - 24, by omega⟩
    let jh1 := pvmSetReaderState jh rAddr ⟨tok, rest, some e, unkAcc, unkBytes⟩
    have hget1 : jh1.get? rAddr =
        some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, rest, some e, unkAcc, unkBytes⟩))]) :=
      jvmHeap_get?_set_self hget
    have hsz1 : jh1.objects.size = jh.objects.size := by simp [jh1, pvmSetReaderState, JvmHeap.set]; split <;> simp
    have hStr1 : jh1.getStatic? pvmClsProtoAdapter "STRING" = none := by
      dsimp only [jh1, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hStr
    let locs0 := setLocal locs 8 (.i32 e.tag)
    let locs1 := setLocal (setLocal locs0 9 (.i32 e.tag)) 10 (.i32 0)
    have hPre : runJvmResFast hooks (f' + 24) (pvmStrDecodeProg cls) 14 ((pvmStrDecodeProg cls).drop 14)
        ⟨14, [], locs, jh, ()⟩ =
        runJvmResFast hooks (f' + 11) (pvmStrDecodeProg cls) 27 ((pvmStrDecodeProg cls).drop 27)
          ⟨27, [.i32 1, .i32 e.tag], locs1, jh1, ()⟩ := by
      dsimp only [pvmStrDecodeProg, List.drop]
      have hl8 : locs0 8 = .i32 e.tag := by simp [locs0, setLocal]
      have hl9 : locs1 9 = .i32 e.tag := by simp [locs1, setLocal]
      rw [pvm_runFast_nop hooks, pvm_runFast_aload hooks, hloc4]
      rw [pvm_runFast_step hooks (hs := pvm_step_reader_nextTag_cons hooks hNext hget rfl)]
      rw [pvm_runFast_istore hooks, show setLocal locs 8 (.i32 e.tag) = locs0 from rfl]
      rw [pvm_runFast_iload hooks, hl8, pvm_runFast_iconst hooks]
      rw [pvm_runFast_if_icmpeq_fallthrough hooks hneEnd]
      rw [pvm_runFast_iload hooks, hl8, pvm_runFast_istore hooks]
      rw [pvm_runFast_iconst hooks, pvm_runFast_istore hooks]
      rw [show setLocal (setLocal locs0 9 (.i32 e.tag)) 10 (.i32 0) = locs1 from rfl]
      rw [pvm_runFast_iload hooks, hl9, pvm_runFast_iconst hooks]
    by_cases htag : e.tag = 1
    · have htagB : (e.tag == 1) = true := by simp [htag]
      obtain ⟨s, hpay⟩ := hVe.2 htag
      have heEq : e = ⟨e.tag, e.encoding, .str s⟩ := by cases e; simp_all
      let locs2 := setLocal locs1 2 (.str s)
      have hMid : runJvmResFast hooks (f' + 11) (pvmStrDecodeProg cls) 27 ((pvmStrDecodeProg cls).drop 27)
          ⟨27, [.i32 1, .i32 e.tag], locs1, jh1, ()⟩ =
          runJvmResFast hooks (f' + 2) (pvmStrDecodeProg cls) 14 ((pvmStrDecodeProg cls).drop 14)
            ⟨14, [], locs2, jh1, ()⟩ := by
        dsimp only [pvmStrDecodeProg, List.drop]
        have hl1 : locs1 1 = .heapRef rAddr := by simp [locs1, locs0, setLocal, hloc1]
        rw [pvm_runFast_if_icmpne_fallthrough hooks htagB]
        rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hStr1 (hResStr _))]
        rw [pvm_runFast_aload hooks, hl1]
        rw [pvm_runFast_step hooks (hs := pvm_step_reader_decodeStr hooks hDecStr hget1 (by rw [heEq]))]
        rw [pvm_runFast_astore hooks, show setLocal locs1 2 (.str s) = locs2 from rfl]
        rw [pvm_runFast_goto hooks]; dsimp only [pvmStrDecodeProg, List.drop]
        rw [pvm_runFast_nop hooks, pvm_runFast_nop hooks]
        exact pvm_runFast_goto hooks
      obtain ⟨endSt, hRun, hNew, hR⟩ := ih hVrest s (some e) unkAcc locs2 jh1
        (by simp [locs2, locs1, locs0, setLocal, hloc1]) (by simp [locs2, setLocal])
        (by simp [locs2, locs1, locs0, setLocal, hloc4]) (by simp [locs2, locs1, locs0, setLocal, hloc6])
        hget1 hStr1 (f' + 2) (by omega)
      refine ⟨endSt, ?_, ?_, ?_⟩
      · rw [hPre, hMid, hRun, hsz1]
      · simpa [pvmFoldStrEntries, htagB, hpay, hsz1] using hNew
      · simpa [pvmFoldStrEntries, htagB, hpay] using hR
    · have htagB : (e.tag == 1) = false := beq_false_of_ne htag
      let jh2 := pvmSetReaderState jh1 rAddr ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩
      have hget2 : jh2.get? rAddr =
          some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩))]) :=
        jvmHeap_get?_set_self hget1
      have hsz2 : jh2.objects.size = jh.objects.size := by
        rw [← hsz1]; simp [jh2, pvmSetReaderState, JvmHeap.set]; split <;> simp
      have hStr2 : jh2.getStatic? pvmClsProtoAdapter "STRING" = none := by
        dsimp only [jh2, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hStr1
      have hMid : runJvmResFast hooks (f' + 11) (pvmStrDecodeProg cls) 27 ((pvmStrDecodeProg cls).drop 27)
          ⟨27, [.i32 1, .i32 e.tag], locs1, jh1, ()⟩ =
          runJvmResFast hooks (f' + 4) (pvmStrDecodeProg cls) 14 ((pvmStrDecodeProg cls).drop 14)
            ⟨14, [], locs1, jh2, ()⟩ := by
        dsimp only [pvmStrDecodeProg, List.drop]
        have hl1 : locs1 1 = .heapRef rAddr := by simp [locs1, locs0, setLocal, hloc1]
        have hl9 : locs1 9 = .i32 e.tag := by simp [locs1, setLocal]
        rw [pvm_runFast_if_icmpne_branch hooks htagB]; dsimp only [pvmStrDecodeProg, List.drop]
        rw [pvm_runFast_aload hooks, hl1, pvm_runFast_iload hooks, hl9]
        rw [pvm_runFast_step hooks (hs := pvm_step_reader_readUnknownField hooks hUnkR hget1)]
        rw [pvm_runFast_nop hooks, pvm_runFast_nop hooks]
        exact pvm_runFast_goto hooks
      obtain ⟨endSt, hRun, hNew, hR⟩ := ih hVrest valAcc (some e) (unkAcc ++ [e.tag]) locs1 jh2
        (by simp [locs1, locs0, setLocal, hloc1]) (by simp [locs1, locs0, setLocal, hloc2])
        (by simp [locs1, locs0, setLocal, hloc4]) (by simp [locs1, locs0, setLocal, hloc6])
        hget2 hStr2 (f' + 4) (by omega)
      refine ⟨endSt, ?_, ?_, ?_⟩
      · rw [hPre, hMid, hRun, hsz2]
      · simpa [pvmFoldStrEntries, htagB, hsz2] using hNew
      · simpa [pvmFoldStrEntries, htagB] using hR

private theorem pvm_strProto_adapter_decode_equiv (hooks : JvmHooks PvmExt Unit)
    (cls : String) (kind : PvmAdapterKind)
    (hnc : hooks.stepNewClass = pvmBaseHooks.stepNewClass)
    (hNeAL : (cls == "java/util/ArrayList") = false) (hNeSB : (cls == "java/lang/StringBuilder") = false)
    (hccStr : ∀ s, hooks.checkCast "java/lang/String" (.str s) = some (.str s))
    (hResStr : ∀ st, hooks.resolveStatic st pvmClsProtoAdapter "STRING" "Lcom/squareup/wire/ProtoAdapter;" =
      some (.ext (.protoAdapter .string)))
    (hBeg : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "beginMessage" "()J" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "beginMessage" "()J")
    (hNext : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "nextTag" "()I")
    (hDecStr : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
    (hUnkR : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "readUnknownField" "(I)V" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "readUnknownField" "(I)V")
    (hEnd : ∀ st, hooks.stepInvokeVirtual st pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;" =
      pvmBaseHooks.stepInvokeVirtual st pvmClsProtoReader "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;")
    (hInit : ∀ {pc addr : Nat} {fields : List (String × PvmVal)} {v0 : String} {u0 : List UInt8}
        {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt},
      jh.get? addr = some (.instance cls fields) →
      stepInstr hooks (.invokespecial cls "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
        ⟨pc, .ext (.byteString u0) :: .str v0 :: .heapRef addr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs,
          jh.set addr (.instance cls (pvmMkStrProtoFields (.str v0) (.ext (.byteString u0)) kind)), ()⟩))
    (self : PvmVal) (rAddr : Nat) (tok : UInt64)
    (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmStrEntryValid e)
    (unkBytes : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, none, [], unkBytes⟩))]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let finalRes := pvmFoldStrEntries "" [] entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes hooks (entries.length * 24 + 40) (pvmStrDecodeProg cls)
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance cls (pvmMkStrProtoFields (.str finalRes.1) (.ext (.byteString unkBytes)) kind)) ∧
      endSt.jvmHeap.get? rAddr =
        some (.instance pvmClsProtoReader
          [("state", .ext (.readerState ⟨tok, [], none, finalRes.2, unkBytes⟩))]) := by
  dsimp only
  let locs0 := (initPvmState [(0, self), (1, .heapRef rAddr)] jh).locals
  let locs1 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs0 2 .null) 2 (.str ""))
    4 (.heapRef rAddr)) 5 (.i32 0)) 6 (.i64 tok))
  let locsInit := setLocal (setLocal (setLocal (setLocal (setLocal locs0 2 .null) 2 (.str ""))
    4 (.heapRef rAddr)) 5 (.i32 0)) 6 (.i64 tok)
  have _ := locs1
  obtain ⟨endSt, hLoop, hNew, hR⟩ := pvm_strProto_decode_loop hooks cls kind hnc hNeAL hNeSB hccStr
    hResStr hNext hDecStr hUnkR hEnd hInit
    rAddr tok unkBytes entries hValid "" none [] locsInit jh
    (by simp [locsInit, locs0, initPvmState, initJvmState, setLocal])
    (by simp [locsInit, setLocal])
    (by simp [locsInit, setLocal])
    (by simp [locsInit, setLocal])
    hget hStr (entries.length * 24 + 26) (by omega)
  refine ⟨endSt, ?_, hNew, hR⟩
  refine runJvmRes_of_runJvmResFast0 hooks _ _ _ _ rfl ?_
  have hPre : runJvmResFast hooks (entries.length * 24 + 40) (pvmStrDecodeProg cls) 0 (pvmStrDecodeProg cls)
      (initPvmState [(0, self), (1, .heapRef rAddr)] jh) =
      runJvmResFast hooks (entries.length * 24 + 26) (pvmStrDecodeProg cls) 14 ((pvmStrDecodeProg cls).drop 14)
        ⟨14, [], locsInit, jh, ()⟩ := by
    have hfl : entries.length * 24 + 40 = (entries.length * 24 + 26) + 14 := by omega
    rw [hfl]
    dsimp only [initPvmState, initJvmState, List.foldl, pvmStrDecodeProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aconstNull hooks, pvm_runFast_astore hooks]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_astore hooks]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_astore hooks, pvm_runFast_iconst hooks, pvm_runFast_istore hooks]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step hooks (hs := pvm_step_reader_beginMessage hooks hBeg hget)]
    rw [pvm_runFast_lstore hooks]; rfl
  exact hPre.trans hLoop

private theorem pvm_strProto_adapter_redact_equiv (hooks : JvmHooks PvmExt Unit) (cls : String) (kind : PvmAdapterKind)
    (hResEmpty : ∀ st, hooks.resolveStatic st "okio/ByteString" "EMPTY" "Lokio/ByteString;" =
      some (.ext (.byteString [])))
    (self : PvmVal) (msgAddr : Nat) (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance cls
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter kind)), ("hashCode", .i32 h)]))
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none)
    (hcopy : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr hooks
        (.invokestatic cls "copy$default"
          ("(L" ++ cls ++ ";Ljava/lang/String;Lokio/ByteString;ILjava/lang/Object;)L" ++ cls ++ ";"))
        ⟨pc, .null :: .i32 1 :: .ext (.byteString []) :: .null :: .heapRef msgAddr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .heapRef jh.objects.size :: rest, locs,
          (jh.alloc (.instance cls (pvmMkStrProtoFields (.str v) (.ext (.byteString [])) kind))).2, ()⟩)) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes hooks 15 (pvmStrRedactProg cls)
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance cls (pvmMkStrProtoFields (.str v) (.ext (.byteString [])) kind)) := by
  dsimp only
  have _ := hget
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, pvmStrRedactProg]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr hooks, pvm_runFast_checkNotNullParam hooks rfl]
    rw [pvm_runFast_aload hooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_aconstNull hooks]
    rw [pvm_runFast_step hooks (hs := pvm_step_getstatic_resolve hooks hEmpty (hResEmpty _))]
    rw [pvm_runFast_iconst hooks, pvm_runFast_aconstNull hooks]
    rw [pvm_runFast_step hooks (hs := hcopy)]
    exact pvm_runFast_areturn hooks
  · exact jvmHeap_get?_alloc_self jh _

/-! ### 1. `DateTimePeriodProto` + `$Companion` + `$Companion$ADAPTER$1` (25 programs) -/

private theorem pvm_step_dtp_unknownFields {pc addr : Nat} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsDtp fields))
    (hfind : (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some v) :
    stepInstr pvmDtpHooks (.invokevirtual pvmClsDtp "unknownFields" "()Lokio/ByteString;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr pvmDtpHooks (.invokevirtual pvmClsDtp "unknownFields" "()Lokio/ByteString;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      (match pvmGetField? jh addr "unknownFields" with
        | some val => .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h1]; unfold pvmGetField?; rw [hget]; dsimp only; rw [hfind]

private theorem pvm_step_dtp_getValue_ {pc addr : Nat} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsDtp fields))
    (hfind : (fields.find? (fun (f, _) => f == "value_")).map Prod.snd = some v) :
    stepInstr pvmDtpHooks (.invokevirtual pvmClsDtp "getValue_" "()Ljava/lang/String;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr pvmDtpHooks (.invokevirtual pvmClsDtp "getValue_" "()Ljava/lang/String;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      (match pvmGetField? jh addr "value_" with
        | some val => .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h1]; unfold pvmGetField?; rw [hget]; dsimp only; rw [hfind]

private theorem pvm_step_dtp_init {pc addr : Nat} {fields : List (String × PvmVal)}
    {v : String} {u : List UInt8}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsDtp fields)) :
    stepInstr pvmDtpHooks (.invokespecial pvmClsDtp "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString u) :: .str v :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance pvmClsDtp (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .dateTimePeriod)), ()⟩) := by
  have h1 : stepInstr pvmDtpHooks (.invokespecial pvmClsDtp "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString u) :: .str v :: .heapRef addr :: rest, locs, jh, ()⟩ =
      (if (match jh.get? addr with | some (.instance c _) => c == pvmClsDtp | _ => false) &&
          !(JvmVal.str v : PvmVal).isNull && !(JvmVal.ext (.byteString u) : PvmVal).isNull then
        .inl (some ⟨pc + 1, rest, locs,
          jh.set addr (.instance pvmClsDtp (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .dateTimePeriod)), ()⟩)
      else .inr none) := rfl
  rw [h1, hget]; rfl

theorem dateTimePeriodProto_init_equiv (v : String) (u : List UInt8) (jh : JvmHeap PvmExt)
    (hstat : jh.getStatic? pvmClsDtp "ADAPTER" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsDtp [])).2
    ∃ endSt,
      runJvmRes pvmDtpHooks 20 DateTimePeriodProto_init_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsDtp (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .dateTimePeriod)) :=
  pvm_strProto_init_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod (fun _ => rfl) (fun _ => rfl) rfl v u jh hstat

theorem dateTimePeriodProto_init_1_equiv (v : String) (u : List UInt8) (mask : UInt32)
    (jh : JvmHeap PvmExt) (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsDtp [])).2
    let v' := if (mask &&& 1) != 0 then "" else v
    let u' := if (mask &&& 2) != 0 then [] else u
    ∃ endSt,
      runJvmRes pvmDtpHooks 25 DateTimePeriodProto_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u)),
          (3, .i32 mask), (4, .null)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsDtp (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) .dateTimePeriod)) :=
  pvm_strProto_init_1_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod (fun _ => rfl) pvm_step_dtp_init v u mask jh hEmpty

theorem dateTimePeriodProto_init_2_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsDtp [])).2
    ∃ endSt,
      runJvmRes pvmDtpHooks 10 DateTimePeriodProto_init_2_prog
        (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsDtp (pvmMkStrProtoFields (.str "") (.ext (.byteString [])) .dateTimePeriod)) := by
  refine pvm_strProto_init_2_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod jh ?_
  intro pc rest locs
  have hget0 : (jh.alloc (.instance pvmClsDtp [])).2.get? jh.objects.size = some (.instance pvmClsDtp []) :=
    jvmHeap_get?_alloc_self jh _
  have h1 : stepInstr pvmDtpHooks
      (.invokespecial pvmClsDtp "<init>"
        "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V")
      ⟨pc, .null :: .i32 3 :: .null :: .null :: .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsDtp [])).2, ()⟩ =
      (if (match (jh.alloc (.instance pvmClsDtp [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsDtp | _ => false) &&
          true && true then
        .inl (some ⟨pc + 1, rest, locs,
          ((jh.alloc (.instance pvmClsDtp [])).2).set jh.objects.size
            (.instance pvmClsDtp (pvmMkStrProtoFields (.str "") (.ext (.byteString [])) .dateTimePeriod)), ()⟩)
      else .inr none) := rfl
  rw [h1, hget0]; rfl

theorem dateTimePeriodProto_getValue__equiv (selfAddr : Nat) (v : String) (u : List UInt8)
    (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes pvmDtpHooks 10 DateTimePeriodProto_getValue__prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.str v, endSt) :=
  pvm_strProto_getValue__equiv pvmDtpHooks pvmClsDtp .dateTimePeriod selfAddr v u h jh hget

theorem dateTimePeriodProto_newBuilder_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers pvmDtpHooks [] (fun _ _ => none) 10 DateTimePeriodProto_newBuilder_prog
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) :=
  pvm_newBuilder_equiv pvmDtpHooks rfl (fun _ => rfl) self jh

theorem dateTimePeriodProto_newBuilder_1_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers pvmDtpHooks [] pvmNewBuilderThrowHook 10 DateTimePeriodProto_newBuilder_1_prog
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) := by
  obtain ⟨endInner, hInner, hEx⟩ := dateTimePeriodProto_newBuilder_equiv self jh
  refine pvm_newBuilder_1_equiv pvmDtpHooks pvmClsDtp self jh endInner hEx ?_
  have h1 : pvmNewBuilderThrowHook ⟨1, [self], (initPvmState [(0, self)] jh).locals, jh, ()⟩
      (.invokevirtual pvmClsDtp "newBuilder" "()Ljava/lang/Void;") =
      (match runJvmResWithHandlers pvmDtpHooks [] (fun _ _ => none) 10 DateTimePeriodProto_newBuilder_prog
          (initPvmState [(0, self)] jh) with
        | some (.thrown ex, eSt) => some (ex, eSt.jvmHeap, eSt.heap)
        | _ => none) := rfl
  rw [h1, hInner]

theorem dateTimePeriodProto_newBuilder_1_bridge_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes (pvmNewBuilder1BridgeHooks pvmClsDtp) 10 DateTimePeriodProto_newBuilder_1_prog
        (initPvmState [(0, self)] jh) = some (.null, endSt) :=
  pvm_newBuilder_1_bridge_equiv pvmClsDtp self jh rfl

theorem dateTimePeriodProto_equals_same_ref (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes pvmDtpHooks 10 DateTimePeriodProto_equals_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh) = some (.i32 1, endSt) :=
  pvm_strProto_equals_same_ref pvmDtpHooks rfl pvmClsDtp selfAddr jh

theorem dateTimePeriodProto_equals_null (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes pvmDtpHooks 15 DateTimePeriodProto_equals_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh) = some (.i32 0, endSt) :=
  pvm_strProto_equals_null pvmDtpHooks rfl pvmClsDtp selfAddr jh

theorem dateTimePeriodProto_equals_distinct (a1 a2 : Nat) (hne : a1 ≠ a2)
    (v1 v2 : String) (u1 u2 : List UInt8) (h1 h2 : UInt32) (jh : JvmHeap PvmExt)
    (hget1 : jh.get? a1 =
      some (.instance pvmClsDtp
        [("value_", .str v1), ("unknownFields", .ext (.byteString u1)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h1)]))
    (hget2 : jh.get? a2 =
      some (.instance pvmClsDtp
        [("value_", .str v2), ("unknownFields", .ext (.byteString u2)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h2)])) :
    ∃ endSt,
      runJvmRes pvmDtpHooks 40 DateTimePeriodProto_equals_prog
        (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh) =
        some (.i32 (if (u1 == u2) && (v1 == v2) then 1 else 0), endSt) :=
  pvm_strProto_equals_distinct pvmDtpHooks rfl pvmClsDtp .dateTimePeriod rfl pvm_step_dtp_unknownFields
    a1 a2 hne v1 v2 u1 u2 h1 h2 jh hget1 hget2

theorem dateTimePeriodProto_hashCode_cached (selfAddr : Nat) (v : String) (u : List UInt8)
    (cached : UInt32) (hne : cached ≠ 0) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 cached)])) :
    ∃ endSt,
      runJvmRes pvmDtpHooks 15 DateTimePeriodProto_hashCode_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 cached, endSt) ∧
      endSt.jvmHeap = jh :=
  pvm_strProto_hashCode_cached pvmDtpHooks rfl pvmClsDtp .dateTimePeriod selfAddr v u cached hne jh hget

theorem dateTimePeriodProto_hashCode_uncached (selfAddr : Nat) (v : String) (u : List UInt8)
    (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 0)])) :
    let expected := pvmByteStringHash u * 37 + pvmStringHash v
    ∃ endSt,
      runJvmRes pvmDtpHooks 30 DateTimePeriodProto_hashCode_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsDtp
          [("hashCode", .i32 expected), ("value_", .str v), ("unknownFields", .ext (.byteString u)),
           ("adapter", .ext (.protoAdapter .dateTimePeriod))]) :=
  pvm_strProto_hashCode_uncached pvmDtpHooks rfl pvmClsDtp .dateTimePeriod
    pvm_step_dtp_unknownFields (fun _ => rfl) (fun _ => rfl) selfAddr v u jh hget

theorem dateTimePeriodProto_toString_equiv (selfAddr : Nat) (v : String) (u : List UInt8)
    (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes pvmDtpHooks 35 DateTimePeriodProto_toString_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) =
        some (.str ("DateTimePeriodProto{value_=" ++ pvmSanitize v ++ "}"), endSt) :=
  pvm_strProto_toString_equiv pvmDtpHooks pvmClsDtp "DateTimePeriodProto{" .dateTimePeriod
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) selfAddr v u h jh hget

theorem dateTimePeriodProto_copy_equiv (self : PvmVal) (v : String) (u : List UInt8)
    (jh : JvmHeap PvmExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmDtpHooks 20 DateTimePeriodProto_copy_prog
        (initPvmState [(0, self), (1, .str v), (2, .ext (.byteString u))] jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsDtp (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .dateTimePeriod)) :=
  pvm_strProto_copy_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod rfl rfl rfl pvm_step_dtp_init self v u jh

theorem dateTimePeriodProto_copy_default_equiv (selfAddr : Nat)
    (origV argV : String) (origU argU : List UInt8) (h mask : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsDtp
        [("value_", .str origV), ("unknownFields", .ext (.byteString origU)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)])) :
    let newAddr := jh.objects.size
    let v' := if (mask &&& 1) != 0 then origV else argV
    let u' := if (mask &&& 2) != 0 then origU else argU
    ∃ endSt,
      runJvmRes pvmDtpHooks 25 DateTimePeriodProto_copy_default_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .str argV), (2, .ext (.byteString argU)),
          (3, .i32 mask), (4, .null)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsDtp (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) .dateTimePeriod)) :=
  pvm_strProto_copy_default_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod
    pvm_step_dtp_unknownFields rfl selfAddr origV argV origU argU h mask jh hget

theorem dateTimePeriodProto_clinit_equiv (jh : JvmHeap PvmExt)
    (hEnc : jh.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none)
    (hSyn : jh.getStatic? "com/squareup/wire/Syntax" "PROTO_3" = none) :
    let compAddr := jh.objects.size
    let adapterAddr := jh.objects.size + 1
    ∃ endSt,
      runJvmRes pvmDtpHooks 30 DateTimePeriodProto_clinit_prog (initPvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pvmClsDtp "Companion" = some (.heapRef compAddr) ∧
      endSt.jvmHeap.getStatic? pvmClsDtp "ADAPTER" = some (.heapRef adapterAddr) ∧
      endSt.jvmHeap.get? adapterAddr =
        some (.instance pvmClsDtpAdapter
          [("fieldEncoding", .ext (.fieldEncoding .lengthDelimited)),
           ("type", .ext (.kClass pvmClsDtp)),
           ("typeUrl", .str "type.googleapis.com/DateTimePeriodProto"),
           ("syntax", .ext (.protoSyntax .proto3)),
           ("identity", .null),
           ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/date_time_period.proto")]) := by
  refine pvm_clinit_equiv pvmDtpHooks pvmClsDtp pvmClsDtpComp pvmClsDtpAdapter
    "type.googleapis.com/DateTimePeriodProto"
    "com/alexvanyo/composelife/preferences/proto/date_time_period.proto"
    rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl jh hEnc hSyn ?_ ?_ rfl rfl
  · intro pc rest locs
    have hg : (jh.alloc (.instance pvmClsDtpComp [])).2.get? jh.objects.size = some (.instance pvmClsDtpComp []) :=
      jvmHeap_get?_alloc_self jh _
    have h1 : stepInstr pvmDtpHooks
        (.invokespecial pvmClsDtpComp "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsDtpComp [])).2, ()⟩ =
        (if (match (jh.alloc (.instance pvmClsDtpComp [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsDtpComp | _ => false) then
          .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance pvmClsDtpComp [])).2, ()⟩) else .inr none) := rfl
    rw [h1, hg]; rfl
  · intro jh1 jh2 adAddr jh3 adObj pc rest locs
    have hg : jh3.get? adAddr = some (.instance pvmClsDtpAdapter []) := jvmHeap_get?_alloc_self jh2 _
    have h1 : stepInstr pvmDtpHooks
        (.invokespecial pvmClsDtpAdapter "<init>"
          "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V")
        ⟨pc, .ext (.protoSyntax .proto3) :: .ext (.kClass pvmClsDtp) :: .ext (.fieldEncoding .lengthDelimited) ::
          .heapRef adAddr :: rest, locs, jh3, ()⟩ =
        (if (match jh3.get? adAddr with | some (.instance c _) => c == pvmClsDtpAdapter | _ => false) then
          .inl (some ⟨pc + 1, rest, locs, jh3.set adAddr adObj, ()⟩) else .inr none) := rfl
    rw [h1, hg]; rfl

theorem dateTimePeriodProto_companion_init_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsDtpComp [])).2
    ∃ endSt,
      runJvmRes pvmDtpHooks 10 DateTimePeriodProto_Companion_init_prog
        (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) :=
  pvm_companion_init_equiv pvmDtpHooks pvmClsDtpComp (fun _ => rfl) jh

theorem dateTimePeriodProto_companion_init_1_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsDtpComp [])).2
    ∃ endSt,
      runJvmRes pvmDtpHooks 10 DateTimePeriodProto_Companion_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh0) = some (.unit, endSt) := by
  refine pvm_companion_init_1_equiv pvmDtpHooks pvmClsDtpComp jh ?_
  intro pc rest locs
  have hg : (jh.alloc (.instance pvmClsDtpComp [])).2.get? jh.objects.size = some (.instance pvmClsDtpComp []) :=
    jvmHeap_get?_alloc_self jh _
  have h1 : stepInstr pvmDtpHooks (.invokespecial pvmClsDtpComp "<init>" "()V")
      ⟨pc, .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsDtpComp [])).2, ()⟩ =
      (if (match (jh.alloc (.instance pvmClsDtpComp [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsDtpComp | _ => false) then
        .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance pvmClsDtpComp [])).2, ()⟩) else .inr none) := rfl
  rw [h1, hg]; rfl

theorem dateTimePeriodProto_adapter_init_equiv (enc : PvmFieldEncoding) (kCls : String)
    (syn : PvmSyntax) (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsDtpAdapter [])).2
    ∃ endSt,
      runJvmRes pvmDtpHooks 15 DateTimePeriodProto_Companion_ADAPTER_1_init_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .ext (.fieldEncoding enc)),
          (2, .ext (.kClass kCls)), (3, .ext (.protoSyntax syn))] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsDtpAdapter
          [("fieldEncoding", .ext (.fieldEncoding enc)), ("type", .ext (.kClass kCls)),
           ("typeUrl", .str "type.googleapis.com/DateTimePeriodProto"),
           ("syntax", .ext (.protoSyntax syn)), ("identity", .null),
           ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/date_time_period.proto")]) :=
  pvm_adapter_init_equiv pvmDtpHooks pvmClsDtpAdapter
    "type.googleapis.com/DateTimePeriodProto"
    "com/alexvanyo/composelife/preferences/proto/date_time_period.proto"
    (fun _ => rfl) rfl enc kCls syn jh

theorem dateTimePeriodProto_adapter_encodedSize_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expected := UInt32.ofNat u.length + (if v == "" then 0 else pvmStringSizeWithTag 1 v)
    ∃ endSt,
      runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encodedSize_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap = jh :=
  pvm_strProto_adapter_encodedSize_equiv pvmDtpHooks rfl pvmClsDtp .dateTimePeriod
    (fun _ => rfl) pvm_step_dtp_unknownFields pvm_step_dtp_getValue_ (fun _ => rfl) (fun _ => rfl)
    self msgAddr v u h jh hget hStr

theorem dateTimePeriodProto_adapter_encode_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ (if v == "" then [] else [.strTag 1 v]) ++ [.rawBytes u]
    ∃ endSt,
      runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encode_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) :=
  pvm_strProto_adapter_encode_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod
    (fun _ => rfl) pvm_step_dtp_unknownFields pvm_step_dtp_getValue_ (fun _ => rfl) (fun _ => rfl)
    self wAddr msgAddr hne evs v u h jh hw hmsg hStr

theorem dateTimePeriodProto_adapter_encode_1_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ [.rawBytes u] ++ (if v == "" then [] else [.strTag 1 v])
    ∃ endSt,
      runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encode_1_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) :=
  pvm_strProto_adapter_encode_1_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod
    (fun _ => rfl) pvm_step_dtp_unknownFields pvm_step_dtp_getValue_ (fun _ => rfl) (fun _ => rfl)
    self wAddr msgAddr hne evs v u h jh hw hmsg hStr

theorem dateTimePeriodProto_adapter_decode_equiv (self : PvmVal) (rAddr : Nat)
    (tok : UInt64) (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmStrEntryValid e)
    (unkBytes : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, none, [], unkBytes⟩))]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let finalRes := pvmFoldStrEntries "" [] entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmDtpHooks (entries.length * 24 + 40) DateTimePeriodProto_Companion_ADAPTER_1_decode_prog
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsDtp
          (pvmMkStrProtoFields (.str finalRes.1) (.ext (.byteString unkBytes)) .dateTimePeriod)) ∧
      endSt.jvmHeap.get? rAddr =
        some (.instance pvmClsProtoReader
          [("state", .ext (.readerState ⟨tok, [], none, finalRes.2, unkBytes⟩))]) :=
  pvm_strProto_adapter_decode_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) pvm_step_dtp_init self rAddr tok entries hValid unkBytes jh hget hStr

theorem dateTimePeriodProto_adapter_redact_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmDtpHooks 15 DateTimePeriodProto_Companion_ADAPTER_1_redact_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsDtp (pvmMkStrProtoFields (.str v) (.ext (.byteString [])) .dateTimePeriod)) := by
  refine pvm_strProto_adapter_redact_equiv pvmDtpHooks pvmClsDtp .dateTimePeriod (fun _ => rfl)
    self msgAddr v u h jh hget hEmpty ?_
  intro pc rest locs
  have h1 : stepInstr pvmDtpHooks
      (.invokestatic pvmClsDtp "copy$default"
        "(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Ljava/lang/String;Lokio/ByteString;ILjava/lang/Object;)Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;")
      ⟨pc, .null :: .i32 1 :: .ext (.byteString []) :: .null :: .heapRef msgAddr :: rest, locs, jh, ()⟩ =
      (match some (1 : UInt32), pvmGetField? jh msgAddr "value_", pvmGetField? jh msgAddr "unknownFields" with
        | some mask, some origVal, some origUnk =>
          let vv := if (mask &&& 1) != 0 then origVal else .null
          let uu := if (mask &&& 2) != 0 then origUnk else .ext (.byteString [])
          if !vv.isNull && !uu.isNull then
            let (na, h') := jh.alloc (.instance pvmClsDtp (pvmMkStrProtoFields vv uu .dateTimePeriod))
            .inl (some ⟨pc + 1, .heapRef na :: rest, locs, h', ()⟩)
          else .inr none
        | _, _, _ => .inr none) := rfl
  exact h1.trans (by unfold pvmGetField?; rw [hget]; rfl)

theorem dateTimePeriodProto_adapter_encodedSize_1_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expected := UInt32.ofNat u.length + (if v == "" then 0 else pvmStringSizeWithTag 1 v)
    ∃ endSt,
      runJvmRes (pvmDtpBridgeHooks 30) 10 DateTimePeriodProto_Companion_ADAPTER_1_encodedSize_1_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) := by
  obtain ⟨endInner, hInner, _⟩ := dateTimePeriodProto_adapter_encodedSize_equiv self msgAddr v u h jh hget hStr
  refine pvm_bridge_encodedSize_1_equiv (pvmDtpBridgeHooks 30) rfl pvmClsDtp pvmClsDtpAdapter self msgAddr _ _ jh endInner hget ?_
  intro pc rest locs
  have h1 : stepInstr (pvmDtpBridgeHooks 30)
      (.invokevirtual pvmClsDtpAdapter "encodedSize"
        "(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)I")
      ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encodedSize_prog
          (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem dateTimePeriodProto_adapter_encode_2_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ (if v == "" then [] else [.strTag 1 v]) ++ [.rawBytes u]
    ∃ endSt,
      runJvmRes (pvmDtpBridgeHooks 30) 10 DateTimePeriodProto_Companion_ADAPTER_1_encode_2_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  obtain ⟨endInner, hInner, hEvs⟩ :=
    dateTimePeriodProto_adapter_encode_equiv self wAddr msgAddr hne evs v u h jh hw hmsg hStr
  refine pvm_bridge_encode_2_equiv (pvmDtpBridgeHooks 30) pvmClsDtp pvmClsDtpAdapter self wAddr msgAddr _ _ jh endInner hmsg hEvs ?_
  intro pc rest locs
  have h1 : stepInstr (pvmDtpBridgeHooks 30)
      (.invokevirtual pvmClsDtpAdapter "encode"
        "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)V")
      ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encode_prog
          (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) with
        | some (_, eSt) => .inl (some ⟨pc + 1, rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem dateTimePeriodProto_adapter_encode_3_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ [.rawBytes u] ++ (if v == "" then [] else [.strTag 1 v])
    ∃ endSt,
      runJvmRes (pvmDtpBridgeHooks 30) 10 DateTimePeriodProto_Companion_ADAPTER_1_encode_3_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  obtain ⟨endInner, hInner, hEvs⟩ :=
    dateTimePeriodProto_adapter_encode_1_equiv self wAddr msgAddr hne evs v u h jh hw hmsg hStr
  refine pvm_bridge_encode_3_equiv (pvmDtpBridgeHooks 30) pvmClsDtp pvmClsDtpAdapter self wAddr msgAddr _ _ jh endInner hmsg hEvs ?_
  intro pc rest locs
  have h1 : stepInstr (pvmDtpBridgeHooks 30)
      (.invokevirtual pvmClsDtpAdapter "encode"
        "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)V")
      ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmDtpHooks 30 DateTimePeriodProto_Companion_ADAPTER_1_encode_1_prog
          (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) with
        | some (_, eSt) => .inl (some ⟨pc + 1, rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem dateTimePeriodProto_adapter_decode_1_equiv (self : PvmVal) (rAddr : Nat)
    (tok : UInt64) (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmStrEntryValid e)
    (unkBytes : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, none, [], unkBytes⟩))]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let finalRes := pvmFoldStrEntries "" [] entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes (pvmDtpBridgeHooks (entries.length * 24 + 40)) 10
        DateTimePeriodProto_Companion_ADAPTER_1_decode_1_prog
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsDtp
          (pvmMkStrProtoFields (.str finalRes.1) (.ext (.byteString unkBytes)) .dateTimePeriod)) := by
  obtain ⟨endInner, hInner, hNew, _⟩ :=
    dateTimePeriodProto_adapter_decode_equiv self rAddr tok entries hValid unkBytes jh hget hStr
  refine pvm_bridge_decode_1_equiv (pvmDtpBridgeHooks (entries.length * 24 + 40)) pvmClsDtp pvmClsDtpAdapter
    self rAddr _ jh endInner hNew ?_
  intro pc rest locs
  have h1 : stepInstr (pvmDtpBridgeHooks (entries.length * 24 + 40))
      (.invokevirtual pvmClsDtpAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;")
      ⟨pc, .heapRef rAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmDtpHooks (entries.length * 24 + 40)
          DateTimePeriodProto_Companion_ADAPTER_1_decode_prog
          (initPvmState [(0, self), (1, .heapRef rAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem dateTimePeriodProto_adapter_redact_1_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsDtp
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .dateTimePeriod)), ("hashCode", .i32 h)]))
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes (pvmDtpBridgeHooks 15) 10 DateTimePeriodProto_Companion_ADAPTER_1_redact_1_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsDtp (pvmMkStrProtoFields (.str v) (.ext (.byteString [])) .dateTimePeriod)) := by
  obtain ⟨endInner, hInner, hNew⟩ :=
    dateTimePeriodProto_adapter_redact_equiv self msgAddr v u h jh hget hEmpty
  refine pvm_bridge_redact_1_equiv (pvmDtpBridgeHooks 15) pvmClsDtp pvmClsDtpAdapter
    self msgAddr _ _ jh endInner hget hNew ?_
  intro pc rest locs
  have h1 : stepInstr (pvmDtpBridgeHooks 15)
      (.invokevirtual pvmClsDtpAdapter "redact"
        "(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;")
      ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmDtpHooks 15 DateTimePeriodProto_Companion_ADAPTER_1_redact_prog
          (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

/-! ### 2. `UUIDProto` + `$Companion` + `$Companion$ADAPTER$1` (25 programs) -/

private theorem pvm_step_uuid_unknownFields {pc addr : Nat} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsUuid fields))
    (hfind : (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some v) :
    stepInstr pvmUuidHooks (.invokevirtual pvmClsUuid "unknownFields" "()Lokio/ByteString;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr pvmUuidHooks (.invokevirtual pvmClsUuid "unknownFields" "()Lokio/ByteString;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      (match pvmGetField? jh addr "unknownFields" with
        | some val => .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h1]; unfold pvmGetField?; rw [hget]; dsimp only; rw [hfind]

private theorem pvm_step_uuid_getValue_ {pc addr : Nat} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsUuid fields))
    (hfind : (fields.find? (fun (f, _) => f == "value_")).map Prod.snd = some v) :
    stepInstr pvmUuidHooks (.invokevirtual pvmClsUuid "getValue_" "()Ljava/lang/String;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr pvmUuidHooks (.invokevirtual pvmClsUuid "getValue_" "()Ljava/lang/String;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      (match pvmGetField? jh addr "value_" with
        | some val => .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h1]; unfold pvmGetField?; rw [hget]; dsimp only; rw [hfind]

private theorem pvm_step_uuid_init {pc addr : Nat} {fields : List (String × PvmVal)}
    {v : String} {u : List UInt8}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsUuid fields)) :
    stepInstr pvmUuidHooks (.invokespecial pvmClsUuid "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString u) :: .str v :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance pvmClsUuid (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .uuid)), ()⟩) := by
  have h1 : stepInstr pvmUuidHooks (.invokespecial pvmClsUuid "<init>" "(Ljava/lang/String;Lokio/ByteString;)V")
      ⟨pc, .ext (.byteString u) :: .str v :: .heapRef addr :: rest, locs, jh, ()⟩ =
      (if (match jh.get? addr with | some (.instance c _) => c == pvmClsUuid | _ => false) &&
          !(JvmVal.str v : PvmVal).isNull && !(JvmVal.ext (.byteString u) : PvmVal).isNull then
        .inl (some ⟨pc + 1, rest, locs,
          jh.set addr (.instance pvmClsUuid (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .uuid)), ()⟩)
      else .inr none) := rfl
  rw [h1, hget]; rfl

theorem uuidProto_init_equiv (v : String) (u : List UInt8) (jh : JvmHeap PvmExt)
    (hstat : jh.getStatic? pvmClsUuid "ADAPTER" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsUuid [])).2
    ∃ endSt,
      runJvmRes pvmUuidHooks 20 UUIDProto_init_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsUuid (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .uuid)) :=
  pvm_strProto_init_equiv pvmUuidHooks pvmClsUuid .uuid (fun _ => rfl) (fun _ => rfl) rfl v u jh hstat

theorem uuidProto_init_1_equiv (v : String) (u : List UInt8) (mask : UInt32)
    (jh : JvmHeap PvmExt) (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsUuid [])).2
    let v' := if (mask &&& 1) != 0 then "" else v
    let u' := if (mask &&& 2) != 0 then [] else u
    ∃ endSt,
      runJvmRes pvmUuidHooks 25 UUIDProto_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .str v), (2, .ext (.byteString u)),
          (3, .i32 mask), (4, .null)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsUuid (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) .uuid)) :=
  pvm_strProto_init_1_equiv pvmUuidHooks pvmClsUuid .uuid (fun _ => rfl) pvm_step_uuid_init v u mask jh hEmpty

theorem uuidProto_init_2_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsUuid [])).2
    ∃ endSt,
      runJvmRes pvmUuidHooks 10 UUIDProto_init_2_prog
        (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsUuid (pvmMkStrProtoFields (.str "") (.ext (.byteString [])) .uuid)) := by
  refine pvm_strProto_init_2_equiv pvmUuidHooks pvmClsUuid .uuid jh ?_
  intro pc rest locs
  have hget0 : (jh.alloc (.instance pvmClsUuid [])).2.get? jh.objects.size = some (.instance pvmClsUuid []) :=
    jvmHeap_get?_alloc_self jh _
  have h1 : stepInstr pvmUuidHooks
      (.invokespecial pvmClsUuid "<init>"
        "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V")
      ⟨pc, .null :: .i32 3 :: .null :: .null :: .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsUuid [])).2, ()⟩ =
      (if (match (jh.alloc (.instance pvmClsUuid [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsUuid | _ => false) &&
          true && true then
        .inl (some ⟨pc + 1, rest, locs,
          ((jh.alloc (.instance pvmClsUuid [])).2).set jh.objects.size
            (.instance pvmClsUuid (pvmMkStrProtoFields (.str "") (.ext (.byteString [])) .uuid)), ()⟩)
      else .inr none) := rfl
  rw [h1, hget0]; rfl

theorem uuidProto_getValue__equiv (selfAddr : Nat) (v : String) (u : List UInt8)
    (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes pvmUuidHooks 10 UUIDProto_getValue__prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.str v, endSt) :=
  pvm_strProto_getValue__equiv pvmUuidHooks pvmClsUuid .uuid selfAddr v u h jh hget

theorem uuidProto_newBuilder_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers pvmUuidHooks [] (fun _ _ => none) 10 UUIDProto_newBuilder_prog
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) :=
  pvm_newBuilder_equiv pvmUuidHooks rfl (fun _ => rfl) self jh

theorem uuidProto_newBuilder_1_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers pvmUuidHooks [] pvmNewBuilderThrowHook 10 UUIDProto_newBuilder_1_prog
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) := by
  obtain ⟨endInner, hInner, hEx⟩ := uuidProto_newBuilder_equiv self jh
  refine pvm_newBuilder_1_equiv pvmUuidHooks pvmClsUuid self jh endInner hEx ?_
  have h1 : pvmNewBuilderThrowHook ⟨1, [self], (initPvmState [(0, self)] jh).locals, jh, ()⟩
      (.invokevirtual pvmClsUuid "newBuilder" "()Ljava/lang/Void;") =
      (match runJvmResWithHandlers pvmUuidHooks [] (fun _ _ => none) 10 UUIDProto_newBuilder_prog
          (initPvmState [(0, self)] jh) with
        | some (.thrown ex, eSt) => some (ex, eSt.jvmHeap, eSt.heap)
        | _ => none) := rfl
  rw [h1, hInner]

theorem uuidProto_newBuilder_1_bridge_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes (pvmNewBuilder1BridgeHooks pvmClsUuid) 10 UUIDProto_newBuilder_1_prog
        (initPvmState [(0, self)] jh) = some (.null, endSt) :=
  pvm_newBuilder_1_bridge_equiv pvmClsUuid self jh rfl

theorem uuidProto_equals_same_ref (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes pvmUuidHooks 10 UUIDProto_equals_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh) = some (.i32 1, endSt) :=
  pvm_strProto_equals_same_ref pvmUuidHooks rfl pvmClsUuid selfAddr jh

theorem uuidProto_equals_null (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes pvmUuidHooks 15 UUIDProto_equals_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh) = some (.i32 0, endSt) :=
  pvm_strProto_equals_null pvmUuidHooks rfl pvmClsUuid selfAddr jh

theorem uuidProto_equals_distinct (a1 a2 : Nat) (hne : a1 ≠ a2)
    (v1 v2 : String) (u1 u2 : List UInt8) (h1 h2 : UInt32) (jh : JvmHeap PvmExt)
    (hget1 : jh.get? a1 =
      some (.instance pvmClsUuid
        [("value_", .str v1), ("unknownFields", .ext (.byteString u1)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h1)]))
    (hget2 : jh.get? a2 =
      some (.instance pvmClsUuid
        [("value_", .str v2), ("unknownFields", .ext (.byteString u2)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h2)])) :
    ∃ endSt,
      runJvmRes pvmUuidHooks 40 UUIDProto_equals_prog
        (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh) =
        some (.i32 (if (u1 == u2) && (v1 == v2) then 1 else 0), endSt) :=
  pvm_strProto_equals_distinct pvmUuidHooks rfl pvmClsUuid .uuid rfl pvm_step_uuid_unknownFields
    a1 a2 hne v1 v2 u1 u2 h1 h2 jh hget1 hget2

theorem uuidProto_hashCode_cached (selfAddr : Nat) (v : String) (u : List UInt8)
    (cached : UInt32) (hne : cached ≠ 0) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 cached)])) :
    ∃ endSt,
      runJvmRes pvmUuidHooks 15 UUIDProto_hashCode_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 cached, endSt) ∧
      endSt.jvmHeap = jh :=
  pvm_strProto_hashCode_cached pvmUuidHooks rfl pvmClsUuid .uuid selfAddr v u cached hne jh hget

theorem uuidProto_hashCode_uncached (selfAddr : Nat) (v : String) (u : List UInt8)
    (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 0)])) :
    let expected := pvmByteStringHash u * 37 + pvmStringHash v
    ∃ endSt,
      runJvmRes pvmUuidHooks 30 UUIDProto_hashCode_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsUuid
          [("hashCode", .i32 expected), ("value_", .str v), ("unknownFields", .ext (.byteString u)),
           ("adapter", .ext (.protoAdapter .uuid))]) :=
  pvm_strProto_hashCode_uncached pvmUuidHooks rfl pvmClsUuid .uuid
    pvm_step_uuid_unknownFields (fun _ => rfl) (fun _ => rfl) selfAddr v u jh hget

theorem uuidProto_toString_equiv (selfAddr : Nat) (v : String) (u : List UInt8)
    (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes pvmUuidHooks 35 UUIDProto_toString_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) =
        some (.str ("UUIDProto{value_=" ++ pvmSanitize v ++ "}"), endSt) :=
  pvm_strProto_toString_equiv pvmUuidHooks pvmClsUuid "UUIDProto{" .uuid
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) selfAddr v u h jh hget

theorem uuidProto_copy_equiv (self : PvmVal) (v : String) (u : List UInt8)
    (jh : JvmHeap PvmExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmUuidHooks 20 UUIDProto_copy_prog
        (initPvmState [(0, self), (1, .str v), (2, .ext (.byteString u))] jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsUuid (pvmMkStrProtoFields (.str v) (.ext (.byteString u)) .uuid)) :=
  pvm_strProto_copy_equiv pvmUuidHooks pvmClsUuid .uuid rfl rfl rfl pvm_step_uuid_init self v u jh

theorem uuidProto_copy_default_equiv (selfAddr : Nat)
    (origV argV : String) (origU argU : List UInt8) (h mask : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsUuid
        [("value_", .str origV), ("unknownFields", .ext (.byteString origU)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)])) :
    let newAddr := jh.objects.size
    let v' := if (mask &&& 1) != 0 then origV else argV
    let u' := if (mask &&& 2) != 0 then origU else argU
    ∃ endSt,
      runJvmRes pvmUuidHooks 25 UUIDProto_copy_default_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .str argV), (2, .ext (.byteString argU)),
          (3, .i32 mask), (4, .null)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsUuid (pvmMkStrProtoFields (.str v') (.ext (.byteString u')) .uuid)) :=
  pvm_strProto_copy_default_equiv pvmUuidHooks pvmClsUuid .uuid
    pvm_step_uuid_unknownFields rfl selfAddr origV argV origU argU h mask jh hget

theorem uuidProto_clinit_equiv (jh : JvmHeap PvmExt)
    (hEnc : jh.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none)
    (hSyn : jh.getStatic? "com/squareup/wire/Syntax" "PROTO_3" = none) :
    let compAddr := jh.objects.size
    let adapterAddr := jh.objects.size + 1
    ∃ endSt,
      runJvmRes pvmUuidHooks 30 UUIDProto_clinit_prog (initPvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pvmClsUuid "Companion" = some (.heapRef compAddr) ∧
      endSt.jvmHeap.getStatic? pvmClsUuid "ADAPTER" = some (.heapRef adapterAddr) ∧
      endSt.jvmHeap.get? adapterAddr =
        some (.instance pvmClsUuidAdapter
          [("fieldEncoding", .ext (.fieldEncoding .lengthDelimited)),
           ("type", .ext (.kClass pvmClsUuid)),
           ("typeUrl", .str "type.googleapis.com/UUIDProto"),
           ("syntax", .ext (.protoSyntax .proto3)),
           ("identity", .null),
           ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/uuid.proto")]) := by
  refine pvm_clinit_equiv pvmUuidHooks pvmClsUuid pvmClsUuidComp pvmClsUuidAdapter
    "type.googleapis.com/UUIDProto"
    "com/alexvanyo/composelife/preferences/proto/uuid.proto"
    rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl jh hEnc hSyn ?_ ?_ rfl rfl
  · intro pc rest locs
    have hg : (jh.alloc (.instance pvmClsUuidComp [])).2.get? jh.objects.size = some (.instance pvmClsUuidComp []) :=
      jvmHeap_get?_alloc_self jh _
    have h1 : stepInstr pvmUuidHooks
        (.invokespecial pvmClsUuidComp "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsUuidComp [])).2, ()⟩ =
        (if (match (jh.alloc (.instance pvmClsUuidComp [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsUuidComp | _ => false) then
          .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance pvmClsUuidComp [])).2, ()⟩) else .inr none) := rfl
    rw [h1, hg]; rfl
  · intro jh1 jh2 adAddr jh3 adObj pc rest locs
    have hg : jh3.get? adAddr = some (.instance pvmClsUuidAdapter []) := jvmHeap_get?_alloc_self jh2 _
    have h1 : stepInstr pvmUuidHooks
        (.invokespecial pvmClsUuidAdapter "<init>"
          "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V")
        ⟨pc, .ext (.protoSyntax .proto3) :: .ext (.kClass pvmClsUuid) :: .ext (.fieldEncoding .lengthDelimited) ::
          .heapRef adAddr :: rest, locs, jh3, ()⟩ =
        (if (match jh3.get? adAddr with | some (.instance c _) => c == pvmClsUuidAdapter | _ => false) then
          .inl (some ⟨pc + 1, rest, locs, jh3.set adAddr adObj, ()⟩) else .inr none) := rfl
    rw [h1, hg]; rfl

theorem uuidProto_companion_init_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsUuidComp [])).2
    ∃ endSt,
      runJvmRes pvmUuidHooks 10 UUIDProto_Companion_init_prog
        (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) :=
  pvm_companion_init_equiv pvmUuidHooks pvmClsUuidComp (fun _ => rfl) jh

theorem uuidProto_companion_init_1_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsUuidComp [])).2
    ∃ endSt,
      runJvmRes pvmUuidHooks 10 UUIDProto_Companion_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh0) = some (.unit, endSt) := by
  refine pvm_companion_init_1_equiv pvmUuidHooks pvmClsUuidComp jh ?_
  intro pc rest locs
  have hg : (jh.alloc (.instance pvmClsUuidComp [])).2.get? jh.objects.size = some (.instance pvmClsUuidComp []) :=
    jvmHeap_get?_alloc_self jh _
  have h1 : stepInstr pvmUuidHooks (.invokespecial pvmClsUuidComp "<init>" "()V")
      ⟨pc, .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsUuidComp [])).2, ()⟩ =
      (if (match (jh.alloc (.instance pvmClsUuidComp [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsUuidComp | _ => false) then
        .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance pvmClsUuidComp [])).2, ()⟩) else .inr none) := rfl
  rw [h1, hg]; rfl

theorem uuidProto_adapter_init_equiv (enc : PvmFieldEncoding) (kCls : String)
    (syn : PvmSyntax) (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsUuidAdapter [])).2
    ∃ endSt,
      runJvmRes pvmUuidHooks 15 UUIDProto_Companion_ADAPTER_1_init_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .ext (.fieldEncoding enc)),
          (2, .ext (.kClass kCls)), (3, .ext (.protoSyntax syn))] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsUuidAdapter
          [("fieldEncoding", .ext (.fieldEncoding enc)), ("type", .ext (.kClass kCls)),
           ("typeUrl", .str "type.googleapis.com/UUIDProto"),
           ("syntax", .ext (.protoSyntax syn)), ("identity", .null),
           ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/uuid.proto")]) :=
  pvm_adapter_init_equiv pvmUuidHooks pvmClsUuidAdapter
    "type.googleapis.com/UUIDProto"
    "com/alexvanyo/composelife/preferences/proto/uuid.proto"
    (fun _ => rfl) rfl enc kCls syn jh

theorem uuidProto_adapter_encodedSize_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expected := UInt32.ofNat u.length + (if v == "" then 0 else pvmStringSizeWithTag 1 v)
    ∃ endSt,
      runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encodedSize_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap = jh :=
  pvm_strProto_adapter_encodedSize_equiv pvmUuidHooks rfl pvmClsUuid .uuid
    (fun _ => rfl) pvm_step_uuid_unknownFields pvm_step_uuid_getValue_ (fun _ => rfl) (fun _ => rfl)
    self msgAddr v u h jh hget hStr

theorem uuidProto_adapter_encode_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ (if v == "" then [] else [.strTag 1 v]) ++ [.rawBytes u]
    ∃ endSt,
      runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encode_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) :=
  pvm_strProto_adapter_encode_equiv pvmUuidHooks pvmClsUuid .uuid
    (fun _ => rfl) pvm_step_uuid_unknownFields pvm_step_uuid_getValue_ (fun _ => rfl) (fun _ => rfl)
    self wAddr msgAddr hne evs v u h jh hw hmsg hStr

theorem uuidProto_adapter_encode_1_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ [.rawBytes u] ++ (if v == "" then [] else [.strTag 1 v])
    ∃ endSt,
      runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encode_1_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) :=
  pvm_strProto_adapter_encode_1_equiv pvmUuidHooks pvmClsUuid .uuid
    (fun _ => rfl) pvm_step_uuid_unknownFields pvm_step_uuid_getValue_ (fun _ => rfl) (fun _ => rfl)
    self wAddr msgAddr hne evs v u h jh hw hmsg hStr

theorem uuidProto_adapter_decode_equiv (self : PvmVal) (rAddr : Nat)
    (tok : UInt64) (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmStrEntryValid e)
    (unkBytes : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, none, [], unkBytes⟩))]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let finalRes := pvmFoldStrEntries "" [] entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmUuidHooks (entries.length * 24 + 40) UUIDProto_Companion_ADAPTER_1_decode_prog
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsUuid
          (pvmMkStrProtoFields (.str finalRes.1) (.ext (.byteString unkBytes)) .uuid)) ∧
      endSt.jvmHeap.get? rAddr =
        some (.instance pvmClsProtoReader
          [("state", .ext (.readerState ⟨tok, [], none, finalRes.2, unkBytes⟩))]) :=
  pvm_strProto_adapter_decode_equiv pvmUuidHooks pvmClsUuid .uuid
    rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) pvm_step_uuid_init self rAddr tok entries hValid unkBytes jh hget hStr

theorem uuidProto_adapter_redact_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmUuidHooks 15 UUIDProto_Companion_ADAPTER_1_redact_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsUuid (pvmMkStrProtoFields (.str v) (.ext (.byteString [])) .uuid)) := by
  refine pvm_strProto_adapter_redact_equiv pvmUuidHooks pvmClsUuid .uuid (fun _ => rfl)
    self msgAddr v u h jh hget hEmpty ?_
  intro pc rest locs
  have h1 : stepInstr pvmUuidHooks
      (.invokestatic pvmClsUuid "copy$default"
        "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Ljava/lang/String;Lokio/ByteString;ILjava/lang/Object;)Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;")
      ⟨pc, .null :: .i32 1 :: .ext (.byteString []) :: .null :: .heapRef msgAddr :: rest, locs, jh, ()⟩ =
      (match some (1 : UInt32), pvmGetField? jh msgAddr "value_", pvmGetField? jh msgAddr "unknownFields" with
        | some mask, some origVal, some origUnk =>
          let vv := if (mask &&& 1) != 0 then origVal else .null
          let uu := if (mask &&& 2) != 0 then origUnk else .ext (.byteString [])
          if !vv.isNull && !uu.isNull then
            let (na, h') := jh.alloc (.instance pvmClsUuid (pvmMkStrProtoFields vv uu .uuid))
            .inl (some ⟨pc + 1, .heapRef na :: rest, locs, h', ()⟩)
          else .inr none
        | _, _, _ => .inr none) := rfl
  exact h1.trans (by unfold pvmGetField?; rw [hget]; rfl)

theorem uuidProto_adapter_encodedSize_1_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expected := UInt32.ofNat u.length + (if v == "" then 0 else pvmStringSizeWithTag 1 v)
    ∃ endSt,
      runJvmRes (pvmUuidBridgeHooks 30) 10 UUIDProto_Companion_ADAPTER_1_encodedSize_1_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) := by
  obtain ⟨endInner, hInner, _⟩ := uuidProto_adapter_encodedSize_equiv self msgAddr v u h jh hget hStr
  refine pvm_bridge_encodedSize_1_equiv (pvmUuidBridgeHooks 30) rfl pvmClsUuid pvmClsUuidAdapter self msgAddr _ _ jh endInner hget ?_
  intro pc rest locs
  have h1 : stepInstr (pvmUuidBridgeHooks 30)
      (.invokevirtual pvmClsUuidAdapter "encodedSize"
        "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)I")
      ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encodedSize_prog
          (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem uuidProto_adapter_encode_2_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ (if v == "" then [] else [.strTag 1 v]) ++ [.rawBytes u]
    ∃ endSt,
      runJvmRes (pvmUuidBridgeHooks 30) 10 UUIDProto_Companion_ADAPTER_1_encode_2_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  obtain ⟨endInner, hInner, hEvs⟩ :=
    uuidProto_adapter_encode_equiv self wAddr msgAddr hne evs v u h jh hw hmsg hStr
  refine pvm_bridge_encode_2_equiv (pvmUuidBridgeHooks 30) pvmClsUuid pvmClsUuidAdapter self wAddr msgAddr _ _ jh endInner hmsg hEvs ?_
  intro pc rest locs
  have h1 : stepInstr (pvmUuidBridgeHooks 30)
      (.invokevirtual pvmClsUuidAdapter "encode"
        "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)V")
      ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encode_prog
          (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) with
        | some (_, eSt) => .inl (some ⟨pc + 1, rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem uuidProto_adapter_encode_3_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let expectedEvs := evs ++ [.rawBytes u] ++ (if v == "" then [] else [.strTag 1 v])
    ∃ endSt,
      runJvmRes (pvmUuidBridgeHooks 30) 10 UUIDProto_Companion_ADAPTER_1_encode_3_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  obtain ⟨endInner, hInner, hEvs⟩ :=
    uuidProto_adapter_encode_1_equiv self wAddr msgAddr hne evs v u h jh hw hmsg hStr
  refine pvm_bridge_encode_3_equiv (pvmUuidBridgeHooks 30) pvmClsUuid pvmClsUuidAdapter self wAddr msgAddr _ _ jh endInner hmsg hEvs ?_
  intro pc rest locs
  have h1 : stepInstr (pvmUuidBridgeHooks 30)
      (.invokevirtual pvmClsUuidAdapter "encode"
        "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)V")
      ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmUuidHooks 30 UUIDProto_Companion_ADAPTER_1_encode_1_prog
          (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) with
        | some (_, eSt) => .inl (some ⟨pc + 1, rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem uuidProto_adapter_decode_1_equiv (self : PvmVal) (rAddr : Nat)
    (tok : UInt64) (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmStrEntryValid e)
    (unkBytes : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, none, [], unkBytes⟩))]))
    (hStr : jh.getStatic? pvmClsProtoAdapter "STRING" = none) :
    let finalRes := pvmFoldStrEntries "" [] entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes (pvmUuidBridgeHooks (entries.length * 24 + 40)) 10
        UUIDProto_Companion_ADAPTER_1_decode_1_prog
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsUuid
          (pvmMkStrProtoFields (.str finalRes.1) (.ext (.byteString unkBytes)) .uuid)) := by
  obtain ⟨endInner, hInner, hNew, _⟩ :=
    uuidProto_adapter_decode_equiv self rAddr tok entries hValid unkBytes jh hget hStr
  refine pvm_bridge_decode_1_equiv (pvmUuidBridgeHooks (entries.length * 24 + 40)) pvmClsUuid pvmClsUuidAdapter
    self rAddr _ jh endInner hNew ?_
  intro pc rest locs
  have h1 : stepInstr (pvmUuidBridgeHooks (entries.length * 24 + 40))
      (.invokevirtual pvmClsUuidAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;")
      ⟨pc, .heapRef rAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmUuidHooks (entries.length * 24 + 40)
          UUIDProto_Companion_ADAPTER_1_decode_prog
          (initPvmState [(0, self), (1, .heapRef rAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem uuidProto_adapter_redact_1_equiv (self : PvmVal) (msgAddr : Nat)
    (v : String) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsUuid
        [("value_", .str v), ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .uuid)), ("hashCode", .i32 h)]))
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes (pvmUuidBridgeHooks 15) 10 UUIDProto_Companion_ADAPTER_1_redact_1_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsUuid (pvmMkStrProtoFields (.str v) (.ext (.byteString [])) .uuid)) := by
  obtain ⟨endInner, hInner, hNew⟩ :=
    uuidProto_adapter_redact_equiv self msgAddr v u h jh hget hEmpty
  refine pvm_bridge_redact_1_equiv (pvmUuidBridgeHooks 15) pvmClsUuid pvmClsUuidAdapter
    self msgAddr _ _ jh endInner hget hNew ?_
  intro pc rest locs
  have h1 : stepInstr (pvmUuidBridgeHooks 15)
      (.invokevirtual pvmClsUuidAdapter "redact"
        "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;")
      ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmUuidHooks 15 UUIDProto_Companion_ADAPTER_1_redact_prog
          (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

/-! ### 3. `RoundRectangleProto` + `$Companion` + `$Companion$ADAPTER$1` (26 programs) -/

private theorem pvm_step_rr_unknownFields {pc addr : Nat} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsRr fields))
    (hfind : (fields.find? (fun (f, _) => f == "unknownFields")).map Prod.snd = some v) :
    stepInstr pvmRrHooks (.invokevirtual pvmClsRr "unknownFields" "()Lokio/ByteString;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr pvmRrHooks (.invokevirtual pvmClsRr "unknownFields" "()Lokio/ByteString;")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      (match pvmGetField? jh addr "unknownFields" with
        | some val => .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h1]; unfold pvmGetField?; rw [hget]; dsimp only; rw [hfind]

private theorem pvm_step_rr_getSize_fraction {pc addr : Nat} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsRr fields))
    (hfind : (fields.find? (fun (f, _) => f == "size_fraction")).map Prod.snd = some v) :
    stepInstr pvmRrHooks (.invokevirtual pvmClsRr "getSize_fraction" "()F")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr pvmRrHooks (.invokevirtual pvmClsRr "getSize_fraction" "()F")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      (match pvmGetField? jh addr "size_fraction" with
        | some val => .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h1]; unfold pvmGetField?; rw [hget]; dsimp only; rw [hfind]

private theorem pvm_step_rr_getCorner_fraction {pc addr : Nat} {fields : List (String × PvmVal)} {v : PvmVal}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsRr fields))
    (hfind : (fields.find? (fun (f, _) => f == "corner_fraction")).map Prod.snd = some v) :
    stepInstr pvmRrHooks (.invokevirtual pvmClsRr "getCorner_fraction" "()F")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, ()⟩) := by
  have h1 : stepInstr pvmRrHooks (.invokevirtual pvmClsRr "getCorner_fraction" "()F")
      ⟨pc, .heapRef addr :: rest, locs, jh, ()⟩ =
      (match pvmGetField? jh addr "corner_fraction" with
        | some val => .inl (some ⟨pc + 1, val :: rest, locs, jh, ()⟩)
        | none => .inr none) := rfl
  rw [h1]; unfold pvmGetField?; rw [hget]; dsimp only; rw [hfind]

private theorem pvm_step_rr_init {pc addr : Nat} {fields : List (String × PvmVal)}
    {sf cf : Float32} {u : List UInt8}
    {rest : List PvmVal} {locs : Nat → PvmVal} {jh : JvmHeap PvmExt}
    (hget : jh.get? addr = some (.instance pvmClsRr fields)) :
    stepInstr pvmRrHooks (.invokespecial pvmClsRr "<init>" "(FFLokio/ByteString;)V")
      ⟨pc, .ext (.byteString u) :: .f32 cf :: .f32 sf :: .heapRef addr :: rest, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u)))), ()⟩) := by
  have h1 : stepInstr pvmRrHooks (.invokespecial pvmClsRr "<init>" "(FFLokio/ByteString;)V")
      ⟨pc, .ext (.byteString u) :: .f32 cf :: .f32 sf :: .heapRef addr :: rest, locs, jh, ()⟩ =
      (if (match jh.get? addr with | some (.instance c _) => c == pvmClsRr | _ => false) &&
          !(JvmVal.ext (.byteString u) : PvmVal).isNull then
        .inl (some ⟨pc + 1, rest, locs,
          jh.set addr (.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u)))), ()⟩)
      else .inr none) := rfl
  rw [h1, hget]; rfl

private theorem pvm_tableswitch_rr_other {t : UInt32} (h1 : t ≠ 1) (h2 : t ≠ 2)
    (t1 t2 dflt : Nat) :
    tableswitchTarget t 1 [t1, t2] dflt = dflt := by
  unfold tableswitchTarget
  dsimp only
  split
  · rename_i h
    have hlo : (1 : Int32).toInt = 1 := rfl
    have hlen : ([t1, t2] : List Nat).length = 2 := rfl
    rw [hlo, hlen] at h
    have hcases : t.toBitVec.toInt = 1 ∨ t.toBitVec.toInt = 2 := by omega
    rcases hcases with heq | heq
    · exfalso; apply h1; apply UInt32.eq_of_toBitVec_eq; exact BitVec.eq_of_toInt_eq heq
    · exfalso; apply h2; apply UInt32.eq_of_toBitVec_eq; exact BitVec.eq_of_toInt_eq heq
  · rfl

theorem roundRectangleProto_init_equiv (sf cf : Float32) (u : List UInt8) (jh : JvmHeap PvmExt)
    (hstat : jh.getStatic? pvmClsRr "ADAPTER" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsRr [])).2
    ∃ endSt,
      runJvmRes pvmRrHooks 20 RoundRectangleProto_init_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf), (3, .ext (.byteString u))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u)))) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance pvmClsRr [])).2
  have hget0 : jh0.get? selfAddr = some (.instance pvmClsRr []) := jvmHeap_get?_alloc_self jh _
  have hstat0 : jh0.getStatic? pvmClsRr "ADAPTER" = none := by rw [pvm_getStatic_alloc]; exact hstat
  let jh1 := jh0.set selfAddr
    (.instance pvmClsRr [("unknownFields", .ext (.byteString u)),
      ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)])
  have hget1 : jh1.get? selfAddr =
      some (.instance pvmClsRr [("unknownFields", .ext (.byteString u)),
        ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)]) :=
    jvmHeap_get?_set_self hget0
  let jh2 := jh1.set selfAddr
    (.instance pvmClsRr [("size_fraction", .f32 sf), ("unknownFields", .ext (.byteString u)),
      ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)])
  have hget2 : jh2.get? selfAddr =
      some (.instance pvmClsRr [("size_fraction", .f32 sf), ("unknownFields", .ext (.byteString u)),
        ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)]) :=
    jvmHeap_get?_set_self hget1
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_init_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hstat0 rfl)]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_message_init pvmRrHooks (fun _ => rfl) hget0 rfl)]
    rw [pvm_runFast_aload pvmRrHooks, pvm_runFast_fload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := stepInstr_putfield_instance pvmRrHooks hget1 (by simp))]
    rw [show List.filter (fun x : String × PvmVal => x.1 != "size_fraction")
      [("unknownFields", .ext (.byteString u)),
        ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)] =
      [("unknownFields", .ext (.byteString u)),
        ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)] from rfl]
    rw [pvm_runFast_aload pvmRrHooks, pvm_runFast_fload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := stepInstr_putfield_instance pvmRrHooks hget2 (by simp))]
    rw [show List.filter (fun x : String × PvmVal => x.1 != "corner_fraction")
      [("size_fraction", .f32 sf), ("unknownFields", .ext (.byteString u)),
        ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)] =
      [("size_fraction", .f32 sf), ("unknownFields", .ext (.byteString u)),
        ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)] from rfl]
    exact pvm_runFast_vreturn pvmRrHooks
  · exact jvmHeap_get?_set_self hget2

theorem roundRectangleProto_init_1_equiv (sf cf : Float32) (u : List UInt8) (mask : UInt32)
    (jh : JvmHeap PvmExt) (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsRr [])).2
    let sf' := if (mask &&& 1) != 0 then Float32.ofBits 0 else sf
    let cf' := if (mask &&& 2) != 0 then Float32.ofBits 0 else cf
    let u' := if (mask &&& 4) != 0 then [] else u
    ∃ endSt,
      runJvmRes pvmRrHooks 35 RoundRectangleProto_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf),
          (3, .ext (.byteString u)), (4, .i32 mask), (5, .null)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields sf' cf' (.ext (.byteString u')))) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance pvmClsRr [])).2
  have hget0 : jh0.get? selfAddr = some (.instance pvmClsRr []) := jvmHeap_get?_alloc_self jh _
  have hEmpty0 : jh0.getStatic? "okio/ByteString" "EMPTY" = none := by rw [pvm_getStatic_alloc]; exact hEmpty
  let sf' := if (mask &&& 1) != 0 then Float32.ofBits 0 else sf
  let cf' := if (mask &&& 2) != 0 then Float32.ofBits 0 else cf
  let u' := if (mask &&& 4) != 0 then [] else u
  let locs0 := (initPvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf),
    (3, .ext (.byteString u)), (4, .i32 mask), (5, .null)] jh0).locals
  have hBit1 : ∃ f1 locs1, f1 ≥ 28 ∧ locs1 0 = .heapRef selfAddr ∧ locs1 1 = .f32 sf' ∧
      locs1 2 = .f32 cf ∧ locs1 3 = .ext (.byteString u) ∧ locs1 4 = .i32 mask ∧
      runJvmResFast pvmRrHooks 35 RoundRectangleProto_init_1_prog 0 RoundRectangleProto_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf),
          (3, .ext (.byteString u)), (4, .i32 mask), (5, .null)] jh0) =
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_init_1_prog 6 (RoundRectangleProto_init_1_prog.drop 6)
        ⟨6, [], locs1, jh0, ()⟩ := by
    have hPre0 : runJvmResFast pvmRrHooks 35 RoundRectangleProto_init_1_prog 0 RoundRectangleProto_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .f32 sf), (2, .f32 cf),
          (3, .ext (.byteString u)), (4, .i32 mask), (5, .null)] jh0) =
        runJvmResFast pvmRrHooks 32 RoundRectangleProto_init_1_prog 3 (RoundRectangleProto_init_1_prog.drop 3)
          ⟨3, [.i32 (mask &&& 1)], locs0, jh0, ()⟩ := by
      dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_init_1_prog]
      rw [pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
      rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]; rfl
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun h1 => ?_) (fun h1 => ?_)
    · have hb1 : ((mask &&& 1) != 0) = true := by simp [bne, h1]
      refine ⟨29, setLocal locs0 1 (.f32 (Float32.ofBits 0)), by omega,
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [sf', hb1, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [RoundRectangleProto_init_1_prog, List.drop]
      rw [pvm_runFast_ifeq_fallthrough pvmRrHooks h1, pvm_runFast_fconst pvmRrHooks, pvm_runFast_fstore pvmRrHooks]
    · have hb1 : ((mask &&& 1) != 0) = false := by simp [bne, h1]
      refine ⟨31, locs0, by omega, by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [sf', hb1, locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [RoundRectangleProto_init_1_prog, List.drop]
      exact pvm_runFast_ifeq_branch pvmRrHooks h1
  obtain ⟨f1, locs1, hf1, hl10, hl11, hl12, hl13, hl14, hRun1⟩ := hBit1
  have hBit2 : ∃ f2 locs2, f2 ≥ 20 ∧ locs2 0 = .heapRef selfAddr ∧ locs2 1 = .f32 sf' ∧
      locs2 2 = .f32 cf' ∧ locs2 3 = .ext (.byteString u) ∧ locs2 4 = .i32 mask ∧
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_init_1_prog 6 (RoundRectangleProto_init_1_prog.drop 6)
        ⟨6, [], locs1, jh0, ()⟩ =
      runJvmResFast pvmRrHooks f2 RoundRectangleProto_init_1_prog 12 (RoundRectangleProto_init_1_prog.drop 12)
        ⟨12, [], locs2, jh0, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 20 := ⟨f1 - 20, by omega⟩
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun h2 => ?_) (fun h2 => ?_)
    · have hb2 : ((mask &&& 2) != 0) = true := by simp [bne, h2]
      refine ⟨g + 14, setLocal locs1 2 (.f32 (Float32.ofBits 0)), by omega,
        by simp [setLocal, hl10], by simp [setLocal, hl11], by simp [cf', hb2, setLocal],
        by simp [setLocal, hl13], by simp [setLocal, hl14], ?_⟩
      dsimp only [RoundRectangleProto_init_1_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl14, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      rw [pvm_runFast_ifeq_fallthrough pvmRrHooks h2, pvm_runFast_fconst pvmRrHooks, pvm_runFast_fstore pvmRrHooks]
    · have hb2 : ((mask &&& 2) != 0) = false := by simp [bne, h2]
      refine ⟨g + 16, locs1, by omega, hl10, hl11, by simp [cf', hb2, hl12], hl13, hl14, ?_⟩
      dsimp only [RoundRectangleProto_init_1_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl14, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      exact pvm_runFast_ifeq_branch pvmRrHooks h2
  obtain ⟨f2, locs2, hf2, hl20, hl21, hl22, hl23, hl24, hRun2⟩ := hBit2
  have hBit3 : ∃ f3 locs3, f3 ≥ 10 ∧ locs3 0 = .heapRef selfAddr ∧ locs3 1 = .f32 sf' ∧
      locs3 2 = .f32 cf' ∧ locs3 3 = .ext (.byteString u') ∧
      runJvmResFast pvmRrHooks f2 RoundRectangleProto_init_1_prog 12 (RoundRectangleProto_init_1_prog.drop 12)
        ⟨12, [], locs2, jh0, ()⟩ =
      runJvmResFast pvmRrHooks f3 RoundRectangleProto_init_1_prog 18 (RoundRectangleProto_init_1_prog.drop 18)
        ⟨18, [], locs3, jh0, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 10 := ⟨f2 - 10, by omega⟩
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 4) == 0))) (fun h4 => ?_) (fun h4 => ?_)
    · have hb4 : ((mask &&& 4) != 0) = true := by simp [bne, h4]
      refine ⟨g + 4, setLocal locs2 3 (.ext (.byteString [])), by omega,
        by simp [setLocal, hl20], by simp [setLocal, hl21], by simp [setLocal, hl22], by simp [u', hb4, setLocal], ?_⟩
      dsimp only [RoundRectangleProto_init_1_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl24, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      rw [pvm_runFast_ifeq_fallthrough pvmRrHooks h4]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hEmpty0 rfl)]
      exact pvm_runFast_astore pvmRrHooks
    · have hb4 : ((mask &&& 4) != 0) = false := by simp [bne, h4]
      refine ⟨g + 6, locs2, by omega, hl20, hl21, hl22, by simp [u', hb4, hl23], ?_⟩
      dsimp only [RoundRectangleProto_init_1_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl24, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      exact pvm_runFast_ifeq_branch pvmRrHooks h4
  obtain ⟨f3, locs3, hf3, hl30, hl31, hl32, hl33, hRun3⟩ := hBit3
  obtain ⟨g3, rfl⟩ : ∃ g3, f3 = g3 + 6 := ⟨f3 - 6, by omega⟩
  have hTail : runJvmResFast pvmRrHooks (g3 + 6) RoundRectangleProto_init_1_prog 18
      (RoundRectangleProto_init_1_prog.drop 18) ⟨18, [], locs3, jh0, ()⟩ =
      some (.unit, ⟨23, [], locs3,
        jh0.set selfAddr (.instance pvmClsRr (pvmMkRrProtoFields sf' cf' (.ext (.byteString u')))), ()⟩) := by
    dsimp only [RoundRectangleProto_init_1_prog, List.drop]
    rw [pvm_runFast_aload pvmRrHooks, hl30, pvm_runFast_fload pvmRrHooks, hl31]
    rw [pvm_runFast_fload pvmRrHooks, hl32, pvm_runFast_aload pvmRrHooks, hl33]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_init hget0)]
    exact pvm_runFast_vreturn pvmRrHooks
  jvm_to_fast
  · exact hRun1.trans (hRun2.trans (hRun3.trans hTail))
  · exact jvmHeap_get?_set_self hget0

theorem roundRectangleProto_init_2_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsRr [])).2
    ∃ endSt,
      runJvmRes pvmRrHooks 12 RoundRectangleProto_init_2_prog
        (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields (Float32.ofBits 0) (Float32.ofBits 0) (.ext (.byteString [])))) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance pvmClsRr [])).2
  have hget0 : jh0.get? selfAddr = some (.instance pvmClsRr []) := jvmHeap_get?_alloc_self jh _
  have hsp : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr pvmRrHooks
        (.invokespecial pvmClsRr "<init>"
          "(FFLokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .i32 7 :: .null :: .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 0) ::
          .heapRef selfAddr :: rest, locs, jh0, ()⟩ =
        .inl (some ⟨pc + 1, rest, locs,
          jh0.set selfAddr (.instance pvmClsRr
            (pvmMkRrProtoFields (Float32.ofBits 0) (Float32.ofBits 0) (.ext (.byteString [])))), ()⟩) := by
    intro pc rest locs
    have h1 : stepInstr pvmRrHooks
        (.invokespecial pvmClsRr "<init>"
          "(FFLokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .i32 7 :: .null :: .f32 (Float32.ofBits 0) :: .f32 (Float32.ofBits 0) ::
          .heapRef selfAddr :: rest, locs, jh0, ()⟩ =
        (if (match jh0.get? selfAddr with | some (.instance c _) => c == pvmClsRr | _ => false) && true then
          .inl (some ⟨pc + 1, rest, locs,
            jh0.set selfAddr (.instance pvmClsRr
              (pvmMkRrProtoFields (Float32.ofBits 0) (Float32.ofBits 0) (.ext (.byteString [])))), ()⟩)
        else .inr none) := rfl
    rw [h1, hget0]; rfl
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_init_2_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_fconst pvmRrHooks, pvm_runFast_fconst pvmRrHooks, pvm_runFast_aconstNull pvmRrHooks]
    rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_aconstNull pvmRrHooks]
    rw [pvm_runFast_step pvmRrHooks (hs := hsp)]
    exact pvm_runFast_vreturn pvmRrHooks
  · exact jvmHeap_get?_set_self hget0

theorem roundRectangleProto_getSize_fraction_equiv (selfAddr : Nat) (sf cf : Float32) (u : List UInt8)
    (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes pvmRrHooks 10 RoundRectangleProto_getSize_fraction_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.f32 sf, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_getSize_fraction_prog]
  rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl)]
  exact pvm_runFast_freturn pvmRrHooks

theorem roundRectangleProto_getCorner_fraction_equiv (selfAddr : Nat) (sf cf : Float32) (u : List UInt8)
    (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes pvmRrHooks 10 RoundRectangleProto_getCorner_fraction_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.f32 cf, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_getCorner_fraction_prog]
  rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl)]
  exact pvm_runFast_freturn pvmRrHooks

theorem roundRectangleProto_newBuilder_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers pvmRrHooks [] (fun _ _ => none) 10 RoundRectangleProto_newBuilder_prog
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) :=
  pvm_newBuilder_equiv pvmRrHooks rfl (fun _ => rfl) self jh

theorem roundRectangleProto_newBuilder_1_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    let exAddr := jh.objects.size
    ∃ endSt,
      runJvmResWithHandlers pvmRrHooks [] pvmNewBuilderThrowHook 10 RoundRectangleProto_newBuilder_1_prog
        (initPvmState [(0, self)] jh) = some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance pvmClsAssertionError [("detailMessage", .str pvmNewBuilderMsg)]) := by
  obtain ⟨endInner, hInner, hEx⟩ := roundRectangleProto_newBuilder_equiv self jh
  refine pvm_newBuilder_1_equiv pvmRrHooks pvmClsRr self jh endInner hEx ?_
  have h1 : pvmNewBuilderThrowHook ⟨1, [self], (initPvmState [(0, self)] jh).locals, jh, ()⟩
      (.invokevirtual pvmClsRr "newBuilder" "()Ljava/lang/Void;") =
      (match runJvmResWithHandlers pvmRrHooks [] (fun _ _ => none) 10 RoundRectangleProto_newBuilder_prog
          (initPvmState [(0, self)] jh) with
        | some (.thrown ex, eSt) => some (ex, eSt.jvmHeap, eSt.heap)
        | _ => none) := rfl
  rw [h1, hInner]

theorem roundRectangleProto_newBuilder_1_bridge_equiv (self : PvmVal) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes (pvmNewBuilder1BridgeHooks pvmClsRr) 10 RoundRectangleProto_newBuilder_1_prog
        (initPvmState [(0, self)] jh) = some (.null, endSt) :=
  pvm_newBuilder_1_bridge_equiv pvmClsRr self jh rfl

theorem roundRectangleProto_equals_same_ref (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes pvmRrHooks 10 RoundRectangleProto_equals_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh) = some (.i32 1, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_equals_prog]
  rw [pvm_runFast_aload pvmRrHooks, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_if_acmpne_fallthrough pvmRrHooks (by simp [JvmVal.refEq?])]
  rw [pvm_runFast_iconst pvmRrHooks]
  exact pvm_runFast_ireturn pvmRrHooks rfl

theorem roundRectangleProto_equals_null (selfAddr : Nat) (jh : JvmHeap PvmExt) :
    ∃ endSt,
      runJvmRes pvmRrHooks 15 RoundRectangleProto_equals_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh) = some (.i32 0, endSt) := by
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_equals_prog]
  rw [pvm_runFast_aload pvmRrHooks, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_if_acmpne_branch pvmRrHooks rfl]
  dsimp only [RoundRectangleProto_equals_prog, List.drop]
  rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_instanceof_null pvmRrHooks)]
  rw [pvm_runFast_ifne_fallthrough pvmRrHooks rfl, pvm_runFast_iconst pvmRrHooks]
  exact pvm_runFast_ireturn pvmRrHooks rfl

theorem roundRectangleProto_equals_distinct (a1 a2 : Nat) (hne : a1 ≠ a2)
    (sf1 sf2 cf1 cf2 : Float32) (u1 u2 : List UInt8) (h1 h2 : UInt32) (jh : JvmHeap PvmExt)
    (hget1 : jh.get? a1 =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf1), ("size_fraction", .f32 sf1),
         ("unknownFields", .ext (.byteString u1)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h1)]))
    (hget2 : jh.get? a2 =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf2), ("size_fraction", .f32 sf2),
         ("unknownFields", .ext (.byteString u2)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h2)])) :
    ∃ endSt,
      runJvmRes pvmRrHooks 55 RoundRectangleProto_equals_prog
        (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh) =
        some (.i32 (if (u1 == u2) && (sf1 == sf2) && (cf1 == cf2) then 1 else 0), endSt) := by
  have hneB : (a2 == a1) = false := beq_false_of_ne (Ne.symm hne)
  let locs := (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh).locals
  have hl0 : locs 0 = .heapRef a1 := by simp [locs, initPvmState, initJvmState, setLocal]
  have hl1 : locs 1 = .heapRef a2 := by simp [locs, initPvmState, initJvmState, setLocal]
  have hPre1 : runJvmResFast pvmRrHooks 55 RoundRectangleProto_equals_prog 0 RoundRectangleProto_equals_prog
      (initPvmState [(0, .heapRef a1), (1, .heapRef a2)] jh) =
      runJvmResFast pvmRrHooks 43 RoundRectangleProto_equals_prog 16 (RoundRectangleProto_equals_prog.drop 16)
        ⟨16, [.bool (u1 == u2)], locs, jh, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_equals_prog]
    rw [pvm_runFast_aload pvmRrHooks, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_if_acmpne_branch pvmRrHooks (by simp [JvmVal.refEq?, hneB])]
    dsimp only [RoundRectangleProto_equals_prog, List.drop]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_instanceof_inst pvmRrHooks (b := true) hget2 rfl)]
    rw [pvm_runFast_ifne_branch pvmRrHooks rfl]
    dsimp only [RoundRectangleProto_equals_prog, List.drop]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_unknownFields hget1 rfl)]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_checkcast_inst pvmRrHooks hget2 rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_unknownFields hget2 rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_areEqual_bs pvmRrHooks rfl)]; rfl
  refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (u1 == u2))) (fun hu => ?_) (fun hu => ?_)
  · rw [hu]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast; rw [hPre1]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
    rw [pvm_runFast_ifne_bool_fallthrough pvmRrHooks hu, pvm_runFast_iconst pvmRrHooks]
    exact pvm_runFast_ireturn pvmRrHooks rfl
  · have hPre2 : runJvmResFast pvmRrHooks 43 RoundRectangleProto_equals_prog 16
        (RoundRectangleProto_equals_prog.drop 16) ⟨16, [.bool (u1 == u2)], locs, jh, ()⟩ =
        runJvmResFast pvmRrHooks 36 RoundRectangleProto_equals_prog 25 (RoundRectangleProto_equals_prog.drop 25)
          ⟨25, [.i32 (pvmFcmpg sf1 sf2)], locs, jh, ()⟩ := by
      dsimp only [RoundRectangleProto_equals_prog, List.drop]
      rw [pvm_runFast_ifne_bool_branch pvmRrHooks hu]
      dsimp only [RoundRectangleProto_equals_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl0]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget1 rfl)]
      rw [pvm_runFast_aload pvmRrHooks, hl1]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_checkcast_inst pvmRrHooks hget2 rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget2 rfl)]
      exact pvm_runFast_fcmpg pvmRrHooks
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (sf1 == sf2))) (fun hsf => ?_) (fun hsf => ?_)
    · have hcmp : (pvmFcmpg sf1 sf2 == 0) = false := by rw [pvmFcmpg_eq_zero_iff, hsf]
      rw [hu, hsf]; simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast; rw [hPre1, hPre2]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
      rw [pvm_runFast_ifne_branch pvmRrHooks hcmp]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
      rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_ifne_fallthrough pvmRrHooks rfl, pvm_runFast_iconst pvmRrHooks]
      exact pvm_runFast_ireturn pvmRrHooks rfl
    · have hcmp : (pvmFcmpg sf1 sf2 == 0) = true := by rw [pvmFcmpg_eq_zero_iff, hsf]
      have hPre3 : runJvmResFast pvmRrHooks 36 RoundRectangleProto_equals_prog 25
          (RoundRectangleProto_equals_prog.drop 25) ⟨25, [.i32 (pvmFcmpg sf1 sf2)], locs, jh, ()⟩ =
          runJvmResFast pvmRrHooks 26 RoundRectangleProto_equals_prog 38 (RoundRectangleProto_equals_prog.drop 38)
            ⟨38, [.i32 (pvmFcmpg cf1 cf2)], locs, jh, ()⟩ := by
        dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_ifne_fallthrough pvmRrHooks hcmp, pvm_runFast_iconst pvmRrHooks, pvm_runFast_goto pvmRrHooks]
        dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_ifne_branch pvmRrHooks rfl]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_aload pvmRrHooks, hl0]
        rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget1 rfl)]
        rw [pvm_runFast_aload pvmRrHooks, hl1]
        rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_checkcast_inst pvmRrHooks hget2 rfl)]
        rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget2 rfl)]
        exact pvm_runFast_fcmpg pvmRrHooks
      refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (cf1 == cf2))) (fun hcf => ?_) (fun hcf => ?_)
      · have hcmp2 : (pvmFcmpg cf1 cf2 == 0) = false := by rw [pvmFcmpg_eq_zero_iff, hcf]
        rw [hu, hsf, hcf]; simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        jvm_to_fast; rw [hPre1, hPre2, hPre3]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_ifne_branch pvmRrHooks hcmp2]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_ifne_fallthrough pvmRrHooks rfl, pvm_runFast_iconst pvmRrHooks]
        exact pvm_runFast_ireturn pvmRrHooks rfl
      · have hcmp2 : (pvmFcmpg cf1 cf2 == 0) = true := by rw [pvmFcmpg_eq_zero_iff, hcf]
        rw [hu, hsf, hcf]; simp only [Bool.true_and, ↓reduceIte]
        jvm_to_fast; rw [hPre1, hPre2, hPre3]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_ifne_fallthrough pvmRrHooks hcmp2, pvm_runFast_iconst pvmRrHooks, pvm_runFast_goto pvmRrHooks]
        dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_ifne_branch pvmRrHooks rfl]; dsimp only [RoundRectangleProto_equals_prog, List.drop]
        rw [pvm_runFast_iconst pvmRrHooks]; exact pvm_runFast_ireturn pvmRrHooks rfl

theorem roundRectangleProto_hashCode_cached (selfAddr : Nat) (sf cf : Float32) (u : List UInt8)
    (cached : UInt32) (hne : cached ≠ 0) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 cached)])) :
    ∃ endSt,
      runJvmRes pvmRrHooks 15 RoundRectangleProto_hashCode_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 cached, endSt) ∧
      endSt.jvmHeap = jh := by
  have hneB : (cached == 0) = false := beq_false_of_ne hne
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_hashCode_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl)]
    rw [pvm_runFast_istore pvmRrHooks, pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ifne_branch pvmRrHooks hneB]; dsimp only [RoundRectangleProto_hashCode_prog, List.drop]
    rw [pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    exact pvm_runFast_ireturn pvmRrHooks rfl
  · rfl

theorem roundRectangleProto_hashCode_uncached (selfAddr : Nat) (sf cf : Float32) (u : List UInt8)
    (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 0)])) :
    let expected := (pvmByteStringHash u * 37 + pvmFloatHash sf) * 37 + pvmFloatHash cf
    ∃ endSt,
      runJvmRes pvmRrHooks 35 RoundRectangleProto_hashCode_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsRr
          [("hashCode", .i32 expected), ("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
           ("unknownFields", .ext (.byteString u)), ("adapter", .ext (.protoAdapter .roundRectangle))]) := by
  dsimp only
  let expected := (pvmByteStringHash u * 37 + pvmFloatHash sf) * 37 + pvmFloatHash cf
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_hashCode_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl)]
    rw [pvm_runFast_istore pvmRrHooks, pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ifne_fallthrough pvmRrHooks rfl, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_unknownFields hget rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_byteString_hashCode pvmRrHooks (fun _ => rfl))]
    rw [pvm_runFast_istore pvmRrHooks, pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_imul pvmRrHooks, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_hashCode pvmRrHooks (fun _ => rfl))]
    rw [pvm_runFast_iadd pvmRrHooks, pvm_runFast_istore pvmRrHooks, pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_imul pvmRrHooks, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_hashCode pvmRrHooks (fun _ => rfl))]
    rw [pvm_runFast_iadd pvmRrHooks, pvm_runFast_istore pvmRrHooks]
    rw [pvm_runFast_aload pvmRrHooks, pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := stepInstr_putfield_instance pvmRrHooks hget (by simp))]
    rw [pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    exact pvm_runFast_ireturn pvmRrHooks rfl
  · simpa [narrowForFieldDesc, expected] using jvmHeap_get?_set_self hget

theorem roundRectangleProto_toString_equiv (fmt : Float32 → String) (selfAddr : Nat)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)])) :
    ∃ endSt,
      runJvmRes (pvmRrHooks fmt) 45 RoundRectangleProto_toString_prog
        (initPvmState [(0, .heapRef selfAddr)] jh) =
        some (.str ("RoundRectangleProto{size_fraction=" ++ fmt sf ++ ", corner_fraction=" ++ fmt cf ++ "}"), endSt) := by
  have hltSelf : selfAddr < jh.objects.size := jvmHeap_get?_some_lt hget
  let arrAddr := jh.objects.size
  let jh1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
  let listAddr := jh1.objects.size
  let jh2 := (jh1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])).2
  have hgetArr1 : jh1.get? arrAddr = some (.objArray "java/lang/Object" #[]) := jvmHeap_get?_alloc_self jh _
  have hgetArr2 : jh2.get? arrAddr = some (.objArray "java/lang/Object" #[]) :=
    jvmHeap_get?_alloc_old jh1 _ (by simp [arrAddr, jh1, JvmHeap.alloc]) |>.trans hgetArr1
  have hgetList2 : jh2.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
    jvmHeap_get?_alloc_self jh1 _
  have hgetSelf1 : jh1.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]) :=
    (jvmHeap_get?_alloc_old jh _ hltSelf).trans hget
  have hgetSelf2 : jh2.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]) :=
    (jvmHeap_get?_alloc_old jh1 _ (by simp [jh1, JvmHeap.alloc]; omega)).trans hgetSelf1
  let item1 := "size_fraction=" ++ fmt sf
  let item2 := "corner_fraction=" ++ fmt cf
  let jh3 := jh2.set arrAddr (.objArray "java/lang/Object" #[.str item1])
  have hneListArr : listAddr ≠ arrAddr := by simp [listAddr, arrAddr, jh1, JvmHeap.alloc]
  have hneSelfArr : selfAddr ≠ arrAddr := Nat.ne_of_lt hltSelf
  have hgetArr3 : jh3.get? arrAddr = some (.objArray "java/lang/Object" #[.str item1]) :=
    jvmHeap_get?_set_self hgetArr2
  have hgetList3 : jh3.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
    (jvmHeap_get?_set_ne jh2 _ hneListArr).trans hgetList2
  have hgetSelf3 : jh3.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]) :=
    (jvmHeap_get?_set_ne jh2 _ hneSelfArr).trans hgetSelf2
  let jh4 := jh3.set arrAddr (.objArray "java/lang/Object" #[.str item1, .str item2])
  have hgetArr4 : jh4.get? arrAddr = some (.objArray "java/lang/Object" #[.str item1, .str item2]) :=
    jvmHeap_get?_set_self hgetArr3
  have hgetList4 : jh4.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
    (jvmHeap_get?_set_ne jh3 _ hneListArr).trans hgetList3
  have hconcat1 : ∀ {pc : Nat} {locs : Nat → PvmVal}, stepInstr (pvmRrHooks fmt)
      (.invokedynamic "makeConcatWithConstants" "size_fraction=\x01" "(F)Ljava/lang/String;")
      ⟨pc, [.f32 sf, .heapRef listAddr], locs, jh2, ()⟩ =
      .inl (some ⟨pc + 1, [.str item1, .heapRef listAddr], locs, jh2, ()⟩) := by
    intro pc locs
    have hev : evalMakeConcatWithConstants "size_fraction=\x01" "(F)Ljava/lang/String;"
        [.f32 sf, .heapRef listAddr] ((pvmRrHooks fmt).formatConcatArgExt jh2 ()) =
        some (item1, [.heapRef listAddr]) := by
      have hraw : evalMakeConcatWithConstants "size_fraction=\x01" "(F)Ljava/lang/String;"
          [.f32 sf, .heapRef listAddr] ((pvmRrHooks fmt).formatConcatArgExt jh2 ()) =
          some (pvmFoldCharsAppend "size_fraction=".toList (fmt sf ++ ""), [.heapRef listAddr]) := rfl
      rw [hraw, pvmFoldCharsAppend_eq]
      simp only [String.ofList_toList, String.append_empty, item1]
    unfold stepInstr; dsimp only; rw [hev]; rfl
  have hconcat2 : ∀ {pc : Nat} {locs : Nat → PvmVal}, stepInstr (pvmRrHooks fmt)
      (.invokedynamic "makeConcatWithConstants" "corner_fraction=\x01" "(F)Ljava/lang/String;")
      ⟨pc, [.f32 cf, .heapRef listAddr], locs, jh3, ()⟩ =
      .inl (some ⟨pc + 1, [.str item2, .heapRef listAddr], locs, jh3, ()⟩) := by
    intro pc locs
    have hev : evalMakeConcatWithConstants "corner_fraction=\x01" "(F)Ljava/lang/String;"
        [.f32 cf, .heapRef listAddr] ((pvmRrHooks fmt).formatConcatArgExt jh3 ()) =
        some (item2, [.heapRef listAddr]) := by
      have hraw : evalMakeConcatWithConstants "corner_fraction=\x01" "(F)Ljava/lang/String;"
          [.f32 cf, .heapRef listAddr] ((pvmRrHooks fmt).formatConcatArgExt jh3 ()) =
          some (pvmFoldCharsAppend "corner_fraction=".toList (fmt cf ++ ""), [.heapRef listAddr]) := rfl
      rw [hraw, pvmFoldCharsAppend_eq]
      simp only [String.ofList_toList, String.append_empty, item2]
    unfold stepInstr; dsimp only; rw [hev]; rfl
  have hjoin : pvmJoinStrings? #[.str item1, .str item2].toList ", " "RoundRectangleProto{" "}" =
      some ("RoundRectangleProto{size_fraction=" ++ fmt sf ++ ", corner_fraction=" ++ fmt cf ++ "}") := by
    change some ("RoundRectangleProto{" ++ (("size_fraction=" ++ fmt sf) ++ ", " ++ ("corner_fraction=" ++ fmt cf)) ++ "}") = _
    simp only [String.append_assoc]
    rfl
  jvm_to_fast
  dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_toString_prog]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_newArrayList (pvmRrHooks fmt) rfl)]
  rw [pvm_runFast_dup_allocRef (pvmRrHooks fmt)]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_arrayList_init (pvmRrHooks fmt))]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_checkcast_inst (pvmRrHooks fmt) hgetList2 rfl)]
  rw [pvm_runFast_astore (pvmRrHooks fmt), pvm_runFast_aload (pvmRrHooks fmt)]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_checkcast_inst (pvmRrHooks fmt) hgetList2 rfl)]
  rw [pvm_runFast_aload (pvmRrHooks fmt)]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_getfield_exact (pvmRrHooks fmt) hgetSelf2 rfl)]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := hconcat1)]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_arrayList_add (pvmRrHooks fmt) hgetList2 hgetArr2)]
  rw [show (#[] : Array PvmVal).push (.str item1) = #[.str item1] from rfl]
  rw [pvm_runFast_pop_i32 (pvmRrHooks fmt), pvm_runFast_aload (pvmRrHooks fmt)]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_checkcast_inst (pvmRrHooks fmt) hgetList3 rfl)]
  rw [pvm_runFast_aload (pvmRrHooks fmt)]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_getfield_exact (pvmRrHooks fmt) hgetSelf3 rfl)]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := hconcat2)]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_arrayList_add (pvmRrHooks fmt) hgetList3 hgetArr3)]
  rw [show (#[.str item1] : Array PvmVal).push (.str item2) = #[.str item1, .str item2] from rfl]
  rw [pvm_runFast_pop_i32 (pvmRrHooks fmt), pvm_runFast_aload (pvmRrHooks fmt)]; conv => lhs; arg 6; arg 2; simp [setLocal]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_checkcast_inst (pvmRrHooks fmt) hgetList4 rfl)]
  rw [pvm_runFast_ldcStr (pvmRrHooks fmt), pvm_runFast_checkcast_str_val (pvmRrHooks fmt) rfl rfl]
  rw [pvm_runFast_ldcStr (pvmRrHooks fmt), pvm_runFast_checkcast_str_val (pvmRrHooks fmt) rfl rfl]
  rw [pvm_runFast_ldcStr (pvmRrHooks fmt), pvm_runFast_checkcast_str_val (pvmRrHooks fmt) rfl rfl]
  rw [pvm_runFast_iconst (pvmRrHooks fmt), pvm_runFast_aconstNull (pvmRrHooks fmt), pvm_runFast_aconstNull (pvmRrHooks fmt)]
  rw [pvm_runFast_iconst (pvmRrHooks fmt), pvm_runFast_aconstNull (pvmRrHooks fmt)]
  rw [pvm_runFast_step (pvmRrHooks fmt) (hs := pvm_step_joinToString (pvmRrHooks fmt) (fun _ => rfl) hgetList4 hgetArr4 hjoin)]
  exact pvm_runFast_areturn (pvmRrHooks fmt)

theorem roundRectangleProto_copy_equiv (self : PvmVal) (sf cf : Float32) (u : List UInt8)
    (jh : JvmHeap PvmExt) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmRrHooks 15 RoundRectangleProto_copy_prog
        (initPvmState [(0, self), (1, .f32 sf), (2, .f32 cf), (3, .ext (.byteString u))] jh) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString u)))) := by
  dsimp only
  let newAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance pvmClsRr [])).2
  have hget0 : jh0.get? newAddr = some (.instance pvmClsRr []) := jvmHeap_get?_alloc_self jh _
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_copy_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_newClass_inst pvmRrHooks rfl rfl rfl, pvm_runFast_dup_ref pvmRrHooks]
    rw [pvm_runFast_fload pvmRrHooks, pvm_runFast_fload pvmRrHooks, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_init hget0)]
    exact pvm_runFast_areturn pvmRrHooks
  · exact jvmHeap_get?_set_self hget0

theorem roundRectangleProto_copy_default_equiv (selfAddr : Nat)
    (origSf argSf origCf argCf : Float32) (origU argU : List UInt8) (h mask : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? selfAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 origCf), ("size_fraction", .f32 origSf),
         ("unknownFields", .ext (.byteString origU)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)])) :
    let newAddr := jh.objects.size
    let sf' := if (mask &&& 1) != 0 then origSf else argSf
    let cf' := if (mask &&& 2) != 0 then origCf else argCf
    let u' := if (mask &&& 4) != 0 then origU else argU
    ∃ endSt,
      runJvmRes pvmRrHooks 35 RoundRectangleProto_copy_default_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf),
          (3, .ext (.byteString argU)), (4, .i32 mask), (5, .null)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields sf' cf' (.ext (.byteString u')))) := by
  dsimp only
  let sf' := if (mask &&& 1) != 0 then origSf else argSf
  let cf' := if (mask &&& 2) != 0 then origCf else argCf
  let u' := if (mask &&& 4) != 0 then origU else argU
  let locs0 := (initPvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf),
    (3, .ext (.byteString argU)), (4, .i32 mask), (5, .null)] jh).locals
  have hBit1 : ∃ f1 locs1, f1 ≥ 28 ∧ locs1 0 = .heapRef selfAddr ∧ locs1 1 = .f32 sf' ∧
      locs1 2 = .f32 argCf ∧ locs1 3 = .ext (.byteString argU) ∧ locs1 4 = .i32 mask ∧
      runJvmResFast pvmRrHooks 35 RoundRectangleProto_copy_default_prog 0 RoundRectangleProto_copy_default_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf),
          (3, .ext (.byteString argU)), (4, .i32 mask), (5, .null)] jh) =
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_copy_default_prog 7 (RoundRectangleProto_copy_default_prog.drop 7)
        ⟨7, [], locs1, jh, ()⟩ := by
    have hPre0 : runJvmResFast pvmRrHooks 35 RoundRectangleProto_copy_default_prog 0 RoundRectangleProto_copy_default_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .f32 argSf), (2, .f32 argCf),
          (3, .ext (.byteString argU)), (4, .i32 mask), (5, .null)] jh) =
        runJvmResFast pvmRrHooks 32 RoundRectangleProto_copy_default_prog 3 (RoundRectangleProto_copy_default_prog.drop 3)
          ⟨3, [.i32 (mask &&& 1)], locs0, jh, ()⟩ := by
      dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_copy_default_prog]
      rw [pvm_runFast_iload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
      rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]; rfl
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 1) == 0))) (fun h1 => ?_) (fun h1 => ?_)
    · have hb1 : ((mask &&& 1) != 0) = true := by simp [bne, h1]
      refine ⟨28, setLocal locs0 1 (.f32 origSf), by omega,
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [sf', hb1, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [RoundRectangleProto_copy_default_prog, List.drop]
      rw [pvm_runFast_ifeq_fallthrough pvmRrHooks h1, pvm_runFast_aload pvmRrHooks]
      have hl0 : locs0 0 = .heapRef selfAddr := by simp [locs0, initPvmState, initJvmState, setLocal]
      rw [hl0, pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl), pvm_runFast_fstore pvmRrHooks]
    · have hb1 : ((mask &&& 1) != 0) = false := by simp [bne, h1]
      refine ⟨31, locs0, by omega, by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [sf', hb1, locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], by simp [locs0, initPvmState, initJvmState, setLocal],
        by simp [locs0, initPvmState, initJvmState, setLocal], ?_⟩
      rw [hPre0]; dsimp only [RoundRectangleProto_copy_default_prog, List.drop]
      exact pvm_runFast_ifeq_branch pvmRrHooks h1
  obtain ⟨f1, locs1, hf1, hl10, hl11, hl12, hl13, hl14, hRun1⟩ := hBit1
  have hBit2 : ∃ f2 locs2, f2 ≥ 20 ∧ locs2 0 = .heapRef selfAddr ∧ locs2 1 = .f32 sf' ∧
      locs2 2 = .f32 cf' ∧ locs2 3 = .ext (.byteString argU) ∧ locs2 4 = .i32 mask ∧
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_copy_default_prog 7 (RoundRectangleProto_copy_default_prog.drop 7)
        ⟨7, [], locs1, jh, ()⟩ =
      runJvmResFast pvmRrHooks f2 RoundRectangleProto_copy_default_prog 14 (RoundRectangleProto_copy_default_prog.drop 14)
        ⟨14, [], locs2, jh, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 20 := ⟨f1 - 20, by omega⟩
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 2) == 0))) (fun h2 => ?_) (fun h2 => ?_)
    · have hb2 : ((mask &&& 2) != 0) = true := by simp [bne, h2]
      refine ⟨g + 13, setLocal locs1 2 (.f32 origCf), by omega,
        by simp [setLocal, hl10], by simp [setLocal, hl11], by simp [cf', hb2, setLocal],
        by simp [setLocal, hl13], by simp [setLocal, hl14], ?_⟩
      dsimp only [RoundRectangleProto_copy_default_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl14, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      rw [pvm_runFast_ifeq_fallthrough pvmRrHooks h2, pvm_runFast_aload pvmRrHooks, hl10]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getfield_exact pvmRrHooks hget rfl), pvm_runFast_fstore pvmRrHooks]
    · have hb2 : ((mask &&& 2) != 0) = false := by simp [bne, h2]
      refine ⟨g + 16, locs1, by omega, hl10, hl11, by simp [cf', hb2, hl12], hl13, hl14, ?_⟩
      dsimp only [RoundRectangleProto_copy_default_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl14, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      exact pvm_runFast_ifeq_branch pvmRrHooks h2
  obtain ⟨f2, locs2, hf2, hl20, hl21, hl22, hl23, hl24, hRun2⟩ := hBit2
  have hBit3 : ∃ f3 locs3, f3 ≥ 10 ∧ locs3 0 = .heapRef selfAddr ∧ locs3 1 = .f32 sf' ∧
      locs3 2 = .f32 cf' ∧ locs3 3 = .ext (.byteString u') ∧
      runJvmResFast pvmRrHooks f2 RoundRectangleProto_copy_default_prog 14 (RoundRectangleProto_copy_default_prog.drop 14)
        ⟨14, [], locs2, jh, ()⟩ =
      runJvmResFast pvmRrHooks f3 RoundRectangleProto_copy_default_prog 21 (RoundRectangleProto_copy_default_prog.drop 21)
        ⟨21, [], locs3, jh, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f2 = g + 10 := ⟨f2 - 10, by omega⟩
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true ((mask &&& 4) == 0))) (fun h4 => ?_) (fun h4 => ?_)
    · have hb4 : ((mask &&& 4) != 0) = true := by simp [bne, h4]
      refine ⟨g + 3, setLocal locs2 3 (.ext (.byteString origU)), by omega,
        by simp [setLocal, hl20], by simp [setLocal, hl21], by simp [setLocal, hl22], by simp [u', hb4, setLocal], ?_⟩
      dsimp only [RoundRectangleProto_copy_default_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl24, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      rw [pvm_runFast_ifeq_fallthrough pvmRrHooks h4, pvm_runFast_aload pvmRrHooks, hl20]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_unknownFields hget rfl)]
      exact pvm_runFast_astore pvmRrHooks
    · have hb4 : ((mask &&& 4) != 0) = false := by simp [bne, h4]
      refine ⟨g + 6, locs2, by omega, hl20, hl21, hl22, by simp [u', hb4, hl23], ?_⟩
      dsimp only [RoundRectangleProto_copy_default_prog, List.drop]
      rw [pvm_runFast_iload pvmRrHooks, hl24, pvm_runFast_iconst pvmRrHooks, pvm_runFast_iand pvmRrHooks]
      exact pvm_runFast_ifeq_branch pvmRrHooks h4
  obtain ⟨f3, locs3, hf3, hl30, hl31, hl32, hl33, hRun3⟩ := hBit3
  obtain ⟨g3, rfl⟩ : ∃ g3, f3 = g3 + 6 := ⟨f3 - 6, by omega⟩
  have hTail : runJvmResFast pvmRrHooks (g3 + 6) RoundRectangleProto_copy_default_prog 21
      (RoundRectangleProto_copy_default_prog.drop 21) ⟨21, [], locs3, jh, ()⟩ =
      some (.heapRef jh.objects.size, ⟨26, [.heapRef jh.objects.size], locs3,
        (jh.alloc (.instance pvmClsRr (pvmMkRrProtoFields sf' cf' (.ext (.byteString u'))))).2, ()⟩) := by
    dsimp only [RoundRectangleProto_copy_default_prog, List.drop]
    rw [pvm_runFast_aload pvmRrHooks, hl30, pvm_runFast_fload pvmRrHooks, hl31]
    rw [pvm_runFast_fload pvmRrHooks, hl32, pvm_runFast_aload pvmRrHooks, hl33]
    rw [pvm_runFast_step pvmRrHooks (hs := rfl)]
    exact pvm_runFast_areturn pvmRrHooks
  jvm_to_fast
  · exact hRun1.trans (hRun2.trans (hRun3.trans hTail))
  · exact jvmHeap_get?_alloc_self jh _

theorem roundRectangleProto_clinit_equiv (jh : JvmHeap PvmExt)
    (hEnc : jh.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none)
    (hSyn : jh.getStatic? "com/squareup/wire/Syntax" "PROTO_3" = none) :
    let compAddr := jh.objects.size
    let adapterAddr := jh.objects.size + 1
    ∃ endSt,
      runJvmRes pvmRrHooks 30 RoundRectangleProto_clinit_prog (initPvmState [] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pvmClsRr "Companion" = some (.heapRef compAddr) ∧
      endSt.jvmHeap.getStatic? pvmClsRr "ADAPTER" = some (.heapRef adapterAddr) ∧
      endSt.jvmHeap.get? adapterAddr =
        some (.instance pvmClsRrAdapter
          [("fieldEncoding", .ext (.fieldEncoding .lengthDelimited)),
           ("type", .ext (.kClass pvmClsRr)),
           ("typeUrl", .str "type.googleapis.com/RoundRectangleProto"),
           ("syntax", .ext (.protoSyntax .proto3)),
           ("identity", .null),
           ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/shapes.proto")]) := by
  refine pvm_clinit_equiv pvmRrHooks pvmClsRr pvmClsRrComp pvmClsRrAdapter
    "type.googleapis.com/RoundRectangleProto"
    "com/alexvanyo/composelife/preferences/proto/shapes.proto"
    rfl rfl rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl jh hEnc hSyn ?_ ?_ rfl rfl
  · intro pc rest locs
    have hg : (jh.alloc (.instance pvmClsRrComp [])).2.get? jh.objects.size = some (.instance pvmClsRrComp []) :=
      jvmHeap_get?_alloc_self jh _
    have h1 : stepInstr pvmRrHooks
        (.invokespecial pvmClsRrComp "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsRrComp [])).2, ()⟩ =
        (if (match (jh.alloc (.instance pvmClsRrComp [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsRrComp | _ => false) then
          .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance pvmClsRrComp [])).2, ()⟩) else .inr none) := rfl
    rw [h1, hg]; rfl
  · intro jh1 jh2 adAddr jh3 adObj pc rest locs
    have hg : jh3.get? adAddr = some (.instance pvmClsRrAdapter []) := jvmHeap_get?_alloc_self jh2 _
    have h1 : stepInstr pvmRrHooks
        (.invokespecial pvmClsRrAdapter "<init>"
          "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V")
        ⟨pc, .ext (.protoSyntax .proto3) :: .ext (.kClass pvmClsRr) :: .ext (.fieldEncoding .lengthDelimited) ::
          .heapRef adAddr :: rest, locs, jh3, ()⟩ =
        (if (match jh3.get? adAddr with | some (.instance c _) => c == pvmClsRrAdapter | _ => false) then
          .inl (some ⟨pc + 1, rest, locs, jh3.set adAddr adObj, ()⟩) else .inr none) := rfl
    rw [h1, hg]; rfl

theorem roundRectangleProto_companion_init_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsRrComp [])).2
    ∃ endSt,
      runJvmRes pvmRrHooks 10 RoundRectangleProto_Companion_init_prog
        (initPvmState [(0, .heapRef selfAddr)] jh0) = some (.unit, endSt) :=
  pvm_companion_init_equiv pvmRrHooks pvmClsRrComp (fun _ => rfl) jh

theorem roundRectangleProto_companion_init_1_equiv (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsRrComp [])).2
    ∃ endSt,
      runJvmRes pvmRrHooks 10 RoundRectangleProto_Companion_init_1_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .null)] jh0) = some (.unit, endSt) := by
  refine pvm_companion_init_1_equiv pvmRrHooks pvmClsRrComp jh ?_
  intro pc rest locs
  have hg : (jh.alloc (.instance pvmClsRrComp [])).2.get? jh.objects.size = some (.instance pvmClsRrComp []) :=
    jvmHeap_get?_alloc_self jh _
  have h1 : stepInstr pvmRrHooks (.invokespecial pvmClsRrComp "<init>" "()V")
      ⟨pc, .heapRef jh.objects.size :: rest, locs, (jh.alloc (.instance pvmClsRrComp [])).2, ()⟩ =
      (if (match (jh.alloc (.instance pvmClsRrComp [])).2.get? jh.objects.size with | some (.instance c _) => c == pvmClsRrComp | _ => false) then
        .inl (some ⟨pc + 1, rest, locs, (jh.alloc (.instance pvmClsRrComp [])).2, ()⟩) else .inr none) := rfl
  rw [h1, hg]; rfl

theorem roundRectangleProto_adapter_init_equiv (enc : PvmFieldEncoding) (kCls : String)
    (syn : PvmSyntax) (jh : JvmHeap PvmExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance pvmClsRrAdapter [])).2
    ∃ endSt,
      runJvmRes pvmRrHooks 15 RoundRectangleProto_Companion_ADAPTER_1_init_prog
        (initPvmState [(0, .heapRef selfAddr), (1, .ext (.fieldEncoding enc)),
          (2, .ext (.kClass kCls)), (3, .ext (.protoSyntax syn))] jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance pvmClsRrAdapter
          [("fieldEncoding", .ext (.fieldEncoding enc)), ("type", .ext (.kClass kCls)),
           ("typeUrl", .str "type.googleapis.com/RoundRectangleProto"),
           ("syntax", .ext (.protoSyntax syn)), ("identity", .null),
           ("sourceFile", .str "com/alexvanyo/composelife/preferences/proto/shapes.proto")]) :=
  pvm_adapter_init_equiv pvmRrHooks pvmClsRrAdapter
    "type.googleapis.com/RoundRectangleProto"
    "com/alexvanyo/composelife/preferences/proto/shapes.proto"
    (fun _ => rfl) rfl enc kCls syn jh

theorem roundRectangleProto_adapter_encodedSize_equiv (self : PvmVal) (msgAddr : Nat)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none) :
    let expected := UInt32.ofNat u.length +
      (if pvmFloat32Eq sf (Float32.ofBits 0) then 0 else pvmFloatSizeWithTag 1 sf) +
      (if pvmFloat32Eq cf (Float32.ofBits 0) then 0 else pvmFloatSizeWithTag 2 cf)
    ∃ endSt,
      runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) ∧
      endSt.jvmHeap = jh := by
  dsimp only
  let sz0 : UInt32 := UInt32.ofNat u.length
  let sz1 : UInt32 := sz0 + (if pvmFloat32Eq sf (Float32.ofBits 0) then 0 else pvmFloatSizeWithTag 1 sf)
  let sz2 : UInt32 := sz1 + (if pvmFloat32Eq cf (Float32.ofBits 0) then 0 else pvmFloatSizeWithTag 2 cf)
  let locs0 := setLocal (initPvmState [(0, self), (1, .heapRef msgAddr)] jh).locals 2 (.i32 sz0)
  have hPre : runJvmResFast pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 0
      RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog
      (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) =
      runJvmResFast pvmRrHooks 43 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 7
        (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 7) ⟨7, [], locs0, jh, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_unknownFields hget rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_byteString_size pvmRrHooks (fun _ => rfl))]
    rw [pvm_runFast_istore pvmRrHooks]; rfl
  have hStage1 : ∃ f1 locs1, f1 ≥ 25 ∧ locs1 1 = .heapRef msgAddr ∧ locs1 2 = .i32 sz1 ∧
      runJvmResFast pvmRrHooks 43 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 7
        (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 7) ⟨7, [], locs0, jh, ()⟩ =
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 23
        (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 23) ⟨23, [], locs1, jh, ()⟩ := by
    have hl01 : locs0 1 = .heapRef msgAddr := by simp [locs0, initPvmState, initJvmState, setLocal]
    have hl02 : locs0 2 = .i32 sz0 := by simp [locs0, setLocal]
    have hCmp1 : runJvmResFast pvmRrHooks 43 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 7
        (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 7) ⟨7, [], locs0, jh, ()⟩ =
        runJvmResFast pvmRrHooks 37 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 13
          (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 13)
          ⟨13, [.bool (pvmFloat32Eq sf (Float32.ofBits 0))], locs0, jh, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl01]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getSize_fraction hget rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_fconst pvmRrHooks]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_float_equals pvmRrHooks (fun _ => rfl))
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (pvmFloat32Eq sf (Float32.ofBits 0)))) (fun hsf => ?_) (fun hsf => ?_)
    · refine ⟨27, setLocal locs0 2 (.i32 (sz0 + pvmFloatSizeWithTag 1 sf)), by omega,
        by simp [setLocal, hl01], by simp [sz1, hsf, setLocal], ?_⟩
      rw [hCmp1]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough pvmRrHooks hsf, pvm_runFast_iload pvmRrHooks, hl02]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt rfl)]
      rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_aload pvmRrHooks, hl01]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getSize_fraction hget rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_adapter_encodedSizeFloat pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_iadd pvmRrHooks, pvm_runFast_istore pvmRrHooks]
    · refine ⟨36, locs0, by omega, hl01, by simp [sz1, hsf, hl02], ?_⟩
      rw [hCmp1]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
      exact pvm_runFast_ifne_bool_branch pvmRrHooks hsf
  obtain ⟨f1, locs1, hf1, hl11, hl12, hRun1⟩ := hStage1
  have hStage2 : ∃ f2 locs2, f2 ≥ 5 ∧ locs2 2 = .i32 sz2 ∧
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 23
        (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 23) ⟨23, [], locs1, jh, ()⟩ =
      runJvmResFast pvmRrHooks f2 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 39
        (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 39) ⟨39, [], locs2, jh, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 25 := ⟨f1 - 25, by omega⟩
    have hCmp2 : runJvmResFast pvmRrHooks (g + 25) RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 23
        (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 23) ⟨23, [], locs1, jh, ()⟩ =
        runJvmResFast pvmRrHooks (g + 19) RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 29
          (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 29)
          ⟨29, [.bool (pvmFloat32Eq cf (Float32.ofBits 0))], locs1, jh, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl11]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getCorner_fraction hget rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_fconst pvmRrHooks]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_float_equals pvmRrHooks (fun _ => rfl))
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (pvmFloat32Eq cf (Float32.ofBits 0)))) (fun hcf => ?_) (fun hcf => ?_)
    · refine ⟨g + 9, setLocal locs1 2 (.i32 (sz1 + pvmFloatSizeWithTag 2 cf)), by omega,
        by simp [sz2, hcf, setLocal], ?_⟩
      rw [hCmp2]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough pvmRrHooks hcf, pvm_runFast_iload pvmRrHooks, hl12]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt rfl)]
      rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_aload pvmRrHooks, hl11]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getCorner_fraction hget rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_adapter_encodedSizeFloat pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_iadd pvmRrHooks, pvm_runFast_istore pvmRrHooks]
    · refine ⟨g + 18, locs1, by omega, by simp [sz2, hcf, hl12], ?_⟩
      rw [hCmp2]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
      exact pvm_runFast_ifne_bool_branch pvmRrHooks hcf
  obtain ⟨f2, locs2, hf2, hl22, hRun2⟩ := hStage2
  obtain ⟨g2, rfl⟩ : ∃ g2, f2 = g2 + 5 := ⟨f2 - 5, by omega⟩
  have hTail : runJvmResFast pvmRrHooks (g2 + 5) RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog 39
      (RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog.drop 39) ⟨39, [], locs2, jh, ()⟩ =
      some (.i32 sz2, ⟨40, [.i32 sz2], locs2, jh, ()⟩) := by
    dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
    rw [pvm_runFast_iload pvmRrHooks, hl22]
    exact pvm_runFast_ireturn pvmRrHooks rfl
  jvm_to_fast
  · exact hPre.trans (hRun1.trans (hRun2.trans hTail))
  · rfl

theorem roundRectangleProto_adapter_encode_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none) :
    let expectedEvs := evs ++
      (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [.floatTag 1 sf]) ++
      (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [.floatTag 2 cf]) ++
      [.rawBytes u]
    ∃ endSt,
      runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  dsimp only
  let evs1 := evs ++ (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [.floatTag 1 sf])
  let evs2 := evs1 ++ (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [.floatTag 2 cf])
  let locs := (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh).locals
  have hl1 : locs 1 = .heapRef wAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hl2 : locs 2 = .heapRef msgAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hPre : runJvmResFast pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 0
      RoundRectangleProto_Companion_ADAPTER_1_encode_prog
      (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) =
      runJvmResFast pvmRrHooks 44 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 6
        (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 6) ⟨6, [], locs, jh, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_Companion_ADAPTER_1_encode_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]; rfl
  have hStage1 : ∃ f1 jh1, f1 ≥ 25 ∧
      jh1.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs1))]) ∧
      jh1.get? msgAddr = some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]) ∧
      jh1.getStatic? pvmClsProtoAdapter "FLOAT" = none ∧
      runJvmResFast pvmRrHooks 44 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 6
        (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 6) ⟨6, [], locs, jh, ()⟩ =
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 20
        (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 20) ⟨20, [], locs, jh1, ()⟩ := by
    have hCmp1 : runJvmResFast pvmRrHooks 44 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 6
        (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 6) ⟨6, [], locs, jh, ()⟩ =
        runJvmResFast pvmRrHooks 38 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 12
          (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 12)
          ⟨12, [.bool (pvmFloat32Eq sf (Float32.ofBits 0))], locs, jh, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getSize_fraction hmsg rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_fconst pvmRrHooks]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_float_equals pvmRrHooks (fun _ => rfl))
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (pvmFloat32Eq sf (Float32.ofBits 0)))) (fun hsf => ?_) (fun hsf => ?_)
    · let jh1 := jh.set wAddr (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs ++ [.floatTag 1 sf])))])
      refine ⟨30, jh1, by omega, by simpa [evs1, hsf] using jvmHeap_get?_set_self hw,
        (jvmHeap_get?_set_ne jh _ (Ne.symm hne)).trans hmsg,
        by dsimp only [jh1]; rw [pvm_getStatic_set]; exact hFlt, ?_⟩
      rw [hCmp1]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_prog, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough pvmRrHooks hsf]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt rfl)]
      rw [pvm_runFast_aload pvmRrHooks, hl1, pvm_runFast_iconst pvmRrHooks, pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getSize_fraction hmsg rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_adapter_encodeFloat pvmRrHooks (fun _ => rfl) hw)
    · refine ⟨37, jh, by omega, by simpa [evs1, hsf] using hw, hmsg, hFlt, ?_⟩
      rw [hCmp1]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_prog, List.drop]
      exact pvm_runFast_ifne_bool_branch pvmRrHooks hsf
  obtain ⟨f1, jh1, hf1, hw1, hmsg1, hFlt1, hRun1⟩ := hStage1
  have hStage2 : ∃ f2 jh2, f2 ≥ 6 ∧
      jh2.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs2))]) ∧
      jh2.get? msgAddr = some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]) ∧
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 20
        (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 20) ⟨20, [], locs, jh1, ()⟩ =
      runJvmResFast pvmRrHooks f2 RoundRectangleProto_Companion_ADAPTER_1_encode_prog 34
        (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 34) ⟨34, [], locs, jh2, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 25 := ⟨f1 - 25, by omega⟩
    have hCmp2 : runJvmResFast pvmRrHooks (g + 25) RoundRectangleProto_Companion_ADAPTER_1_encode_prog 20
        (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 20) ⟨20, [], locs, jh1, ()⟩ =
        runJvmResFast pvmRrHooks (g + 19) RoundRectangleProto_Companion_ADAPTER_1_encode_prog 26
          (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 26)
          ⟨26, [.bool (pvmFloat32Eq cf (Float32.ofBits 0))], locs, jh1, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getCorner_fraction hmsg1 rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_fconst pvmRrHooks]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_float_equals pvmRrHooks (fun _ => rfl))
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (pvmFloat32Eq cf (Float32.ofBits 0)))) (fun hcf => ?_) (fun hcf => ?_)
    · let jh2 := jh1.set wAddr (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs1 ++ [.floatTag 2 cf])))])
      refine ⟨g + 11, jh2, by omega, by simpa [evs2, hcf] using jvmHeap_get?_set_self hw1,
        (jvmHeap_get?_set_ne jh1 _ (Ne.symm hne)).trans hmsg1, ?_⟩
      rw [hCmp2]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_prog, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough pvmRrHooks hcf]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt1 rfl)]
      rw [pvm_runFast_aload pvmRrHooks, hl1, pvm_runFast_iconst pvmRrHooks, pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getCorner_fraction hmsg1 rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_adapter_encodeFloat pvmRrHooks (fun _ => rfl) hw1)
    · refine ⟨g + 18, jh1, by omega, by simpa [evs2, hcf] using hw1, hmsg1, ?_⟩
      rw [hCmp2]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_prog, List.drop]
      exact pvm_runFast_ifne_bool_branch pvmRrHooks hcf
  obtain ⟨f2, jh2, hf2, hw2, hmsg2, hRun2⟩ := hStage2
  obtain ⟨g2, rfl⟩ : ∃ g2, f2 = g2 + 6 := ⟨f2 - 6, by omega⟩
  have hTail : runJvmResFast pvmRrHooks (g2 + 6) RoundRectangleProto_Companion_ADAPTER_1_encode_prog 34
      (RoundRectangleProto_Companion_ADAPTER_1_encode_prog.drop 34) ⟨34, [], locs, jh2, ()⟩ =
      some (.unit, ⟨38, [], locs,
        jh2.set wAddr (.instance pvmClsProtoWriter [("events", .ext (.writeLog (evs2 ++ [.rawBytes u])))]), ()⟩) := by
    dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_prog, List.drop]
    rw [pvm_runFast_aload pvmRrHooks, hl1, pvm_runFast_aload pvmRrHooks, hl2]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_unknownFields hmsg2 rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_writer_writeBytes pvmRrHooks (fun _ => rfl) hw2)]
    exact pvm_runFast_vreturn pvmRrHooks
  jvm_to_fast
  · exact hPre.trans (hRun1.trans (hRun2.trans hTail))
  · exact jvmHeap_get?_set_self hw2

theorem roundRectangleProto_adapter_encode_1_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none) :
    let expectedEvs := evs ++ [.rawBytes u] ++
      (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [.floatTag 2 cf]) ++
      (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [.floatTag 1 sf])
    ∃ endSt,
      runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  dsimp only
  let evs0 := evs ++ [.rawBytes u]
  let evs1 := evs0 ++ (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [.floatTag 2 cf])
  let evs2 := evs1 ++ (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [.floatTag 1 sf])
  let jh0 := jh.set wAddr (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs0))])
  have hw0 : jh0.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs0))]) :=
    jvmHeap_get?_set_self hw
  have hmsg0 : jh0.get? msgAddr = some (.instance pvmClsRr
      [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
       ("unknownFields", .ext (.byteString u)),
       ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]) :=
    (jvmHeap_get?_set_ne jh _ (Ne.symm hne)).trans hmsg
  have hFlt0 : jh0.getStatic? pvmClsProtoAdapter "FLOAT" = none := by rw [pvm_getStatic_set]; exact hFlt
  let locs := (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh).locals
  have hl1 : locs 1 = .heapRef wAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hl2 : locs 2 = .heapRef msgAddr := by simp [locs, initPvmState, initJvmState, setLocal]
  have hPre : runJvmResFast pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 0
      RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog
      (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) =
      runJvmResFast pvmRrHooks 40 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 10
        (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 10) ⟨10, [], locs, jh0, ()⟩ := by
    dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_aload pvmRrHooks, pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_unknownFields hmsg rfl)]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_revWriter_writeBytes pvmRrHooks (fun _ => rfl) hw)]; rfl
  have hStage1 : ∃ f1 jh1, f1 ≥ 22 ∧
      jh1.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs1))]) ∧
      jh1.get? msgAddr = some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]) ∧
      jh1.getStatic? pvmClsProtoAdapter "FLOAT" = none ∧
      runJvmResFast pvmRrHooks 40 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 10
        (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 10) ⟨10, [], locs, jh0, ()⟩ =
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 24
        (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 24) ⟨24, [], locs, jh1, ()⟩ := by
    have hCmp1 : runJvmResFast pvmRrHooks 40 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 10
        (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 10) ⟨10, [], locs, jh0, ()⟩ =
        runJvmResFast pvmRrHooks 34 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 16
          (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 16)
          ⟨16, [.bool (pvmFloat32Eq cf (Float32.ofBits 0))], locs, jh0, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getCorner_fraction hmsg0 rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_fconst pvmRrHooks]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_float_equals pvmRrHooks (fun _ => rfl))
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (pvmFloat32Eq cf (Float32.ofBits 0)))) (fun hcf => ?_) (fun hcf => ?_)
    · let jh1 := jh0.set wAddr (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog (evs0 ++ [.floatTag 2 cf])))])
      refine ⟨26, jh1, by omega, by simpa [evs1, hcf] using jvmHeap_get?_set_self hw0,
        (jvmHeap_get?_set_ne jh0 _ (Ne.symm hne)).trans hmsg0,
        by dsimp only [jh1]; rw [pvm_getStatic_set]; exact hFlt0, ?_⟩
      rw [hCmp1]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough pvmRrHooks hcf]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt0 rfl)]
      rw [pvm_runFast_aload pvmRrHooks, hl1, pvm_runFast_iconst pvmRrHooks, pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getCorner_fraction hmsg0 rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_adapter_revEncodeFloat pvmRrHooks (fun _ => rfl) hw0)
    · refine ⟨33, jh0, by omega, by simpa [evs1, hcf] using hw0, hmsg0, hFlt0, ?_⟩
      rw [hCmp1]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
      exact pvm_runFast_ifne_bool_branch pvmRrHooks hcf
  obtain ⟨f1, jh1, hf1, hw1, hmsg1, hFlt1, hRun1⟩ := hStage1
  have hStage2 : ∃ f2 jh2, f2 ≥ 2 ∧
      jh2.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs2))]) ∧
      runJvmResFast pvmRrHooks f1 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 24
        (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 24) ⟨24, [], locs, jh1, ()⟩ =
      runJvmResFast pvmRrHooks f2 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 38
        (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 38) ⟨38, [], locs, jh2, ()⟩ := by
    obtain ⟨g, rfl⟩ : ∃ g, f1 = g + 22 := ⟨f1 - 22, by omega⟩
    have hCmp2 : runJvmResFast pvmRrHooks (g + 22) RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 24
        (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 24) ⟨24, [], locs, jh1, ()⟩ =
        runJvmResFast pvmRrHooks (g + 16) RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 30
          (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 30)
          ⟨30, [.bool (pvmFloat32Eq sf (Float32.ofBits 0))], locs, jh1, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getSize_fraction hmsg1 rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      rw [pvm_runFast_fconst pvmRrHooks]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_float_equals pvmRrHooks (fun _ => rfl))
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (pvmFloat32Eq sf (Float32.ofBits 0)))) (fun hsf => ?_) (fun hsf => ?_)
    · let jh2 := jh1.set wAddr (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog (evs1 ++ [.floatTag 1 sf])))])
      refine ⟨g + 8, jh2, by omega, by simpa [evs2, hsf] using jvmHeap_get?_set_self hw1, ?_⟩
      rw [hCmp2]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
      rw [pvm_runFast_ifne_bool_fallthrough pvmRrHooks hsf]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt1 rfl)]
      rw [pvm_runFast_aload pvmRrHooks, hl1, pvm_runFast_iconst pvmRrHooks, pvm_runFast_aload pvmRrHooks, hl2]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_getSize_fraction hmsg1 rfl)]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_float_valueOf pvmRrHooks (fun _ => rfl))]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_adapter_revEncodeFloat pvmRrHooks (fun _ => rfl) hw1)
    · refine ⟨g + 15, jh1, by omega, by simpa [evs2, hsf] using hw1, ?_⟩
      rw [hCmp2]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
      exact pvm_runFast_ifne_bool_branch pvmRrHooks hsf
  obtain ⟨f2, jh2, hf2, hw2, hRun2⟩ := hStage2
  obtain ⟨g2, rfl⟩ : ∃ g2, f2 = g2 + 2 := ⟨f2 - 2, by omega⟩
  have hTail : runJvmResFast pvmRrHooks (g2 + 2) RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog 38
      (RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog.drop 38) ⟨38, [], locs, jh2, ()⟩ =
      some (.unit, ⟨38, [], locs, jh2, ()⟩) := by
    dsimp only [RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
    exact pvm_runFast_vreturn pvmRrHooks
  jvm_to_fast
  · exact hPre.trans (hRun1.trans (hRun2.trans hTail))
  · exact hw2

private theorem roundRectangleProto_decode_loop (rAddr : Nat) (tok : UInt64) (unkBytes : List UInt8)
    (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmRrEntryValid e)
    (sfAcc cfAcc : Float32) (cur : Option PvmReadEntry) (unkAcc : List UInt32)
    (locs : Nat → PvmVal) (jh : JvmHeap PvmExt)
    (hloc1 : locs 1 = .heapRef rAddr) (hloc2 : locs 2 = .f32 sfAcc) (hloc3 : locs 3 = .f32 cfAcc)
    (hloc5 : locs 5 = .heapRef rAddr) (hloc7 : locs 7 = .i64 tok)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, cur, unkAcc, unkBytes⟩))]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none)
    (hLen : jh.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none)
    (fuel : Nat) (hfuel : fuel ≥ entries.length * 32 + 24) :
    let finalRes := pvmFoldRrEntries sfAcc cfAcc unkAcc entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmResFast pvmRrHooks fuel RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
        (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14)
        ⟨14, [], locs, jh, ()⟩ = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields finalRes.1 finalRes.2.1 (.ext (.byteString unkBytes)))) ∧
      endSt.jvmHeap.get? rAddr =
        some (.instance pvmClsProtoReader
          [("state", .ext (.readerState ⟨tok, [], none, finalRes.2.2, unkBytes⟩))]) := by
  induction entries generalizing sfAcc cfAcc cur unkAcc locs jh fuel with
  | nil =>
    dsimp only [pvmFoldRrEntries, List.length] at hfuel ⊢
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 24 := ⟨fuel - 24, by omega⟩
    let jh1 := pvmSetReaderState jh rAddr ⟨tok, [], none, unkAcc, unkBytes⟩
    have hget1 : jh1.get? rAddr =
        some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, [], none, unkAcc, unkBytes⟩))]) :=
      jvmHeap_get?_set_self hget
    let newAddr := jh1.objects.size
    have hsz : newAddr = jh.objects.size := by simp [newAddr, jh1, pvmSetReaderState, JvmHeap.set]; split <;> simp
    let jh2 := (jh1.alloc (.instance pvmClsRr [])).2
    have hgetNew2 : jh2.get? newAddr = some (.instance pvmClsRr []) := jvmHeap_get?_alloc_self jh1 _
    have hltR : rAddr < jh1.objects.size := jvmHeap_get?_some_lt hget1
    have hgetR2 : jh2.get? rAddr =
        some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, [], none, unkAcc, unkBytes⟩))]) :=
      (jvmHeap_get?_alloc_old jh1 _ hltR).trans hget1
    have hneRN : rAddr ≠ newAddr := Nat.ne_of_lt hltR
    let locs1 := setLocal locs 9 (.i32 4294967295)
    let locs2 := setLocal locs1 4 (.ext (.byteString unkBytes))
    have hstep1 : runJvmResFast pvmRrHooks (f' + 24) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
        (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locs, jh, ()⟩ =
        runJvmResFast pvmRrHooks (f' + 17) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 57
          (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 57) ⟨57, [], locs1, jh1, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
      rw [pvm_runFast_nop pvmRrHooks, pvm_runFast_aload pvmRrHooks, hloc5]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_nextTag_nil pvmRrHooks (fun _ => rfl) hget rfl)]
      rw [pvm_runFast_istore pvmRrHooks, pvm_runFast_iload pvmRrHooks]
      have hl9 : locs1 9 = .i32 4294967295 := by simp [locs1, setLocal]
      rw [show setLocal locs 9 (.i32 4294967295) = locs1 from rfl, hl9, pvm_runFast_iconst pvmRrHooks]
      exact pvm_runFast_if_icmpeq_branch pvmRrHooks rfl
    have hstep2 : runJvmResFast pvmRrHooks (f' + 17) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 57
        (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 57) ⟨57, [], locs1, jh1, ()⟩ =
        some (.heapRef newAddr,
          ⟨67, [.heapRef newAddr], locs2,
            jh2.set newAddr (.instance pvmClsRr (pvmMkRrProtoFields sfAcc cfAcc (.ext (.byteString unkBytes)))), ()⟩) := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
      have hl5 : locs1 5 = .heapRef rAddr := by simp [locs1, setLocal, hloc5]
      have hl7 : locs1 7 = .i64 tok := by simp [locs1, setLocal, hloc7]
      have hl2 : locs2 2 = .f32 sfAcc := by simp [locs2, locs1, setLocal, hloc2]
      have hl3 : locs2 3 = .f32 cfAcc := by simp [locs2, locs1, setLocal, hloc3]
      have hl4 : locs2 4 = .ext (.byteString unkBytes) := by simp [locs2, setLocal]
      rw [pvm_runFast_aload pvmRrHooks, hl5, pvm_runFast_lload pvmRrHooks, hl7]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_endMessage pvmRrHooks (fun _ => rfl) hget1)]
      rw [pvm_runFast_astore pvmRrHooks, show setLocal locs1 4 (.ext (.byteString unkBytes)) = locs2 from rfl]
      rw [pvm_runFast_newClass_inst pvmRrHooks rfl rfl rfl, pvm_runFast_dup_ref pvmRrHooks]
      rw [pvm_runFast_fload pvmRrHooks, hl2, pvm_runFast_fload pvmRrHooks, hl3, pvm_runFast_aload pvmRrHooks, hl4]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_rr_init hgetNew2)]
      exact pvm_runFast_areturn pvmRrHooks
    refine ⟨⟨67, [.heapRef newAddr], locs2,
        jh2.set newAddr (.instance pvmClsRr (pvmMkRrProtoFields sfAcc cfAcc (.ext (.byteString unkBytes)))), ()⟩,
      ?_, ?_, ?_⟩
    · rw [hstep1, hstep2, hsz]
    · rw [← hsz]; exact jvmHeap_get?_set_self hgetNew2
    · exact (jvmHeap_get?_set_ne jh2 _ hneRN).trans hgetR2
  | cons e rest ih =>
    have hVe : pvmRrEntryValid e := hValid e List.mem_cons_self
    have hVrest : ∀ e' ∈ rest, pvmRrEntryValid e' := fun e' hm => hValid e' (List.mem_cons_of_mem e hm)
    have hneEnd : (e.tag == 4294967295) = false := beq_false_of_ne hVe.1
    dsimp only [List.length] at hfuel
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 32 := ⟨fuel - 32, by omega⟩
    let jh1 := pvmSetReaderState jh rAddr ⟨tok, rest, some e, unkAcc, unkBytes⟩
    have hget1 : jh1.get? rAddr =
        some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, rest, some e, unkAcc, unkBytes⟩))]) :=
      jvmHeap_get?_set_self hget
    have hsz1 : jh1.objects.size = jh.objects.size := by simp [jh1, pvmSetReaderState, JvmHeap.set]; split <;> simp
    have hFlt1 : jh1.getStatic? pvmClsProtoAdapter "FLOAT" = none := by
      dsimp only [jh1, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hFlt
    have hLen1 : jh1.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none := by
      dsimp only [jh1, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hLen
    let locs0 := setLocal locs 9 (.i32 e.tag)
    let locs1 := setLocal (setLocal locs0 10 (.i32 e.tag)) 11 (.i32 0)
    have hl1_1 : locs1 1 = .heapRef rAddr := by simp [locs1, locs0, setLocal, hloc1]
    have hl1_10 : locs1 10 = .i32 e.tag := by simp [locs1, setLocal]
    have hPre : runJvmResFast pvmRrHooks (f' + 32) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
        (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locs, jh, ()⟩ =
        runJvmResFast pvmRrHooks (f' + 18) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 28
          (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 28)
          ⟨28, [.ext (.fieldEncoding .lengthDelimited), .ext (.fieldEncoding e.encoding)], locs1, jh1, ()⟩ := by
      dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
      have hl9 : locs0 9 = .i32 e.tag := by simp [locs0, setLocal]
      rw [pvm_runFast_nop pvmRrHooks, pvm_runFast_aload pvmRrHooks, hloc5]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_nextTag_cons pvmRrHooks (fun _ => rfl) hget rfl)]
      rw [pvm_runFast_istore pvmRrHooks, show setLocal locs 9 (.i32 e.tag) = locs0 from rfl]
      rw [pvm_runFast_iload pvmRrHooks, hl9, pvm_runFast_iconst pvmRrHooks]
      rw [pvm_runFast_if_icmpeq_fallthrough pvmRrHooks hneEnd]
      rw [pvm_runFast_iload pvmRrHooks, hl9, pvm_runFast_istore pvmRrHooks]
      rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_istore pvmRrHooks]
      rw [show setLocal (setLocal locs0 10 (.i32 e.tag)) 11 (.i32 0) = locs1 from rfl]
      rw [pvm_runFast_aload pvmRrHooks, hl1_1]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_peekEncoding pvmRrHooks (fun _ => rfl) hget1 rfl)]
      exact pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hLen1 rfl)
    -- Helper: handle unknown field at PC 51 (after tableswitch default)
    have hUnkTail : ∀ (frem : Nat), frem ≥ 8 →
        runJvmResFast pvmRrHooks frem RoundRectangleProto_Companion_ADAPTER_1_decode_prog 51
          (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 51) ⟨51, [], locs1, jh1, ()⟩ =
        runJvmResFast pvmRrHooks (frem - 6) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
          (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14)
          ⟨14, [], locs1, pvmSetReaderState jh1 rAddr ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩, ()⟩ := by
      intro frem hfrem
      obtain ⟨g, rfl⟩ : ∃ g, frem = g + 6 := ⟨frem - 6, by omega⟩
      have hsub : g + 6 - 6 = g := by omega
      rw [hsub]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
      rw [pvm_runFast_aload pvmRrHooks, hl1_1, pvm_runFast_iload pvmRrHooks, hl1_10]
      rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_readUnknownField pvmRrHooks (fun _ => rfl) hget1)]
      rw [pvm_runFast_nop pvmRrHooks, pvm_runFast_nop pvmRrHooks]
      exact pvm_runFast_goto pvmRrHooks
    by_cases hEncLD : e.encoding = .lengthDelimited
    · have hEncB : (e.encoding == .lengthDelimited) = true := by simp [hEncLD]
      have hStep28 : runJvmResFast pvmRrHooks (f' + 18) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 28
          (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 28)
          ⟨28, [.ext (.fieldEncoding .lengthDelimited), .ext (.fieldEncoding e.encoding)], locs1, jh1, ()⟩ =
          runJvmResFast pvmRrHooks (f' + 16) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 30
            (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 30) ⟨30, [.i32 e.tag], locs1, jh1, ()⟩ := by
        dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
        rw [pvm_runFast_if_acmpne_fallthrough pvmRrHooks (by simp [JvmVal.refEq?, pvmRrHooks, pvmBaseHooks, pvmBeqRefExt, hEncLD])]
        rw [pvm_runFast_iload pvmRrHooks, hl1_10]
      by_cases ht12 : e.tag = 1 ∨ e.tag = 2
      · have ht12B : (e.tag == 1 || e.tag == 2) = true := by rcases ht12 with h | h <;> simp [h]
        have hsw : tableswitchTarget e.tag 1 [31, 31] 35 = 31 := by rcases ht12 with h | h <;> (rw [h]; rfl)
        let jh2 := pvmSetReaderState jh1 rAddr ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩
        have hget2 : jh2.get? rAddr =
            some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩))]) :=
          jvmHeap_get?_set_self hget1
        have hsz2 : jh2.objects.size = jh.objects.size := by
          rw [← hsz1]; simp [jh2, pvmSetReaderState, JvmHeap.set]; split <;> simp
        have hFlt2 : jh2.getStatic? pvmClsProtoAdapter "FLOAT" = none := by
          dsimp only [jh2, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hFlt1
        have hLen2 : jh2.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none := by
          dsimp only [jh2, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hLen1
        have hMid : runJvmResFast pvmRrHooks (f' + 16) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 30
            (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 30) ⟨30, [.i32 e.tag], locs1, jh1, ()⟩ =
            runJvmResFast pvmRrHooks (f' + 9) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
              (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locs1, jh2, ()⟩ := by
          dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_tableswitch pvmRrHooks hsw]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_aload pvmRrHooks, hl1_1, pvm_runFast_iload pvmRrHooks, hl1_10]
          rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_readUnknownField pvmRrHooks (fun _ => rfl) hget1)]
          rw [pvm_runFast_goto pvmRrHooks]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_nop pvmRrHooks]; exact pvm_runFast_goto pvmRrHooks
        obtain ⟨endSt, hRun, hNew, hR⟩ := ih hVrest sfAcc cfAcc (some e) (unkAcc ++ [e.tag]) locs1 jh2
          hl1_1 (by simp [locs1, locs0, setLocal, hloc2]) (by simp [locs1, locs0, setLocal, hloc3])
          (by simp [locs1, locs0, setLocal, hloc5]) (by simp [locs1, locs0, setLocal, hloc7])
          hget2 hFlt2 hLen2 (f' + 9) (by omega)
        refine ⟨endSt, ?_, ?_, ?_⟩
        · rw [hPre, hStep28, hMid, hRun, hsz2]
        · simpa [pvmFoldRrEntries, hEncB, ht12B, hsz2] using hNew
        · simpa [pvmFoldRrEntries, hEncB, ht12B] using hR
      · have hnt1 : e.tag ≠ 1 := fun h => ht12 (Or.inl h)
        have hnt2 : e.tag ≠ 2 := fun h => ht12 (Or.inr h)
        have ht1B : (e.tag == 1) = false := beq_false_of_ne hnt1
        have ht2B : (e.tag == 2) = false := beq_false_of_ne hnt2
        have hsw1 : tableswitchTarget e.tag 1 [31, 31] 35 = 35 := pvm_tableswitch_rr_other hnt1 hnt2 31 31 35
        have hsw2 : tableswitchTarget e.tag 1 [37, 44] 51 = 51 := pvm_tableswitch_rr_other hnt1 hnt2 37 44 51
        let jh2 := pvmSetReaderState jh1 rAddr ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩
        have hget2 : jh2.get? rAddr =
            some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩))]) :=
          jvmHeap_get?_set_self hget1
        have hsz2 : jh2.objects.size = jh.objects.size := by
          rw [← hsz1]; simp [jh2, pvmSetReaderState, JvmHeap.set]; split <;> simp
        have hFlt2 : jh2.getStatic? pvmClsProtoAdapter "FLOAT" = none := by
          dsimp only [jh2, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hFlt1
        have hLen2 : jh2.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none := by
          dsimp only [jh2, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hLen1
        have hMid : runJvmResFast pvmRrHooks (f' + 16) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 30
            (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 30) ⟨30, [.i32 e.tag], locs1, jh1, ()⟩ =
            runJvmResFast pvmRrHooks (f' + 7) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
              (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locs1, jh2, ()⟩ := by
          dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_tableswitch pvmRrHooks hsw1]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_iload pvmRrHooks, hl1_10, pvm_runFast_tableswitch pvmRrHooks hsw2]
          exact hUnkTail (f' + 13) (by omega)
        obtain ⟨endSt, hRun, hNew, hR⟩ := ih hVrest sfAcc cfAcc (some e) (unkAcc ++ [e.tag]) locs1 jh2
          hl1_1 (by simp [locs1, locs0, setLocal, hloc2]) (by simp [locs1, locs0, setLocal, hloc3])
          (by simp [locs1, locs0, setLocal, hloc5]) (by simp [locs1, locs0, setLocal, hloc7])
          hget2 hFlt2 hLen2 (f' + 7) (by omega)
        refine ⟨endSt, ?_, ?_, ?_⟩
        · rw [hPre, hStep28, hMid, hRun, hsz2]
        · simpa [pvmFoldRrEntries, hEncB, ht1B, ht2B, hsz2] using hNew
        · simpa [pvmFoldRrEntries, hEncB, ht1B, ht2B] using hR
    · have hEncB : (e.encoding == .lengthDelimited) = false := beq_false_of_ne hEncLD
      have hStep28 : runJvmResFast pvmRrHooks (f' + 18) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 28
          (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 28)
          ⟨28, [.ext (.fieldEncoding .lengthDelimited), .ext (.fieldEncoding e.encoding)], locs1, jh1, ()⟩ =
          runJvmResFast pvmRrHooks (f' + 16) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 36
            (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 36) ⟨36, [.i32 e.tag], locs1, jh1, ()⟩ := by
        dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
        rw [pvm_runFast_if_acmpne_branch pvmRrHooks (by simp [JvmVal.refEq?, pvmRrHooks, pvmBaseHooks, pvmBeqRefExt, hEncB])]
        dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
        rw [pvm_runFast_iload pvmRrHooks, hl1_10]
      by_cases ht1 : e.tag = 1
      · have ht1B : (e.tag == 1) = true := by simp [ht1]
        have hsw : tableswitchTarget e.tag 1 [37, 44] 51 = 37 := by rw [ht1]; rfl
        obtain ⟨f, hpay⟩ := hVe.2 hEncLD (Or.inl ht1)
        have heEq : e = ⟨e.tag, e.encoding, .f32 f⟩ := by cases e; simp_all
        let locs2 := setLocal locs1 2 (.f32 f)
        have hMid : runJvmResFast pvmRrHooks (f' + 16) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 36
            (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 36) ⟨36, [.i32 e.tag], locs1, jh1, ()⟩ =
            runJvmResFast pvmRrHooks (f' + 5) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
              (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locs2, jh1, ()⟩ := by
          dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_tableswitch pvmRrHooks hsw]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt1 rfl)]
          rw [pvm_runFast_aload pvmRrHooks, hl1_1]
          rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_decodeFloat pvmRrHooks (fun _ => rfl) hget1 (by rw [heEq]))]
          rw [pvm_runFast_checkcast_number pvmRrHooks rfl]
          rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_floatValue pvmRrHooks (fun _ => rfl))]
          rw [pvm_runFast_fstore pvmRrHooks, show setLocal locs1 2 (.f32 f) = locs2 from rfl]
          rw [pvm_runFast_goto pvmRrHooks]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
          rw [pvm_runFast_nop pvmRrHooks, pvm_runFast_nop pvmRrHooks]
          exact pvm_runFast_goto pvmRrHooks
        obtain ⟨endSt, hRun, hNew, hR⟩ := ih hVrest f cfAcc (some e) unkAcc locs2 jh1
          (by simp [locs2, setLocal, hl1_1]) (by simp [locs2, setLocal])
          (by simp [locs2, locs1, locs0, setLocal, hloc3]) (by simp [locs2, locs1, locs0, setLocal, hloc5])
          (by simp [locs2, locs1, locs0, setLocal, hloc7]) hget1 hFlt1 hLen1 (f' + 5) (by omega)
        refine ⟨endSt, ?_, ?_, ?_⟩
        · rw [hPre, hStep28, hMid, hRun, hsz1]
        · simpa [pvmFoldRrEntries, hEncB, ht1B, hpay, hsz1] using hNew
        · simpa [pvmFoldRrEntries, hEncB, ht1B, hpay] using hR
      · by_cases ht2 : e.tag = 2
        · have ht1B : (e.tag == 1) = false := beq_false_of_ne ht1
          have ht2B : (e.tag == 2) = true := by simp [ht2]
          have hsw : tableswitchTarget e.tag 1 [37, 44] 51 = 44 := by rw [ht2]; rfl
          obtain ⟨f, hpay⟩ := hVe.2 hEncLD (Or.inr ht2)
          have heEq : e = ⟨e.tag, e.encoding, .f32 f⟩ := by cases e; simp_all
          let locs2 := setLocal locs1 3 (.f32 f)
          have hMid : runJvmResFast pvmRrHooks (f' + 16) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 36
              (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 36) ⟨36, [.i32 e.tag], locs1, jh1, ()⟩ =
              runJvmResFast pvmRrHooks (f' + 5) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
                (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locs2, jh1, ()⟩ := by
            dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
            rw [pvm_runFast_tableswitch pvmRrHooks hsw]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
            rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hFlt1 rfl)]
            rw [pvm_runFast_aload pvmRrHooks, hl1_1]
            rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_decodeFloat pvmRrHooks (fun _ => rfl) hget1 (by rw [heEq]))]
            rw [pvm_runFast_checkcast_number pvmRrHooks rfl]
            rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_floatValue pvmRrHooks (fun _ => rfl))]
            rw [pvm_runFast_fstore pvmRrHooks, show setLocal locs1 3 (.f32 f) = locs2 from rfl]
            rw [pvm_runFast_goto pvmRrHooks]; dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
            rw [pvm_runFast_nop pvmRrHooks, pvm_runFast_nop pvmRrHooks]
            exact pvm_runFast_goto pvmRrHooks
          obtain ⟨endSt, hRun, hNew, hR⟩ := ih hVrest sfAcc f (some e) unkAcc locs2 jh1
            (by simp [locs2, setLocal, hl1_1]) (by simp [locs2, locs1, locs0, setLocal, hloc2])
            (by simp [locs2, setLocal]) (by simp [locs2, locs1, locs0, setLocal, hloc5])
            (by simp [locs2, locs1, locs0, setLocal, hloc7]) hget1 hFlt1 hLen1 (f' + 5) (by omega)
          refine ⟨endSt, ?_, ?_, ?_⟩
          · rw [hPre, hStep28, hMid, hRun, hsz1]
          · simpa [pvmFoldRrEntries, hEncB, ht1B, ht2B, hpay, hsz1] using hNew
          · simpa [pvmFoldRrEntries, hEncB, ht1B, ht2B, hpay] using hR
        · have ht1B : (e.tag == 1) = false := beq_false_of_ne ht1
          have ht2B : (e.tag == 2) = false := beq_false_of_ne ht2
          have hsw : tableswitchTarget e.tag 1 [37, 44] 51 = 51 := pvm_tableswitch_rr_other ht1 ht2 37 44 51
          let jh2 := pvmSetReaderState jh1 rAddr ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩
          have hget2 : jh2.get? rAddr =
              some (.instance pvmClsProtoReader [("state", .ext (.readerState ⟨tok, rest, some e, unkAcc ++ [e.tag], unkBytes⟩))]) :=
            jvmHeap_get?_set_self hget1
          have hsz2 : jh2.objects.size = jh.objects.size := by
            rw [← hsz1]; simp [jh2, pvmSetReaderState, JvmHeap.set]; split <;> simp
          have hFlt2 : jh2.getStatic? pvmClsProtoAdapter "FLOAT" = none := by
            dsimp only [jh2, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hFlt1
          have hLen2 : jh2.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none := by
            dsimp only [jh2, pvmSetReaderState]; rw [pvm_getStatic_set]; exact hLen1
          have hMid : runJvmResFast pvmRrHooks (f' + 16) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 36
              (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 36) ⟨36, [.i32 e.tag], locs1, jh1, ()⟩ =
              runJvmResFast pvmRrHooks (f' + 9) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
                (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locs1, jh2, ()⟩ := by
            dsimp only [RoundRectangleProto_Companion_ADAPTER_1_decode_prog, List.drop]
            rw [pvm_runFast_tableswitch pvmRrHooks hsw]
            exact hUnkTail (f' + 15) (by omega)
          obtain ⟨endSt, hRun, hNew, hR⟩ := ih hVrest sfAcc cfAcc (some e) (unkAcc ++ [e.tag]) locs1 jh2
            hl1_1 (by simp [locs1, locs0, setLocal, hloc2]) (by simp [locs1, locs0, setLocal, hloc3])
            (by simp [locs1, locs0, setLocal, hloc5]) (by simp [locs1, locs0, setLocal, hloc7])
            hget2 hFlt2 hLen2 (f' + 9) (by omega)
          refine ⟨endSt, ?_, ?_, ?_⟩
          · rw [hPre, hStep28, hMid, hRun, hsz2]
          · simpa [pvmFoldRrEntries, hEncB, ht1B, ht2B, hsz2] using hNew
          · simpa [pvmFoldRrEntries, hEncB, ht1B, ht2B] using hR

theorem roundRectangleProto_adapter_decode_equiv (self : PvmVal) (rAddr : Nat)
    (tok : UInt64) (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmRrEntryValid e)
    (unkBytes : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, none, [], unkBytes⟩))]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none)
    (hLen : jh.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none) :
    let finalRes := pvmFoldRrEntries (Float32.ofBits 0) (Float32.ofBits 0) [] entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmRrHooks (entries.length * 32 + 40) RoundRectangleProto_Companion_ADAPTER_1_decode_prog
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields finalRes.1 finalRes.2.1 (.ext (.byteString unkBytes)))) ∧
      endSt.jvmHeap.get? rAddr =
        some (.instance pvmClsProtoReader
          [("state", .ext (.readerState ⟨tok, [], none, finalRes.2.2, unkBytes⟩))]) := by
  dsimp only
  let locs0 := (initPvmState [(0, self), (1, .heapRef rAddr)] jh).locals
  let locsInit := setLocal (setLocal (setLocal (setLocal (setLocal locs0 2 (.f32 (Float32.ofBits 0)))
    3 (.f32 (Float32.ofBits 0))) 5 (.heapRef rAddr)) 6 (.i32 0)) 7 (.i64 tok)
  obtain ⟨endSt, hLoop, hNew, hR⟩ := roundRectangleProto_decode_loop rAddr tok unkBytes entries hValid
    (Float32.ofBits 0) (Float32.ofBits 0) none [] locsInit jh
    (by simp [locsInit, locs0, initPvmState, initJvmState, setLocal])
    (by simp [locsInit, setLocal]) (by simp [locsInit, setLocal])
    (by simp [locsInit, setLocal]) (by simp [locsInit, setLocal])
    hget hFlt hLen (entries.length * 32 + 26) (by omega)
  refine ⟨endSt, ?_, hNew, hR⟩
  refine runJvmRes_of_runJvmResFast0 pvmRrHooks _ _ _ _ rfl ?_
  have hPre : runJvmResFast pvmRrHooks (entries.length * 32 + 40) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 0
      RoundRectangleProto_Companion_ADAPTER_1_decode_prog (initPvmState [(0, self), (1, .heapRef rAddr)] jh) =
      runJvmResFast pvmRrHooks (entries.length * 32 + 26) RoundRectangleProto_Companion_ADAPTER_1_decode_prog 14
        (RoundRectangleProto_Companion_ADAPTER_1_decode_prog.drop 14) ⟨14, [], locsInit, jh, ()⟩ := by
    have hfl : entries.length * 32 + 40 = (entries.length * 32 + 26) + 14 := by omega
    rw [hfl]
    dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_Companion_ADAPTER_1_decode_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_fconst pvmRrHooks, pvm_runFast_fstore pvmRrHooks]
    rw [pvm_runFast_fconst pvmRrHooks, pvm_runFast_fstore pvmRrHooks]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_astore pvmRrHooks, pvm_runFast_iconst pvmRrHooks, pvm_runFast_istore pvmRrHooks]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_reader_beginMessage pvmRrHooks (fun _ => rfl) hget)]
    rw [pvm_runFast_lstore pvmRrHooks]; rfl
  exact hPre.trans hLoop

theorem roundRectangleProto_adapter_redact_equiv (self : PvmVal) (msgAddr : Nat)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes pvmRrHooks 15 RoundRectangleProto_Companion_ADAPTER_1_redact_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString [])))) := by
  dsimp only
  have hcopy : ∀ {pc : Nat} {rest : List PvmVal} {locs : Nat → PvmVal},
      stepInstr pvmRrHooks
        (.invokestatic pvmClsRr "copy$default"
          "(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;FFLokio/ByteString;ILjava/lang/Object;)Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;")
        ⟨pc, .null :: .i32 3 :: .ext (.byteString []) :: .f32 (Float32.ofBits 0) ::
          .f32 (Float32.ofBits 0) :: .heapRef msgAddr :: rest, locs, jh, ()⟩ =
        .inl (some ⟨pc + 1, .heapRef jh.objects.size :: rest, locs,
          (jh.alloc (.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString []))))).2, ()⟩) := by
    intro pc rest locs
    have h1 : stepInstr pvmRrHooks
        (.invokestatic pvmClsRr "copy$default"
          "(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;FFLokio/ByteString;ILjava/lang/Object;)Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;")
        ⟨pc, .null :: .i32 3 :: .ext (.byteString []) :: .f32 (Float32.ofBits 0) ::
          .f32 (Float32.ofBits 0) :: .heapRef msgAddr :: rest, locs, jh, ()⟩ =
        (match some (3 : UInt32), some (Float32.ofBits 0), some (Float32.ofBits 0),
            pvmGetField? jh msgAddr "size_fraction",
            pvmGetField? jh msgAddr "corner_fraction",
            pvmGetField? jh msgAddr "unknownFields" with
          | some mask, some sf0, some cf0, some (.f32 origSf), some (.f32 origCf), some origUnk =>
            let sf' := if (mask &&& 1) != 0 then origSf else sf0
            let cf' := if (mask &&& 2) != 0 then origCf else cf0
            let uu := if (mask &&& 4) != 0 then origUnk else .ext (.byteString [])
            if !uu.isNull then
              let (na, h') := jh.alloc (.instance pvmClsRr (pvmMkRrProtoFields sf' cf' uu))
              .inl (some ⟨pc + 1, .heapRef na :: rest, locs, h', ()⟩)
            else .inr none
          | _, _, _, _, _, _ => .inr none) := rfl
    rw [h1]; unfold pvmGetField?; rw [hget]; rfl
  jvm_to_fast
  · dsimp only [initPvmState, initJvmState, List.foldl, RoundRectangleProto_Companion_ADAPTER_1_redact_prog]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_ldcStr pvmRrHooks, pvm_runFast_checkNotNullParam pvmRrHooks rfl]
    rw [pvm_runFast_aload pvmRrHooks]; conv => lhs; arg 6; arg 2; simp [setLocal]
    rw [pvm_runFast_fconst pvmRrHooks, pvm_runFast_fconst pvmRrHooks]
    rw [pvm_runFast_step pvmRrHooks (hs := pvm_step_getstatic_resolve pvmRrHooks hEmpty rfl)]
    rw [pvm_runFast_iconst pvmRrHooks, pvm_runFast_aconstNull pvmRrHooks]
    rw [pvm_runFast_step pvmRrHooks (hs := hcopy)]
    exact pvm_runFast_areturn pvmRrHooks
  · exact jvmHeap_get?_alloc_self jh _

theorem roundRectangleProto_adapter_encodedSize_1_equiv (self : PvmVal) (msgAddr : Nat)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none) :
    let expected := UInt32.ofNat u.length +
      (if pvmFloat32Eq sf (Float32.ofBits 0) then 0 else pvmFloatSizeWithTag 1 sf) +
      (if pvmFloat32Eq cf (Float32.ofBits 0) then 0 else pvmFloatSizeWithTag 2 cf)
    ∃ endSt,
      runJvmRes (pvmRrBridgeHooks 50) 10 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_1_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.i32 expected, endSt) := by
  obtain ⟨endInner, hInner, _⟩ :=
    roundRectangleProto_adapter_encodedSize_equiv self msgAddr sf cf u h jh hget hFlt
  refine pvm_bridge_encodedSize_1_equiv (pvmRrBridgeHooks 50) rfl pvmClsRr pvmClsRrAdapter
    self msgAddr _ _ jh endInner hget ?_
  intro pc rest locs
  have h1 : stepInstr (pvmRrBridgeHooks 50)
      (.invokevirtual pvmClsRrAdapter "encodedSize"
        "(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)I")
      ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encodedSize_prog
          (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem roundRectangleProto_adapter_encode_2_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none) :
    let expectedEvs := evs ++
      (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [.floatTag 1 sf]) ++
      (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [.floatTag 2 cf]) ++
      [.rawBytes u]
    ∃ endSt,
      runJvmRes (pvmRrBridgeHooks 50) 10 RoundRectangleProto_Companion_ADAPTER_1_encode_2_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  obtain ⟨endInner, hInner, hEvs⟩ :=
    roundRectangleProto_adapter_encode_equiv self wAddr msgAddr hne evs sf cf u h jh hw hmsg hFlt
  refine pvm_bridge_encode_2_equiv (pvmRrBridgeHooks 50) pvmClsRr pvmClsRrAdapter
    self wAddr msgAddr _ _ jh endInner hmsg hEvs ?_
  intro pc rest locs
  have h1 : stepInstr (pvmRrBridgeHooks 50)
      (.invokevirtual pvmClsRrAdapter "encode"
        "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)V")
      ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_prog
          (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) with
        | some (_, eSt) => .inl (some ⟨pc + 1, rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem roundRectangleProto_adapter_encode_3_equiv (self : PvmVal) (wAddr msgAddr : Nat)
    (hne : wAddr ≠ msgAddr) (evs : List PvmWriteEvent)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hw : jh.get? wAddr = some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog evs))]))
    (hmsg : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none) :
    let expectedEvs := evs ++ [.rawBytes u] ++
      (if pvmFloat32Eq cf (Float32.ofBits 0) then [] else [.floatTag 2 cf]) ++
      (if pvmFloat32Eq sf (Float32.ofBits 0) then [] else [.floatTag 1 sf])
    ∃ endSt,
      runJvmRes (pvmRrBridgeHooks 50) 10 RoundRectangleProto_Companion_ADAPTER_1_encode_3_prog
        (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? wAddr =
        some (.instance pvmClsRevProtoWriter [("events", .ext (.writeLog expectedEvs))]) := by
  obtain ⟨endInner, hInner, hEvs⟩ :=
    roundRectangleProto_adapter_encode_1_equiv self wAddr msgAddr hne evs sf cf u h jh hw hmsg hFlt
  refine pvm_bridge_encode_3_equiv (pvmRrBridgeHooks 50) pvmClsRr pvmClsRrAdapter
    self wAddr msgAddr _ _ jh endInner hmsg hEvs ?_
  intro pc rest locs
  have h1 : stepInstr (pvmRrBridgeHooks 50)
      (.invokevirtual pvmClsRrAdapter "encode"
        "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)V")
      ⟨pc, .heapRef msgAddr :: .heapRef wAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmRrHooks 50 RoundRectangleProto_Companion_ADAPTER_1_encode_1_prog
          (initPvmState [(0, self), (1, .heapRef wAddr), (2, .heapRef msgAddr)] jh) with
        | some (_, eSt) => .inl (some ⟨pc + 1, rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem roundRectangleProto_adapter_decode_1_equiv (self : PvmVal) (rAddr : Nat)
    (tok : UInt64) (entries : List PvmReadEntry) (hValid : ∀ e ∈ entries, pvmRrEntryValid e)
    (unkBytes : List UInt8) (jh : JvmHeap PvmExt)
    (hget : jh.get? rAddr = some (.instance pvmClsProtoReader
      [("state", .ext (.readerState ⟨tok, entries, none, [], unkBytes⟩))]))
    (hFlt : jh.getStatic? pvmClsProtoAdapter "FLOAT" = none)
    (hLen : jh.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none) :
    let finalRes := pvmFoldRrEntries (Float32.ofBits 0) (Float32.ofBits 0) [] entries
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes (pvmRrBridgeHooks (entries.length * 32 + 40)) 10
        RoundRectangleProto_Companion_ADAPTER_1_decode_1_prog
        (initPvmState [(0, self), (1, .heapRef rAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields finalRes.1 finalRes.2.1 (.ext (.byteString unkBytes)))) := by
  obtain ⟨endInner, hInner, hNew, _⟩ :=
    roundRectangleProto_adapter_decode_equiv self rAddr tok entries hValid unkBytes jh hget hFlt hLen
  refine pvm_bridge_decode_1_equiv (pvmRrBridgeHooks (entries.length * 32 + 40)) pvmClsRr pvmClsRrAdapter
    self rAddr _ jh endInner hNew ?_
  intro pc rest locs
  have h1 : stepInstr (pvmRrBridgeHooks (entries.length * 32 + 40))
      (.invokevirtual pvmClsRrAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;")
      ⟨pc, .heapRef rAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmRrHooks (entries.length * 32 + 40)
          RoundRectangleProto_Companion_ADAPTER_1_decode_prog
          (initPvmState [(0, self), (1, .heapRef rAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

theorem roundRectangleProto_adapter_redact_1_equiv (self : PvmVal) (msgAddr : Nat)
    (sf cf : Float32) (u : List UInt8) (h : UInt32) (jh : JvmHeap PvmExt)
    (hget : jh.get? msgAddr =
      some (.instance pvmClsRr
        [("corner_fraction", .f32 cf), ("size_fraction", .f32 sf),
         ("unknownFields", .ext (.byteString u)),
         ("adapter", .ext (.protoAdapter .roundRectangle)), ("hashCode", .i32 h)]))
    (hEmpty : jh.getStatic? "okio/ByteString" "EMPTY" = none) :
    let newAddr := jh.objects.size
    ∃ endSt,
      runJvmRes (pvmRrBridgeHooks 15) 10 RoundRectangleProto_Companion_ADAPTER_1_redact_1_prog
        (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr =
        some (.instance pvmClsRr (pvmMkRrProtoFields sf cf (.ext (.byteString [])))) := by
  obtain ⟨endInner, hInner, hNew⟩ :=
    roundRectangleProto_adapter_redact_equiv self msgAddr sf cf u h jh hget hEmpty
  refine pvm_bridge_redact_1_equiv (pvmRrBridgeHooks 15) pvmClsRr pvmClsRrAdapter
    self msgAddr _ _ jh endInner hget hNew ?_
  intro pc rest locs
  have h1 : stepInstr (pvmRrBridgeHooks 15)
      (.invokevirtual pvmClsRrAdapter "redact"
        "(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;")
      ⟨pc, .heapRef msgAddr :: self :: rest, locs, jh, ()⟩ =
      (match runJvmRes pvmRrHooks 15 RoundRectangleProto_Companion_ADAPTER_1_redact_prog
          (initPvmState [(0, self), (1, .heapRef msgAddr)] jh) with
        | some (retVal, eSt) => .inl (some ⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, ()⟩)
        | none => .inr none) := rfl
  exact h1.trans (by rw [hInner])

end Preferences.KotlinJvmVerification
