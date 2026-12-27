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
import ComposeLife.PreferencesProto.Model

namespace ComposeLife.PreferencesProto.Contract

open PreferencesProto.Model

/-- Exact JVM class, method, and descriptor strings for `:preferences-proto`. -/
def algorithmProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/AlgorithmProto"
def currentShapeTypeProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto"
def darkThemeConfigProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto"
def quickAccessSettingProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto"
def toolConfigProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/ToolConfigProto"
def dateTimePeriodProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto"
def uuidProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/UUIDProto"
def roundRectangleProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto"
def preferencesProtoClass : String :=
  "com/alexvanyo/composelife/preferences/proto/PreferencesProto"

def getValueMethod : String := "getValue"
def getValueDesc : String := "()I"
def fromValueMethod : String := "fromValue"
def encodeMethod : String := "encode"
def decodeMethod : String := "decode"
def encodedSizeMethod : String := "encodedSize"
def redactMethod : String := "redact"
def copyMethod : String := "copy"
def copyDefaultMethod : String := "copy$default"

/-- Cross-module assume-guarantee contract for a Wire `WireEnum` class exported to downstream
    modules (`:preferences`):
    - `fromValueRange`: `fromValue(v)` returns the unique enum constant for every valid wire value
      `0 ≤ v < numConstants`, and returns `null` for every out-of-range wire value.
    - `adapterFromValueMatches`: `ADAPTER.fromValue(v)` agrees identically with `fromValue(v)`.
    - `getValueMatches`: `getValue()` returns the exact integer wire value stored on the instance.

    Discharged against compiled `:preferences-proto` JVM bytecode in
    `preferences-proto/lean/proofs/KotlinJvmEquiv/ProtoEnums.lean`. -/
structure ProtoEnumCalleeContract {Ext : Type}
    (numConstants : Nat)
    (expectedConst : Nat → Jvm.JvmVal Ext)
    (invokeFromValue : UInt32 → Option (Jvm.JvmVal Ext))
    (invokeAdapterFromValue : UInt32 → Option (Jvm.JvmVal Ext))
    (invokeGetValue : UInt32 → Option (Jvm.JvmVal Ext)) : Prop where
  fromValueInRange :
    ∀ v : UInt32, v.toNat < numConstants →
      invokeFromValue v = some (expectedConst v.toNat)
  fromValueOutOfRange :
    ∀ v : UInt32, numConstants ≤ v.toNat →
      invokeFromValue v = some .null
  adapterFromValueMatches :
    ∀ v : UInt32, invokeAdapterFromValue v = invokeFromValue v
  getValueMatches :
    ∀ v : UInt32, invokeGetValue v = some (.i32 v)

/-- Cross-module assume-guarantee contract for a single-string Wire value message
    (`DateTimePeriodProto` or `UUIDProto`) exported to `:preferences`:
    - `getValueMatches`: `getValue()` returns the stored string payload.
    - `copyUpdatesValue`: `copy(value, unknownFields)` produces a message with the updated value
      and unknown fields.
    - `redactClearsUnknownFields`: `ADAPTER.redact(msg)` preserves `value` and clears
      `unknownFields` to `ByteString.EMPTY`.
    - `encodeOmitsDefault`: `ADAPTER.encode(writer, msg)` writes tag 1 iff `value ≠ ""` followed
      by `unknownFields`.
    - `decodeFoldsStream`: `ADAPTER.decode(reader)` folds incoming tag-1 string fields and
      unknown bytes into the decoded message.

    Discharged against compiled `:preferences-proto` JVM bytecode in
    `preferences-proto/lean/proofs/KotlinJvmEquiv/ProtoValueMessages.lean`. -/
structure StringValueProtoCalleeContract {Msg WriteLog ReadStream : Type}
    (encodeSpec : String → List UInt8 → WriteLog)
    (decodeSpec : ReadStream → List UInt8 → Msg)
    (mkMsg : String → List UInt8 → Msg)
    (invokeGetValue : String → List UInt8 → Option String)
    (invokeCopy : String → List UInt8 → Option Msg)
    (invokeRedact : String → List UInt8 → Option Msg)
    (invokeEncode : String → List UInt8 → Option WriteLog)
    (invokeDecode : ReadStream → List UInt8 → Option Msg) : Prop where
  getValueMatches :
    ∀ s u, invokeGetValue s u = some s
  copyUpdatesValue :
    ∀ s u, invokeCopy s u = some (mkMsg s u)
  redactClearsUnknownFields :
    ∀ s u, invokeRedact s u = some (mkMsg s [])
  encodeOmitsDefault :
    ∀ s u, invokeEncode s u = some (encodeSpec s u)
  decodeFoldsStream :
    ∀ stream u, invokeDecode stream u = some (decodeSpec stream u)

/-- Cross-module assume-guarantee contract for `RoundRectangleProto` exported to `:preferences`:
    - `gettersMatch`: `getSize_fraction()` and `getCorner_fraction()` return the exact IEEE-754
      `Float32` fields.
    - `copyUpdatesFields`: `copy(sf, cf, unknownFields)` constructs the updated message.
    - `redactClearsUnknownFields`: `ADAPTER.redact(msg)` preserves `(sf, cf)` and clears
      `unknownFields`.
    - `encodeOmitsDefault`: `ADAPTER.encode(writer, msg)` writes tag 1 iff `sf ≠ 0.0f` and
      tag 2 iff `cf ≠ 0.0f`, followed by `unknownFields`.
    - `decodeFoldsStream`: `ADAPTER.decode(reader)` folds incoming float fields and unknown bytes.

    Discharged against compiled `:preferences-proto` JVM bytecode in
    `preferences-proto/lean/proofs/KotlinJvmEquiv/ProtoValueMessages.lean`. -/
structure RoundRectangleProtoCalleeContract {Msg WriteLog ReadStream : Type}
    (encodeSpec : Float32 → Float32 → List UInt8 → WriteLog)
    (decodeSpec : ReadStream → List UInt8 → Msg)
    (mkMsg : Float32 → Float32 → List UInt8 → Msg)
    (invokeGetSizeFraction : Float32 → Float32 → List UInt8 → Option Float32)
    (invokeGetCornerFraction : Float32 → Float32 → List UInt8 → Option Float32)
    (invokeCopy : Float32 → Float32 → List UInt8 → Option Msg)
    (invokeRedact : Float32 → Float32 → List UInt8 → Option Msg)
    (invokeEncode : Float32 → Float32 → List UInt8 → Option WriteLog)
    (invokeDecode : ReadStream → List UInt8 → Option Msg) : Prop where
  getSizeFractionMatches :
    ∀ sf cf u, invokeGetSizeFraction sf cf u = some sf
  getCornerFractionMatches :
    ∀ sf cf u, invokeGetCornerFraction sf cf u = some cf
  copyUpdatesFields :
    ∀ sf cf u, invokeCopy sf cf u = some (mkMsg sf cf u)
  redactClearsUnknownFields :
    ∀ sf cf u, invokeRedact sf cf u = some (mkMsg sf cf [])
  encodeOmitsDefault :
    ∀ sf cf u, invokeEncode sf cf u = some (encodeSpec sf cf u)
  decodeFoldsStream :
    ∀ stream u, invokeDecode stream u = some (decodeSpec stream u)

/-- Cross-module assume-guarantee contract for `PreferencesProto` exported to `:preferences`:
    - `copyMatches`: `PreferencesProto.copy(...)` allocates a fresh message with the supplied
      24 fields and zeroed cached `hashCode`.
    - `copyDefaultMatches`: `PreferencesProto.copy$default(...)` merges masked fields with the
      receiver's existing fields.
    - `redactMatches`: `ADAPTER.redact(msg)` recursively redacts submessages and clears
      `unknownFields`.
    - `encodedSizeMatches`: `ADAPTER.encodedSize(msg)` matches the proto3 wire-size specification.
    - `encodeMatches`: `ADAPTER.encode(writer, msg)` writes non-default fields in tag order plus
      `unknownFields`.
    - `decodeMatches`: `ADAPTER.decode(reader)` folds wire events into a `PreferencesProto`
      instance, routing unknown tags and unknown enum values to `unknownFields`.

    Discharged against compiled `:preferences-proto` JVM bytecode in
    `preferences-proto/lean/proofs/KotlinJvmEquiv/PreferencesProtoMessage.lean`. -/
structure PreferencesProtoMessageCalleeContract {Msg Obj WriteLog ReadInput : Type}
    (mkObj : Msg → Obj)
    (copyDefaultSpec : Msg → Msg → UInt32 → Msg)
    (redactSpec : Msg → Msg)
    (encodedSizeSpec : Msg → UInt32)
    (encodeSpec : Msg → WriteLog)
    (decodeSpec : ReadInput → Msg)
    (invokeCopy : Msg → Option Obj)
    (invokeCopyDefault : Msg → Msg → UInt32 → Option Obj)
    (invokeRedact : Msg → Option Obj)
    (invokeEncodedSize : Msg → Option UInt32)
    (invokeEncode : Msg → Option WriteLog)
    (invokeDecode : ReadInput → Option Obj) : Prop where
  copyMatches :
    ∀ m, invokeCopy m = some (mkObj m)
  copyDefaultMatches :
    ∀ base ovr mask, invokeCopyDefault base ovr mask = some (mkObj (copyDefaultSpec base ovr mask))
  redactMatches :
    ∀ m, invokeRedact m = some (mkObj (redactSpec m))
  encodedSizeMatches :
    ∀ m, invokeEncodedSize m = some (encodedSizeSpec m)
  encodeMatches :
    ∀ m, invokeEncode m = some (encodeSpec m)
  decodeMatches :
    ∀ inp, invokeDecode inp = some (mkObj (decodeSpec inp))

/-- Bundled cross-module assume-guarantee contract for `:preferences-proto` covering all 5 Wire
    enums, all 3 value messages, and the root `PreferencesProto` message (all 27 JVM classes). -/
def PreferencesProtoCalleeContract
    (algEnumContract shapeTypeEnumContract darkThemeEnumContract
     quickAccessEnumContract toolConfigEnumContract
     dateTimePeriodContract uuidContract roundRectangleContract
     preferencesProtoContract : Prop) : Prop :=
  algEnumContract ∧
  shapeTypeEnumContract ∧
  darkThemeEnumContract ∧
  quickAccessEnumContract ∧
  toolConfigEnumContract ∧
  dateTimePeriodContract ∧
  uuidContract ∧
  roundRectangleContract ∧
  preferencesProtoContract

end ComposeLife.PreferencesProto.Contract
