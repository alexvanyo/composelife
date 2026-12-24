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

namespace Preferences.KotlinJvmVerification

open Preferences.KotlinJvmBytecode
open Jvm

set_option maxRecDepth 8000

/-! ### Constants & Pure Models for `PreferencesProto` -/

def ppmClsProto : String :=
  "com/alexvanyo/composelife/preferences/proto/PreferencesProto"

def ppmClsCompanion : String :=
  "com/alexvanyo/composelife/preferences/proto/PreferencesProto$Companion"

def ppmClsAdapter : String :=
  "com/alexvanyo/composelife/preferences/proto/PreferencesProto$Companion$ADAPTER$1"

def ppmInitDesc : String :=
  "(Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;Ljava/util/List;ZZZLcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;ZZZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;ZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lokio/ByteString;)V"

def ppmInitDefaultDesc : String :=
  "(Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;Ljava/util/List;ZZZLcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;ZZZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;ZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V"

def ppmCopyDesc : String :=
  "(Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;Ljava/util/List;ZZZLcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;ZZZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;ZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lokio/ByteString;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;"

def ppmCopyDefaultDesc : String :=
  "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;Ljava/util/List;ZZZLcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;ZZZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;ZLcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;Lokio/ByteString;ILjava/lang/Object;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;"

def ppmNewBuilderMsg : String :=
  "Builders are deprecated and only available in a javaInterop build; see https://square.github.io/wire/wire_compiler/#kotlin"

inductive PpmAdapterKind where
  | algorithm
  | currentShapeType
  | roundRectangle
  | uuid
  | darkThemeConfig
  | quickAccess
  | quickAccessPacked
  | bool
  | toolConfig
  | dateTimePeriod
  | preferencesProto
  deriving DecidableEq, BEq

inductive PpmExt where
  | alg (id : Nat)
  | shapeType (id : Nat)
  | roundRect (id : Nat)
  | uuid (id : Nat)
  | darkTheme (id : Nat)
  | qaList (xs : List Nat)
  | qaElem (id : Nat)
  | toolConfig (id : Nat)
  | period (id : Nat)
  | byteString (id : Nat)
  | fieldEncoding (isLenDelim : Bool)
  | syntaxProto3
  | kclass (cls : String)
  | adapter (kind : PpmAdapterKind)
  | protoWriter
  | reverseProtoWriter
  | protoReader
  deriving DecidableEq, BEq

abbrev PpmVal := Jvm.JvmVal PpmExt

inductive PpmEncodedEntry where
  | tagVal (adapter : PpmAdapterKind) (tag : UInt32) (v : PpmVal)
  | unknownBytes (bsId : Nat)

/-- Scalar tags that reject `FieldEncoding.LENGTH_DELIMITED` in `decode`'s first `tableswitch`. -/
inductive PpmScalarTag where
  | t1 | t2 | t4 | t6 | t7 | t8 | t9 | t10 | t11 | t12 | t13 | t16 | t20
  deriving DecidableEq, BEq

def PpmScalarTag.toTag : PpmScalarTag → UInt32
  | .t1 => 1 | .t2 => 2 | .t4 => 4 | .t6 => 6 | .t7 => 7 | .t8 => 8 | .t9 => 9
  | .t10 => 10 | .t11 => 11 | .t12 => 12 | .t13 => 13 | .t16 => 16 | .t20 => 20

inductive PpmDecodeEvent where
  | alg (v : Nat)
  | algUnknownEnum (rawVal : UInt32)
  | shapeType (v : Nat)
  | shapeTypeUnknownEnum (rawVal : UInt32)
  | roundRect (v : Nat)
  | roundRectSessionId (v : Nat)
  | roundRectValueId (v : Nat)
  | darkTheme (v : Nat)
  | darkThemeUnknownEnum (rawVal : UInt32)
  | quickAccess (v : Nat)
  | quickAccessUnknownEnum (rawVal : UInt32)
  | disableAgsl (b : Bool)
  | disableOpengl (b : Bool)
  | doNotKeepProcess (b : Bool)
  | touchTool (v : Nat)
  | touchToolUnknownEnum (rawVal : UInt32)
  | stylusTool (v : Nat)
  | stylusToolUnknownEnum (rawVal : UInt32)
  | mouseTool (v : Nat)
  | mouseToolUnknownEnum (rawVal : UInt32)
  | completedOnboarding (b : Bool)
  | enableClipboard (b : Bool)
  | syncMetered (b : Bool)
  | syncPeriod (v : Nat)
  | syncPeriodSessionId (v : Nat)
  | syncPeriodValueId (v : Nat)
  | windowShapeClipping (b : Bool)
  | pruningPeriod (v : Nat)
  | pruningPeriodSessionId (v : Nat)
  | pruningPeriodValueId (v : Nat)
  | unknownTag (extra : Nat) (hBound : extra < 1000000) (isLenDelim : Bool)
  | lenDelimMismatch (st : PpmScalarTag)

def PpmDecodeEvent.tag : PpmDecodeEvent → UInt32
  | .alg _ | .algUnknownEnum _ => 1
  | .shapeType _ | .shapeTypeUnknownEnum _ => 2
  | .roundRect _ => 3
  | .darkTheme _ | .darkThemeUnknownEnum _ => 4
  | .quickAccess _ | .quickAccessUnknownEnum _ => 5
  | .disableAgsl _ => 6
  | .disableOpengl _ => 7
  | .doNotKeepProcess _ => 8
  | .touchTool _ | .touchToolUnknownEnum _ => 9
  | .stylusTool _ | .stylusToolUnknownEnum _ => 10
  | .mouseTool _ | .mouseToolUnknownEnum _ => 11
  | .completedOnboarding _ => 12
  | .enableClipboard _ => 13
  | .roundRectSessionId _ => 14
  | .roundRectValueId _ => 15
  | .syncMetered _ => 16
  | .syncPeriod _ => 17
  | .syncPeriodSessionId _ => 18
  | .syncPeriodValueId _ => 19
  | .windowShapeClipping _ => 20
  | .pruningPeriod _ => 21
  | .pruningPeriodSessionId _ => 22
  | .pruningPeriodValueId _ => 23
  | .unknownTag extra _ _ => UInt32.ofNat (24 + extra)
  | .lenDelimMismatch st => st.toTag

def PpmDecodeEvent.isLenDelim : PpmDecodeEvent → Bool
  | .roundRect _ | .roundRectSessionId _ | .roundRectValueId _
  | .quickAccess _ | .quickAccessUnknownEnum _
  | .syncPeriod _ | .syncPeriodSessionId _ | .syncPeriodValueId _
  | .pruningPeriod _ | .pruningPeriodSessionId _ | .pruningPeriodValueId _ => true
  | .unknownTag _ _ b => b
  | .lenDelimMismatch _ => true
  | _ => false

structure PpmHeap where
  writerLog : List PpmEncodedEntry := []
  readerEvents : List PpmDecodeEvent := []
  readerToken : UInt64 := 0
  readerUnknown : Nat := 0
  readerUnknownAdded : List (UInt32 × UInt64) := []
  readerUnknownRead : List UInt32 := []
  readerHasMerges : Bool := false
  readerMergesEnded : Bool := false

abbrev PpmState := Jvm.JvmState PpmExt PpmHeap

structure PpmOracle where
  hashAlg : Nat → UInt32 := fun _ => 0
  hashShape : Nat → UInt32 := fun _ => 0
  hashRoundRect : Nat → UInt32 := fun _ => 0
  hashUuid : Nat → UInt32 := fun _ => 0
  hashDark : Nat → UInt32 := fun _ => 0
  hashQaList : List Nat → UInt32 := fun _ => 0
  hashTool : Nat → UInt32 := fun _ => 0
  hashPeriod : Nat → UInt32 := fun _ => 0
  hashByteString : Nat → UInt32 := fun _ => 0
  byteStringSize : Nat → UInt32 := fun _ => 0
  encodedSizeWithTag : PpmAdapterKind → UInt32 → PpmVal → UInt32 := fun _ _ _ => 0
  fmtExt : PpmExt → String := fun _ => ""
  redactRoundRect : Nat → Nat := id
  redactUuid : Nat → Nat := id
  redactPeriod : Nat → Nat := id
  mergeSubmessage : UInt32 → Option Nat → Nat → Nat := fun _ _ incoming => incoming
  finishMergeSubmessage : UInt32 → Option Nat → Option Nat := fun _ cur => cur

structure PpmModel where
  algorithm : Nat
  currentShapeType : Nat
  roundRectangle : Option Nat
  roundRectangleSessionId : Option Nat
  roundRectangleValueId : Option Nat
  darkThemeConfig : Nat
  quickAccessSettings : List Nat
  disableAgsl : Bool
  disableOpengl : Bool
  doNotKeepProcess : Bool
  touchToolConfig : Nat
  stylusToolConfig : Nat
  mouseToolConfig : Nat
  completedClipboardWatchingOnboarding : Bool
  enableClipboardWatching : Bool
  synchronizePatternCollectionsOnMeteredNetwork : Bool
  patternCollectionsSynchronizationPeriod : Option Nat
  patternCollectionsSynchronizationPeriodSessionId : Option Nat
  patternCollectionsSynchronizationPeriodValueId : Option Nat
  enableWindowShapeClipping : Bool
  cellStatePruningPeriod : Option Nat
  cellStatePruningPeriodSessionId : Option Nat
  cellStatePruningPeriodValueId : Option Nat
  unknownFields : Nat
  deriving DecidableEq

def ppmDefaultModel : PpmModel where
  algorithm := 0
  currentShapeType := 0
  roundRectangle := none
  roundRectangleSessionId := none
  roundRectangleValueId := none
  darkThemeConfig := 0
  quickAccessSettings := []
  disableAgsl := false
  disableOpengl := false
  doNotKeepProcess := false
  touchToolConfig := 0
  stylusToolConfig := 0
  mouseToolConfig := 0
  completedClipboardWatchingOnboarding := false
  enableClipboardWatching := false
  synchronizePatternCollectionsOnMeteredNetwork := false
  patternCollectionsSynchronizationPeriod := none
  patternCollectionsSynchronizationPeriodSessionId := none
  patternCollectionsSynchronizationPeriodValueId := none
  enableWindowShapeClipping := false
  cellStatePruningPeriod := none
  cellStatePruningPeriodSessionId := none
  cellStatePruningPeriodValueId := none
  unknownFields := 0

def ppmBoolToI32 (b : Bool) : UInt32 :=
  if b then 1 else 0

def ppmBoolHash (b : Bool) : UInt32 :=
  if b then 1231 else 1237

def ppmOptRoundRectVal : Option Nat → PpmVal
  | none => .null
  | some id => .ext (.roundRect id)

def ppmOptUuidVal : Option Nat → PpmVal
  | none => .null
  | some id => .ext (.uuid id)

def ppmOptPeriodVal : Option Nat → PpmVal
  | none => .null
  | some id => .ext (.period id)

def ppmExtractOptRoundRect : PpmVal → Option (Option Nat)
  | .null => some none
  | .ext (.roundRect id) => some (some id)
  | _ => none

def ppmExtractOptUuid : PpmVal → Option (Option Nat)
  | .null => some none
  | .ext (.uuid id) => some (some id)
  | _ => none

def ppmExtractOptPeriod : PpmVal → Option (Option Nat)
  | .null => some none
  | .ext (.period id) => some (some id)
  | _ => none

def ppmFields (m : PpmModel) (cachedHash : UInt32 := 0) : List (String × PpmVal) :=
  [ ("quick_access_settings", .ext (.qaList m.quickAccessSettings))
  , ("cell_state_pruning_period_value_id", ppmOptUuidVal m.cellStatePruningPeriodValueId)
  , ("cell_state_pruning_period_session_id", ppmOptUuidVal m.cellStatePruningPeriodSessionId)
  , ("cell_state_pruning_period", ppmOptPeriodVal m.cellStatePruningPeriod)
  , ("enable_window_shape_clipping", .i32 (ppmBoolToI32 m.enableWindowShapeClipping))
  , ("pattern_collections_synchronization_period_value_id",
      ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId)
  , ("pattern_collections_synchronization_period_session_id",
      ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId)
  , ("pattern_collections_synchronization_period",
      ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod)
  , ("synchronize_pattern_collections_on_metered_network",
      .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork))
  , ("enable_clipboard_watching", .i32 (ppmBoolToI32 m.enableClipboardWatching))
  , ("completed_clipboard_watching_onboarding", .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding))
  , ("mouse_tool_config", .ext (.toolConfig m.mouseToolConfig))
  , ("stylus_tool_config", .ext (.toolConfig m.stylusToolConfig))
  , ("touch_tool_config", .ext (.toolConfig m.touchToolConfig))
  , ("do_not_keep_process", .i32 (ppmBoolToI32 m.doNotKeepProcess))
  , ("disable_opengl", .i32 (ppmBoolToI32 m.disableOpengl))
  , ("disable_agsl", .i32 (ppmBoolToI32 m.disableAgsl))
  , ("dark_theme_config", .ext (.darkTheme m.darkThemeConfig))
  , ("round_rectangle_value_id", ppmOptUuidVal m.roundRectangleValueId)
  , ("round_rectangle_session_id", ppmOptUuidVal m.roundRectangleSessionId)
  , ("round_rectangle", ppmOptRoundRectVal m.roundRectangle)
  , ("current_shape_type", .ext (.shapeType m.currentShapeType))
  , ("algorithm", .ext (.alg m.algorithm))
  , ("hashCode", .i32 cachedHash)
  , ("unknownFields", .ext (.byteString m.unknownFields))
  , ("adapter", .ext (.adapter .preferencesProto))
  ]

def ppmInitState (slots : List (Nat × PpmVal)) (jh : Jvm.JvmHeap PpmExt := {})
    (hp : PpmHeap := {}) : PpmState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def ppmExtractQaElems : List PpmVal → Option (List Nat)
  | [] => some []
  | .ext (.qaElem x) :: rest => (ppmExtractQaElems rest).map (x :: ·)
  | _ :: _ => none

def ppmJoinStrings (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ ppmJoinStrings sep rest

def ppmExtractStrElems : List PpmVal → Option (List String)
  | [] => some []
  | .str s :: rest => (ppmExtractStrElems rest).map (s :: ·)
  | _ :: _ => none

/-! ### Layer-0 Base Hooks for `PreferencesProto` -/

def ppmIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "com/squareup/wire/Message" => true
  | "com/alexvanyo/composelife/preferences/proto/PreferencesProto$Companion$ADAPTER$1",
      "com/squareup/wire/ProtoAdapter" => true
  | "java/lang/AssertionError", "java/lang/Error" => true
  | "java/lang/AssertionError", "java/lang/Throwable" => true
  | "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException", "java/lang/IllegalArgumentException" => true
  | "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException", "java/lang/RuntimeException" => true
  | "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException", "java/lang/Exception" => true
  | "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def ppmCheckInstanceOfExt (cls : String) : PpmExt → Bool
  | .alg _ => cls == "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" || cls == "java/lang/Object"
  | .shapeType _ =>
    cls == "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" || cls == "java/lang/Object"
  | .roundRect _ =>
    cls == "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" || cls == "java/lang/Object"
  | .uuid _ => cls == "com/alexvanyo/composelife/preferences/proto/UUIDProto" || cls == "java/lang/Object"
  | .darkTheme _ =>
    cls == "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" || cls == "java/lang/Object"
  | .qaList _ =>
    cls == "java/util/List" || cls == "java/util/Collection" || cls == "java/lang/Iterable" ||
      cls == "java/lang/Object"
  | .qaElem _ =>
    cls == "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" || cls == "java/lang/Object"
  | .toolConfig _ =>
    cls == "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" || cls == "java/lang/Object"
  | .period _ =>
    cls == "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" || cls == "java/lang/Object"
  | .byteString _ => cls == "okio/ByteString" || cls == "java/lang/Object"
  | .fieldEncoding _ => cls == "com/squareup/wire/FieldEncoding" || cls == "java/lang/Object"
  | .syntaxProto3 => cls == "com/squareup/wire/Syntax" || cls == "java/lang/Object"
  | .kclass _ => cls == "kotlin/reflect/KClass" || cls == "java/lang/Object"
  | .adapter _ => cls == "com/squareup/wire/ProtoAdapter" || cls == "java/lang/Object"
  | .protoWriter => cls == "com/squareup/wire/ProtoWriter" || cls == "java/lang/Object"
  | .reverseProtoWriter => cls == "com/squareup/wire/ReverseProtoWriter" || cls == "java/lang/Object"
  | .protoReader => cls == "com/squareup/wire/ProtoReader" || cls == "java/lang/Object"

def ppmResolveStatic (_st : PpmState) (cls field desc : String) : Option PpmVal :=
  match cls with
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" =>
    match field, desc with
    | "ALGORITHM_UNKNOWN", "Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;" => some (.ext (.alg 0))
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .algorithm))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" =>
    match field, desc with
    | "CURRENT_SHAPE_TYPE_UNKNOWN", "Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;" =>
      some (.ext (.shapeType 0))
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .currentShapeType))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" =>
    match field, desc with
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .roundRectangle))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/UUIDProto" =>
    match field, desc with
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .uuid))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" =>
    match field, desc with
    | "DARK_THEME_UNKNOWN", "Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;" =>
      some (.ext (.darkTheme 0))
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .darkThemeConfig))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" =>
    match field, desc with
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .quickAccess))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" =>
    match field, desc with
    | "TOOL_CONFIG_UNKNOWN", "Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;" =>
      some (.ext (.toolConfig 0))
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .toolConfig))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" =>
    match field, desc with
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .dateTimePeriod))
    | _, _ => none
  | "com/alexvanyo/composelife/preferences/proto/PreferencesProto" =>
    match field, desc with
    | "ADAPTER", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .preferencesProto))
    | _, _ => none
  | "com/squareup/wire/FieldEncoding" =>
    match field, desc with
    | "LENGTH_DELIMITED", "Lcom/squareup/wire/FieldEncoding;" => some (.ext (.fieldEncoding true))
    | "VARINT", "Lcom/squareup/wire/FieldEncoding;" => some (.ext (.fieldEncoding false))
    | _, _ => none
  | "com/squareup/wire/ProtoAdapter" =>
    match field, desc with
    | "BOOL", "Lcom/squareup/wire/ProtoAdapter;" => some (.ext (.adapter .bool))
    | _, _ => none
  | "com/squareup/wire/Syntax" =>
    match field, desc with
    | "PROTO_3", "Lcom/squareup/wire/Syntax;" => some (.ext .syntaxProto3)
    | _, _ => none
  | "okio/ByteString" =>
    match field, desc with
    | "EMPTY", "Lokio/ByteString;" => some (.ext (.byteString 0))
    | _, _ => none
  | _ => none

def ppmReadProtoField (jh : Jvm.JvmHeap PpmExt) (addr : Nat) (fname : String) : Option PpmVal :=
  match jh.get? addr with
  | some (.instance cls fields) =>
    if cls == ppmClsProto then (fields.find? (fun (f, _) => f == fname)).map Prod.snd else none
  | _ => none

def ppmBaseStepNewClass (st : PpmState) (cls : String) : Option PpmState ⊕ Option PpmVal :=
  match cls with
  | "java/util/ArrayList" =>
    .inl (some { st with pc := st.pc + 1, stack := .allocRef "java/util/ArrayList" :: st.stack })
  | _ =>
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })

def ppmBaseStepInvokeSpecial (st : PpmState) (cls method desc : String) : Option PpmState ⊕ Option PpmVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  | "java/lang/AssertionError", "<init>", "(Ljava/lang/Object;)V", msg :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "java/lang/AssertionError" _) =>
      let h' := st.jvmHeap.set addr (.instance "java/lang/AssertionError" [("detailMessage", msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _ => .inr none
  | "com/squareup/wire/Message", "<init>", "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V",
      unk :: adp :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls fields) =>
      if ppmIsSubtypeOf objCls "com/squareup/wire/Message" then
        let fields' := ("hashCode", .i32 0) :: ("unknownFields", unk) :: ("adapter", adp) :: fields
        let h' := st.jvmHeap.set addr (.instance objCls fields')
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | _ => .inr none
  | "com/squareup/wire/ProtoAdapter", "<init>",
      "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V",
      src :: idVal :: syn :: typeUrl :: kcls :: enc :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance objCls _) =>
      if ppmIsSubtypeOf objCls "com/squareup/wire/ProtoAdapter" then
        let h' := st.jvmHeap.set addr (.instance objCls
          [("fieldEncoding", enc), ("type", kcls), ("typeUrl", typeUrl),
           ("syntax", syn), ("identity", idVal), ("source", src)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | _ => .inr none
  | _, _, _, _ => .inr none

def ppmBaseStepInvokeStatic (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  match cls, method, desc, st.stack with
  | "java/lang/Boolean", "hashCode", "(Z)I", v :: rest =>
    match v.asI32? with
    | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 (if x != 0 then 1231 else 1237) :: rest })
    | none => .inr none
  | "java/lang/Long", "valueOf", "(J)Ljava/lang/Long;", v :: rest =>
    match v.asI64? with
    | some x => .inl (some { st with pc := st.pc + 1, stack := .boxedLong x :: rest })
    | none => .inr none
  | "kotlin/collections/CollectionsKt", "emptyList", "()Ljava/util/List;", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.qaList []) :: rest })
  | "kotlin/collections/CollectionsKt", "joinToString$default",
      "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;",
      .null :: _mask :: .null :: .null :: _lim :: .str post :: .str pre :: .str sep :: .heapRef listAddr :: rest =>
    match st.jvmHeap.get? listAddr with
    | some (.instance "java/util/ArrayList" fields) =>
      match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd with
      | some (.heapRef arrAddr) =>
        match st.jvmHeap.get? arrAddr with
        | some (.objArray _ elems) =>
          match ppmExtractStrElems elems.toList with
          | some strs =>
            .inl (some { st with pc := st.pc + 1, stack := .str (pre ++ ppmJoinStrings sep strs ++ post) :: rest })
          | none => .inr none
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "kotlin/jvm/internal/Reflection", "getOrCreateKotlinClass", "(Ljava/lang/Class;)Lkotlin/reflect/KClass;",
      .classRef c :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.kclass c) :: rest })
  | "com/squareup/wire/internal/Internal", "immutableCopyOf",
      "(Ljava/lang/String;Ljava/util/List;)Ljava/util/List;", listVal :: .str _ :: rest =>
    match listVal with
    | .ext (.qaList xs) =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaList xs) :: rest })
    | .heapRef listAddr =>
      match st.jvmHeap.get? listAddr with
      | some (.instance "java/util/ArrayList" fields) =>
        match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd with
        | some (.heapRef arrAddr) =>
          match st.jvmHeap.get? arrAddr with
          | some (.objArray _ elems) =>
            match ppmExtractQaElems elems.toList with
            | some xs => .inl (some { st with pc := st.pc + 1, stack := .ext (.qaList xs) :: rest })
            | none => .inr none
          | _ => .inr none
        | _ => .inr none
      | _ => .inr none
    | _ => .inr none
  | "com/squareup/wire/internal/Internal", "decodeMessageOrDefer",
      "(Lcom/squareup/wire/ProtoAdapter;Lcom/squareup/wire/ProtoReader;ILjava/lang/Object;)Ljava/lang/Object;",
      curVal :: tagVal :: .ext .protoReader :: .ext (.adapter kind) :: rest =>
    match tagVal.asI32?, st.heap.readerEvents with
    | some t, ev :: evRest =>
      match kind, ev, curVal with
      | .roundRectangle, .roundRect v, _ =>
        match ppmExtractOptRoundRect curVal with
        | some curOpt =>
          let merged := oracle.mergeSubmessage t curOpt v
          let hp' : PpmHeap := { st.heap with readerEvents := evRest }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.roundRect merged) :: rest, heap := hp' })
        | none => .inr none
      | .uuid, .roundRectSessionId v, _
      | .uuid, .roundRectValueId v, _
      | .uuid, .syncPeriodSessionId v, _
      | .uuid, .syncPeriodValueId v, _
      | .uuid, .pruningPeriodSessionId v, _
      | .uuid, .pruningPeriodValueId v, _ =>
        match ppmExtractOptUuid curVal with
        | some curOpt =>
          let merged := oracle.mergeSubmessage t curOpt v
          let hp' : PpmHeap := { st.heap with readerEvents := evRest }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid merged) :: rest, heap := hp' })
        | none => .inr none
      | .dateTimePeriod, .syncPeriod v, _
      | .dateTimePeriod, .pruningPeriod v, _ =>
        match ppmExtractOptPeriod curVal with
        | some curOpt =>
          let merged := oracle.mergeSubmessage t curOpt v
          let hp' : PpmHeap := { st.heap with readerEvents := evRest }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.period merged) :: rest, heap := hp' })
        | none => .inr none
      | _, _, _ => .inr none
    | _, _ => .inr none
  | "com/squareup/wire/internal/Internal", "hasMerges", "(Lcom/squareup/wire/ProtoReader;)Z",
      .ext .protoReader :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (ppmBoolToI32 st.heap.readerHasMerges) :: rest })
  | "com/squareup/wire/internal/Internal", "finishMerge",
      "(Lcom/squareup/wire/ProtoReader;ILcom/squareup/wire/ProtoAdapter;Ljava/lang/Object;)Ljava/lang/Object;",
      curVal :: .ext (.adapter kind) :: tagVal :: .ext .protoReader :: rest =>
    match tagVal.asI32? with
    | some t =>
      match kind with
      | .roundRectangle =>
        match ppmExtractOptRoundRect curVal with
        | some curOpt =>
          let stk' := ppmOptRoundRectVal (oracle.finishMergeSubmessage t curOpt) :: rest
          .inl (some { st with pc := st.pc + 1, stack := stk' })
        | none => .inr none
      | .uuid =>
        match ppmExtractOptUuid curVal with
        | some curOpt =>
          let stk' := ppmOptUuidVal (oracle.finishMergeSubmessage t curOpt) :: rest
          .inl (some { st with pc := st.pc + 1, stack := stk' })
        | none => .inr none
      | .dateTimePeriod =>
        match ppmExtractOptPeriod curVal with
        | some curOpt =>
          let stk' := ppmOptPeriodVal (oracle.finishMergeSubmessage t curOpt) :: rest
          .inl (some { st with pc := st.pc + 1, stack := stk' })
        | none => .inr none
      | _ => .inr none
    | none => .inr none
  | "com/squareup/wire/internal/Internal", "endMerges", "(Lcom/squareup/wire/ProtoReader;)V",
      .ext .protoReader :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with readerMergesEnded := true } })
  | _, _, _, _ => .inr none

def ppmBaseStepInvokeInterface (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  match cls, method, desc, st.stack with
  | "java/util/Collection", "isEmpty", "()Z", .ext (.qaList xs) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.isEmpty then 1 else 0) :: rest })
  | _, _, _, _ => .inr none

def ppmBaseStepInvokeVirtual (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  match cls with
  | "com/alexvanyo/composelife/preferences/proto/PreferencesProto" =>
    match method, desc, st.stack with
    | "unknownFields", "()Lokio/ByteString;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "unknownFields" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "newBuilder", "()Ljava/lang/Void;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance c _) =>
        if c == ppmClsProto then .inl (some { st with pc := st.pc + 1, stack := .null :: rest }) else .inr none
      | _ => .inr none
    | "getAlgorithm", "()Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "algorithm" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getCurrent_shape_type", "()Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "current_shape_type" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getRound_rectangle", "()Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "round_rectangle" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getRound_rectangle_session_id", "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "round_rectangle_session_id" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getRound_rectangle_value_id", "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "round_rectangle_value_id" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getDark_theme_config", "()Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "dark_theme_config" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getQuick_access_settings", "()Ljava/util/List;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "quick_access_settings" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getDisable_agsl", "()Z", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "disable_agsl" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getDisable_opengl", "()Z", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "disable_opengl" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getDo_not_keep_process", "()Z", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "do_not_keep_process" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getTouch_tool_config", "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "touch_tool_config" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getStylus_tool_config", "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "stylus_tool_config" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getMouse_tool_config", "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;",
        .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "mouse_tool_config" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getCompleted_clipboard_watching_onboarding", "()Z", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "completed_clipboard_watching_onboarding" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getEnable_clipboard_watching", "()Z", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "enable_clipboard_watching" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSynchronize_pattern_collections_on_metered_network", "()Z", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "synchronize_pattern_collections_on_metered_network" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getPattern_collections_synchronization_period",
        "()Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "pattern_collections_synchronization_period" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getPattern_collections_synchronization_period_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "pattern_collections_synchronization_period_session_id" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getPattern_collections_synchronization_period_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "pattern_collections_synchronization_period_value_id" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getEnable_window_shape_clipping", "()Z", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "enable_window_shape_clipping" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getCell_state_pruning_period",
        "()Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "cell_state_pruning_period" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getCell_state_pruning_period_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "cell_state_pruning_period_session_id" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getCell_state_pruning_period_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .heapRef addr :: rest =>
      match ppmReadProtoField st.jvmHeap addr "cell_state_pruning_period_value_id" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "okio/ByteString" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.byteString id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashByteString id) :: rest })
    | "size", "()I", .ext (.byteString id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.byteStringSize id) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.alg id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashAlg id) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.shapeType id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashShape id) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.roundRect id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashRoundRect id) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/proto/UUIDProto" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.uuid id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashUuid id) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.darkTheme id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashDark id) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.toolConfig id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashTool id) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.period id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashPeriod id) :: rest })
    | _, _, _ => .inr none
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "hashCode", "()I", .ext (.qaList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.hashQaList xs) :: rest })
    | _, _, _ => .inr none
  | "com/squareup/wire/ProtoAdapter" =>
    match method, desc, st.stack with
    | "asPacked", "()Lcom/squareup/wire/ProtoAdapter;", .ext (.adapter .quickAccess) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.adapter .quickAccessPacked) :: rest })
    | "encodedSizeWithTag", "(ILjava/lang/Object;)I", valArg :: tagVal :: .ext (.adapter kind) :: rest =>
      match tagVal.asI32? with
      | some t =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (oracle.encodedSizeWithTag kind t valArg) :: rest })
      | none => .inr none
    | "encodeWithTag", "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V",
        valArg :: tagVal :: .ext .protoWriter :: .ext (.adapter kind) :: rest =>
      match tagVal.asI32? with
      | some t =>
        let hp' : PpmHeap := { st.heap with writerLog := st.heap.writerLog ++ [.tagVal kind t valArg] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "encodeWithTag", "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V",
        valArg :: tagVal :: .ext .reverseProtoWriter :: .ext (.adapter kind) :: rest =>
      match tagVal.asI32? with
      | some t =>
        let hp' : PpmHeap := { st.heap with writerLog := st.heap.writerLog ++ [.tagVal kind t valArg] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "redact", "(Ljava/lang/Object;)Ljava/lang/Object;", valArg :: .ext (.adapter kind) :: rest =>
      match kind, valArg with
      | .roundRectangle, .ext (.roundRect id) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.roundRect (oracle.redactRoundRect id)) :: rest })
      | .uuid, .ext (.uuid id) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid (oracle.redactUuid id)) :: rest })
      | .dateTimePeriod, .ext (.period id) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.period (oracle.redactPeriod id)) :: rest })
      | _, _ => .inr none
    | "decode", "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;",
        .ext .protoReader :: .ext (.adapter kind) :: rest =>
      match kind, st.heap.readerEvents with
      | .algorithm, .alg v :: evRest =>
        let hp' : PpmHeap := { st.heap with readerEvents := evRest }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alg v) :: rest, heap := hp' })
      | .currentShapeType, .shapeType v :: evRest =>
        let hp' : PpmHeap := { st.heap with readerEvents := evRest }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.shapeType v) :: rest, heap := hp' })
      | .darkThemeConfig, .darkTheme v :: evRest =>
        let hp' : PpmHeap := { st.heap with readerEvents := evRest }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.darkTheme v) :: rest, heap := hp' })
      | .toolConfig, .touchTool v :: evRest
      | .toolConfig, .stylusTool v :: evRest
      | .toolConfig, .mouseTool v :: evRest =>
        let hp' : PpmHeap := { st.heap with readerEvents := evRest }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig v) :: rest, heap := hp' })
      | .bool, .disableAgsl b :: evRest
      | .bool, .disableOpengl b :: evRest
      | .bool, .doNotKeepProcess b :: evRest
      | .bool, .completedOnboarding b :: evRest
      | .bool, .enableClipboard b :: evRest
      | .bool, .syncMetered b :: evRest
      | .bool, .windowShapeClipping b :: evRest =>
        let hp' : PpmHeap := { st.heap with readerEvents := evRest }
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool b :: rest, heap := hp' })
      | _, _ => .inr none
    | "tryDecode", "(Lcom/squareup/wire/ProtoReader;Ljava/util/List;)V",
        .heapRef listAddr :: .ext .protoReader :: .ext (.adapter .quickAccess) :: rest =>
      match st.heap.readerEvents, st.jvmHeap.get? listAddr with
      | .quickAccess v :: evRest, some (.instance "java/util/ArrayList" fields) =>
        match (fields.find? (fun (f, _) => f == "arr")).map Prod.snd with
        | some (.heapRef arrAddr) =>
          match st.jvmHeap.get? arrAddr with
          | some (.objArray arrCls elems) =>
            let h' := st.jvmHeap.set arrAddr (.objArray arrCls (elems.push (.ext (.qaElem v))))
            let hp' : PpmHeap := { st.heap with readerEvents := evRest }
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h', heap := hp' })
          | _ => .inr none
        | _ => .inr none
      | _, _ => .inr none
    | _, _, _ => .inr none
  | "com/squareup/wire/ProtoWriter" =>
    match method, desc, st.stack with
    | "writeBytes", "(Lokio/ByteString;)V", .ext (.byteString bsId) :: .ext .protoWriter :: rest =>
      let hp' : PpmHeap := { st.heap with writerLog := st.heap.writerLog ++ [.unknownBytes bsId] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/squareup/wire/ReverseProtoWriter" =>
    match method, desc, st.stack with
    | "writeBytes", "(Lokio/ByteString;)V", .ext (.byteString bsId) :: .ext .reverseProtoWriter :: rest =>
      let hp' : PpmHeap := { st.heap with writerLog := st.heap.writerLog ++ [.unknownBytes bsId] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/squareup/wire/ProtoReader" =>
    match method, desc, st.stack with
    | "beginMessage", "()J", .ext .protoReader :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.readerToken :: rest })
    | "nextTag", "()I", .ext .protoReader :: rest =>
      let tag : UInt32 := match st.heap.readerEvents with
        | [] => 4294967295
        | ev :: _ => ev.tag
      .inl (some { st with pc := st.pc + 1, stack := .i32 tag :: rest })
    | "peekFieldEncoding", "()Lcom/squareup/wire/FieldEncoding;", .ext .protoReader :: rest =>
      match st.heap.readerEvents with
      | ev :: _ =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.fieldEncoding ev.isLenDelim) :: rest })
      | [] => .inr none
    | "readUnknownField", "(I)V", tagVal :: .ext .protoReader :: rest =>
      match tagVal.asI32?, st.heap.readerEvents with
      | some t, _ :: evRest =>
        let hp' : PpmHeap :=
          { st.heap with readerEvents := evRest, readerUnknownRead := st.heap.readerUnknownRead ++ [t] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _, _ => .inr none
    | "addUnknownField", "(ILcom/squareup/wire/FieldEncoding;Ljava/lang/Object;)V",
        .boxedLong lv :: .ext (.fieldEncoding false) :: tagVal :: .ext .protoReader :: rest =>
      match tagVal.asI32? with
      | some t =>
        let hp' : PpmHeap :=
          { st.heap with readerUnknownAdded := st.heap.readerUnknownAdded ++ [(t, lv)] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | none => .inr none
    | "endMessageAndGetUnknownFields", "(J)Lokio/ByteString;", tokVal :: .ext .protoReader :: rest =>
      match tokVal.asI64? with
      | some tok =>
        if tok == st.heap.readerToken then
          .inl (some { st with pc := st.pc + 1, stack := .ext (.byteString st.heap.readerUnknown) :: rest })
        else .inr none
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

def ppmBaseHooks (oracle : PpmOracle) : Jvm.JvmHooks PpmExt PpmHeap where
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  stepNewClass := ppmBaseStepNewClass
  isSubtypeOf := ppmIsSubtypeOf
  checkInstanceOf := Jvm.defaultCheckInstanceOf ppmCheckInstanceOfExt
  checkCast := Jvm.defaultCheckCast (fun cls e => if ppmCheckInstanceOfExt cls e then some (.ext e) else none)
  resolveStatic := ppmResolveStatic
  stepInvokeSpecial := ppmBaseStepInvokeSpecial
  stepInvokeStatic := ppmBaseStepInvokeStatic oracle
  stepInvokeInterface := ppmBaseStepInvokeInterface
  stepInvokeVirtual := ppmBaseStepInvokeVirtual oracle
  formatConcatArgExt := fun _ _ v => match v with | .ext e => some (oracle.fmtExt e) | _ => none

/-! ### Reusable Fast Stepping Helpers -/

private theorem ppmBoolToI32_narrow (b : Bool) :
    Jvm.narrowForFieldDesc "Z" (.i32 (ppmBoolToI32 b) : PpmVal) = .i32 (ppmBoolToI32 b) := by
  cases b <;> rfl

private theorem ppmBoolToI32_beq (a b : Bool) :
    (ppmBoolToI32 a == ppmBoolToI32 b) = (a == b) := by
  cases a <;> cases b <;> rfl

private theorem ppmBoolToI32_eq_zero (b : Bool) :
    (ppmBoolToI32 b == 0) = !b := by
  cases b <;> rfl

private theorem ppmSetLocal_self (locs : Nat → PpmVal) (k : Nat) :
    setLocal locs k (locs k) = locs := by
  funext i; dsimp [setLocal]; split <;> simp_all

private theorem ppmSetLocal_same (locs : Nat → PpmVal) (k : Nat) (v1 v2 : PpmVal) :
    setLocal (setLocal locs k v1) k v2 = setLocal locs k v2 := by
  funext i; dsimp [setLocal]; split <;> rfl

private theorem ppmSetLocal_eq (locs : Nat → PpmVal) (k : Nat) (v : PpmVal) :
    setLocal locs k v k = v := by
  dsimp [setLocal]; simp

private theorem ppmSetLocal_ne (locs : Nat → PpmVal) {k j : Nat} (v : PpmVal) (hne : j ≠ k) :
    setLocal locs k v j = locs j := by
  dsimp [setLocal]; simp [hne]

private theorem ppmHeap_set_alloc_self (h : Jvm.JvmHeap PpmExt) (o1 o2 : Jvm.HeapObj PpmExt) :
    (h.alloc o1).2.set h.objects.size o2 = (h.alloc o2).2 := by
  rcases h with ⟨objs, statics⟩
  simp only [Jvm.JvmHeap.alloc, Jvm.JvmHeap.set, Array.size_push, Nat.lt_succ_self, ↓reduceDIte]
  congr 1
  apply Array.ext
  · simp
  · intro i hi1 hi2
    by_cases hlt : i < objs.size
    · have hne : objs.size ≠ i := Nat.ne_of_gt hlt
      simp [Array.getElem_set, Array.getElem_push, hlt, hne]
    · have heq : i = objs.size := by simp at hi1; omega
      subst heq
      simp [Array.getElem_push]

private theorem ppmList_filter_eq_self {α : Type} (p : α → Bool) (xs : List α)
    (h : xs.all p = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.filter, h.1, ih h.2]

private theorem ppmHeap_get?_alloc_ne {jh : Jvm.JvmHeap PpmExt} {obj : Jvm.HeapObj PpmExt} {a : Nat}
    (hne : a ≠ jh.objects.size) :
    (jh.alloc obj).2.get? a = jh.get? a := by
  unfold Jvm.JvmHeap.alloc Jvm.JvmHeap.get?
  rw [Array.getElem?_push]
  simp [hne]

private theorem ppmDecideEq_eq_beq {α : Type} [BEq α] [DecidableEq α] [LawfulBEq α] (a b : α) :
    decide (a = b) = (a == b) := by
  cases h : (a == b) <;> simp_all

private theorem ppmDrop_get0 {α : Type} {l rest : List α} {pc : Nat} {x : α}
    (h : l.drop pc = x :: rest) : l[pc]? = some x := by
  have h0 : (l.drop pc)[0]? = some x := by rw [h]; rfl
  rw [List.getElem?_drop, Nat.add_zero] at h0; exact h0

private theorem ppmDrop_get_k {α : Type} {l tail : List α} {pc k : Nat} {x : α}
    (h : l.drop pc = tail) (hk : tail[k]? = some x) : l[pc + k]? = some x := by
  rw [← List.getElem?_drop, h]; exact hk

private theorem ppmDrop_advance {α : Type} {l tail rest : List α} {pc k : Nat}
    (h : l.drop pc = tail) (hk : tail.drop k = rest) : l.drop (pc + k) = rest := by
  rw [← List.drop_drop, h]; exact hk

private theorem ppmRunRes_step_inl {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel : Nat} {prog : List JvmInstr} {st st' : PpmState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private theorem ppmRunRes_step_inr {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : PpmState} {instr : JvmInstr} {v : PpmVal}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inr (some v)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = some (v, st) := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

private def ppmIsAthrow : JvmInstr → Bool
  | .athrow => true
  | _ => false

private theorem ppmRunHandlers_step_inl {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel : Nat} {prog : List JvmInstr} {st st' : PpmState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hnoathrow : ppmIsAthrow instr = false)
    (hnothrow : (if Jvm.canThrowInstr instr then throwHook st instr else none) = none)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hfetch]
  cases instr <;> simp_all [Jvm.isBranchInstr, ppmIsAthrow]

private theorem ppmRunHandlers_step_inr {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : PpmState} {instr : JvmInstr} {v : PpmVal}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hnoathrow : ppmIsAthrow instr = false)
    (hnothrow : (if Jvm.canThrowInstr instr then throwHook st instr else none) = none)
    (hstep : Jvm.stepInstr hooks instr st = .inr (some v)) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      some (.returned v, st) := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hfetch]
  cases instr <;> simp_all [Jvm.isBranchInstr, ppmIsAthrow]

private theorem ppmRunHandlers_step_athrow_uncaught {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : PpmState} {exVal : PpmVal} {rest : List PpmVal}
    (hfetch : prog[st.pc]? = some .athrow)
    (hstk : st.stack = exVal :: rest)
    (hdisp : Jvm.dispatchException hooks handlers st.pc st exVal = some (.inr exVal)) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      some (.thrown exVal, st) := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hfetch, hstk]
  dsimp only
  rw [hdisp]

private theorem ppmRunHandlers_step_throw_uncaught {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : PpmState} {instr : JvmInstr}
    {exVal : PpmVal} {jh' : Jvm.JvmHeap PpmExt} {hp' : PpmHeap}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hnoathrow : ppmIsAthrow instr = false)
    (hthrow : (if Jvm.canThrowInstr instr then throwHook st instr else none) = some (exVal, jh', hp'))
    (hdisp : Jvm.dispatchException hooks handlers st.pc { st with jvmHeap := jh', heap := hp' } exVal =
      some (.inr exVal)) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      some (.thrown exVal, { st with jvmHeap := jh', heap := hp' }) := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hfetch]
  cases instr <;> simp_all [Jvm.isBranchInstr, ppmIsAthrow]

private theorem ppmDispatch_nil_heapRef {hooks : Jvm.JvmHooks PpmExt PpmHeap} {pc addr : Nat}
    {st : PpmState} {obj : Jvm.HeapObj PpmExt}
    (hget : st.jvmHeap.get? addr = some obj) :
    Jvm.dispatchException hooks [] pc st (.heapRef addr) = some (.inr (.heapRef addr)) := by
  unfold Jvm.dispatchException Jvm.isValidThrowableRef
  simp [hget]; rfl

private theorem ppmRunRes_step_goto {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.goto target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; rfl

private theorem ppmStep_iconst {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {n : UInt32} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.iconst n)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, .i32 n :: stk, locs, jh, hp⟩ :=
  ppmRunRes_step_inl hfetch rfl rfl

private theorem ppmStep_iadd {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {a b : UInt32} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some .iadd) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, hp⟩ :=
  ppmRunRes_step_inl hfetch rfl rfl

private theorem ppmStep_imul {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {a b : UInt32} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some .imul) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, .i32 (a * b) :: stk, locs, jh, hp⟩ :=
  ppmRunRes_step_inl hfetch rfl rfl

private theorem ppmStep_aconstNull {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some .aconstNull) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, .null :: stk, locs, jh, hp⟩ :=
  ppmRunRes_step_inl hfetch rfl rfl

private theorem ppmStep_dup {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {v : PpmVal} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some .dup)
    (hcat : v.isCat2 = false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, v :: v :: stk, locs, jh, hp⟩ := by
  refine ppmRunRes_step_inl hfetch rfl ?_
  unfold Jvm.stepInstr; simp [hcat]

private theorem ppmStep_pop {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {v : PpmVal} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some .pop)
    (hcat : v.isCat2 = false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, stk, locs, jh, hp⟩ := by
  refine ppmRunRes_step_inl hfetch rfl ?_
  unfold Jvm.stepInstr; simp [hcat]

private theorem ppmStep_ldcStr {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {s : String} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.ldcStr s)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, .str s :: stk, locs, jh, hp⟩ :=
  ppmRunRes_step_inl hfetch rfl rfl

private theorem ppmStep_checkNotNullParam {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {s : String} {v : PpmVal} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V"))
    (hnn : v.isNull = false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .str s :: v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, stk, locs, jh, hp⟩ := by
  refine ppmRunRes_step_inl hfetch rfl ?_
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
  simp only [hnn, Bool.false_eq_true, ↓reduceIte]

private theorem ppmRunRes_step_ifnull_true {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.ifnull target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .null :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; rfl

private theorem ppmRunRes_step_ifnull_false {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.ifnull target))
    (hnn : v.isNull = false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [hnn]; rfl

private theorem ppmRunRes_step_ifne_zero {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.ifne target))
    (hz : hooks.isZero? v = some true) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [hz]

private theorem ppmRunRes_step_ifne_nonzero {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.ifne target))
    (hnz : hooks.isZero? v = some false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [hnz]

private theorem ppmRunRes_step_ifeq_zero {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hz : hooks.isZero? v = some true) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [hz]

private theorem ppmRunRes_step_ifeq_nonzero {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hnz : hooks.isZero? v = some false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [hnz]

private theorem ppmRunRes_step_if_acmpne_true {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.if_acmpne target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some true) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [href]

private theorem ppmRunRes_step_if_acmpne_false {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.if_acmpne target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [href]

private theorem ppmRunRes_step_if_acmpeq_true {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.if_acmpeq target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some true) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [href]

private theorem ppmRunRes_step_if_acmpeq_false {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.if_acmpeq target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only; rw [href]

private theorem ppmRunRes_step_if_icmpeq_true {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {av bv : UInt32} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.if_icmpeq target))
    (heq : (av == bv) = true) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only [Jvm.JvmVal.asI32?]; rw [heq]; rfl

private theorem ppmRunRes_step_if_icmpeq_false {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {av bv : UInt32} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hfetch : prog[pc]? = some (.if_icmpeq target))
    (hne : (av == bv) = false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes, hfetch]; dsimp only [Jvm.JvmVal.asI32?]; rw [hne]; rfl

private theorem ppmArrayList_is_list : ppmIsSubtypeOf "java/util/ArrayList" "java/util/List" = true := by decide
private theorem ppmArrayList_is_coll : ppmIsSubtypeOf "java/util/ArrayList" "java/util/Collection" = true := by decide
private theorem ppmArrayList_is_iter : ppmIsSubtypeOf "java/util/ArrayList" "java/lang/Iterable" = true := by decide

private theorem ppmStep_aload {hooks : Jvm.JvmHooks PpmExt PpmHeap} {prog : List JvmInstr}
    {fuel pc slot : Nat} {v : PpmVal} {stk : List PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.aload slot))
    (hl : locs slot = v) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  have hs : Jvm.stepInstr hooks (.aload slot) ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by unfold Jvm.stepInstr; simp [hl]
  exact ppmRunRes_step_inl hf rfl hs

private theorem ppmStep_iload {hooks : Jvm.JvmHooks PpmExt PpmHeap} {prog : List JvmInstr}
    {fuel pc slot : Nat} {v : PpmVal} {stk : List PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.iload slot))
    (hl : locs slot = v) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  have hs : Jvm.stepInstr hooks (.iload slot) ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: stk, locs, jh, hp⟩) := by unfold Jvm.stepInstr; simp [hl]
  exact ppmRunRes_step_inl hf rfl hs

private theorem ppmStep_getfield (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    {pc addr : Nat} {cls : String} (field desc : String) {fields : List (String × PpmVal)} {v : PpmVal}
    {rest : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls field desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfind]

private theorem ppmStep_checkNotNull {hooks : Jvm.JvmHooks PpmExt PpmHeap} {prog : List JvmInstr}
    {fuel pc slot : Nat} {msg : String} {v : PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf0 : prog[pc]? = some (.aload slot))
    (hf1 : prog[pc + 1]? = some (.ldcStr msg))
    (hf2 : prog[pc + 2]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V"))
    (hl : locs slot = v)
    (hnn : v.isNull = false) :
    Jvm.runJvmRes hooks (fuel + 3) prog ⟨pc, [], locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 3, [], locs, jh, hp⟩ := by
  have hs0 : Jvm.stepInstr hooks (.aload slot) ⟨pc, [], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [v], locs, jh, hp⟩) := by unfold Jvm.stepInstr; simp [hl]
  have hs1 : Jvm.stepInstr hooks (.ldcStr msg) ⟨pc + 1, [v], locs, jh, hp⟩ =
      .inl (some ⟨pc + 2, [.str msg, v], locs, jh, hp⟩) := rfl
  have hs2 : Jvm.stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨pc + 2, [.str msg, v], locs, jh, hp⟩ =
      .inl (some ⟨pc + 3, [], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
    simp [hnn]
  rw [ppmRunRes_step_inl (fuel := fuel + 2) hf0 rfl hs0]
  rw [ppmRunRes_step_inl (fuel := fuel + 1) hf1 rfl hs1]
  rw [ppmRunRes_step_inl (fuel := fuel) hf2 rfl hs2]

private theorem ppmStep_init_putfield_ref {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel pc slot : Nat} {field desc : String}
    {fields : List (String × PpmVal)} {v : PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf0 : prog[pc]? = some (.aload 0))
    (hf1 : prog[pc + 1]? = some (.aload slot))
    (hf2 : prog[pc + 2]? = some (.putfield ppmClsProto field desc))
    (hl0 : locs 0 = .heapRef jh.objects.size)
    (hlk : locs slot = v)
    (hfresh : fields.all (fun (f, _) => f != field) = true)
    (hvn : Jvm.narrowForFieldDesc desc v = v) :
    Jvm.runJvmRes (ppmBaseHooks oracle) (fuel + 3) prog
      ⟨pc, [], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩ =
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc + 3, [], locs, (jh.alloc (.instance ppmClsProto ((field, v) :: fields))).2, hp⟩ := by
  have hget := Jvm.jvmHeap_get?_alloc_self jh (.instance ppmClsProto fields)
  have hs0 : Jvm.stepInstr (ppmBaseHooks oracle) (.aload 0)
      ⟨pc, [], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩ =
      .inl (some ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩) := by
    unfold Jvm.stepInstr; simp [hl0]
  have hs1 : Jvm.stepInstr (ppmBaseHooks oracle) (.aload slot)
      ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩ =
      .inl (some ⟨pc + 2, [v, .heapRef jh.objects.size], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩) := by
    unfold Jvm.stepInstr; simp [hlk]
  have hs2 := Jvm.stepInstr_putfield_instance (hooks := ppmBaseHooks oracle)
    (pc := pc + 2) (cls := ppmClsProto) (field := field) (desc := desc)
    (v := v) (rest := []) (locs := locs) (hp := hp) hget (by simp) hvn
  rw [ppmList_filter_eq_self _ _ hfresh, ppmHeap_set_alloc_self] at hs2
  rw [ppmRunRes_step_inl (fuel := fuel + 2) hf0 rfl hs0]
  rw [ppmRunRes_step_inl (fuel := fuel + 1) hf1 rfl hs1]
  rw [ppmRunRes_step_inl (fuel := fuel) hf2 rfl hs2]

private theorem ppmStep_init_putfield_bool {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel pc slot : Nat} {field : String}
    {fields : List (String × PpmVal)} {b : Bool} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf0 : prog[pc]? = some (.aload 0))
    (hf1 : prog[pc + 1]? = some (.iload slot))
    (hf2 : prog[pc + 2]? = some (.putfield ppmClsProto field "Z"))
    (hl0 : locs 0 = .heapRef jh.objects.size)
    (hlk : locs slot = .i32 (ppmBoolToI32 b))
    (hfresh : fields.all (fun (f, _) => f != field) = true) :
    Jvm.runJvmRes (ppmBaseHooks oracle) (fuel + 3) prog
      ⟨pc, [], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩ =
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc + 3, [], locs, (jh.alloc (.instance ppmClsProto ((field, .i32 (ppmBoolToI32 b)) :: fields))).2, hp⟩ := by
  have hget := Jvm.jvmHeap_get?_alloc_self jh (.instance ppmClsProto fields)
  have hs0 : Jvm.stepInstr (ppmBaseHooks oracle) (.aload 0)
      ⟨pc, [], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩ =
      .inl (some ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩) := by
    unfold Jvm.stepInstr; simp [hl0]
  have hs1 : Jvm.stepInstr (ppmBaseHooks oracle) (.iload slot)
      ⟨pc + 1, [.heapRef jh.objects.size], locs, (jh.alloc (.instance ppmClsProto fields)).2, hp⟩ =
      .inl (some ⟨pc + 2, [.i32 (ppmBoolToI32 b), .heapRef jh.objects.size], locs,
        (jh.alloc (.instance ppmClsProto fields)).2, hp⟩) := by
    unfold Jvm.stepInstr; simp [hlk]
  have hs2 := Jvm.stepInstr_putfield_instance (hooks := ppmBaseHooks oracle)
    (pc := pc + 2) (cls := ppmClsProto) (field := field) (desc := "Z")
    (v := .i32 (ppmBoolToI32 b)) (rest := []) (locs := locs) (hp := hp) hget (by simp) (ppmBoolToI32_narrow b)
  rw [ppmList_filter_eq_self _ _ hfresh, ppmHeap_set_alloc_self] at hs2
  rw [ppmRunRes_step_inl (fuel := fuel + 2) hf0 rfl hs0]
  rw [ppmRunRes_step_inl (fuel := fuel + 1) hf1 rfl hs1]
  rw [ppmRunRes_step_inl (fuel := fuel) hf2 rfl hs2]

def ppmModelSlotsQa (selfVal : PpmVal) (m : PpmModel) (qaVal : PpmVal) : List (Nat × PpmVal) :=
  [(0, selfVal),
   (1, .ext (.alg m.algorithm)),
   (2, .ext (.shapeType m.currentShapeType)),
   (3, ppmOptRoundRectVal m.roundRectangle),
   (4, ppmOptUuidVal m.roundRectangleSessionId),
   (5, ppmOptUuidVal m.roundRectangleValueId),
   (6, .ext (.darkTheme m.darkThemeConfig)),
   (7, qaVal),
   (8, .i32 (ppmBoolToI32 m.disableAgsl)),
   (9, .i32 (ppmBoolToI32 m.disableOpengl)),
   (10, .i32 (ppmBoolToI32 m.doNotKeepProcess)),
   (11, .ext (.toolConfig m.touchToolConfig)),
   (12, .ext (.toolConfig m.stylusToolConfig)),
   (13, .ext (.toolConfig m.mouseToolConfig)),
   (14, .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding)),
   (15, .i32 (ppmBoolToI32 m.enableClipboardWatching)),
   (16, .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork)),
   (17, ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod),
   (18, ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId),
   (19, ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId),
   (20, .i32 (ppmBoolToI32 m.enableWindowShapeClipping)),
   (21, ppmOptPeriodVal m.cellStatePruningPeriod),
   (22, ppmOptUuidVal m.cellStatePruningPeriodSessionId),
   (23, ppmOptUuidVal m.cellStatePruningPeriodValueId),
   (24, .ext (.byteString m.unknownFields))]

def ppmModelSlots (selfVal : PpmVal) (m : PpmModel) : List (Nat × PpmVal) :=
  ppmModelSlotsQa selfVal m (.ext (.qaList m.quickAccessSettings))

/-! ### `PreferencesProto.<init>` (Primary 24-arg Constructor — #1) -/

private theorem ppmInit_run_qa (oracle : PpmOracle) (m : PpmModel) (qaVal : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : jh.getStatic? ppmClsProto "ADAPTER" = none)
    (hnnQa : qaVal.isNull = false)
    (hcopy : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokestatic "com/squareup/wire/internal/Internal" "immutableCopyOf"
        "(Ljava/lang/String;Ljava/util/List;)Ljava/util/List;")
      ⟨97, [qaVal, .str "quick_access_settings", .heapRef jh.objects.size],
        (ppmInitState (ppmModelSlotsQa (.heapRef jh.objects.size) m qaVal) (jh.alloc (.instance ppmClsProto [])).2 hp).locals,
        (jh.alloc (.instance ppmClsProto (ppmFields m 0).tail)).2, hp⟩ =
      .inl (some ⟨98, [.ext (.qaList m.quickAccessSettings), .heapRef jh.objects.size],
        (ppmInitState (ppmModelSlotsQa (.heapRef jh.objects.size) m qaVal) (jh.alloc (.instance ppmClsProto [])).2 hp).locals,
        (jh.alloc (.instance ppmClsProto (ppmFields m 0).tail)).2, hp⟩)) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsProto [])).2
    Jvm.runJvmRes (ppmBaseHooks oracle) 110 PreferencesProto_init_prog
      (ppmInitState (ppmModelSlotsQa (.heapRef selfAddr) m qaVal) jh0 hp) =
    some (.unit, ⟨99, [], (ppmInitState (ppmModelSlotsQa (.heapRef selfAddr) m qaVal) jh0 hp).locals,
      (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2, hp⟩) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance ppmClsProto [])).2
  let locs := (ppmInitState (ppmModelSlotsQa (.heapRef selfAddr) m qaVal) jh0 hp).locals
  have hget0 : jh0.get? selfAddr = some (.instance ppmClsProto []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance ppmClsProto [])
  have hstat0 : jh0.getStatic? ppmClsProto "ADAPTER" = none := hstat
  have hs25 : Jvm.stepInstr (ppmBaseHooks oracle)
      (.getstatic ppmClsProto "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨25, [.heapRef selfAddr], locs, jh0, hp⟩ =
      .inl (some ⟨26, [.ext (.adapter .preferencesProto), .heapRef selfAddr], locs, jh0, hp⟩) := by
    unfold Jvm.stepInstr
    simp only [hstat0]
    rfl
  have hs27 : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokespecial "com/squareup/wire/Message" "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V")
      ⟨27, [.ext (.byteString m.unknownFields), .ext (.adapter .preferencesProto), .heapRef selfAddr],
        locs, jh0, hp⟩ =
      .inl (some ⟨28, [], locs,
        (jh.alloc (.instance ppmClsProto
          [("hashCode", .i32 0), ("unknownFields", .ext (.byteString m.unknownFields)),
           ("adapter", .ext (.adapter .preferencesProto))])).2, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
    change (match jh0.get? selfAddr with
      | some (.instance objCls fields) =>
        if ppmIsSubtypeOf objCls "com/squareup/wire/Message" = true then
          Sum.inl (some (⟨28, [], locs,
            jh0.set selfAddr (.instance objCls
              (("hashCode", .i32 0) :: ("unknownFields", .ext (.byteString m.unknownFields)) ::
               ("adapter", .ext (.adapter .preferencesProto)) :: fields)), hp⟩ : PpmState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget0]
    dsimp only [ppmIsSubtypeOf, ppmClsProto]
    rw [ppmHeap_set_alloc_self]
    rfl
  change Jvm.runJvmRes (ppmBaseHooks oracle) 110 PreferencesProto_init_prog ⟨0, [], locs, jh0, hp⟩ = _
  rw [ppmStep_checkNotNull (fuel := 107) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 104) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 101) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 98) rfl rfl rfl rfl hnnQa]
  rw [ppmStep_checkNotNull (fuel := 95) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 92) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 89) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 86) rfl rfl rfl rfl rfl]
  rw [ppmStep_aload (fuel := 85) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 84)
    (instr := .getstatic ppmClsProto "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;") rfl rfl hs25]
  rw [ppmStep_aload (fuel := 83) (locs := locs) (v := .ext (.byteString m.unknownFields)) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 82)
    (instr := .invokespecial "com/squareup/wire/Message" "<init>" "(Lcom/squareup/wire/ProtoAdapter;Lokio/ByteString;)V")
    rfl rfl hs27]
  rw [ppmStep_init_putfield_ref (fuel := 79) (v := .ext (.alg m.algorithm)) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 76) (v := .ext (.shapeType m.currentShapeType)) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 73) (v := ppmOptRoundRectVal m.roundRectangle) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 70) (v := ppmOptUuidVal m.roundRectangleSessionId) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 67) (v := ppmOptUuidVal m.roundRectangleValueId) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 64) (v := .ext (.darkTheme m.darkThemeConfig)) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_bool (fuel := 61) rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_bool (fuel := 58) rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_bool (fuel := 55) rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 52) (v := .ext (.toolConfig m.touchToolConfig)) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 49) (v := .ext (.toolConfig m.stylusToolConfig)) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 46) (v := .ext (.toolConfig m.mouseToolConfig)) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_bool (fuel := 43) rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_bool (fuel := 40) rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_bool (fuel := 37) rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 34) (v := ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 31) (v := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 28) (v := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_bool (fuel := 25) rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 22) (v := ppmOptPeriodVal m.cellStatePruningPeriod) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 19) (v := ppmOptUuidVal m.cellStatePruningPeriodSessionId) rfl rfl rfl rfl rfl rfl rfl]
  rw [ppmStep_init_putfield_ref (fuel := 16) (v := ppmOptUuidVal m.cellStatePruningPeriodValueId) rfl rfl rfl rfl rfl rfl rfl]
  -- pc 94..98: aload 0; ldcStr "quick_access_settings"; aload 7; Internal.immutableCopyOf; putfield
  rw [ppmStep_aload (fuel := 15) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 14) (instr := .ldcStr "quick_access_settings") rfl rfl rfl]; dsimp only
  rw [ppmStep_aload (fuel := 13) (locs := locs) (v := qaVal) rfl rfl]
  change Jvm.runJvmRes (ppmBaseHooks oracle) 13 PreferencesProto_init_prog
    ⟨97, [qaVal, .str "quick_access_settings", .heapRef selfAddr], locs,
      (jh.alloc (.instance ppmClsProto (ppmFields m 0).tail)).2, hp⟩ = _
  rw [ppmRunRes_step_inl (fuel := 12)
    (instr := .invokestatic "com/squareup/wire/internal/Internal" "immutableCopyOf"
      "(Ljava/lang/String;Ljava/util/List;)Ljava/util/List;") rfl rfl hcopy]
  have hget98 := Jvm.jvmHeap_get?_alloc_self jh (.instance ppmClsProto (ppmFields m 0).tail)
  have hs98 := Jvm.stepInstr_putfield_instance (hooks := ppmBaseHooks oracle)
    (pc := 98) (cls := ppmClsProto) (field := "quick_access_settings") (desc := "Ljava/util/List;")
    (v := .ext (.qaList m.quickAccessSettings)) (rest := []) (locs := locs) (hp := hp) hget98 (by simp) rfl
  rw [ppmList_filter_eq_self _ _ (by rfl), ppmHeap_set_alloc_self] at hs98
  change Jvm.runJvmRes (ppmBaseHooks oracle) 12 PreferencesProto_init_prog
    ⟨98, [.ext (.qaList m.quickAccessSettings), .heapRef selfAddr], locs,
      (jh.alloc (.instance ppmClsProto (ppmFields m 0).tail)).2, hp⟩ = _
  rw [ppmRunRes_step_inl (fuel := 11)
    (instr := .putfield ppmClsProto "quick_access_settings" "Ljava/util/List;") rfl rfl hs98]
  exact ppmRunRes_step_inr (fuel := 10) (instr := .vreturn) rfl rfl rfl

private theorem ppmInit_run (oracle : PpmOracle) (m : PpmModel) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : jh.getStatic? ppmClsProto "ADAPTER" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsProto [])).2
    Jvm.runJvmRes (ppmBaseHooks oracle) 110 PreferencesProto_init_prog
      (ppmInitState (ppmModelSlots (.heapRef selfAddr) m) jh0 hp) =
    some (.unit, ⟨99, [], (ppmInitState (ppmModelSlots (.heapRef selfAddr) m) jh0 hp).locals,
      (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2, hp⟩) :=
  ppmInit_run_qa oracle m (.ext (.qaList m.quickAccessSettings)) jh hp hstat rfl (Eq.refl _)

theorem preferencesProto_init_equiv (oracle : PpmOracle) (m : PpmModel)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : jh.getStatic? ppmClsProto "ADAPTER" = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsProto [])).2
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 110 PreferencesProto_init_prog
        (ppmInitState (ppmModelSlots (.heapRef selfAddr) m) jh0 hp) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance ppmClsProto (ppmFields m 0)) := by
  dsimp only
  refine ⟨_, ppmInit_run oracle m jh hp hstat, Jvm.jvmHeap_get?_alloc_self jh _⟩

/-! ### `PreferencesProto` Property Getters (23 methods — #2..#24) -/

private theorem ppmStep_getter {oracle : PpmOracle}
    {prog : List JvmInstr} {field desc : String} {retInstr : JvmInstr}
    {selfAddr : Nat} {m : PpmModel} {cachedHash : UInt32}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {v : PpmVal}
    (hprog : prog = [.aload 0, .getfield ppmClsProto field desc, retInstr])
    (hret : retInstr = .areturn ∨ retInstr = .ireturn)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m cachedHash)))
    (hfind : ((ppmFields m cachedHash).find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 10 prog (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
        some (v, endSt) := by
  subst hprog
  let locs := (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals
  have h0 : Jvm.stepInstr (ppmBaseHooks oracle) (.aload 0) ⟨0, [], locs, jh, hp⟩ =
      .inl (some ⟨1, [.heapRef selfAddr], locs, jh, hp⟩) := rfl
  have h1 := ppmStep_getfield (ppmBaseHooks oracle) field desc (pc := 1) (rest := []) (locs := locs) (hp := hp) hget hfind
  rcases hret with rfl | rfl
  · refine ⟨⟨2, [v], locs, jh, hp⟩, ?_⟩
    change Jvm.runJvmRes (ppmBaseHooks oracle) 10 _ ⟨0, [], locs, jh, hp⟩ = _
    rw [ppmRunRes_step_inl (fuel := 9) (instr := .aload 0) rfl rfl h0]
    rw [ppmRunRes_step_inl (fuel := 8) (instr := .getfield ppmClsProto field desc) rfl rfl h1]
    exact ppmRunRes_step_inr (fuel := 7) (instr := .areturn) rfl rfl rfl
  · refine ⟨⟨2, [v], locs, jh, hp⟩, ?_⟩
    change Jvm.runJvmRes (ppmBaseHooks oracle) 10 _ ⟨0, [], locs, jh, hp⟩ = _
    rw [ppmRunRes_step_inl (fuel := 9) (instr := .aload 0) rfl rfl h0]
    rw [ppmRunRes_step_inl (fuel := 8) (instr := .getfield ppmClsProto field desc) rfl rfl h1]
    exact ppmRunRes_step_inr (fuel := 7) (instr := .ireturn) rfl rfl rfl

theorem preferencesProto_getAlgorithm_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getAlgorithm_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.ext (.alg m.algorithm), endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getCurrent_shape_type_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getCurrent_shape_type_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.ext (.shapeType m.currentShapeType), endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getRound_rectangle_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getRound_rectangle_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (ppmOptRoundRectVal m.roundRectangle, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getRound_rectangle_session_id_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getRound_rectangle_session_id_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (ppmOptUuidVal m.roundRectangleSessionId, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getRound_rectangle_value_id_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getRound_rectangle_value_id_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (ppmOptUuidVal m.roundRectangleValueId, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getDark_theme_config_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getDark_theme_config_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.ext (.darkTheme m.darkThemeConfig), endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getDisable_agsl_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getDisable_agsl_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.i32 (ppmBoolToI32 m.disableAgsl), endSt) :=
  ppmStep_getter rfl (.inr rfl) hget rfl

theorem preferencesProto_getDisable_opengl_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getDisable_opengl_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.i32 (ppmBoolToI32 m.disableOpengl), endSt) :=
  ppmStep_getter rfl (.inr rfl) hget rfl

theorem preferencesProto_getDo_not_keep_process_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getDo_not_keep_process_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.i32 (ppmBoolToI32 m.doNotKeepProcess), endSt) :=
  ppmStep_getter rfl (.inr rfl) hget rfl

theorem preferencesProto_getTouch_tool_config_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getTouch_tool_config_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.ext (.toolConfig m.touchToolConfig), endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getStylus_tool_config_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getStylus_tool_config_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.ext (.toolConfig m.stylusToolConfig), endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getMouse_tool_config_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getMouse_tool_config_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.ext (.toolConfig m.mouseToolConfig), endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getCompleted_clipboard_watching_onboarding_equiv (oracle : PpmOracle)
    (selfAddr : Nat) (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10
      PreferencesProto_getCompleted_clipboard_watching_onboarding_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (.i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding), endSt) :=
  ppmStep_getter rfl (.inr rfl) hget rfl

theorem preferencesProto_getEnable_clipboard_watching_equiv (oracle : PpmOracle)
    (selfAddr : Nat) (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getEnable_clipboard_watching_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (.i32 (ppmBoolToI32 m.enableClipboardWatching), endSt) :=
  ppmStep_getter rfl (.inr rfl) hget rfl

theorem preferencesProto_getSynchronize_pattern_collections_on_metered_network_equiv
    (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10
      PreferencesProto_getSynchronize_pattern_collections_on_metered_network_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (.i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork), endSt) :=
  ppmStep_getter rfl (.inr rfl) hget rfl

theorem preferencesProto_getPattern_collections_synchronization_period_equiv
    (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10
      PreferencesProto_getPattern_collections_synchronization_period_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getPattern_collections_synchronization_period_session_id_equiv
    (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10
      PreferencesProto_getPattern_collections_synchronization_period_session_id_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getPattern_collections_synchronization_period_value_id_equiv
    (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10
      PreferencesProto_getPattern_collections_synchronization_period_value_id_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getEnable_window_shape_clipping_equiv (oracle : PpmOracle)
    (selfAddr : Nat) (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getEnable_window_shape_clipping_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (.i32 (ppmBoolToI32 m.enableWindowShapeClipping), endSt) :=
  ppmStep_getter rfl (.inr rfl) hget rfl

theorem preferencesProto_getCell_state_pruning_period_equiv (oracle : PpmOracle)
    (selfAddr : Nat) (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getCell_state_pruning_period_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (ppmOptPeriodVal m.cellStatePruningPeriod, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getCell_state_pruning_period_session_id_equiv (oracle : PpmOracle)
    (selfAddr : Nat) (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10
      PreferencesProto_getCell_state_pruning_period_session_id_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (ppmOptUuidVal m.cellStatePruningPeriodSessionId, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getCell_state_pruning_period_value_id_equiv (oracle : PpmOracle)
    (selfAddr : Nat) (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10
      PreferencesProto_getCell_state_pruning_period_value_id_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (ppmOptUuidVal m.cellStatePruningPeriodValueId, endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

theorem preferencesProto_getQuick_access_settings_equiv (oracle : PpmOracle)
    (selfAddr : Nat) (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_getQuick_access_settings_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (.ext (.qaList m.quickAccessSettings), endSt) :=
  ppmStep_getter rfl (.inl rfl) hget rfl

/-! ### `PreferencesProto.newBuilder` & Bridge `newBuilder_1` (#25..#26) -/

theorem preferencesProto_newBuilder_throws (oracle : PpmOracle) (selfVal : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    let exAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmResWithHandlers (ppmBaseHooks oracle) [] (fun _ _ => none) 10
        PreferencesProto_newBuilder_prog (ppmInitState [(0, selfVal)] jh hp) =
      some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance "java/lang/AssertionError" [("detailMessage", .str ppmNewBuilderMsg)]) := by
  dsimp only
  let exAddr := jh.objects.size
  let locs := (ppmInitState [(0, selfVal)] jh hp).locals
  let jh1 := (jh.alloc (.instance "java/lang/AssertionError" [])).2
  let jh2 := (jh.alloc (.instance "java/lang/AssertionError" [("detailMessage", .str ppmNewBuilderMsg)])).2
  have hget1 : jh1.get? exAddr = some (.instance "java/lang/AssertionError" []) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hget2 : jh2.get? exAddr =
      some (.instance "java/lang/AssertionError" [("detailMessage", .str ppmNewBuilderMsg)]) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hs3 : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokespecial "java/lang/AssertionError" "<init>" "(Ljava/lang/Object;)V")
      ⟨3, [.str ppmNewBuilderMsg, .heapRef exAddr, .heapRef exAddr], locs, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef exAddr], locs, jh2, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
    change (match jh1.get? exAddr with
      | some (.instance "java/lang/AssertionError" _) =>
        Sum.inl (some (⟨4, [.heapRef exAddr], locs,
          jh1.set exAddr (.instance "java/lang/AssertionError" [("detailMessage", .str ppmNewBuilderMsg)]),
          hp⟩ : PpmState))
      | _ => Sum.inr none) = _
    rw [hget1, ppmHeap_set_alloc_self]
    rfl
  refine ⟨⟨4, [.heapRef exAddr], locs, jh2, hp⟩, ?_, hget2⟩
  change Jvm.runJvmResWithHandlers (ppmBaseHooks oracle) [] (fun _ _ => none) 10
    PreferencesProto_newBuilder_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmRunHandlers_step_inl (fuel := 9) (instr := .newClass "java/lang/AssertionError")
    (st' := ⟨1, [.heapRef exAddr], locs, jh1, hp⟩) rfl rfl rfl rfl rfl]
  rw [ppmRunHandlers_step_inl (fuel := 8) (instr := .dup)
    (st' := ⟨2, [.heapRef exAddr, .heapRef exAddr], locs, jh1, hp⟩) rfl rfl rfl rfl rfl]
  rw [ppmRunHandlers_step_inl (fuel := 7) (instr := .ldcStr ppmNewBuilderMsg)
    (st' := ⟨3, [.str ppmNewBuilderMsg, .heapRef exAddr, .heapRef exAddr], locs, jh1, hp⟩)
    rfl rfl rfl rfl rfl]
  rw [ppmRunHandlers_step_inl (fuel := 6)
    (instr := .invokespecial "java/lang/AssertionError" "<init>" "(Ljava/lang/Object;)V")
    rfl rfl rfl rfl hs3]
  exact ppmRunHandlers_step_athrow_uncaught (fuel := 5) rfl rfl (ppmDispatch_nil_heapRef hget2)

def ppmNewBuilderThrowHook (oracle : PpmOracle) : Jvm.JvmThrowHook PpmExt PpmHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokevirtual "com/alexvanyo/composelife/preferences/proto/PreferencesProto" "newBuilder" "()Ljava/lang/Void;",
        selfVal :: _ =>
      match Jvm.runJvmResWithHandlers (ppmBaseHooks oracle) [] (fun _ _ => none) 10
          PreferencesProto_newBuilder_prog (ppmInitState [(0, selfVal)] st.jvmHeap st.heap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

theorem preferencesProto_newBuilder_1_throws (oracle : PpmOracle) (selfAddr : Nat)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    let exAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmResWithHandlers (ppmBaseHooks oracle) [] (ppmNewBuilderThrowHook oracle) 10
        PreferencesProto_newBuilder_1_prog (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr =
        some (.instance "java/lang/AssertionError" [("detailMessage", .str ppmNewBuilderMsg)]) := by
  dsimp only
  let exAddr := jh.objects.size
  let locs := (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals
  obtain ⟨innerEnd, hInner, hExGet⟩ := preferencesProto_newBuilder_throws oracle (.heapRef selfAddr) jh hp
  refine ⟨⟨1, [.heapRef selfAddr], locs, innerEnd.jvmHeap, innerEnd.heap⟩, ?_, hExGet⟩
  change Jvm.runJvmResWithHandlers (ppmBaseHooks oracle) [] (ppmNewBuilderThrowHook oracle) 10
    PreferencesProto_newBuilder_1_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmRunHandlers_step_inl (fuel := 9) (instr := .aload 0)
    (st' := ⟨1, [.heapRef selfAddr], locs, jh, hp⟩) rfl rfl rfl rfl rfl]
  have hth : (if Jvm.canThrowInstr (.invokevirtual ppmClsProto "newBuilder" "()Ljava/lang/Void;") then
      ppmNewBuilderThrowHook oracle ⟨1, [.heapRef selfAddr], locs, jh, hp⟩
        (.invokevirtual ppmClsProto "newBuilder" "()Ljava/lang/Void;")
      else none) = some (.heapRef exAddr, innerEnd.jvmHeap, innerEnd.heap) := by
    change (match Jvm.runJvmResWithHandlers (ppmBaseHooks oracle) [] (fun _ _ => none) 10
        PreferencesProto_newBuilder_prog (ppmInitState [(0, .heapRef selfAddr)] jh hp) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none) = _
    rw [hInner]
  exact ppmRunHandlers_step_throw_uncaught (fuel := 8)
    (instr := .invokevirtual ppmClsProto "newBuilder" "()Ljava/lang/Void;")
    rfl rfl rfl hth (ppmDispatch_nil_heapRef hExGet)

theorem preferencesProto_newBuilder_1_bridge_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (fields : List (String × PpmVal)) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto fields)) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_newBuilder_1_prog
        (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.null, endSt) := by
  let locs := (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals
  have hs1 : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual ppmClsProto "newBuilder" "()Ljava/lang/Void;")
      ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ =
      .inl (some ⟨2, [.null], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeVirtualGeneric
    change (match jh.get? selfAddr with
      | some (.instance c _) =>
        if (c == ppmClsProto) = true then Sum.inl (some (⟨2, [.null], locs, jh, hp⟩ : PpmState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget]; simp
  refine ⟨⟨3, [.null], locs, jh, hp⟩, ?_⟩
  change Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_newBuilder_1_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 9) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 8) (instr := .invokevirtual ppmClsProto "newBuilder" "()Ljava/lang/Void;") rfl rfl hs1]
  rw [ppmRunRes_step_inl (fuel := 7) (instr := .checkcast "com/squareup/wire/Message$Builder") rfl rfl rfl]
  exact ppmRunRes_step_inr (fuel := 6) (instr := .areturn) rfl rfl rfl

/-! ### `PreferencesProto$Companion.<init>` (#27) & `ADAPTER$1.<init>` (#28) -/

private theorem ppmCompanionInit_run (oracle : PpmOracle) (selfAddr : Nat)
    (fields : List (String × PpmVal)) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsCompanion fields)) :
    Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_Companion_init_prog
      (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
    some (.unit, ⟨2, [], (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals, jh, hp⟩) := by
  let locs := (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals
  have hs1 : Jvm.stepInstr (ppmBaseHooks oracle) (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = .inl (some ⟨2, [], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
    change (match jh.get? selfAddr with
      | some (.instance _ _) => Sum.inl (some (⟨2, [], locs, jh, hp⟩ : PpmState))
      | _ => Sum.inr none) = _
    rw [hget]
  change Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_Companion_init_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 9) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 8) (instr := .invokespecial "java/lang/Object" "<init>" "()V") rfl rfl hs1]
  exact ppmRunRes_step_inr (fuel := 7) (instr := .vreturn) rfl rfl rfl

theorem preferencesProto_companion_init_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (fields : List (String × PpmVal)) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_Companion_init_prog
        (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.unit, endSt) ∧
      endSt.jvmHeap = jh :=
  ⟨_, ppmCompanionInit_run oracle selfAddr fields jh hp hget, rfl⟩

def ppmAdapterFields (enc kcls syn : PpmVal) : List (String × PpmVal) :=
  [("fieldEncoding", enc), ("type", kcls), ("typeUrl", .str "type.googleapis.com/PreferencesProto"),
   ("syntax", syn), ("identity", .null),
   ("source", .str "com/alexvanyo/composelife/preferences/proto/preferences.proto")]

private theorem ppmAdapterInit_run (oracle : PpmOracle) (enc kcls syn : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsAdapter [])).2
    Jvm.runJvmRes (ppmBaseHooks oracle) 20 PreferencesProto_Companion_ADAPTER_1_init_prog
      (ppmInitState [(0, .heapRef selfAddr), (1, enc), (2, kcls), (3, syn)] jh0 hp) =
    some (.unit, ⟨8, [],
      (ppmInitState [(0, .heapRef selfAddr), (1, enc), (2, kcls), (3, syn)] jh0 hp).locals,
      (jh.alloc (.instance ppmClsAdapter (ppmAdapterFields enc kcls syn))).2, hp⟩) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance ppmClsAdapter [])).2
  let locs := (ppmInitState [(0, .heapRef selfAddr), (1, enc), (2, kcls), (3, syn)] jh0 hp).locals
  have hget0 : jh0.get? selfAddr = some (.instance ppmClsAdapter []) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hs7 : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokespecial "com/squareup/wire/ProtoAdapter" "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V")
      ⟨7, [.str "com/alexvanyo/composelife/preferences/proto/preferences.proto", .null, syn,
           .str "type.googleapis.com/PreferencesProto", kcls, enc, .heapRef selfAddr], locs, jh0, hp⟩ =
      .inl (some ⟨8, [], locs, (jh.alloc (.instance ppmClsAdapter (ppmAdapterFields enc kcls syn))).2, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
    change (match jh0.get? selfAddr with
      | some (.instance objCls _) =>
        if ppmIsSubtypeOf objCls "com/squareup/wire/ProtoAdapter" = true then
          Sum.inl (some (⟨8, [], locs,
            jh0.set selfAddr (.instance objCls (ppmAdapterFields enc kcls syn)), hp⟩ : PpmState))
        else Sum.inr none
      | _ => Sum.inr none) = _
    rw [hget0]
    dsimp only [ppmIsSubtypeOf, ppmClsAdapter]
    rw [ppmHeap_set_alloc_self]
    rfl
  change Jvm.runJvmRes (ppmBaseHooks oracle) 20 PreferencesProto_Companion_ADAPTER_1_init_prog
    ⟨0, [], locs, jh0, hp⟩ = _
  rw [ppmStep_aload (fuel := 19) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmStep_aload (fuel := 18) (locs := locs) (v := enc) rfl rfl]
  rw [ppmStep_aload (fuel := 17) (locs := locs) (v := kcls) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 16) (instr := .ldcStr "type.googleapis.com/PreferencesProto") rfl rfl rfl]
  rw [ppmStep_aload (fuel := 15) (locs := locs) (v := syn) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 14) (instr := .aconstNull) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 13)
    (instr := .ldcStr "com/alexvanyo/composelife/preferences/proto/preferences.proto") rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 12)
    (instr := .invokespecial "com/squareup/wire/ProtoAdapter" "<init>"
      "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Ljava/lang/String;Lcom/squareup/wire/Syntax;Ljava/lang/Object;Ljava/lang/String;)V")
    rfl rfl hs7]
  exact ppmRunRes_step_inr (fuel := 11) (instr := .vreturn) rfl rfl rfl

theorem preferencesProto_companion_adapter_init_equiv (oracle : PpmOracle)
    (enc kcls syn : PpmVal) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsAdapter [])).2
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 20 PreferencesProto_Companion_ADAPTER_1_init_prog
        (ppmInitState [(0, .heapRef selfAddr), (1, enc), (2, kcls), (3, syn)] jh0 hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance ppmClsAdapter (ppmAdapterFields enc kcls syn)) := by
  dsimp only
  refine ⟨_, ppmAdapterInit_run oracle enc kcls syn jh hp, Jvm.jvmHeap_get?_alloc_self jh _⟩

/-! ### `PreferencesProto.equals` (#29) -/

def ppmJavaEq (m1 m2 : PpmModel) : Bool :=
  (m1.unknownFields == m2.unknownFields) &&
  (m1.algorithm == m2.algorithm) &&
  (m1.currentShapeType == m2.currentShapeType) &&
  (m1.roundRectangle == m2.roundRectangle) &&
  (m1.roundRectangleSessionId == m2.roundRectangleSessionId) &&
  (m1.roundRectangleValueId == m2.roundRectangleValueId) &&
  (m1.darkThemeConfig == m2.darkThemeConfig) &&
  (m1.quickAccessSettings == m2.quickAccessSettings) &&
  (m1.disableAgsl == m2.disableAgsl) &&
  (m1.disableOpengl == m2.disableOpengl) &&
  (m1.doNotKeepProcess == m2.doNotKeepProcess) &&
  (m1.touchToolConfig == m2.touchToolConfig) &&
  (m1.stylusToolConfig == m2.stylusToolConfig) &&
  (m1.mouseToolConfig == m2.mouseToolConfig) &&
  (m1.completedClipboardWatchingOnboarding == m2.completedClipboardWatchingOnboarding) &&
  (m1.enableClipboardWatching == m2.enableClipboardWatching) &&
  (m1.synchronizePatternCollectionsOnMeteredNetwork == m2.synchronizePatternCollectionsOnMeteredNetwork) &&
  (m1.patternCollectionsSynchronizationPeriod == m2.patternCollectionsSynchronizationPeriod) &&
  (m1.patternCollectionsSynchronizationPeriodSessionId == m2.patternCollectionsSynchronizationPeriodSessionId) &&
  (m1.patternCollectionsSynchronizationPeriodValueId == m2.patternCollectionsSynchronizationPeriodValueId) &&
  (m1.enableWindowShapeClipping == m2.enableWindowShapeClipping) &&
  (m1.cellStatePruningPeriod == m2.cellStatePruningPeriod) &&
  (m1.cellStatePruningPeriodSessionId == m2.cellStatePruningPeriodSessionId) &&
  (m1.cellStatePruningPeriodValueId == m2.cellStatePruningPeriodValueId)

private theorem ppmBaseHooks_isZero? (oracle : PpmOracle) (v : PpmVal) :
    (ppmBaseHooks oracle).isZero? v = v.asI32?.map (· == 0) := rfl

private theorem ppmStep_instanceof_self (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    {pc addr : Nat} {cls : String} {fields : List (String × PpmVal)}
    {rest : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.instanceof cls) ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalInstanceOf?
  dsimp only
  rw [hget]
  simp [Jvm.HeapObj.matchesType]

private theorem ppmStep_checkcast_self (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    {pc addr : Nat} {cls : String} {fields : List (String × PpmVal)}
    {rest : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.checkcast cls) ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  simp [Jvm.HeapObj.matchesType]

private theorem ppmOptRoundRect_equalsModeled (oracle : PpmOracle) (jh : Jvm.JvmHeap PpmExt) (o : Option Nat) :
    (ppmOptRoundRectVal o).equalsModeled jh (fun e => (ppmBaseHooks oracle).beqExt e e) = true := by
  cases o <;> simp only [ppmOptRoundRectVal, Jvm.JvmVal.equalsModeled, ppmBaseHooks, decide_true]

private theorem ppmOptUuid_equalsModeled (oracle : PpmOracle) (jh : Jvm.JvmHeap PpmExt) (o : Option Nat) :
    (ppmOptUuidVal o).equalsModeled jh (fun e => (ppmBaseHooks oracle).beqExt e e) = true := by
  cases o <;> simp only [ppmOptUuidVal, Jvm.JvmVal.equalsModeled, ppmBaseHooks, decide_true]

private theorem ppmOptPeriod_equalsModeled (oracle : PpmOracle) (jh : Jvm.JvmHeap PpmExt) (o : Option Nat) :
    (ppmOptPeriodVal o).equalsModeled jh (fun e => (ppmBaseHooks oracle).beqExt e e) = true := by
  cases o <;> simp only [ppmOptPeriodVal, Jvm.JvmVal.equalsModeled, ppmBaseHooks, decide_true]

private theorem ppmOptRoundRect_beq (oracle : PpmOracle) (a b : Option Nat) :
    Jvm.JvmVal.beqVal (ppmBaseHooks oracle).beqExt (ppmOptRoundRectVal a) (ppmOptRoundRectVal b) = (a == b) := by
  cases a <;> cases b <;> simp [ppmOptRoundRectVal, Jvm.JvmVal.beqVal, ppmBaseHooks, ppmDecideEq_eq_beq]

private theorem ppmOptUuid_beq (oracle : PpmOracle) (a b : Option Nat) :
    Jvm.JvmVal.beqVal (ppmBaseHooks oracle).beqExt (ppmOptUuidVal a) (ppmOptUuidVal b) = (a == b) := by
  cases a <;> cases b <;> simp [ppmOptUuidVal, Jvm.JvmVal.beqVal, ppmBaseHooks, ppmDecideEq_eq_beq]

private theorem ppmOptPeriod_beq (oracle : PpmOracle) (a b : Option Nat) :
    Jvm.JvmVal.beqVal (ppmBaseHooks oracle).beqExt (ppmOptPeriodVal a) (ppmOptPeriodVal b) = (a == b) := by
  cases a <;> cases b <;> simp [ppmOptPeriodVal, Jvm.JvmVal.beqVal, ppmBaseHooks, ppmDecideEq_eq_beq]

private theorem ppmStep_eq_acmp {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr otherAddr : Nat} {field desc : String} {e1 e2 : PpmExt}
    {m1 m2 : PpmModel} {ch1 ch2 : UInt32} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {restEq : Bool} {rest : List JvmInstr}
    (hfuel : minFuel + 8 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 0 :: .getfield ppmClsProto field desc :: .aload 1 :: .checkcast ppmClsProto ::
      .getfield ppmClsProto field desc :: .if_acmpeq pc' :: .iconst 0 :: .ireturn :: rest)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl1 : locs 1 = .heapRef otherAddr)
    (hget1 : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m1 ch1)))
    (hget2 : jh.get? otherAddr = some (.instance ppmClsProto (ppmFields m2 ch2)))
    (hfind1 : ((ppmFields m1 ch1).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext e1))
    (hfind2 : ((ppmFields m2 ch2).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext e2))
    (hpc : pc + 8 = pc')
    (hcont : decide (e1 = e2) = true → ∀ f, minFuel ≤ f →
      prog.drop pc' = rest →
      ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) f prog ⟨pc', [], locs, jh, hp⟩ =
        some (.i32 (if restEq then 1 else 0), endSt)) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, hp⟩ =
        some (.i32 (if (decide (e1 = e2) && restEq) then 1 else 0), endSt) := by
  subst hpc
  have h0 : prog[pc]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 0) rfl
  have h1 : prog[pc + 1]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 1) rfl
  have h2 : prog[pc + 2]? = some (.aload 1) := ppmDrop_get_k hdrop (k := 2) rfl
  have h3 : prog[pc + 3]? = some (.checkcast ppmClsProto) := ppmDrop_get_k hdrop (k := 3) rfl
  have h4 : prog[pc + 4]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 4) rfl
  have h5 : prog[pc + 5]? = some (.if_acmpeq (pc + 8)) := ppmDrop_get_k hdrop (k := 5) rfl
  have h6 : prog[pc + 6]? = some (.iconst 0) := ppmDrop_get_k hdrop (k := 6) rfl
  have h7 : prog[pc + 7]? = some .ireturn := ppmDrop_get_k hdrop (k := 7) rfl
  have hd' : prog.drop (pc + 8) = rest := ppmDrop_advance hdrop (k := 8) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  have hg1 := ppmStep_getfield hooks field desc (pc := pc + 1) (rest := []) (locs := locs) (hp := hp) hget1 hfind1
  have hcast := ppmStep_checkcast_self hooks (pc := pc + 3) (rest := [.ext e1]) (locs := locs) (hp := hp) hget2
  have hg2 := ppmStep_getfield hooks field desc (pc := pc + 4) (rest := [.ext e1]) (locs := locs) (hp := hp) hget2 hfind2
  have hprefix : Jvm.runJvmRes hooks (k + (minFuel + 8)) prog ⟨pc, [], locs, jh, hp⟩ =
      Jvm.runJvmRes hooks (k + minFuel + 3) prog ⟨pc + 5, [.ext e2, .ext e1], locs, jh, hp⟩ := by
    rw [show k + (minFuel + 8) = (k + minFuel + 7) + 1 by omega, ppmStep_aload h0 hl0]
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_inl h1 rfl hg1]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmStep_aload h2 hl1]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmRunRes_step_inl h3 rfl hcast]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_inl h4 rfl hg2]
  by_cases hEq : decide (e1 = e2) = true
  · obtain ⟨endSt, hEnd⟩ := hcont hEq (k + minFuel + 2) (by omega) hd'
    refine ⟨endSt, ?_⟩
    have href : Jvm.JvmVal.refEq? hooks.beqRefExt (.ext e1) (.ext e2) hooks.extDisjointFromHeap = some true := by
      change some (decide (e1 = e2)) = some true; rw [hEq]
    rw [hprefix, hEq, Bool.true_and,
      show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_if_acmpeq_true h5 href]
    exact hEnd
  · have hNe : decide (e1 = e2) = false := Bool.eq_false_iff.mpr hEq
    refine ⟨⟨pc + 7, [.i32 0], locs, jh, hp⟩, ?_⟩
    have href : Jvm.JvmVal.refEq? hooks.beqRefExt (.ext e1) (.ext e2) hooks.extDisjointFromHeap = some false := by
      change some (decide (e1 = e2)) = some false; rw [hNe]
    rw [hprefix, hNe, Bool.false_and,
      show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_if_acmpeq_false h5 href]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega,
      ppmRunRes_step_inl h6 (st' := ⟨pc + 7, [.i32 0], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega]
    exact ppmRunRes_step_inr h7 rfl rfl

private theorem ppmStep_eq_areEqual {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr otherAddr : Nat} {field desc : String} {v1 v2 : PpmVal} {eqB : Bool}
    {m1 m2 : PpmModel} {ch1 ch2 : UInt32} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {restEq : Bool} {rest : List JvmInstr}
    (hfuel : minFuel + 9 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 0 :: .getfield ppmClsProto field desc :: .aload 1 :: .checkcast ppmClsProto ::
      .getfield ppmClsProto field desc ::
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" ::
      .ifne pc' :: .iconst 0 :: .ireturn :: rest)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl1 : locs 1 = .heapRef otherAddr)
    (hget1 : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m1 ch1)))
    (hget2 : jh.get? otherAddr = some (.instance ppmClsProto (ppmFields m2 ch2)))
    (hfind1 : ((ppmFields m1 ch1).find? (fun (f, _) => f == field)).map Prod.snd = some v1)
    (hfind2 : ((ppmFields m2 ch2).find? (fun (f, _) => f == field)).map Prod.snd = some v2)
    (hm1 : v1.equalsModeled jh (fun e => (ppmBaseHooks oracle).beqExt e e) = true)
    (hm2 : v2.equalsModeled jh (fun e => (ppmBaseHooks oracle).beqExt e e) = true)
    (hbeq : Jvm.JvmVal.beqVal (ppmBaseHooks oracle).beqExt v1 v2 = eqB)
    (hpc : pc + 9 = pc')
    (hcont : eqB = true → ∀ f, minFuel ≤ f →
      prog.drop pc' = rest →
      ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) f prog ⟨pc', [], locs, jh, hp⟩ =
        some (.i32 (if restEq then 1 else 0), endSt)) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, hp⟩ =
        some (.i32 (if (eqB && restEq) then 1 else 0), endSt) := by
  subst hpc
  have h0 : prog[pc]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 0) rfl
  have h1 : prog[pc + 1]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 1) rfl
  have h2 : prog[pc + 2]? = some (.aload 1) := ppmDrop_get_k hdrop (k := 2) rfl
  have h3 : prog[pc + 3]? = some (.checkcast ppmClsProto) := ppmDrop_get_k hdrop (k := 3) rfl
  have h4 : prog[pc + 4]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 4) rfl
  have h5 : prog[pc + 5]? =
      some (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z") := ppmDrop_get_k hdrop (k := 5) rfl
  have h6 : prog[pc + 6]? = some (.ifne (pc + 9)) := ppmDrop_get_k hdrop (k := 6) rfl
  have h7 : prog[pc + 7]? = some (.iconst 0) := ppmDrop_get_k hdrop (k := 7) rfl
  have h8 : prog[pc + 8]? = some .ireturn := ppmDrop_get_k hdrop (k := 8) rfl
  have hd' : prog.drop (pc + 9) = rest := ppmDrop_advance hdrop (k := 9) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  have hg1 := ppmStep_getfield hooks field desc (pc := pc + 1) (rest := []) (locs := locs) (hp := hp) hget1 hfind1
  have hcast := ppmStep_checkcast_self hooks (pc := pc + 3) (rest := [v1]) (locs := locs) (hp := hp) hget2
  have hg2 := ppmStep_getfield hooks field desc (pc := pc + 4) (rest := [v1]) (locs := locs) (hp := hp) hget2 hfind2
  have hAreEq : Jvm.stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc + 5, [v2, v1], locs, jh, hp⟩ = .inl (some ⟨pc + 6, [.bool eqB], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
    change (if (v1.equalsModeled jh (fun e => hooks.beqExt e e) && v2.equalsModeled jh (fun e => hooks.beqExt e e)) = true then
      Sum.inl (some (⟨pc + 6, [.bool (Jvm.JvmVal.beqVal hooks.beqExt v1 v2)], locs, jh, hp⟩ : PpmState))
      else _) = _
    rw [hm1, hm2, hbeq]; rfl
  have hprefix : Jvm.runJvmRes hooks (k + (minFuel + 9)) prog ⟨pc, [], locs, jh, hp⟩ =
      Jvm.runJvmRes hooks (k + minFuel + 3) prog ⟨pc + 6, [.bool eqB], locs, jh, hp⟩ := by
    rw [show k + (minFuel + 9) = (k + minFuel + 8) + 1 by omega, ppmStep_aload h0 hl0]
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_inl h1 rfl hg1]
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmStep_aload h2 hl1]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_inl h3 rfl hcast]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmRunRes_step_inl h4 rfl hg2]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_inl h5 rfl hAreEq]
  by_cases hEq : eqB = true
  · obtain ⟨endSt, hEnd⟩ := hcont hEq (k + minFuel + 2) (by omega) hd'
    refine ⟨endSt, ?_⟩
    rw [hprefix, hEq, Bool.true_and,
      show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_ifne_nonzero h6 rfl]
    exact hEnd
  · have hNe : eqB = false := Bool.eq_false_iff.mpr hEq
    refine ⟨⟨pc + 8, [.i32 0], locs, jh, hp⟩, ?_⟩
    rw [hprefix, hNe, Bool.false_and,
      show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_ifne_zero h6 rfl]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega,
      ppmRunRes_step_inl h7 (st' := ⟨pc + 8, [.i32 0], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega]
    exact ppmRunRes_step_inr h8 rfl rfl

private theorem ppmStep_eq_bool {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr otherAddr : Nat} {field : String} {b1 b2 : Bool}
    {m1 m2 : PpmModel} {ch1 ch2 : UInt32} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {restEq : Bool} {rest : List JvmInstr}
    (hfuel : minFuel + 8 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 0 :: .getfield ppmClsProto field "Z" :: .aload 1 :: .checkcast ppmClsProto ::
      .getfield ppmClsProto field "Z" :: .if_icmpeq pc' :: .iconst 0 :: .ireturn :: rest)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl1 : locs 1 = .heapRef otherAddr)
    (hget1 : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m1 ch1)))
    (hget2 : jh.get? otherAddr = some (.instance ppmClsProto (ppmFields m2 ch2)))
    (hfind1 : ((ppmFields m1 ch1).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (ppmBoolToI32 b1)))
    (hfind2 : ((ppmFields m2 ch2).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (ppmBoolToI32 b2)))
    (hpc : pc + 8 = pc')
    (hcont : (b1 == b2) = true → ∀ f, minFuel ≤ f →
      prog.drop pc' = rest →
      ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) f prog ⟨pc', [], locs, jh, hp⟩ =
        some (.i32 (if restEq then 1 else 0), endSt)) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, hp⟩ =
        some (.i32 (if ((b1 == b2) && restEq) then 1 else 0), endSt) := by
  subst hpc
  have h0 : prog[pc]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 0) rfl
  have h1 : prog[pc + 1]? = some (.getfield ppmClsProto field "Z") := ppmDrop_get_k hdrop (k := 1) rfl
  have h2 : prog[pc + 2]? = some (.aload 1) := ppmDrop_get_k hdrop (k := 2) rfl
  have h3 : prog[pc + 3]? = some (.checkcast ppmClsProto) := ppmDrop_get_k hdrop (k := 3) rfl
  have h4 : prog[pc + 4]? = some (.getfield ppmClsProto field "Z") := ppmDrop_get_k hdrop (k := 4) rfl
  have h5 : prog[pc + 5]? = some (.if_icmpeq (pc + 8)) := ppmDrop_get_k hdrop (k := 5) rfl
  have h6 : prog[pc + 6]? = some (.iconst 0) := ppmDrop_get_k hdrop (k := 6) rfl
  have h7 : prog[pc + 7]? = some .ireturn := ppmDrop_get_k hdrop (k := 7) rfl
  have hd' : prog.drop (pc + 8) = rest := ppmDrop_advance hdrop (k := 8) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  have hg1 := ppmStep_getfield hooks field "Z" (pc := pc + 1) (rest := []) (locs := locs) (hp := hp) hget1 hfind1
  have hcast := ppmStep_checkcast_self hooks (pc := pc + 3) (rest := [.i32 (ppmBoolToI32 b1)]) (locs := locs) (hp := hp) hget2
  have hg2 := ppmStep_getfield hooks field "Z" (pc := pc + 4) (rest := [.i32 (ppmBoolToI32 b1)]) (locs := locs) (hp := hp) hget2 hfind2
  have hprefix : Jvm.runJvmRes hooks (k + (minFuel + 8)) prog ⟨pc, [], locs, jh, hp⟩ =
      Jvm.runJvmRes hooks (k + minFuel + 3) prog
        ⟨pc + 5, [.i32 (ppmBoolToI32 b2), .i32 (ppmBoolToI32 b1)], locs, jh, hp⟩ := by
    rw [show k + (minFuel + 8) = (k + minFuel + 7) + 1 by omega, ppmStep_aload h0 hl0]
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_inl h1 rfl hg1]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmStep_aload h2 hl1]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmRunRes_step_inl h3 rfl hcast]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_inl h4 rfl hg2]
  by_cases hEq : (b1 == b2) = true
  · obtain ⟨endSt, hEnd⟩ := hcont hEq (k + minFuel + 2) (by omega) hd'
    refine ⟨endSt, ?_⟩
    have hbi : (ppmBoolToI32 b1 == ppmBoolToI32 b2) = true := by rw [ppmBoolToI32_beq]; exact hEq
    rw [hprefix, hEq, Bool.true_and,
      show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_if_icmpeq_true h5 hbi]
    exact hEnd
  · have hNe : (b1 == b2) = false := Bool.eq_false_iff.mpr hEq
    refine ⟨⟨pc + 7, [.i32 0], locs, jh, hp⟩, ?_⟩
    have hbi : (ppmBoolToI32 b1 == ppmBoolToI32 b2) = false := by rw [ppmBoolToI32_beq]; exact hNe
    rw [hprefix, hNe, Bool.false_and,
      show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_if_icmpeq_false h5 hbi]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega,
      ppmRunRes_step_inl h6 (st' := ⟨pc + 7, [.i32 0], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega]
    exact ppmRunRes_step_inr h7 rfl rfl

theorem preferencesProto_equals_self_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_equals_prog
        (ppmInitState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh hp) =
        some (.i32 1, endSt) := by
  let locs := (ppmInitState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] jh hp).locals
  refine ⟨⟨4, [.i32 1], locs, jh, hp⟩, ?_⟩
  change Jvm.runJvmRes (ppmBaseHooks oracle) 10 PreferencesProto_equals_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 9) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmStep_aload (fuel := 8) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  have href : Jvm.JvmVal.refEq? (ppmBaseHooks oracle).beqRefExt (.heapRef selfAddr) (.heapRef selfAddr)
      (ppmBaseHooks oracle).extDisjointFromHeap = some true := by simp [Jvm.JvmVal.refEq?]
  rw [ppmRunRes_step_if_acmpne_true (fuel := 7) (target := 5) rfl href]
  rw [ppmRunRes_step_inl (fuel := 6) (instr := .iconst 1) (st' := ⟨4, [.i32 1], locs, jh, hp⟩) rfl rfl rfl]
  exact ppmRunRes_step_inr (fuel := 5) (instr := .ireturn) rfl rfl rfl

theorem preferencesProto_equals_null_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 15 PreferencesProto_equals_prog
        (ppmInitState [(0, .heapRef selfAddr), (1, .null)] jh hp) =
        some (.i32 0, endSt) := by
  let locs := (ppmInitState [(0, .heapRef selfAddr), (1, .null)] jh hp).locals
  refine ⟨⟨9, [.i32 0], locs, jh, hp⟩, ?_⟩
  change Jvm.runJvmRes (ppmBaseHooks oracle) 15 PreferencesProto_equals_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 14) (locs := locs) (v := .null) rfl rfl]
  rw [ppmStep_aload (fuel := 13) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  have href : Jvm.JvmVal.refEq? (ppmBaseHooks oracle).beqRefExt .null (.heapRef selfAddr)
      (ppmBaseHooks oracle).extDisjointFromHeap = some false := rfl
  rw [ppmRunRes_step_if_acmpne_false (fuel := 12) (target := 5) rfl href]
  rw [ppmStep_aload (fuel := 11) (locs := locs) (v := .null) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 10) (instr := .instanceof ppmClsProto)
    (st' := ⟨7, [.i32 0], locs, jh, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_ifne_zero (fuel := 9) (target := 10) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 8) (instr := .iconst 0) (st' := ⟨9, [.i32 0], locs, jh, hp⟩) rfl rfl rfl]
  exact ppmRunRes_step_inr (fuel := 7) (instr := .ireturn) rfl rfl rfl

theorem preferencesProto_equals_equiv (oracle : PpmOracle) (selfAddr otherAddr : Nat)
    (m1 m2 : PpmModel) (ch1 ch2 : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hne : selfAddr ≠ otherAddr)
    (hget1 : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m1 ch1)))
    (hget2 : jh.get? otherAddr = some (.instance ppmClsProto (ppmFields m2 ch2))) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 250 PreferencesProto_equals_prog
        (ppmInitState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] jh hp) =
      some (.i32 (if ppmJavaEq m1 m2 then 1 else 0), endSt) := by
  let hooks := ppmBaseHooks oracle
  let locs := (ppmInitState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] jh hp).locals
  have hl0 : locs 0 = .heapRef selfAddr := rfl
  have hl1 : locs 1 = .heapRef otherAddr := rfl
  have href : Jvm.JvmVal.refEq? hooks.beqRefExt (.heapRef otherAddr) (.heapRef selfAddr)
      hooks.extDisjointFromHeap = some false := by
    simp [Jvm.JvmVal.refEq?, Ne.symm hne]
  have hinst := ppmStep_instanceof_self hooks (pc := 6) (rest := []) (locs := locs) (hp := hp) hget2
  have hcast13 := ppmStep_checkcast_self hooks (pc := 13) (rest := [.ext (.byteString m1.unknownFields)])
    (locs := locs) (hp := hp) hget2
  have hunk1 : Jvm.stepInstr hooks (.invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;")
      ⟨11, [.heapRef selfAddr], locs, jh, hp⟩ =
      .inl (some ⟨12, [.ext (.byteString m1.unknownFields)], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeVirtualGeneric
    change (match ppmReadProtoField jh selfAddr "unknownFields" with
      | some v => Sum.inl (some (⟨12, [v], locs, jh, hp⟩ : PpmState))
      | none => Sum.inr none) = _
    unfold ppmReadProtoField; rw [hget1]; simp [ppmFields]
  have hunk2 : Jvm.stepInstr hooks (.invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;")
      ⟨14, [.heapRef otherAddr, .ext (.byteString m1.unknownFields)], locs, jh, hp⟩ =
      .inl (some ⟨15, [.ext (.byteString m2.unknownFields), .ext (.byteString m1.unknownFields)], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeVirtualGeneric
    change (match ppmReadProtoField jh otherAddr "unknownFields" with
      | some v => Sum.inl (some (⟨15, [v, .ext (.byteString m1.unknownFields)], locs, jh, hp⟩ : PpmState))
      | none => Sum.inr none) = _
    unfold ppmReadProtoField; rw [hget2]; simp [ppmFields]
  have hAreUnk : Jvm.stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨15, [.ext (.byteString m2.unknownFields), .ext (.byteString m1.unknownFields)], locs, jh, hp⟩ =
      .inl (some ⟨16, [.bool (m1.unknownFields == m2.unknownFields)], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
    change (if ((JvmVal.ext (PpmExt.byteString m1.unknownFields)).equalsModeled jh (fun e => hooks.beqExt e e) &&
        (JvmVal.ext (PpmExt.byteString m2.unknownFields)).equalsModeled jh (fun e => hooks.beqExt e e)) = true then
      Sum.inl (some (⟨16, [.bool (decide (PpmExt.byteString m1.unknownFields = PpmExt.byteString m2.unknownFields))],
        locs, jh, hp⟩ : PpmState))
      else _) = _
    simp [Jvm.JvmVal.equalsModeled, hooks, ppmBaseHooks, ppmDecideEq_eq_beq]
  have hpre : Jvm.runJvmRes hooks 250 PreferencesProto_equals_prog ⟨0, [], locs, jh, hp⟩ =
      Jvm.runJvmRes hooks 238 PreferencesProto_equals_prog
        ⟨16, [.bool (m1.unknownFields == m2.unknownFields)], locs, jh, hp⟩ := by
    rw [ppmStep_aload (fuel := 249) rfl hl1]
    rw [ppmStep_aload (fuel := 248) rfl hl0]
    rw [ppmRunRes_step_if_acmpne_false (fuel := 247) (target := 5) rfl href]
    rw [ppmStep_aload (fuel := 246) rfl hl1]
    rw [ppmRunRes_step_inl (fuel := 245) (instr := .instanceof ppmClsProto) rfl rfl hinst]
    rw [ppmRunRes_step_ifne_nonzero (fuel := 244) (target := 10) rfl rfl]
    rw [ppmStep_aload (fuel := 243) rfl hl0]
    rw [ppmRunRes_step_inl (fuel := 242) (instr := .invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;") rfl rfl hunk1]
    rw [ppmStep_aload (fuel := 241) rfl hl1]
    rw [ppmRunRes_step_inl (fuel := 240) (instr := .checkcast ppmClsProto) rfl rfl hcast13]
    rw [ppmRunRes_step_inl (fuel := 239) (instr := .invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;") rfl rfl hunk2]
    rw [ppmRunRes_step_inl (fuel := 238)
      (instr := .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      rfl rfl hAreUnk]
  have heqAssoc : ppmJavaEq m1 m2 =
      ((m1.unknownFields == m2.unknownFields) &&
      ((decide (PpmExt.alg m1.algorithm = PpmExt.alg m2.algorithm)) &&
      ((decide (PpmExt.shapeType m1.currentShapeType = PpmExt.shapeType m2.currentShapeType)) &&
      ((m1.roundRectangle == m2.roundRectangle) &&
      ((m1.roundRectangleSessionId == m2.roundRectangleSessionId) &&
      ((m1.roundRectangleValueId == m2.roundRectangleValueId) &&
      ((decide (PpmExt.darkTheme m1.darkThemeConfig = PpmExt.darkTheme m2.darkThemeConfig)) &&
      ((m1.quickAccessSettings == m2.quickAccessSettings) &&
      ((m1.disableAgsl == m2.disableAgsl) &&
      ((m1.disableOpengl == m2.disableOpengl) &&
      ((m1.doNotKeepProcess == m2.doNotKeepProcess) &&
      ((decide (PpmExt.toolConfig m1.touchToolConfig = PpmExt.toolConfig m2.touchToolConfig)) &&
      ((decide (PpmExt.toolConfig m1.stylusToolConfig = PpmExt.toolConfig m2.stylusToolConfig)) &&
      ((decide (PpmExt.toolConfig m1.mouseToolConfig = PpmExt.toolConfig m2.mouseToolConfig)) &&
      ((m1.completedClipboardWatchingOnboarding == m2.completedClipboardWatchingOnboarding) &&
      ((m1.enableClipboardWatching == m2.enableClipboardWatching) &&
      ((m1.synchronizePatternCollectionsOnMeteredNetwork == m2.synchronizePatternCollectionsOnMeteredNetwork) &&
      ((m1.patternCollectionsSynchronizationPeriod == m2.patternCollectionsSynchronizationPeriod) &&
      ((m1.patternCollectionsSynchronizationPeriodSessionId == m2.patternCollectionsSynchronizationPeriodSessionId) &&
      ((m1.patternCollectionsSynchronizationPeriodValueId == m2.patternCollectionsSynchronizationPeriodValueId) &&
      ((m1.enableWindowShapeClipping == m2.enableWindowShapeClipping) &&
      ((m1.cellStatePruningPeriod == m2.cellStatePruningPeriod) &&
      ((m1.cellStatePruningPeriodSessionId == m2.cellStatePruningPeriodSessionId) &&
      ((m1.cellStatePruningPeriodValueId == m2.cellStatePruningPeriodValueId) &&
        true)))))))))))))))))))))))) := by
    simp only [ppmJavaEq, Bool.and_assoc, Bool.and_true, PpmExt.alg.injEq, PpmExt.shapeType.injEq,
      PpmExt.darkTheme.injEq, PpmExt.toolConfig.injEq]; rfl
  change ∃ endSt, Jvm.runJvmRes hooks 250 PreferencesProto_equals_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [hpre, heqAssoc]
  by_cases hUnkEq : (m1.unknownFields == m2.unknownFields) = true
  · rw [hUnkEq, Bool.true_and, ppmRunRes_step_ifne_nonzero (fuel := 237) (target := 19) rfl rfl]
    have hd0 : PreferencesProto_equals_prog.drop 19 = PreferencesProto_equals_prog.drop 19 := rfl
    conv at hd0 => rhs; dsimp only [PreferencesProto_equals_prog, List.drop]
    refine ppmStep_eq_acmp (minFuel := 229) (pc' := 27) (Nat.le_refl _) hd0 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f1 hf1 hd1
    refine ppmStep_eq_acmp (minFuel := 221) (pc' := 35) hf1 hd1 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f2 hf2 hd2
    refine ppmStep_eq_areEqual (minFuel := 212) (pc' := 44) hf2 hd2 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptRoundRect_equalsModeled oracle jh _) (ppmOptRoundRect_equalsModeled oracle jh _)
      (ppmOptRoundRect_beq oracle _ _) rfl ?_; intro _ f3 hf3 hd3
    refine ppmStep_eq_areEqual (minFuel := 203) (pc' := 53) hf3 hd3 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptUuid_equalsModeled oracle jh _) (ppmOptUuid_equalsModeled oracle jh _)
      (ppmOptUuid_beq oracle _ _) rfl ?_; intro _ f4 hf4 hd4
    refine ppmStep_eq_areEqual (minFuel := 194) (pc' := 62) hf4 hd4 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptUuid_equalsModeled oracle jh _) (ppmOptUuid_equalsModeled oracle jh _)
      (ppmOptUuid_beq oracle _ _) rfl ?_; intro _ f5 hf5 hd5
    refine ppmStep_eq_acmp (minFuel := 186) (pc' := 70) hf5 hd5 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f6 hf6 hd6
    refine ppmStep_eq_areEqual (minFuel := 177) (pc' := 79) hf6 hd6 hl0 hl1 hget1 hget2 rfl rfl
      (by simp [Jvm.JvmVal.equalsModeled, ppmBaseHooks]) (by simp [Jvm.JvmVal.equalsModeled, ppmBaseHooks])
      (by simp [Jvm.JvmVal.beqVal, ppmBaseHooks, ppmDecideEq_eq_beq]) rfl ?_; intro _ f7 hf7 hd7
    refine ppmStep_eq_bool (minFuel := 169) (pc' := 87) hf7 hd7 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f8 hf8 hd8
    refine ppmStep_eq_bool (minFuel := 161) (pc' := 95) hf8 hd8 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f9 hf9 hd9
    refine ppmStep_eq_bool (minFuel := 153) (pc' := 103) hf9 hd9 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f10 hf10 hd10
    refine ppmStep_eq_acmp (minFuel := 145) (pc' := 111) hf10 hd10 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f11 hf11 hd11
    refine ppmStep_eq_acmp (minFuel := 137) (pc' := 119) hf11 hd11 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f12 hf12 hd12
    refine ppmStep_eq_acmp (minFuel := 129) (pc' := 127) hf12 hd12 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f13 hf13 hd13
    refine ppmStep_eq_bool (minFuel := 121) (pc' := 135) hf13 hd13 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f14 hf14 hd14
    refine ppmStep_eq_bool (minFuel := 113) (pc' := 143) hf14 hd14 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f15 hf15 hd15
    refine ppmStep_eq_bool (minFuel := 105) (pc' := 151) hf15 hd15 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f16 hf16 hd16
    refine ppmStep_eq_areEqual (minFuel := 96) (pc' := 160) hf16 hd16 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptPeriod_equalsModeled oracle jh _) (ppmOptPeriod_equalsModeled oracle jh _)
      (ppmOptPeriod_beq oracle _ _) rfl ?_; intro _ f17 hf17 hd17
    refine ppmStep_eq_areEqual (minFuel := 87) (pc' := 169) hf17 hd17 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptUuid_equalsModeled oracle jh _) (ppmOptUuid_equalsModeled oracle jh _)
      (ppmOptUuid_beq oracle _ _) rfl ?_; intro _ f18 hf18 hd18
    refine ppmStep_eq_areEqual (minFuel := 78) (pc' := 178) hf18 hd18 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptUuid_equalsModeled oracle jh _) (ppmOptUuid_equalsModeled oracle jh _)
      (ppmOptUuid_beq oracle _ _) rfl ?_; intro _ f19 hf19 hd19
    refine ppmStep_eq_bool (minFuel := 70) (pc' := 186) hf19 hd19 hl0 hl1 hget1 hget2 rfl rfl rfl ?_; intro _ f20 hf20 hd20
    refine ppmStep_eq_areEqual (minFuel := 61) (pc' := 195) hf20 hd20 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptPeriod_equalsModeled oracle jh _) (ppmOptPeriod_equalsModeled oracle jh _)
      (ppmOptPeriod_beq oracle _ _) rfl ?_; intro _ f21 hf21 hd21
    refine ppmStep_eq_areEqual (minFuel := 52) (pc' := 204) hf21 hd21 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptUuid_equalsModeled oracle jh _) (ppmOptUuid_equalsModeled oracle jh _)
      (ppmOptUuid_beq oracle _ _) rfl ?_; intro _ f22 hf22 hd22
    refine ppmStep_eq_areEqual (minFuel := 43) (pc' := 213) hf22 hd22 hl0 hl1 hget1 hget2 rfl rfl
      (ppmOptUuid_equalsModeled oracle jh _) (ppmOptUuid_equalsModeled oracle jh _)
      (ppmOptUuid_beq oracle _ _) rfl ?_; intro _ f23 hf23 hd23
    obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf23
    refine ⟨⟨214, [.i32 1], locs, jh, hp⟩, ?_⟩
    rw [ppmRunRes_step_inl (fuel := rem + 42) (instr := .iconst 1) (st' := ⟨214, [.i32 1], locs, jh, hp⟩) (ppmDrop_get_k hd23 (k := 0) rfl) rfl rfl]
    exact ppmRunRes_step_inr (fuel := rem + 41) (instr := .ireturn) (ppmDrop_get_k hd23 (k := 1) rfl) rfl rfl
  · have hUnkNe : (m1.unknownFields == m2.unknownFields) = false := Bool.eq_false_iff.mpr hUnkEq
    refine ⟨⟨18, [.i32 0], locs, jh, hp⟩, ?_⟩
    rw [hUnkNe, Bool.false_and, ppmRunRes_step_ifne_zero (fuel := 237) (target := 19) rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 236) (instr := .iconst 0) (st' := ⟨18, [.i32 0], locs, jh, hp⟩) rfl rfl rfl]
    exact ppmRunRes_step_inr (fuel := 235) (instr := .ireturn) rfl rfl rfl

/-! ### `PreferencesProto.hashCode` (#30) -/

def ppmOptHash (f : Nat → UInt32) : Option Nat → UInt32
  | none => 0
  | some id => f id

def ppmHashCode (oracle : PpmOracle) (m : PpmModel) : UInt32 :=
  let h0 := oracle.hashByteString m.unknownFields
  let h1 := h0 * 37 + oracle.hashAlg m.algorithm
  let h2 := h1 * 37 + oracle.hashShape m.currentShapeType
  let h3 := h2 * 37 + ppmOptHash oracle.hashRoundRect m.roundRectangle
  let h4 := h3 * 37 + ppmOptHash oracle.hashUuid m.roundRectangleSessionId
  let h5 := h4 * 37 + ppmOptHash oracle.hashUuid m.roundRectangleValueId
  let h6 := h5 * 37 + oracle.hashDark m.darkThemeConfig
  let h7 := h6 * 37 + oracle.hashQaList m.quickAccessSettings
  let h8 := h7 * 37 + ppmBoolHash m.disableAgsl
  let h9 := h8 * 37 + ppmBoolHash m.disableOpengl
  let h10 := h9 * 37 + ppmBoolHash m.doNotKeepProcess
  let h11 := h10 * 37 + oracle.hashTool m.touchToolConfig
  let h12 := h11 * 37 + oracle.hashTool m.stylusToolConfig
  let h13 := h12 * 37 + oracle.hashTool m.mouseToolConfig
  let h14 := h13 * 37 + ppmBoolHash m.completedClipboardWatchingOnboarding
  let h15 := h14 * 37 + ppmBoolHash m.enableClipboardWatching
  let h16 := h15 * 37 + ppmBoolHash m.synchronizePatternCollectionsOnMeteredNetwork
  let h17 := h16 * 37 + ppmOptHash oracle.hashPeriod m.patternCollectionsSynchronizationPeriod
  let h18 := h17 * 37 + ppmOptHash oracle.hashUuid m.patternCollectionsSynchronizationPeriodSessionId
  let h19 := h18 * 37 + ppmOptHash oracle.hashUuid m.patternCollectionsSynchronizationPeriodValueId
  let h20 := h19 * 37 + ppmBoolHash m.enableWindowShapeClipping
  let h21 := h20 * 37 + ppmOptHash oracle.hashPeriod m.cellStatePruningPeriod
  let h22 := h21 * 37 + ppmOptHash oracle.hashUuid m.cellStatePruningPeriodSessionId
  h22 * 37 + ppmOptHash oracle.hashUuid m.cellStatePruningPeriodValueId

private theorem ppmStep_hash_ref {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr : Nat} {field desc hashCls : String} {v : PpmVal} {hv acc : UInt32}
    {m : PpmModel} {l0 : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 8 ≤ fuel)
    (hdrop : prog.drop pc =
      .iload 1 :: .iconst 37 :: .imul :: .aload 0 :: .getfield ppmClsProto field desc ::
      .invokevirtual hashCls "hashCode" "()I" :: .iadd :: .istore 1 :: rest)
    (hl0 : l0 0 = .heapRef selfAddr)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m 0)))
    (hfind : ((ppmFields m 0).find? (fun (f, _) => f == field)).map Prod.snd = some v)
    (hhash : Jvm.stepInstr (ppmBaseHooks oracle) (.invokevirtual hashCls "hashCode" "()I")
      ⟨pc + 5, [v, .i32 (acc * 37)], setLocal l0 1 (.i32 acc), jh, hp⟩ =
      .inl (some ⟨pc + 6, [.i32 hv, .i32 (acc * 37)], setLocal l0 1 (.i32 acc), jh, hp⟩))
    (hpc : pc + 8 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], setLocal l0 1 (.i32 (acc * 37 + hv)), jh, hp⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc, [], setLocal l0 1 (.i32 acc), jh, hp⟩ = some res := by
  subst hpc
  have hf0 : prog[pc]? = some (.iload 1) := ppmDrop_get_k hdrop (k := 0) rfl
  have hf1 : prog[pc + 1]? = some (.iconst 37) := ppmDrop_get_k hdrop (k := 1) rfl
  have hf2 : prog[pc + 2]? = some .imul := ppmDrop_get_k hdrop (k := 2) rfl
  have hf3 : prog[pc + 3]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 3) rfl
  have hf4 : prog[pc + 4]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 4) rfl
  have hf5 : prog[pc + 5]? = some (.invokevirtual hashCls "hashCode" "()I") := ppmDrop_get_k hdrop (k := 5) rfl
  have hf6 : prog[pc + 6]? = some .iadd := ppmDrop_get_k hdrop (k := 6) rfl
  have hf7 : prog[pc + 7]? = some (.istore 1) := ppmDrop_get_k hdrop (k := 7) rfl
  have hd' : prog.drop (pc + 8) = rest := ppmDrop_advance hdrop (k := 8) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  let locs := setLocal l0 1 (.i32 acc)
  have hs3 : Jvm.stepInstr hooks (.aload 0) ⟨pc + 3, [.i32 (acc * 37)], locs, jh, hp⟩ =
      .inl (some ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 37)], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr; simp [locs, setLocal, hl0]
  have hs4 := ppmStep_getfield hooks field desc (pc := pc + 4) (rest := [.i32 (acc * 37)]) (locs := locs) (hp := hp) hget hfind
  have hs7 : Jvm.stepInstr hooks (.istore 1) ⟨pc + 7, [.i32 (acc * 37 + hv)], locs, jh, hp⟩ =
      .inl (some ⟨pc + 8, [], setLocal l0 1 (.i32 (acc * 37 + hv)), jh, hp⟩) := by
    change Sum.inl (some (⟨pc + 8, [], setLocal (setLocal l0 1 (.i32 acc)) 1 (.i32 (acc * 37 + hv)), jh, hp⟩ : PpmState)) = _
    rw [ppmSetLocal_same]
  rw [show k + (minFuel + 8) = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_inl hf0 rfl rfl]
  rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_inl hf1 rfl rfl]
  rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_inl hf2 rfl rfl]
  rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmRunRes_step_inl hf3 rfl hs3]
  rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_inl hf4 rfl hs4]
  rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_inl hf5 rfl hhash]
  rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl hf6 rfl rfl]
  rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl hf7 rfl hs7]
  exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_hash_bool {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr : Nat} {field : String} {b : Bool} {acc : UInt32}
    {m : PpmModel} {l0 : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 8 ≤ fuel)
    (hdrop : prog.drop pc =
      .iload 1 :: .iconst 37 :: .imul :: .aload 0 :: .getfield ppmClsProto field "Z" ::
      .invokestatic "java/lang/Boolean" "hashCode" "(Z)I" :: .iadd :: .istore 1 :: rest)
    (hl0 : l0 0 = .heapRef selfAddr)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m 0)))
    (hfind : ((ppmFields m 0).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (ppmBoolToI32 b)))
    (hpc : pc + 8 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], setLocal l0 1 (.i32 (acc * 37 + ppmBoolHash b)), jh, hp⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc, [], setLocal l0 1 (.i32 acc), jh, hp⟩ = some res := by
  subst hpc
  have hf0 : prog[pc]? = some (.iload 1) := ppmDrop_get_k hdrop (k := 0) rfl
  have hf1 : prog[pc + 1]? = some (.iconst 37) := ppmDrop_get_k hdrop (k := 1) rfl
  have hf2 : prog[pc + 2]? = some .imul := ppmDrop_get_k hdrop (k := 2) rfl
  have hf3 : prog[pc + 3]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 3) rfl
  have hf4 : prog[pc + 4]? = some (.getfield ppmClsProto field "Z") := ppmDrop_get_k hdrop (k := 4) rfl
  have hf5 : prog[pc + 5]? = some (.invokestatic "java/lang/Boolean" "hashCode" "(Z)I") := ppmDrop_get_k hdrop (k := 5) rfl
  have hf6 : prog[pc + 6]? = some .iadd := ppmDrop_get_k hdrop (k := 6) rfl
  have hf7 : prog[pc + 7]? = some (.istore 1) := ppmDrop_get_k hdrop (k := 7) rfl
  have hd' : prog.drop (pc + 8) = rest := ppmDrop_advance hdrop (k := 8) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  let locs := setLocal l0 1 (.i32 acc)
  have hs3 : Jvm.stepInstr hooks (.aload 0) ⟨pc + 3, [.i32 (acc * 37)], locs, jh, hp⟩ =
      .inl (some ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 37)], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr; simp [locs, setLocal, hl0]
  have hs4 := ppmStep_getfield hooks field "Z" (pc := pc + 4) (rest := [.i32 (acc * 37)]) (locs := locs) (hp := hp) hget hfind
  have hs5 : Jvm.stepInstr hooks (.invokestatic "java/lang/Boolean" "hashCode" "(Z)I")
      ⟨pc + 5, [.i32 (ppmBoolToI32 b), .i32 (acc * 37)], locs, jh, hp⟩ =
      .inl (some ⟨pc + 6, [.i32 (ppmBoolHash b), .i32 (acc * 37)], locs, jh, hp⟩) := by
    cases b <;> rfl
  have hs7 : Jvm.stepInstr hooks (.istore 1) ⟨pc + 7, [.i32 (acc * 37 + ppmBoolHash b)], locs, jh, hp⟩ =
      .inl (some ⟨pc + 8, [], setLocal l0 1 (.i32 (acc * 37 + ppmBoolHash b)), jh, hp⟩) := by
    change Sum.inl (some (⟨pc + 8, [], setLocal (setLocal l0 1 (.i32 acc)) 1 (.i32 (acc * 37 + ppmBoolHash b)), jh, hp⟩ : PpmState)) = _
    rw [ppmSetLocal_same]
  rw [show k + (minFuel + 8) = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_inl hf0 rfl rfl]
  rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_inl hf1 rfl rfl]
  rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_inl hf2 rfl rfl]
  rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmRunRes_step_inl hf3 rfl hs3]
  rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_inl hf4 rfl hs4]
  rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_inl hf5 rfl hs5]
  rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl hf6 rfl rfl]
  rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl hf7 rfl hs7]
  exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_hash_nullable {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr : Nat} {field desc hashCls : String}
    {opt : Option Nat} {wrap : Nat → PpmExt} {optVal : PpmVal} {hashFn : Nat → UInt32} {acc : UInt32}
    {m : PpmModel} {l0 : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 12 ≤ fuel)
    (hdrop : prog.drop pc =
      .iload 1 :: .iconst 37 :: .imul :: .aload 0 :: .getfield ppmClsProto field desc ::
      .dup :: .ifnull (pc + 9) :: .invokevirtual hashCls "hashCode" "()I" :: .goto (pc + 11) ::
      .pop :: .iconst 0 :: .iadd :: .istore 1 :: rest)
    (hl0 : l0 0 = .heapRef selfAddr)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m 0)))
    (hfind : ((ppmFields m 0).find? (fun (f, _) => f == field)).map Prod.snd = some optVal)
    (hoptVal : optVal = match opt with | none => .null | some id => .ext (wrap id))
    (hhash : ∀ id, Jvm.stepInstr (ppmBaseHooks oracle) (.invokevirtual hashCls "hashCode" "()I")
      ⟨pc + 7, [.ext (wrap id), .i32 (acc * 37)], setLocal l0 1 (.i32 acc), jh, hp⟩ =
      .inl (some ⟨pc + 8, [.i32 (hashFn id), .i32 (acc * 37)], setLocal l0 1 (.i32 acc), jh, hp⟩))
    (hpc : pc + 13 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], setLocal l0 1 (.i32 (acc * 37 + ppmOptHash hashFn opt)), jh, hp⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc, [], setLocal l0 1 (.i32 acc), jh, hp⟩ = some res := by
  subst hpc; subst hoptVal
  have hf0 : prog[pc]? = some (.iload 1) := ppmDrop_get_k hdrop (k := 0) rfl
  have hf1 : prog[pc + 1]? = some (.iconst 37) := ppmDrop_get_k hdrop (k := 1) rfl
  have hf2 : prog[pc + 2]? = some .imul := ppmDrop_get_k hdrop (k := 2) rfl
  have hf3 : prog[pc + 3]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 3) rfl
  have hf4 : prog[pc + 4]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 4) rfl
  have hf5 : prog[pc + 5]? = some .dup := ppmDrop_get_k hdrop (k := 5) rfl
  have hf6 : prog[pc + 6]? = some (.ifnull (pc + 9)) := ppmDrop_get_k hdrop (k := 6) rfl
  have hf7 : prog[pc + 7]? = some (.invokevirtual hashCls "hashCode" "()I") := ppmDrop_get_k hdrop (k := 7) rfl
  have hf8 : prog[pc + 8]? = some (.goto (pc + 11)) := ppmDrop_get_k hdrop (k := 8) rfl
  have hf9 : prog[pc + 9]? = some .pop := ppmDrop_get_k hdrop (k := 9) rfl
  have hf10 : prog[pc + 10]? = some (.iconst 0) := ppmDrop_get_k hdrop (k := 10) rfl
  have hf11 : prog[pc + 11]? = some .iadd := ppmDrop_get_k hdrop (k := 11) rfl
  have hf12 : prog[pc + 12]? = some (.istore 1) := ppmDrop_get_k hdrop (k := 12) rfl
  have hd' : prog.drop (pc + 13) = rest := ppmDrop_advance hdrop (k := 13) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  let locs := setLocal l0 1 (.i32 acc)
  have hs3 : Jvm.stepInstr hooks (.aload 0) ⟨pc + 3, [.i32 (acc * 37)], locs, jh, hp⟩ =
      .inl (some ⟨pc + 4, [.heapRef selfAddr, .i32 (acc * 37)], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr; simp [locs, setLocal, hl0]
  have hs4 := ppmStep_getfield hooks field desc (pc := pc + 4) (rest := [.i32 (acc * 37)]) (locs := locs) (hp := hp) hget hfind
  rw [show k + (minFuel + 12) = (k + minFuel + 11) + 1 by omega, ppmRunRes_step_inl hf0 rfl rfl]
  rw [show k + minFuel + 11 = (k + minFuel + 10) + 1 by omega, ppmRunRes_step_inl hf1 rfl rfl]
  rw [show k + minFuel + 10 = (k + minFuel + 9) + 1 by omega, ppmRunRes_step_inl hf2 rfl rfl]
  rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega, ppmRunRes_step_inl hf3 rfl hs3]
  rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_inl hf4 rfl hs4]
  cases opt with
  | none =>
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega,
      ppmRunRes_step_inl hf5 (st' := ⟨pc + 6, [.null, .null, .i32 (acc * 37)], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_ifnull_true hf6]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega,
      ppmRunRes_step_inl hf9 (st' := ⟨pc + 10, [.i32 (acc * 37)], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega,
      ppmRunRes_step_inl hf10 (st' := ⟨pc + 11, [.i32 0, .i32 (acc * 37)], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega,
      ppmRunRes_step_inl hf11 (st' := ⟨pc + 12, [.i32 (acc * 37 + 0)], locs, jh, hp⟩) rfl rfl]
    have hs12 : Jvm.stepInstr hooks (.istore 1) ⟨pc + 12, [.i32 (acc * 37 + 0)], locs, jh, hp⟩ =
        .inl (some ⟨pc + 13, [], setLocal l0 1 (.i32 (acc * 37 + 0)), jh, hp⟩) := by
      change Sum.inl (some (⟨pc + 13, [], setLocal (setLocal l0 1 (.i32 acc)) 1 (.i32 (acc * 37 + 0)), jh, hp⟩ : PpmState)) = _
      rw [ppmSetLocal_same]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl hf12 rfl hs12]
    exact hcont (k + minFuel + 1) (by omega) hd'
  | some id =>
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega,
      ppmRunRes_step_inl hf5 (st' := ⟨pc + 6, [.ext (wrap id), .ext (wrap id), .i32 (acc * 37)], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_ifnull_false hf6 rfl]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmRunRes_step_inl hf7 rfl (hhash id)]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_goto hf8]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega,
      ppmRunRes_step_inl hf11 (st' := ⟨pc + 12, [.i32 (acc * 37 + hashFn id)], locs, jh, hp⟩) rfl rfl]
    have hs12 : Jvm.stepInstr hooks (.istore 1) ⟨pc + 12, [.i32 (acc * 37 + hashFn id)], locs, jh, hp⟩ =
        .inl (some ⟨pc + 13, [], setLocal l0 1 (.i32 (acc * 37 + hashFn id)), jh, hp⟩) := by
      change Sum.inl (some (⟨pc + 13, [], setLocal (setLocal l0 1 (.i32 acc)) 1 (.i32 (acc * 37 + hashFn id)), jh, hp⟩ : PpmState)) = _
      rw [ppmSetLocal_same]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl hf12 rfl hs12]
    exact hcont (k + minFuel + 1) (by omega) hd'

theorem preferencesProto_hashCode_cached_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hch : ch ≠ 0)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 15 PreferencesProto_hashCode_prog
        (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.i32 ch, endSt) ∧
      endSt.jvmHeap = jh := by
  let hooks := ppmBaseHooks oracle
  let l0 := (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals
  let l1 := setLocal l0 1 (.i32 ch)
  have hg0 := ppmStep_getfield hooks "hashCode" "I" (pc := 1) (rest := []) (locs := l0) (hp := hp) hget rfl
  refine ⟨⟨242, [.i32 ch], l1, jh, hp⟩, ?_, rfl⟩
  change Jvm.runJvmRes hooks 15 PreferencesProto_hashCode_prog ⟨0, [], l0, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 14) (locs := l0) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 13) (instr := .getfield ppmClsProto "hashCode" "I") rfl rfl hg0]
  rw [ppmRunRes_step_inl (fuel := 12) (instr := .istore 1) (st' := ⟨3, [], l1, jh, hp⟩) rfl rfl rfl]
  rw [ppmStep_iload (fuel := 11) (locs := l1) (v := .i32 ch) rfl rfl]
  have hnz : hooks.isZero? (.i32 ch) = some false := by
    rw [ppmBaseHooks_isZero?]; dsimp only [Option.map, Jvm.JvmVal.asI32?]; rw [beq_false_of_ne hch]
  rw [ppmRunRes_step_ifne_nonzero (fuel := 10) (target := 241) rfl hnz]
  rw [ppmStep_iload (fuel := 9) (locs := l1) (v := .i32 ch) rfl rfl]
  exact ppmRunRes_step_inr (fuel := 8) (instr := .ireturn) rfl rfl rfl

private theorem ppmOptRoundRectVal_eq (o : Option Nat) :
    ppmOptRoundRectVal o = match o with | none => .null | some id => .ext (.roundRect id) := by cases o <;> rfl

private theorem ppmOptUuidVal_eq (o : Option Nat) :
    ppmOptUuidVal o = match o with | none => .null | some id => .ext (.uuid id) := by cases o <;> rfl

private theorem ppmOptPeriodVal_eq (o : Option Nat) :
    ppmOptPeriodVal o = match o with | none => .null | some id => .ext (.period id) := by cases o <;> rfl

theorem preferencesProto_hashCode_uncached_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (m : PpmModel) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m 0))) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 280 PreferencesProto_hashCode_prog
        (ppmInitState [(0, .heapRef selfAddr)] jh hp) = some (.i32 (ppmHashCode oracle m), endSt) ∧
      ppmReadProtoField endSt.jvmHeap selfAddr "hashCode" = some (.i32 (ppmHashCode oracle m)) := by
  let hooks := ppmBaseHooks oracle
  let l0 := (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals
  have hl0 : l0 0 = .heapRef selfAddr := rfl
  let l1 := setLocal l0 1 (.i32 0)
  let hRes := ppmHashCode oracle m
  let jhEnd := jh.set selfAddr (.instance ppmClsProto
    (("hashCode", .i32 hRes) :: (ppmFields m 0).filter (fun (f, _) => f != "hashCode")))
  have hlt : selfAddr < jh.objects.size := by
    unfold Jvm.JvmHeap.get? at hget
    exact (Array.getElem?_eq_some_iff.mp hget).1
  have hgetEnd : jhEnd.get? selfAddr = some (.instance ppmClsProto
      (("hashCode", .i32 hRes) :: (ppmFields m 0).filter (fun (f, _) => f != "hashCode"))) := by
    unfold jhEnd Jvm.JvmHeap.set Jvm.JvmHeap.get?
    simp [hlt]
  have hreadEnd : ppmReadProtoField jhEnd selfAddr "hashCode" = some (.i32 hRes) := by
    unfold ppmReadProtoField; rw [hgetEnd]; simp
  refine ⟨⟨242, [.i32 hRes], setLocal l0 1 (.i32 hRes), jhEnd, hp⟩, ?_, hreadEnd⟩
  have hg0 := ppmStep_getfield hooks "hashCode" "I" (pc := 1) (rest := []) (locs := l0) (hp := hp) hget rfl
  have hunk : Jvm.stepInstr hooks (.invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;")
      ⟨6, [.heapRef selfAddr], l1, jh, hp⟩ =
      .inl (some ⟨7, [.ext (.byteString m.unknownFields)], l1, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeVirtualGeneric
    change (match ppmReadProtoField jh selfAddr "unknownFields" with
      | some v => Sum.inl (some (⟨7, [v], l1, jh, hp⟩ : PpmState))
      | none => Sum.inr none) = _
    unfold ppmReadProtoField; rw [hget]; simp [ppmFields]
  have hs8 : Jvm.stepInstr hooks (.istore 1) ⟨8, [.i32 (oracle.hashByteString m.unknownFields)], l1, jh, hp⟩ =
      .inl (some ⟨9, [], setLocal l0 1 (.i32 (oracle.hashByteString m.unknownFields)), jh, hp⟩) := by
    change Sum.inl (some (⟨9, [], setLocal (setLocal l0 1 (.i32 0)) 1 (.i32 (oracle.hashByteString m.unknownFields)),
      jh, hp⟩ : PpmState)) = _
    rw [ppmSetLocal_same]
  change Jvm.runJvmRes hooks 280 PreferencesProto_hashCode_prog ⟨0, [], l0, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 279) (locs := l0) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 278) (instr := .getfield ppmClsProto "hashCode" "I") rfl rfl hg0]
  rw [ppmRunRes_step_inl (fuel := 277) (instr := .istore 1) (st' := ⟨3, [], l1, jh, hp⟩) rfl rfl rfl]
  rw [ppmStep_iload (fuel := 276) (locs := l1) (v := .i32 0) rfl rfl]
  rw [ppmRunRes_step_ifne_zero (fuel := 275) (target := 241) rfl rfl]
  rw [ppmStep_aload (fuel := 274) (locs := l1) (v := .heapRef selfAddr) rfl (by simp [l1, setLocal, hl0])]
  rw [ppmRunRes_step_inl (fuel := 273) (instr := .invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;") rfl rfl hunk]
  rw [ppmRunRes_step_inl (fuel := 272) (instr := .invokevirtual "okio/ByteString" "hashCode" "()I")
    (st' := ⟨8, [.i32 (oracle.hashByteString m.unknownFields)], l1, jh, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 271) (instr := .istore 1) rfl rfl hs8]
  -- pc 9..238: 23 fields
  have hd0 : PreferencesProto_hashCode_prog.drop 9 = PreferencesProto_hashCode_prog.drop 9 := rfl
  conv at hd0 => rhs; dsimp only [PreferencesProto_hashCode_prog, List.drop]
  refine ppmStep_hash_ref (minFuel := 263) (pc' := 17) (l0 := l0) (hv := oracle.hashAlg m.algorithm) (Nat.le_refl _) hd0 hl0 hget rfl rfl rfl ?_; intro f1 hf1 hd1
  refine ppmStep_hash_ref (minFuel := 255) (pc' := 25) (l0 := l0) (hv := oracle.hashShape m.currentShapeType) hf1 hd1 hl0 hget rfl rfl rfl ?_; intro f2 hf2 hd2
  refine ppmStep_hash_nullable (minFuel := 243) (pc' := 38) (l0 := l0) (opt := m.roundRectangle)
    (wrap := PpmExt.roundRect) (hashFn := oracle.hashRoundRect) hf2 hd2 hl0 hget rfl (ppmOptRoundRectVal_eq _) (fun _ => rfl) rfl ?_; intro f3 hf3 hd3
  refine ppmStep_hash_nullable (minFuel := 231) (pc' := 51) (l0 := l0) (opt := m.roundRectangleSessionId)
    (wrap := PpmExt.uuid) (hashFn := oracle.hashUuid) hf3 hd3 hl0 hget rfl (ppmOptUuidVal_eq _) (fun _ => rfl) rfl ?_; intro f4 hf4 hd4
  refine ppmStep_hash_nullable (minFuel := 219) (pc' := 64) (l0 := l0) (opt := m.roundRectangleValueId)
    (wrap := PpmExt.uuid) (hashFn := oracle.hashUuid) hf4 hd4 hl0 hget rfl (ppmOptUuidVal_eq _) (fun _ => rfl) rfl ?_; intro f5 hf5 hd5
  refine ppmStep_hash_ref (minFuel := 211) (pc' := 72) (l0 := l0) (hv := oracle.hashDark m.darkThemeConfig) hf5 hd5 hl0 hget rfl rfl rfl ?_; intro f6 hf6 hd6
  refine ppmStep_hash_ref (minFuel := 203) (pc' := 80) (l0 := l0) (hv := oracle.hashQaList m.quickAccessSettings) hf6 hd6 hl0 hget rfl rfl rfl ?_; intro f7 hf7 hd7
  refine ppmStep_hash_bool (minFuel := 195) (pc' := 88) (l0 := l0) hf7 hd7 hl0 hget rfl rfl ?_; intro f8 hf8 hd8
  refine ppmStep_hash_bool (minFuel := 187) (pc' := 96) (l0 := l0) hf8 hd8 hl0 hget rfl rfl ?_; intro f9 hf9 hd9
  refine ppmStep_hash_bool (minFuel := 179) (pc' := 104) (l0 := l0) hf9 hd9 hl0 hget rfl rfl ?_; intro f10 hf10 hd10
  refine ppmStep_hash_ref (minFuel := 171) (pc' := 112) (l0 := l0) (hv := oracle.hashTool m.touchToolConfig) hf10 hd10 hl0 hget rfl rfl rfl ?_; intro f11 hf11 hd11
  refine ppmStep_hash_ref (minFuel := 163) (pc' := 120) (l0 := l0) (hv := oracle.hashTool m.stylusToolConfig) hf11 hd11 hl0 hget rfl rfl rfl ?_; intro f12 hf12 hd12
  refine ppmStep_hash_ref (minFuel := 155) (pc' := 128) (l0 := l0) (hv := oracle.hashTool m.mouseToolConfig) hf12 hd12 hl0 hget rfl rfl rfl ?_; intro f13 hf13 hd13
  refine ppmStep_hash_bool (minFuel := 147) (pc' := 136) (l0 := l0) hf13 hd13 hl0 hget rfl rfl ?_; intro f14 hf14 hd14
  refine ppmStep_hash_bool (minFuel := 139) (pc' := 144) (l0 := l0) hf14 hd14 hl0 hget rfl rfl ?_; intro f15 hf15 hd15
  refine ppmStep_hash_bool (minFuel := 131) (pc' := 152) (l0 := l0) hf15 hd15 hl0 hget rfl rfl ?_; intro f16 hf16 hd16
  refine ppmStep_hash_nullable (minFuel := 119) (pc' := 165) (l0 := l0)
    (opt := m.patternCollectionsSynchronizationPeriod) (wrap := PpmExt.period) (hashFn := oracle.hashPeriod)
    hf16 hd16 hl0 hget rfl (ppmOptPeriodVal_eq _) (fun _ => rfl) rfl ?_; intro f17 hf17 hd17
  refine ppmStep_hash_nullable (minFuel := 107) (pc' := 178) (l0 := l0)
    (opt := m.patternCollectionsSynchronizationPeriodSessionId) (wrap := PpmExt.uuid) (hashFn := oracle.hashUuid)
    hf17 hd17 hl0 hget rfl (ppmOptUuidVal_eq _) (fun _ => rfl) rfl ?_; intro f18 hf18 hd18
  refine ppmStep_hash_nullable (minFuel := 95) (pc' := 191) (l0 := l0)
    (opt := m.patternCollectionsSynchronizationPeriodValueId) (wrap := PpmExt.uuid) (hashFn := oracle.hashUuid)
    hf18 hd18 hl0 hget rfl (ppmOptUuidVal_eq _) (fun _ => rfl) rfl ?_; intro f19 hf19 hd19
  refine ppmStep_hash_bool (minFuel := 87) (pc' := 199) (l0 := l0) hf19 hd19 hl0 hget rfl rfl ?_; intro f20 hf20 hd20
  refine ppmStep_hash_nullable (minFuel := 75) (pc' := 212) (l0 := l0)
    (opt := m.cellStatePruningPeriod) (wrap := PpmExt.period) (hashFn := oracle.hashPeriod)
    hf20 hd20 hl0 hget rfl (ppmOptPeriodVal_eq _) (fun _ => rfl) rfl ?_; intro f21 hf21 hd21
  refine ppmStep_hash_nullable (minFuel := 63) (pc' := 225) (l0 := l0)
    (opt := m.cellStatePruningPeriodSessionId) (wrap := PpmExt.uuid) (hashFn := oracle.hashUuid)
    hf21 hd21 hl0 hget rfl (ppmOptUuidVal_eq _) (fun _ => rfl) rfl ?_; intro f22 hf22 hd22
  refine ppmStep_hash_nullable (minFuel := 51) (pc' := 238) (l0 := l0)
    (opt := m.cellStatePruningPeriodValueId) (wrap := PpmExt.uuid) (hashFn := oracle.hashUuid)
    hf22 hd22 hl0 hget rfl (ppmOptUuidVal_eq _) (fun _ => rfl) rfl ?_; intro f23 hf23 hd23
  obtain ⟨r9, rfl⟩ := Nat.exists_eq_add_of_le' hf23
  let lFinal := setLocal l0 1 (.i32 hRes)
  change Jvm.runJvmRes hooks (r9 + 51) PreferencesProto_hashCode_prog ⟨238, [], lFinal, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := r9 + 50) (locs := lFinal) (v := .heapRef selfAddr)
    (ppmDrop_get_k hd23 (k := 0) rfl) (by simp [lFinal, setLocal, hl0])]
  rw [ppmStep_iload (fuel := r9 + 49) (locs := lFinal) (v := .i32 hRes)
    (ppmDrop_get_k hd23 (k := 1) rfl) rfl]
  have hs240 := Jvm.stepInstr_putfield_instance (hooks := hooks)
    (pc := 240) (cls := ppmClsProto) (field := "hashCode") (desc := "I")
    (v := .i32 hRes) (rest := []) (locs := lFinal) (hp := hp) hget (by simp) rfl
  rw [ppmRunRes_step_inl (fuel := r9 + 48) (instr := .putfield ppmClsProto "hashCode" "I")
    (ppmDrop_get_k hd23 (k := 2) rfl) rfl hs240]
  rw [ppmStep_iload (fuel := r9 + 47) (locs := lFinal) (v := .i32 hRes)
    (ppmDrop_get_k hd23 (k := 3) rfl) rfl]
  exact ppmRunRes_step_inr (fuel := r9 + 46) (instr := .ireturn)
    (ppmDrop_get_k hd23 (k := 4) rfl) rfl rfl

/-! ### `PreferencesProto.toString` (#31) -/

def ppmToStringParts (oracle : PpmOracle) (m : PpmModel) : List String :=
  ["algorithm=" ++ oracle.fmtExt (.alg m.algorithm),
   "current_shape_type=" ++ oracle.fmtExt (.shapeType m.currentShapeType)] ++
  (match m.roundRectangle with | none => [] | some id => ["round_rectangle=" ++ oracle.fmtExt (.roundRect id)]) ++
  (match m.roundRectangleSessionId with | none => [] | some id => ["round_rectangle_session_id=" ++ oracle.fmtExt (.uuid id)]) ++
  (match m.roundRectangleValueId with | none => [] | some id => ["round_rectangle_value_id=" ++ oracle.fmtExt (.uuid id)]) ++
  ["dark_theme_config=" ++ oracle.fmtExt (.darkTheme m.darkThemeConfig)] ++
  (if m.quickAccessSettings.isEmpty then [] else ["quick_access_settings=" ++ oracle.fmtExt (.qaList m.quickAccessSettings)]) ++
  ["disable_agsl=" ++ (if m.disableAgsl then "true" else "false"),
   "disable_opengl=" ++ (if m.disableOpengl then "true" else "false"),
   "do_not_keep_process=" ++ (if m.doNotKeepProcess then "true" else "false"),
   "touch_tool_config=" ++ oracle.fmtExt (.toolConfig m.touchToolConfig),
   "stylus_tool_config=" ++ oracle.fmtExt (.toolConfig m.stylusToolConfig),
   "mouse_tool_config=" ++ oracle.fmtExt (.toolConfig m.mouseToolConfig),
   "completed_clipboard_watching_onboarding=" ++ (if m.completedClipboardWatchingOnboarding then "true" else "false"),
   "enable_clipboard_watching=" ++ (if m.enableClipboardWatching then "true" else "false"),
   "synchronize_pattern_collections_on_metered_network=" ++ (if m.synchronizePatternCollectionsOnMeteredNetwork then "true" else "false")] ++
  (match m.patternCollectionsSynchronizationPeriod with | none => [] | some id => ["pattern_collections_synchronization_period=" ++ oracle.fmtExt (.period id)]) ++
  (match m.patternCollectionsSynchronizationPeriodSessionId with | none => [] | some id => ["pattern_collections_synchronization_period_session_id=" ++ oracle.fmtExt (.uuid id)]) ++
  (match m.patternCollectionsSynchronizationPeriodValueId with | none => [] | some id => ["pattern_collections_synchronization_period_value_id=" ++ oracle.fmtExt (.uuid id)]) ++
  ["enable_window_shape_clipping=" ++ (if m.enableWindowShapeClipping then "true" else "false")] ++
  (match m.cellStatePruningPeriod with | none => [] | some id => ["cell_state_pruning_period=" ++ oracle.fmtExt (.period id)]) ++
  (match m.cellStatePruningPeriodSessionId with | none => [] | some id => ["cell_state_pruning_period_session_id=" ++ oracle.fmtExt (.uuid id)]) ++
  (match m.cellStatePruningPeriodValueId with | none => [] | some id => ["cell_state_pruning_period_value_id=" ++ oracle.fmtExt (.uuid id)])

def ppmToString (oracle : PpmOracle) (m : PpmModel) : String :=
  "PreferencesProto{" ++ ppmJoinStrings ", " (ppmToStringParts oracle m) ++ "}"

private theorem ppmEvalConcat_cons_char (c : Char) (cs : List Char) (desc : String)
    (stk : List PpmVal) (fmtFn : PpmVal → Option String)
    (hc1 : (c.toNat == 1) = false) (hc2 : (c.toNat == 2) = false) :
    Jvm.evalMakeConcatWithConstants (String.ofList (c :: cs)) desc stk fmtFn =
    (Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn).map
      (fun (s, r) => (String.singleton c ++ s, r)) := by
  unfold Jvm.evalMakeConcatWithConstants
  rw [String.toList_ofList, String.toList_ofList]
  dsimp only
  split
  · rfl
  · change (match (if (c.toNat == 2) = true then none
        else if (c.toNat == 1) = true then _
        else match _ with | some s2 => some (String.singleton c ++ s2) | none => none) with
      | some s => some (s, _)
      | none => none) = _
    rw [hc2, hc1]
    rw [eq_comm]
    split <;> rename_i heq <;> simp [heq]

private theorem ppmEvalConcat_append_clean (p cs : List Char) (desc : String)
    (stk : List PpmVal) (fmtFn : PpmVal → Option String)
    (hp : p.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true) :
    Jvm.evalMakeConcatWithConstants (String.ofList (p ++ cs)) desc stk fmtFn =
    (Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn).map
      (fun (s, r) => (String.ofList p ++ s, r)) := by
  induction p with
  | nil =>
    simp only [List.nil_append]
    cases Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn with
    | none => rfl
    | some sr =>
      rcases sr with ⟨s, r⟩
      change some (s, r) = some ("" ++ s, r)
      rw [String.empty_append]
  | cons c tl ih =>
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    have hc1 : (c.toNat == 1) = false := beq_false_of_ne hp.1.1
    have hc2 : (c.toNat == 2) = false := beq_false_of_ne hp.1.2
    have htl : tl.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true := by
      simpa only [Bool.and_eq_true, bne_iff_ne, ne_eq] using hp.2
    rw [List.cons_append, ppmEvalConcat_cons_char c (tl ++ cs) desc stk fmtFn hc1 hc2, ih htl]
    cases Jvm.evalMakeConcatWithConstants (String.ofList cs) desc stk fmtFn with
    | none => rfl
    | some sr =>
      rcases sr with ⟨s, r⟩
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [← String.append_assoc]
      congr 1
      apply String.toList_inj.mp
      simp [String.toList_append]

private theorem ppmEvalConcat_single (preStr desc : String) (tag : Char)
    (v : PpmVal) (rest : List PpmVal) (fmtFn : PpmVal → Option String) (s : String)
    (htags : Jvm.parseMethodParamTags desc = [tag])
    (hclean : preStr.toList.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true)
    (hfmt : Jvm.formatConcatArg fmtFn tag v = some s) :
    Jvm.evalMakeConcatWithConstants (preStr ++ "\x01") desc (v :: rest) fmtFn =
      some (preStr ++ s, rest) := by
  have hstr : preStr ++ "\x01" = String.ofList (preStr.toList ++ ['\x01']) := by
    apply String.toList_inj.mp
    simp [String.toList_append]
  rw [hstr, ppmEvalConcat_append_clean preStr.toList ['\x01'] desc (v :: rest) fmtFn hclean]
  have h1 : Jvm.evalMakeConcatWithConstants (String.ofList ['\x01']) desc (v :: rest) fmtFn =
      some (s, rest) := by
    unfold Jvm.evalMakeConcatWithConstants
    rw [htags, String.toList_ofList]
    simp only [List.length_cons, List.length_nil, Nat.zero_add,
      List.take_succ_cons, List.take_zero, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.drop_succ_cons, List.drop_zero, List.zip_cons_cons,
      List.zip_nil_right]
    have hlt : ¬(rest.length + 1 < 1) := by omega
    simp only [hlt, ↓reduceIte]
    change (match (match Jvm.formatConcatArg fmtFn tag v, some "" with
        | some s1, some s2 => some (s1 ++ s2)
        | _, _ => none) with
      | some r => some (r, rest)
      | none => none) = _
    rw [hfmt]; simp
  rw [h1]
  simp only [Option.map_some, String.ofList_toList]

private theorem ppmHeap_set_preserves_ne {jh : Jvm.JvmHeap PpmExt} {a b : Nat}
    {obj : Jvm.HeapObj PpmExt} (hne : a ≠ b) :
    (jh.set a obj).get? b = jh.get? b := by
  unfold Jvm.JvmHeap.set Jvm.JvmHeap.get?
  split
  · simp [hne]
  · rfl

private theorem ppmHeap_set_self_of_get {jh : Jvm.JvmHeap PpmExt} {a : Nat}
    {oldObj newObj : Jvm.HeapObj PpmExt} (hget : jh.get? a = some oldObj) :
    (jh.set a newObj).get? a = some newObj := by
  unfold Jvm.JvmHeap.set Jvm.JvmHeap.get? at *
  have hlt : a < jh.objects.size := (Array.getElem?_eq_some_iff.mp hget).1
  simp [hlt]

private theorem ppmExtractStrElems_map (xs : List String) :
    ppmExtractStrElems (xs.map (@Jvm.JvmVal.str PpmExt)) = some xs := by
  induction xs with
  | nil => rfl
  | cons s tl ih => simp [ppmExtractStrElems, ih]

private theorem ppmTags_alg : Jvm.parseMethodParamTags "(Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;)Ljava/lang/String;" = ['L'] := Eq.refl _
private theorem ppmTags_shape : Jvm.parseMethodParamTags "(Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;)Ljava/lang/String;" = ['L'] := Eq.refl _
private theorem ppmTags_rr : Jvm.parseMethodParamTags "(Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;)Ljava/lang/String;" = ['L'] := Eq.refl _
private theorem ppmTags_uuid : Jvm.parseMethodParamTags "(Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;)Ljava/lang/String;" = ['L'] := Eq.refl _
private theorem ppmTags_dark : Jvm.parseMethodParamTags "(Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;)Ljava/lang/String;" = ['L'] := Eq.refl _
private theorem ppmTags_qa : Jvm.parseMethodParamTags "(Ljava/util/List;)Ljava/lang/String;" = ['L'] := Eq.refl _
private theorem ppmTags_bool : Jvm.parseMethodParamTags "(Z)Ljava/lang/String;" = ['Z'] := Eq.refl _
private theorem ppmTags_tool : Jvm.parseMethodParamTags "(Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;)Ljava/lang/String;" = ['L'] := Eq.refl _
private theorem ppmTags_period : Jvm.parseMethodParamTags "(Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;)Ljava/lang/String;" = ['L'] := Eq.refl _

private theorem ppmStep_toString_mandatory {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel pc pc' selfAddr listAddr arrAddr : Nat}
    {field desc dynDesc recipe preStr : String} {tag : Char}
    {v : PpmVal} {s : String} {m : PpmModel} {ch : UInt32}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {acc : List String}
    {rest : List JvmInstr}
    (hdrop : prog.drop pc =
      .aload 1 :: .checkcast "java/util/Collection" :: .aload 0 ::
      .getfield ppmClsProto field desc ::
      .invokedynamic "makeConcatWithConstants" recipe dynDesc ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
      .pop :: rest)
    (hrec : recipe = preStr ++ "\x01")
    (htags : Jvm.parseMethodParamTags dynDesc = [tag])
    (hclean : preStr.toList.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true)
    (hfmt : Jvm.formatConcatArg ((ppmBaseHooks oracle).formatConcatArgExt jh hp) tag v = some s)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl1 : locs 1 = .heapRef listAddr)
    (hgetSelf : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some v)
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr = some (.objArray "java/lang/Object" (acc.map (@Jvm.JvmVal.str PpmExt)).toArray))
    (hpc : pc + 7 = pc') :
    Jvm.runJvmRes (ppmBaseHooks oracle) (fuel + 7) prog ⟨pc, [], locs, jh, hp⟩ =
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc', [], locs, jh.set arrAddr (.objArray "java/lang/Object" ((acc ++ [preStr ++ s]).map (@Jvm.JvmVal.str PpmExt)).toArray), hp⟩ := by
  subst hpc; subst hrec
  have h0 : prog[pc]? = some (.aload 1) := ppmDrop_get_k hdrop (k := 0) rfl
  have h1 : prog[pc + 1]? = some (.checkcast "java/util/Collection") := ppmDrop_get_k hdrop (k := 1) rfl
  have h2 : prog[pc + 2]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 2) rfl
  have h3 : prog[pc + 3]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 3) rfl
  have h4 : prog[pc + 4]? = some (.invokedynamic "makeConcatWithConstants" (preStr ++ "\x01") dynDesc) := ppmDrop_get_k hdrop (k := 4) rfl
  have h5 : prog[pc + 5]? = some (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z") := ppmDrop_get_k hdrop (k := 5) rfl
  have h6 : prog[pc + 6]? = some .pop := ppmDrop_get_k hdrop (k := 6) rfl
  let hooks := ppmBaseHooks oracle
  have hcast : Jvm.stepInstr hooks (.checkcast "java/util/Collection")
      ⟨pc + 1, [.heapRef listAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 2, [.heapRef listAddr], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only; rw [hgetList]
    simp [Jvm.HeapObj.matchesType, hooks, ppmBaseHooks, ppmArrayList_is_coll]
  have hgf := ppmStep_getfield hooks field desc (pc := pc + 3) (rest := [.heapRef listAddr]) (locs := locs) (hp := hp) hgetSelf hfind
  have hev := ppmEvalConcat_single preStr dynDesc tag v [.heapRef listAddr]
    (hooks.formatConcatArgExt jh hp) s htags hclean hfmt
  have hdyn : Jvm.stepInstr hooks
      (.invokedynamic "makeConcatWithConstants" (preStr ++ "\x01") dynDesc)
      ⟨pc + 4, [v, .heapRef listAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 5, [.str (preStr ++ s), .heapRef listAddr], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr; simp only [beq_self_eq_true, ↓reduceIte, hev]
  have hadd : Jvm.stepInstr hooks (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z")
      ⟨pc + 5, [.str (preStr ++ s), .heapRef listAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 6, [.i32 1], locs,
        jh.set arrAddr (.objArray "java/lang/Object" ((acc ++ [preStr ++ s]).map (@Jvm.JvmVal.str PpmExt)).toArray), hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
    have hcompat : Jvm.isArrayElemCompat (ppmBaseHooks oracle) jh "java/lang/Object" (.str (preStr ++ s)) = true := by
      simp [Jvm.isArrayElemCompat, Jvm.JvmVal.isRef]
    simp [hooks, hgetList, hgetArr, hcompat]
  rw [ppmStep_aload (fuel := fuel + 6) h0 hl1]
  rw [ppmRunRes_step_inl (fuel := fuel + 5) h1 rfl hcast]
  rw [ppmStep_aload (fuel := fuel + 4) h2 hl0]
  rw [ppmRunRes_step_inl (fuel := fuel + 3) h3 rfl hgf]
  rw [ppmRunRes_step_inl (fuel := fuel + 2) h4 rfl hdyn]
  rw [ppmRunRes_step_inl (fuel := fuel + 1) h5 rfl hadd]
  rw [ppmRunRes_step_inl (fuel := fuel) h6 (st' := ⟨pc + 7, [], locs, _, hp⟩) rfl rfl]

private theorem ppmStep_toString_mand_ex {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr listAddr arrAddr : Nat}
    {field desc dynDesc recipe preStr : String} {tag : Char}
    {v : PpmVal} {s : String} {m : PpmModel} {ch : UInt32}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {acc : List String}
    {retVal : PpmVal} {rest : List JvmInstr}
    (hfuel : minFuel + 7 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 1 :: .checkcast "java/util/Collection" :: .aload 0 ::
      .getfield ppmClsProto field desc ::
      .invokedynamic "makeConcatWithConstants" recipe dynDesc ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
      .pop :: rest)
    (hrec : recipe = preStr ++ "\x01")
    (htags : Jvm.parseMethodParamTags dynDesc = [tag])
    (hclean : preStr.toList.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true)
    (hfmt : Jvm.formatConcatArg ((ppmBaseHooks oracle).formatConcatArgExt jh hp) tag v = some s)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl1 : locs 1 = .heapRef listAddr)
    (hNeSelf : arrAddr ≠ selfAddr)
    (hNeList : arrAddr ≠ listAddr)
    (hgetSelf : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some v)
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr = some (.objArray "java/lang/Object" (acc.map (@Jvm.JvmVal.str PpmExt)).toArray))
    (hpc : pc + 7 = pc')
    (hcont : ∀ f jh', minFuel ≤ f →
      prog.drop pc' = rest →
      jh'.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)) →
      jh'.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) →
      jh'.get? arrAddr = some (.objArray "java/lang/Object" ((acc ++ [preStr ++ s]).map (@Jvm.JvmVal.str PpmExt)).toArray) →
      ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) f prog ⟨pc', [], locs, jh', hp⟩ =
        some (retVal, endSt)) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, hp⟩ =
      some (retVal, endSt) := by
  subst hpc
  have hd' : prog.drop (pc + 7) = rest := ppmDrop_advance hdrop (k := 7) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  rw [show k + (minFuel + 7) = (k + minFuel) + 7 by omega,
    ppmStep_toString_mandatory hdrop hrec htags hclean hfmt hl0 hl1 hgetSelf hfind hgetList hgetArr rfl]
  exact hcont (k + minFuel) _ (by omega) hd'
    ((ppmHeap_set_preserves_ne hNeSelf).trans hgetSelf)
    ((ppmHeap_set_preserves_ne hNeList).trans hgetList)
    (ppmHeap_set_self_of_get hgetArr)

private def ppmOptStrPart (oracle : PpmOracle) (preStr : String) (wrap : Nat → PpmExt) : Option Nat → List String
  | none => []
  | some id => [preStr ++ oracle.fmtExt (wrap id)]

private theorem ppmStep_toString_nullable {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' selfAddr listAddr arrAddr : Nat}
    {field desc dynDesc recipe preStr : String} {opt : Option Nat} {wrap : Nat → PpmExt} {optVal : PpmVal}
    {m : PpmModel} {ch : UInt32}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {acc : List String}
    {retVal : PpmVal} {rest : List JvmInstr}
    (hfuel : minFuel + 10 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 0 :: .getfield ppmClsProto field desc :: .ifnull pc' ::
      .aload 1 :: .checkcast "java/util/Collection" :: .aload 0 ::
      .getfield ppmClsProto field desc ::
      .invokedynamic "makeConcatWithConstants" recipe dynDesc ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
      .pop :: rest)
    (hrec : recipe = preStr ++ "\x01")
    (htags : Jvm.parseMethodParamTags dynDesc = ['L'])
    (hclean : preStr.toList.all (fun c => (c.toNat != 1) && (c.toNat != 2)) = true)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl1 : locs 1 = .heapRef listAddr)
    (hNeSelf : arrAddr ≠ selfAddr)
    (hNeList : arrAddr ≠ listAddr)
    (hgetSelf : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some optVal)
    (hoptVal : optVal = match opt with | none => .null | some id => .ext (wrap id))
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr = some (.objArray "java/lang/Object" (acc.map (@Jvm.JvmVal.str PpmExt)).toArray))
    (hpc : pc + 10 = pc')
    (hcont : ∀ f jh', minFuel ≤ f →
      prog.drop pc' = rest →
      jh'.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)) →
      jh'.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) →
      jh'.get? arrAddr = some (.objArray "java/lang/Object"
        ((acc ++ ppmOptStrPart oracle preStr wrap opt).map (@Jvm.JvmVal.str PpmExt)).toArray) →
      ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) f prog ⟨pc', [], locs, jh', hp⟩ =
        some (retVal, endSt)) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, hp⟩ =
      some (retVal, endSt) := by
  subst hpc; subst hoptVal
  have h0 : prog[pc]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 0) rfl
  have h1 : prog[pc + 1]? = some (.getfield ppmClsProto field desc) := ppmDrop_get_k hdrop (k := 1) rfl
  have h2 : prog[pc + 2]? = some (.ifnull (pc + 10)) := ppmDrop_get_k hdrop (k := 2) rfl
  have hd3 : prog.drop (pc + 3) =
      .aload 1 :: .checkcast "java/util/Collection" :: .aload 0 ::
      .getfield ppmClsProto field desc ::
      .invokedynamic "makeConcatWithConstants" recipe dynDesc ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" ::
      .pop :: rest := ppmDrop_advance hdrop (k := 3) rfl
  have hd' : prog.drop (pc + 10) = rest := ppmDrop_advance hdrop (k := 10) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  have hgf := ppmStep_getfield hooks field desc (pc := pc + 1) (rest := []) (locs := locs) (hp := hp) hgetSelf hfind
  rw [show k + (minFuel + 10) = (k + minFuel + 9) + 1 by omega, ppmStep_aload h0 hl0]
  rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega, ppmRunRes_step_inl h1 rfl hgf]
  cases opt with
  | none =>
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_ifnull_true h2]
    exact hcont (k + minFuel + 7) jh (by omega) hd' hgetSelf hgetList (by simpa [ppmOptStrPart] using hgetArr)
  | some id =>
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_ifnull_false h2 rfl]
    rw [show k + minFuel + 7 = (k + minFuel) + 7 by omega,
      ppmStep_toString_mandatory (pc := pc + 3) (pc' := pc + 10) (v := .ext (wrap id))
        (s := oracle.fmtExt (wrap id)) hd3 hrec htags hclean rfl
        hl0 hl1 hgetSelf hfind hgetList hgetArr rfl]
    exact hcont (k + minFuel) _ (by omega) hd'
      ((ppmHeap_set_preserves_ne hNeSelf).trans hgetSelf)
      ((ppmHeap_set_preserves_ne hNeList).trans hgetList)
      (by simpa [ppmOptStrPart] using ppmHeap_set_self_of_get hgetArr)

private theorem ppmStep_toString_qa {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel selfAddr listAddr arrAddr : Nat}
    {m : PpmModel} {ch : UInt32}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {acc : List String}
    {retVal : PpmVal} {rest : List JvmInstr}
    (hfuel : minFuel + 16 ≤ fuel)
    (hdrop : prog.drop 56 =
      .aload 0 :: .getfield ppmClsProto "quick_access_settings" "Ljava/util/List;" ::
      .checkcast "java/util/Collection" :: .invokeinterface "java/util/Collection" "isEmpty" "()Z" ::
      .ifne 63 :: .iconst 1 :: .goto 64 :: .iconst 0 :: .ifeq 72 ::
      .aload 1 :: .checkcast "java/util/Collection" :: .aload 0 ::
      .getfield ppmClsProto "quick_access_settings" "Ljava/util/List;" ::
      .invokedynamic "makeConcatWithConstants" "quick_access_settings=\x01" "(Ljava/util/List;)Ljava/lang/String;" ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" :: .pop :: rest)
    (hl0 : locs 0 = .heapRef selfAddr)
    (hl1 : locs 1 = .heapRef listAddr)
    (hNeSelf : arrAddr ≠ selfAddr)
    (hNeList : arrAddr ≠ listAddr)
    (hgetSelf : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr = some (.objArray "java/lang/Object" (acc.map (@Jvm.JvmVal.str PpmExt)).toArray))
    (hcont : ∀ f jh', minFuel ≤ f →
      prog.drop 72 = rest →
      jh'.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)) →
      jh'.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) →
      jh'.get? arrAddr = some (.objArray "java/lang/Object"
        ((acc ++ if m.quickAccessSettings.isEmpty then [] else
          ["quick_access_settings=" ++ oracle.fmtExt (.qaList m.quickAccessSettings)]).map (@Jvm.JvmVal.str PpmExt)).toArray) →
      ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) f prog ⟨72, [], locs, jh', hp⟩ =
        some (retVal, endSt)) :
    ∃ endSt, Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨56, [], locs, jh, hp⟩ =
      some (retVal, endSt) := by
  have hd65 : prog.drop 65 =
      .aload 1 :: .checkcast "java/util/Collection" :: .aload 0 ::
      .getfield ppmClsProto "quick_access_settings" "Ljava/util/List;" ::
      .invokedynamic "makeConcatWithConstants" "quick_access_settings=\x01" "(Ljava/util/List;)Ljava/lang/String;" ::
      .invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z" :: .pop :: rest :=
    ppmDrop_advance hdrop (k := 9) rfl
  have hd' : prog.drop 72 = rest := ppmDrop_advance hdrop (k := 16) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let hooks := ppmBaseHooks oracle
  have hgf := ppmStep_getfield hooks "quick_access_settings" "Ljava/util/List;" (pc := 57) (rest := []) (locs := locs) (hp := hp) hgetSelf rfl
  rw [show k + (minFuel + 16) = (k + minFuel + 15) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 0) rfl) hl0]
  rw [show k + minFuel + 15 = (k + minFuel + 14) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hgf]
  rw [show k + minFuel + 14 = (k + minFuel + 13) + 1 by omega,
    ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 2) rfl) rfl
      (st' := ⟨59, [.ext (.qaList m.quickAccessSettings)], locs, jh, hp⟩) rfl]
  rw [show k + minFuel + 13 = (k + minFuel + 12) + 1 by omega,
    ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 3) rfl) rfl
      (st' := ⟨60, [.i32 (if m.quickAccessSettings.isEmpty then 1 else 0)], locs, jh, hp⟩) rfl]
  by_cases hEmp : m.quickAccessSettings.isEmpty = true
  · rw [hEmp]
    rw [show k + minFuel + 12 = (k + minFuel + 11) + 1 by omega, ppmRunRes_step_ifne_nonzero (ppmDrop_get_k hdrop (k := 4) rfl) rfl]
    rw [show k + minFuel + 11 = (k + minFuel + 10) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 7) rfl) rfl (st' := ⟨64, [.i32 0], locs, jh, hp⟩) rfl]
    rw [show k + minFuel + 10 = (k + minFuel + 9) + 1 by omega, ppmRunRes_step_ifeq_zero (ppmDrop_get_k hdrop (k := 8) rfl) rfl]
    exact hcont (k + minFuel + 9) jh (by omega) hd' hgetSelf hgetList (by simpa [hEmp] using hgetArr)
  · have hNonEmp : m.quickAccessSettings.isEmpty = false := Bool.eq_false_iff.mpr hEmp
    rw [hNonEmp]
    rw [show k + minFuel + 12 = (k + minFuel + 11) + 1 by omega, ppmRunRes_step_ifne_zero (ppmDrop_get_k hdrop (k := 4) rfl) rfl]
    rw [show k + minFuel + 11 = (k + minFuel + 10) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 5) rfl) rfl (st' := ⟨62, [.i32 1], locs, jh, hp⟩) rfl]
    rw [show k + minFuel + 10 = (k + minFuel + 9) + 1 by omega, ppmRunRes_step_goto (ppmDrop_get_k hdrop (k := 6) rfl)]
    rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega, ppmRunRes_step_ifeq_nonzero (ppmDrop_get_k hdrop (k := 8) rfl) rfl]
    rw [show k + minFuel + 8 = (k + minFuel + 1) + 7 by omega,
      ppmStep_toString_mandatory (pc := 65) (pc' := 72) (preStr := "quick_access_settings=")
        (v := .ext (.qaList m.quickAccessSettings))
        (s := oracle.fmtExt (.qaList m.quickAccessSettings)) hd65 rfl ppmTags_qa rfl rfl
        hl0 hl1 hgetSelf rfl hgetList hgetArr rfl]
    exact hcont (k + minFuel + 1) _ (by omega) hd'
      ((ppmHeap_set_preserves_ne hNeSelf).trans hgetSelf)
      ((ppmHeap_set_preserves_ne hNeList).trans hgetList)
      (by simpa [hNonEmp] using ppmHeap_set_self_of_get hgetArr)

theorem preferencesProto_toString_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch))) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 260 PreferencesProto_toString_prog
        (ppmInitState [(0, .heapRef selfAddr)] jh hp) =
      some (.str (ppmToString oracle m), endSt) := by
  let hooks := ppmBaseHooks oracle
  let l0 := (ppmInitState [(0, .heapRef selfAddr)] jh hp).locals
  let arrAddr := jh.objects.size
  let jh1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
  let listAddr := jh1.objects.size
  let jh2 := (jh1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])).2
  let l1 := setLocal l0 1 (.heapRef listAddr)
  have hSelfLt : selfAddr < jh.objects.size := by
    unfold Jvm.JvmHeap.get? at hget
    exact (Array.getElem?_eq_some_iff.mp hget).1
  have hListEq : listAddr = jh.objects.size + 1 := by simp [listAddr, jh1, Jvm.JvmHeap.alloc]
  have hNeSelf : arrAddr ≠ selfAddr := by omega
  have hNeList : arrAddr ≠ listAddr := by omega
  have hgetSelf2 : jh2.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)) := by
    have h1 : jh1.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)) :=
      (ppmHeap_get?_alloc_ne (by omega)).trans hget
    exact (ppmHeap_get?_alloc_ne (by omega)).trans h1
  have hgetList2 : jh2.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
    Jvm.jvmHeap_get?_alloc_self jh1 _
  have hgetArr2 : jh2.get? arrAddr =
      some (.objArray "java/lang/Object" (([] : List String).map (@Jvm.JvmVal.str PpmExt)).toArray) := by
    have h1 : jh1.get? arrAddr = some (.objArray "java/lang/Object" #[]) :=
      Jvm.jvmHeap_get?_alloc_self jh _
    exact (ppmHeap_get?_alloc_ne (by omega)).trans h1
  have hcast3 : Jvm.stepInstr hooks (.checkcast "java/util/List") ⟨3, [.heapRef listAddr], l0, jh2, hp⟩ =
      .inl (some ⟨4, [.heapRef listAddr], l0, jh2, hp⟩) := by
    unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only; rw [hgetList2]
    simp [Jvm.HeapObj.matchesType, hooks, ppmBaseHooks, ppmArrayList_is_list]
  have hl1_0 : l1 0 = .heapRef selfAddr := rfl
  have hl1_1 : l1 1 = .heapRef listAddr := rfl
  have hfmtZ : ∀ (jhx : Jvm.JvmHeap PpmExt) (b : Bool),
      Jvm.formatConcatArg (hooks.formatConcatArgExt jhx hp) 'Z' (.i32 (ppmBoolToI32 b)) =
        some (if b then "true" else "false") := fun _ b => by cases b <;> rfl
  have hpre : Jvm.runJvmRes hooks 260 PreferencesProto_toString_prog ⟨0, [], l0, jh, hp⟩ =
      Jvm.runJvmRes hooks 255 PreferencesProto_toString_prog ⟨5, [], l1, jh2, hp⟩ := by
    rw [ppmRunRes_step_inl (fuel := 259) (instr := .newClass "java/util/ArrayList")
      (st' := ⟨1, [.allocRef "java/util/ArrayList"], l0, jh, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 258) (instr := .dup)
      (st' := ⟨2, [.allocRef "java/util/ArrayList", .allocRef "java/util/ArrayList"], l0, jh, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 257) (instr := .invokespecial "java/util/ArrayList" "<init>" "()V")
      (st' := ⟨3, [.heapRef listAddr], l0, jh2, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 256) (instr := .checkcast "java/util/List") rfl rfl hcast3]
    rw [ppmRunRes_step_inl (fuel := 255) (instr := .astore 1) (st' := ⟨5, [], l1, jh2, hp⟩) rfl rfl rfl]
  change ∃ endSt, Jvm.runJvmRes hooks 260 PreferencesProto_toString_prog ⟨0, [], l0, jh, hp⟩ = _
  rw [hpre]
  have hd0 : PreferencesProto_toString_prog.drop 5 = PreferencesProto_toString_prog.drop 5 := rfl
  conv at hd0 => rhs; dsimp only [PreferencesProto_toString_prog, List.drop]
  refine ppmStep_toString_mand_ex (minFuel := 248) (pc := 5) (pc' := 12) (preStr := "algorithm=")
    (v := .ext (.alg m.algorithm)) (s := oracle.fmtExt (.alg m.algorithm))
    (Nat.le_refl _) hd0 rfl ppmTags_alg rfl rfl
    hl1_0 hl1_1 hNeSelf hNeList hgetSelf2 rfl hgetList2 hgetArr2 rfl ?_
  intro f1 j1 hf1 hd1 hs1 hl1' ha1
  refine ppmStep_toString_mand_ex (minFuel := 241) (pc := 12) (pc' := 19) (preStr := "current_shape_type=")
    (v := .ext (.shapeType m.currentShapeType)) (s := oracle.fmtExt (.shapeType m.currentShapeType))
    hf1 hd1 rfl ppmTags_shape rfl rfl
    hl1_0 hl1_1 hNeSelf hNeList hs1 rfl hl1' ha1 rfl ?_
  intro f2 j2 hf2 hd2 hs2 hl2 ha2
  refine ppmStep_toString_nullable (minFuel := 231) (pc := 19) (pc' := 29) (preStr := "round_rectangle=")
    (opt := m.roundRectangle) (wrap := PpmExt.roundRect) hf2 hd2 rfl ppmTags_rr rfl
    hl1_0 hl1_1 hNeSelf hNeList hs2 rfl (ppmOptRoundRectVal_eq _) hl2 ha2 rfl ?_
  intro f3 j3 hf3 hd3 hs3 hl3 ha3
  refine ppmStep_toString_nullable (minFuel := 221) (pc := 29) (pc' := 39) (preStr := "round_rectangle_session_id=")
    (opt := m.roundRectangleSessionId) (wrap := PpmExt.uuid) hf3 hd3 rfl ppmTags_uuid rfl
    hl1_0 hl1_1 hNeSelf hNeList hs3 rfl (ppmOptUuidVal_eq _) hl3 ha3 rfl ?_
  intro f4 j4 hf4 hd4 hs4 hl4 ha4
  refine ppmStep_toString_nullable (minFuel := 211) (pc := 39) (pc' := 49) (preStr := "round_rectangle_value_id=")
    (opt := m.roundRectangleValueId) (wrap := PpmExt.uuid) hf4 hd4 rfl ppmTags_uuid rfl
    hl1_0 hl1_1 hNeSelf hNeList hs4 rfl (ppmOptUuidVal_eq _) hl4 ha4 rfl ?_
  intro f5 j5 hf5 hd5 hs5 hl5 ha5
  refine ppmStep_toString_mand_ex (minFuel := 204) (pc := 49) (pc' := 56) (preStr := "dark_theme_config=")
    (v := .ext (.darkTheme m.darkThemeConfig)) (s := oracle.fmtExt (.darkTheme m.darkThemeConfig))
    hf5 hd5 rfl ppmTags_dark rfl rfl
    hl1_0 hl1_1 hNeSelf hNeList hs5 rfl hl5 ha5 rfl ?_
  intro f6 j6 hf6 hd6 hs6 hl6 ha6
  refine ppmStep_toString_qa (minFuel := 188) hf6 hd6 hl1_0 hl1_1 hNeSelf hNeList hs6 hl6 ha6 ?_
  intro f7 j7 hf7 hd7 hs7 hl7 ha7
  refine ppmStep_toString_mand_ex (minFuel := 181) (pc := 72) (pc' := 79) (preStr := "disable_agsl=")
    (v := .i32 (ppmBoolToI32 m.disableAgsl)) (s := if m.disableAgsl then "true" else "false")
    hf7 hd7 rfl ppmTags_bool rfl (hfmtZ j7 _)
    hl1_0 hl1_1 hNeSelf hNeList hs7 rfl hl7 ha7 rfl ?_
  intro f8 j8 hf8 hd8 hs8 hl8 ha8
  refine ppmStep_toString_mand_ex (minFuel := 174) (pc := 79) (pc' := 86) (preStr := "disable_opengl=")
    (v := .i32 (ppmBoolToI32 m.disableOpengl)) (s := if m.disableOpengl then "true" else "false")
    hf8 hd8 rfl ppmTags_bool rfl (hfmtZ j8 _)
    hl1_0 hl1_1 hNeSelf hNeList hs8 rfl hl8 ha8 rfl ?_
  intro f9 j9 hf9 hd9 hs9 hl9 ha9
  refine ppmStep_toString_mand_ex (minFuel := 167) (pc := 86) (pc' := 93) (preStr := "do_not_keep_process=")
    (v := .i32 (ppmBoolToI32 m.doNotKeepProcess)) (s := if m.doNotKeepProcess then "true" else "false")
    hf9 hd9 rfl ppmTags_bool rfl (hfmtZ j9 _)
    hl1_0 hl1_1 hNeSelf hNeList hs9 rfl hl9 ha9 rfl ?_
  intro f10 j10 hf10 hd10 hs10 hl10 ha10
  refine ppmStep_toString_mand_ex (minFuel := 160) (pc := 93) (pc' := 100) (preStr := "touch_tool_config=")
    (v := .ext (.toolConfig m.touchToolConfig)) (s := oracle.fmtExt (.toolConfig m.touchToolConfig))
    hf10 hd10 rfl ppmTags_tool rfl rfl
    hl1_0 hl1_1 hNeSelf hNeList hs10 rfl hl10 ha10 rfl ?_
  intro f11 j11 hf11 hd11 hs11 hl11 ha11
  refine ppmStep_toString_mand_ex (minFuel := 153) (pc := 100) (pc' := 107) (preStr := "stylus_tool_config=")
    (v := .ext (.toolConfig m.stylusToolConfig)) (s := oracle.fmtExt (.toolConfig m.stylusToolConfig))
    hf11 hd11 rfl ppmTags_tool rfl rfl
    hl1_0 hl1_1 hNeSelf hNeList hs11 rfl hl11 ha11 rfl ?_
  intro f12 j12 hf12 hd12 hs12 hl12 ha12
  refine ppmStep_toString_mand_ex (minFuel := 146) (pc := 107) (pc' := 114) (preStr := "mouse_tool_config=")
    (v := .ext (.toolConfig m.mouseToolConfig)) (s := oracle.fmtExt (.toolConfig m.mouseToolConfig))
    hf12 hd12 rfl ppmTags_tool rfl rfl
    hl1_0 hl1_1 hNeSelf hNeList hs12 rfl hl12 ha12 rfl ?_
  intro f13 j13 hf13 hd13 hs13 hl13 ha13
  refine ppmStep_toString_mand_ex (minFuel := 139) (pc := 114) (pc' := 121)
    (preStr := "completed_clipboard_watching_onboarding=")
    (v := .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding))
    (s := if m.completedClipboardWatchingOnboarding then "true" else "false") hf13 hd13
    rfl ppmTags_bool rfl (hfmtZ j13 _)
    hl1_0 hl1_1 hNeSelf hNeList hs13 rfl hl13 ha13 rfl ?_
  intro f14 j14 hf14 hd14 hs14 hl14 ha14
  refine ppmStep_toString_mand_ex (minFuel := 132) (pc := 121) (pc' := 128)
    (preStr := "enable_clipboard_watching=")
    (v := .i32 (ppmBoolToI32 m.enableClipboardWatching))
    (s := if m.enableClipboardWatching then "true" else "false") hf14 hd14
    rfl ppmTags_bool rfl (hfmtZ j14 _)
    hl1_0 hl1_1 hNeSelf hNeList hs14 rfl hl14 ha14 rfl ?_
  intro f15 j15 hf15 hd15 hs15 hl15 ha15
  refine ppmStep_toString_mand_ex (minFuel := 125) (pc := 128) (pc' := 135)
    (preStr := "synchronize_pattern_collections_on_metered_network=")
    (v := .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork))
    (s := if m.synchronizePatternCollectionsOnMeteredNetwork then "true" else "false") hf15 hd15
    rfl ppmTags_bool rfl (hfmtZ j15 _)
    hl1_0 hl1_1 hNeSelf hNeList hs15 rfl hl15 ha15 rfl ?_
  intro f16 j16 hf16 hd16 hs16 hl16 ha16
  refine ppmStep_toString_nullable (minFuel := 115) (pc := 135) (pc' := 145)
    (preStr := "pattern_collections_synchronization_period=")
    (opt := m.patternCollectionsSynchronizationPeriod) (wrap := PpmExt.period) hf16 hd16
    rfl ppmTags_period rfl
    hl1_0 hl1_1 hNeSelf hNeList hs16 rfl (ppmOptPeriodVal_eq _) hl16 ha16 rfl ?_
  intro f17 j17 hf17 hd17 hs17 hl17 ha17
  refine ppmStep_toString_nullable (minFuel := 105) (pc := 145) (pc' := 155)
    (preStr := "pattern_collections_synchronization_period_session_id=")
    (opt := m.patternCollectionsSynchronizationPeriodSessionId) (wrap := PpmExt.uuid) hf17 hd17
    rfl ppmTags_uuid rfl
    hl1_0 hl1_1 hNeSelf hNeList hs17 rfl (ppmOptUuidVal_eq _) hl17 ha17 rfl ?_
  intro f18 j18 hf18 hd18 hs18 hl18 ha18
  refine ppmStep_toString_nullable (minFuel := 95) (pc := 155) (pc' := 165)
    (preStr := "pattern_collections_synchronization_period_value_id=")
    (opt := m.patternCollectionsSynchronizationPeriodValueId) (wrap := PpmExt.uuid) hf18 hd18
    rfl ppmTags_uuid rfl
    hl1_0 hl1_1 hNeSelf hNeList hs18 rfl (ppmOptUuidVal_eq _) hl18 ha18 rfl ?_
  intro f19 j19 hf19 hd19 hs19 hl19 ha19
  refine ppmStep_toString_mand_ex (minFuel := 88) (pc := 165) (pc' := 172)
    (preStr := "enable_window_shape_clipping=")
    (v := .i32 (ppmBoolToI32 m.enableWindowShapeClipping))
    (s := if m.enableWindowShapeClipping then "true" else "false") hf19 hd19
    rfl ppmTags_bool rfl (hfmtZ j19 _)
    hl1_0 hl1_1 hNeSelf hNeList hs19 rfl hl19 ha19 rfl ?_
  intro f20 j20 hf20 hd20 hs20 hl20 ha20
  refine ppmStep_toString_nullable (minFuel := 78) (pc := 172) (pc' := 182)
    (preStr := "cell_state_pruning_period=")
    (opt := m.cellStatePruningPeriod) (wrap := PpmExt.period) hf20 hd20
    rfl ppmTags_period rfl
    hl1_0 hl1_1 hNeSelf hNeList hs20 rfl (ppmOptPeriodVal_eq _) hl20 ha20 rfl ?_
  intro f21 j21 hf21 hd21 hs21 hl21 ha21
  refine ppmStep_toString_nullable (minFuel := 68) (pc := 182) (pc' := 192)
    (preStr := "cell_state_pruning_period_session_id=")
    (opt := m.cellStatePruningPeriodSessionId) (wrap := PpmExt.uuid) hf21 hd21
    rfl ppmTags_uuid rfl
    hl1_0 hl1_1 hNeSelf hNeList hs21 rfl (ppmOptUuidVal_eq _) hl21 ha21 rfl ?_
  intro f22 j22 hf22 hd22 hs22 hl22 ha22
  refine ppmStep_toString_nullable (minFuel := 58) (pc := 192) (pc' := 202)
    (preStr := "cell_state_pruning_period_value_id=")
    (opt := m.cellStatePruningPeriodValueId) (wrap := PpmExt.uuid) hf22 hd22
    rfl ppmTags_uuid rfl
    hl1_0 hl1_1 hNeSelf hNeList hs22 rfl (ppmOptUuidVal_eq _) hl22 ha22 rfl ?_
  intro f23 j23 hf23 hd23 _hs23 hl23 ha23
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf23
  have ha23' : j23.get? arrAddr = some (.objArray "java/lang/Object"
      ((ppmToStringParts oracle m).map (@Jvm.JvmVal.str PpmExt)).toArray) := by
    simpa only [ppmToStringParts, ppmOptStrPart, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append] using ha23
  have hcastIt : Jvm.stepInstr hooks (.checkcast "java/lang/Iterable") ⟨203, [.heapRef listAddr], l1, j23, hp⟩ =
      .inl (some ⟨204, [.heapRef listAddr], l1, j23, hp⟩) := by
    unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only; rw [hl23]
    simp [Jvm.HeapObj.matchesType, hooks, ppmBaseHooks, ppmArrayList_is_iter]
  have hjoin : Jvm.stepInstr hooks
      (.invokestatic "kotlin/collections/CollectionsKt" "joinToString$default"
        "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;")
      ⟨215, [.null, .i32 56, .null, .null, .i32 0, .str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr],
        l1, j23, hp⟩ =
      .inl (some ⟨216, [.str (ppmToString oracle m)], l1, j23, hp⟩) := by
    unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
    change (match j23.get? listAddr with
      | some (.instance "java/util/ArrayList" fields) =>
        match (fields.find? (fun (p : String × PpmVal) => p.1 == "arr")).map Prod.snd with
        | some (.heapRef a) =>
          match j23.get? a with
          | some (.objArray _ elems) =>
            match ppmExtractStrElems elems.toList with
            | some strs =>
              Sum.inl (some (⟨216, [.str ("PreferencesProto{" ++ ppmJoinStrings ", " strs ++ "}")], l1, j23, hp⟩ : PpmState))
            | none => Sum.inr none
          | _ => Sum.inr none
        | _ => Sum.inr none
      | _ => Sum.inr none) = _
    rw [hl23]; simp only [List.find?, beq_self_eq_true, Option.map]
    rw [ha23']; simp only [ppmExtractStrElems_map]; rfl
  refine ⟨⟨216, [.str (ppmToString oracle m)], l1, j23, hp⟩, ?_⟩
  rw [ppmStep_aload (fuel := rem + 57) (ppmDrop_get_k hd23 (k := 0) rfl) hl1_1]
  rw [ppmRunRes_step_inl (fuel := rem + 56) (instr := .checkcast "java/lang/Iterable") (ppmDrop_get_k hd23 (k := 1) rfl) rfl hcastIt]
  rw [ppmRunRes_step_inl (fuel := rem + 55) (instr := .ldcStr ", ") (st' := ⟨205, [.str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 2) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 54) (instr := .checkcast "java/lang/CharSequence") (st' := ⟨206, [.str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 3) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 53) (instr := .ldcStr "PreferencesProto{") (st' := ⟨207, [.str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 4) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 52) (instr := .checkcast "java/lang/CharSequence") (st' := ⟨208, [.str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 5) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 51) (instr := .ldcStr "}") (st' := ⟨209, [.str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 6) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 50) (instr := .checkcast "java/lang/CharSequence") (st' := ⟨210, [.str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 7) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 49) (instr := .iconst 0) (st' := ⟨211, [.i32 0, .str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 8) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 48) (instr := .aconstNull) (st' := ⟨212, [.null, .i32 0, .str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 9) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 47) (instr := .aconstNull) (st' := ⟨213, [.null, .null, .i32 0, .str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 10) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 46) (instr := .iconst 56) (st' := ⟨214, [.i32 56, .null, .null, .i32 0, .str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 11) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 45) (instr := .aconstNull) (st' := ⟨215, [.null, .i32 56, .null, .null, .i32 0, .str "}", .str "PreferencesProto{", .str ", ", .heapRef listAddr], l1, j23, hp⟩) (ppmDrop_get_k hd23 (k := 12) rfl) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 44) (instr := .invokestatic "kotlin/collections/CollectionsKt" "joinToString$default" "(Ljava/lang/Iterable;Ljava/lang/CharSequence;Ljava/lang/CharSequence;Ljava/lang/CharSequence;ILjava/lang/CharSequence;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Ljava/lang/String;") (ppmDrop_get_k hd23 (k := 13) rfl) rfl hjoin]
  exact ppmRunRes_step_inr (fuel := rem + 43) (instr := .areturn) (ppmDrop_get_k hd23 (k := 14) rfl) rfl rfl

/-! ### Level-1 Hooks (Delegating to Level-0 Lifted Bytecode) -/

private def ppmTakeRev? : Nat → List PpmVal → List PpmVal → Option (List PpmVal × List PpmVal)
  | 0, acc, rest => some (acc, rest)
  | n + 1, acc, x :: xs => ppmTakeRev? n (x :: acc) xs
  | _ + 1, _, [] => none

private def ppmPopSlots (n : Nat) (stk : List PpmVal) : Option (List (Nat × PpmVal) × List PpmVal) :=
  match ppmTakeRev? n [] stk with
  | some (args, rest) => some (args.zipIdx.map (fun p => (p.2, p.1)), rest)
  | none => none

private def ppmCallVoid (res : Option (PpmVal × PpmState)) (st : PpmState) (rest : List PpmVal) :
    Option PpmState ⊕ Option PpmVal :=
  match res with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | _ => .inr none

private def ppmCallRet (res : Option (PpmVal × PpmState)) (st : PpmState) (rest : List PpmVal) :
    Option PpmState ⊕ Option PpmVal :=
  match res with
  | some (retVal, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | _ => .inr none

private def ppmDispatchVoid (n fuel : Nat) (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (prog : List JvmInstr) (st : PpmState) : Option PpmState ⊕ Option PpmVal :=
  match ppmPopSlots n st.stack with
  | some (slots, rest) =>
    ppmCallVoid (Jvm.runJvmRes hooks fuel prog (ppmInitState slots st.jvmHeap st.heap)) st rest
  | none => .inr none

private def ppmDispatchRet (n fuel : Nat) (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (prog : List JvmInstr) (st : PpmState) : Option PpmState ⊕ Option PpmVal :=
  match ppmPopSlots n st.stack with
  | some (slots, rest) =>
    ppmCallRet (Jvm.runJvmRes hooks fuel prog (ppmInitState slots st.jvmHeap st.heap)) st rest
  | none => .inr none

private theorem ppmDispatchVoid_eq {n fuel pc endPc : Nat} {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {prog : List JvmInstr} {stk endStk : List PpmVal} {locs endLocs : Nat → PpmVal}
    {jh jh' : Jvm.JvmHeap PpmExt} {hp hp' : PpmHeap}
    {slots : List (Nat × PpmVal)} {rest : List PpmVal}
    (hpop : ppmPopSlots n stk = some (slots, rest))
    (hrun : Jvm.runJvmRes hooks fuel prog (ppmInitState slots jh hp) =
      some (.unit, ⟨endPc, endStk, endLocs, jh', hp'⟩)) :
    ppmDispatchVoid n fuel hooks prog ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh', hp'⟩) := by
  unfold ppmDispatchVoid; dsimp only; rw [hpop]; dsimp only; unfold ppmCallVoid; rw [hrun]

private theorem ppmDispatchRet_eq {n fuel pc endPc : Nat} {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {prog : List JvmInstr} {stk endStk : List PpmVal} {locs endLocs : Nat → PpmVal}
    {jh jh' : Jvm.JvmHeap PpmExt} {hp hp' : PpmHeap}
    {slots : List (Nat × PpmVal)} {rest : List PpmVal} {retVal : PpmVal}
    (hpop : ppmPopSlots n stk = some (slots, rest))
    (hrun : Jvm.runJvmRes hooks fuel prog (ppmInitState slots jh hp) =
      some (retVal, ⟨endPc, endStk, endLocs, jh', hp'⟩)) :
    ppmDispatchRet n fuel hooks prog ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, jh', hp'⟩) := by
  unfold ppmDispatchRet; dsimp only; rw [hpop]; dsimp only; unfold ppmCallRet; rw [hrun]

def ppmL1StepInvokeSpecial (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  if cls == ppmClsProto && method == "<init>" && desc == ppmInitDesc then
    ppmDispatchVoid 25 110 (ppmBaseHooks oracle) PreferencesProto_init_prog st
  else if cls == ppmClsCompanion && method == "<init>" && desc == "()V" then
    ppmDispatchVoid 1 10 (ppmBaseHooks oracle) PreferencesProto_Companion_init_prog st
  else if cls == ppmClsAdapter && method == "<init>" &&
      desc == "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V" then
    ppmDispatchVoid 4 20 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_init_prog st
  else ppmBaseStepInvokeSpecial st cls method desc

def ppmL1Hooks (oracle : PpmOracle) : Jvm.JvmHooks PpmExt PpmHeap :=
  { ppmBaseHooks oracle with
    stepInvokeSpecial := ppmL1StepInvokeSpecial oracle }

private theorem ppmCls_comp_ne_proto : (ppmClsCompanion == ppmClsProto) = false := by decide
private theorem ppmCls_ad_ne_proto : (ppmClsAdapter == ppmClsProto) = false := by decide
private theorem ppmCls_ad_ne_comp : (ppmClsAdapter == ppmClsCompanion) = false := by decide

private theorem ppmStep_invokespecial_proto (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (st : PpmState) (method desc : String) :
    Jvm.stepInstr hooks (.invokespecial ppmClsProto method desc) st =
      hooks.stepInvokeSpecial st ppmClsProto method desc := rfl

private theorem ppmStep_invokespecial_comp (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (st : PpmState) (method desc : String) :
    Jvm.stepInstr hooks (.invokespecial ppmClsCompanion method desc) st =
      hooks.stepInvokeSpecial st ppmClsCompanion method desc := rfl

private theorem ppmStep_invokespecial_adapter (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (st : PpmState) (method desc : String) :
    Jvm.stepInstr hooks (.invokespecial ppmClsAdapter method desc) st =
      hooks.stepInvokeSpecial st ppmClsAdapter method desc := rfl

private theorem ppmStep_invokevirtual_proto (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (st : PpmState) (method desc : String) :
    Jvm.stepInstr hooks (.invokevirtual ppmClsProto method desc) st =
      hooks.stepInvokeVirtual st ppmClsProto method desc := rfl

private theorem ppmStep_invokevirtual_adapter (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (st : PpmState) (method desc : String) :
    Jvm.stepInstr hooks (.invokevirtual ppmClsAdapter method desc) st =
      hooks.stepInvokeVirtual st ppmClsAdapter method desc := rfl

private theorem ppmStep_L1_protoInit (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL1Hooks oracle) (.invokespecial ppmClsProto "<init>" ppmInitDesc) st =
    ppmDispatchVoid 25 110 (ppmBaseHooks oracle) PreferencesProto_init_prog st := by
  rw [ppmStep_invokespecial_proto]; dsimp only [ppmL1Hooks]; unfold ppmL1StepInvokeSpecial
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem ppmStep_L1_compInit (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL1Hooks oracle) (.invokespecial ppmClsCompanion "<init>" "()V") st =
    ppmDispatchVoid 1 10 (ppmBaseHooks oracle) PreferencesProto_Companion_init_prog st := by
  rw [ppmStep_invokespecial_comp]; dsimp only [ppmL1Hooks]; unfold ppmL1StepInvokeSpecial
  simp only [ppmCls_comp_ne_proto, beq_self_eq_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

/-! ### `PreferencesProto.<init>` Default-Mask Overload (#32) -/

def ppmMaskBit (mask bit : UInt32) : Bool := (mask &&& bit) != 0

def ppmSelectVal (mask bit : UInt32) (orig defVal : PpmVal) : PpmVal :=
  if ppmMaskBit mask bit then defVal else orig

private theorem ppmSelectVal_ite {α : Type} (f : α → PpmVal) (mask bit : UInt32) (orig defA : α) :
    ppmSelectVal mask bit (f orig) (f defA) = f (if ppmMaskBit mask bit then defA else orig) := by
  unfold ppmSelectVal; cases ppmMaskBit mask bit <;> rfl

def ppmApplyInitDefault (ovr : PpmModel) (mask : UInt32) : PpmModel :=
  { algorithm := if ppmMaskBit mask 1 then 0 else ovr.algorithm
  , currentShapeType := if ppmMaskBit mask 2 then 0 else ovr.currentShapeType
  , roundRectangle := if ppmMaskBit mask 4 then none else ovr.roundRectangle
  , roundRectangleSessionId := if ppmMaskBit mask 8 then none else ovr.roundRectangleSessionId
  , roundRectangleValueId := if ppmMaskBit mask 16 then none else ovr.roundRectangleValueId
  , darkThemeConfig := if ppmMaskBit mask 32 then 0 else ovr.darkThemeConfig
  , quickAccessSettings := if ppmMaskBit mask 64 then [] else ovr.quickAccessSettings
  , disableAgsl := if ppmMaskBit mask 128 then false else ovr.disableAgsl
  , disableOpengl := if ppmMaskBit mask 256 then false else ovr.disableOpengl
  , doNotKeepProcess := if ppmMaskBit mask 512 then false else ovr.doNotKeepProcess
  , touchToolConfig := if ppmMaskBit mask 1024 then 0 else ovr.touchToolConfig
  , stylusToolConfig := if ppmMaskBit mask 2048 then 0 else ovr.stylusToolConfig
  , mouseToolConfig := if ppmMaskBit mask 4096 then 0 else ovr.mouseToolConfig
  , completedClipboardWatchingOnboarding :=
      if ppmMaskBit mask 8192 then false else ovr.completedClipboardWatchingOnboarding
  , enableClipboardWatching := if ppmMaskBit mask 16384 then false else ovr.enableClipboardWatching
  , synchronizePatternCollectionsOnMeteredNetwork :=
      if ppmMaskBit mask 32768 then false else ovr.synchronizePatternCollectionsOnMeteredNetwork
  , patternCollectionsSynchronizationPeriod :=
      if ppmMaskBit mask 65536 then none else ovr.patternCollectionsSynchronizationPeriod
  , patternCollectionsSynchronizationPeriodSessionId :=
      if ppmMaskBit mask 131072 then none else ovr.patternCollectionsSynchronizationPeriodSessionId
  , patternCollectionsSynchronizationPeriodValueId :=
      if ppmMaskBit mask 262144 then none else ovr.patternCollectionsSynchronizationPeriodValueId
  , enableWindowShapeClipping := if ppmMaskBit mask 524288 then false else ovr.enableWindowShapeClipping
  , cellStatePruningPeriod := if ppmMaskBit mask 1048576 then none else ovr.cellStatePruningPeriod
  , cellStatePruningPeriodSessionId :=
      if ppmMaskBit mask 2097152 then none else ovr.cellStatePruningPeriodSessionId
  , cellStatePruningPeriodValueId :=
      if ppmMaskBit mask 4194304 then none else ovr.cellStatePruningPeriodValueId
  , unknownFields := if ppmMaskBit mask 8388608 then 0 else ovr.unknownFields }

private structure PpmArgs where
  a1 : PpmVal
  a2 : PpmVal
  a3 : PpmVal
  a4 : PpmVal
  a5 : PpmVal
  a6 : PpmVal
  a7 : PpmVal
  a8 : PpmVal
  a9 : PpmVal
  a10 : PpmVal
  a11 : PpmVal
  a12 : PpmVal
  a13 : PpmVal
  a14 : PpmVal
  a15 : PpmVal
  a16 : PpmVal
  a17 : PpmVal
  a18 : PpmVal
  a19 : PpmVal
  a20 : PpmVal
  a21 : PpmVal
  a22 : PpmVal
  a23 : PpmVal
  a24 : PpmVal

private def ppmArgsLocs (selfVal : PpmVal) (a : PpmArgs) (mask : UInt32) (marker : PpmVal) : Nat → PpmVal
  | 0 => selfVal
  | 1 => a.a1 | 2 => a.a2 | 3 => a.a3 | 4 => a.a4 | 5 => a.a5 | 6 => a.a6
  | 7 => a.a7 | 8 => a.a8 | 9 => a.a9 | 10 => a.a10 | 11 => a.a11 | 12 => a.a12
  | 13 => a.a13 | 14 => a.a14 | 15 => a.a15 | 16 => a.a16 | 17 => a.a17 | 18 => a.a18
  | 19 => a.a19 | 20 => a.a20 | 21 => a.a21 | 22 => a.a22 | 23 => a.a23 | 24 => a.a24
  | 25 => .i32 mask
  | 26 => marker
  | _ => .i32 0

private def PpmArgs.setAt (a : PpmArgs) (slot : Nat) (v : PpmVal) : PpmArgs :=
  match slot with
  | 1 => { a with a1 := v } | 2 => { a with a2 := v } | 3 => { a with a3 := v }
  | 4 => { a with a4 := v } | 5 => { a with a5 := v } | 6 => { a with a6 := v }
  | 7 => { a with a7 := v } | 8 => { a with a8 := v } | 9 => { a with a9 := v }
  | 10 => { a with a10 := v } | 11 => { a with a11 := v } | 12 => { a with a12 := v }
  | 13 => { a with a13 := v } | 14 => { a with a14 := v } | 15 => { a with a15 := v }
  | 16 => { a with a16 := v } | 17 => { a with a17 := v } | 18 => { a with a18 := v }
  | 19 => { a with a19 := v } | 20 => { a with a20 := v } | 21 => { a with a21 := v }
  | 22 => { a with a22 := v } | 23 => { a with a23 := v } | 24 => { a with a24 := v }
  | _ => a

private theorem ppmArgs_setAt_all (a : PpmArgs)
    (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 : PpmVal) :
    PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt
      (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt
      (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt
      (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt (PpmArgs.setAt a 1 w1)
        2 w2) 3 w3) 4 w4) 5 w5) 6 w6) 7 w7) 8 w8) 9 w9) 10 w10) 11 w11) 12 w12)
        13 w13) 14 w14) 15 w15) 16 w16) 17 w17) 18 w18) 19 w19) 20 w20) 21 w21) 22 w22) 23 w23) 24 w24 =
    ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16,
     w17, w18, w19, w20, w21, w22, w23, w24⟩ := Eq.refl _

private theorem ppmSetLocal_argsLocs (selfVal : PpmVal) (a : PpmArgs) (mask : UInt32) (marker : PpmVal)
    (slot : Nat) (v : PpmVal) (h : 1 ≤ slot ∧ slot ≤ 24) :
    setLocal (ppmArgsLocs selfVal a mask marker) slot v =
      ppmArgsLocs selfVal (a.setAt slot v) mask marker := by
  funext k
  rcases h with ⟨h1, h2⟩
  match slot with
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
    | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => rfl
    | _ + 27 => rfl
  | 0 | _ + 25 => omega

private theorem ppmInitState_eq_argsLocs (selfVal : PpmVal) (a : PpmArgs) (mask : UInt32) (marker : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    (ppmInitState
      [(0, selfVal), (1, a.a1), (2, a.a2), (3, a.a3), (4, a.a4), (5, a.a5), (6, a.a6), (7, a.a7),
       (8, a.a8), (9, a.a9), (10, a.a10), (11, a.a11), (12, a.a12), (13, a.a13), (14, a.a14),
       (15, a.a15), (16, a.a16), (17, a.a17), (18, a.a18), (19, a.a19), (20, a.a20), (21, a.a21),
       (22, a.a22), (23, a.a23), (24, a.a24), (25, .i32 mask), (26, marker)]
      jh hp).locals = ppmArgsLocs selfVal a mask marker := by
  funext k
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 => rfl
  | n + 27 =>
    simp [ppmInitState, Jvm.initJvmState, setLocal, ppmArgsLocs]

private theorem ppmSetLocal_self_eq (locs : Nat → PpmVal) (slot : Nat) :
    setLocal locs slot (locs slot) = locs := by
  funext k; dsimp [setLocal]; by_cases h : k = slot <;> simp [h]

private theorem ppmStep_init1_bit {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' slot : Nat} {selfVal marker : PpmVal} {a a' : PpmArgs} {mask bit : UInt32}
    {defInstr storeInstr : JvmInstr} {defVal vNew : PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {P : PpmVal × PpmState → Prop} {rest : List JvmInstr}
    (hfuel : minFuel + 6 ≤ fuel)
    (hslot : 1 ≤ slot ∧ slot ≤ 24)
    (hdrop : prog.drop pc =
      .iload 25 :: .iconst bit :: .iand :: .ifeq pc' :: defInstr :: storeInstr :: rest)
    (hdef : Jvm.stepInstr (ppmL1Hooks oracle) defInstr
        ⟨pc + 4, [], ppmArgsLocs selfVal a mask marker, jh, hp⟩ =
      .inl (some ⟨pc + 5, [defVal], ppmArgsLocs selfVal a mask marker, jh, hp⟩))
    (hstore : Jvm.stepInstr (ppmL1Hooks oracle) storeInstr
        ⟨pc + 5, [defVal], ppmArgsLocs selfVal a mask marker, jh, hp⟩ =
      .inl (some ⟨pc', [], setLocal (ppmArgsLocs selfVal a mask marker) slot defVal, jh, hp⟩))
    (hsel : ppmSelectVal mask bit (ppmArgsLocs selfVal a mask marker slot) defVal = vNew)
    (ha' : a.setAt slot vNew = a')
    (hpc : pc + 6 = pc')
    (hno4 : Jvm.isBranchInstr defInstr = false)
    (hno5 : Jvm.isBranchInstr storeInstr = false)
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      ∃ res, Jvm.runJvmRes (ppmL1Hooks oracle) f prog
        ⟨pc', [], ppmArgsLocs selfVal a' mask marker, jh, hp⟩ = some res ∧ P res) :
    ∃ res, Jvm.runJvmRes (ppmL1Hooks oracle) fuel prog
        ⟨pc, [], ppmArgsLocs selfVal a mask marker, jh, hp⟩ = some res ∧ P res := by
  subst hpc; subst ha'
  have h0 : prog[pc]? = some (.iload 25) := ppmDrop_get_k hdrop (k := 0) rfl
  have h1 : prog[pc + 1]? = some (.iconst bit) := ppmDrop_get_k hdrop (k := 1) rfl
  have h2 : prog[pc + 2]? = some .iand := ppmDrop_get_k hdrop (k := 2) rfl
  have h3 : prog[pc + 3]? = some (.ifeq (pc + 6)) := ppmDrop_get_k hdrop (k := 3) rfl
  have h4 : prog[pc + 4]? = some defInstr := ppmDrop_get_k hdrop (k := 4) rfl
  have h5 : prog[pc + 5]? = some storeInstr := ppmDrop_get_k hdrop (k := 5) rfl
  have hd' : prog.drop (pc + 6) = rest := ppmDrop_advance hdrop (k := 6) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let locs := ppmArgsLocs selfVal a mask marker
  have hpre : Jvm.runJvmRes (ppmL1Hooks oracle) (k + (minFuel + 6)) prog
        ⟨pc, [], locs, jh, hp⟩ =
      Jvm.runJvmRes (ppmL1Hooks oracle) (k + minFuel + 3) prog
        ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩ := by
    rw [show k + (minFuel + 6) = (k + minFuel + 5) + 1 by omega, ppmStep_iload h0 (v := .i32 mask) rfl]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega,
      ppmRunRes_step_inl h1 (st' := ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega,
      ppmRunRes_step_inl h2 (st' := ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩) rfl rfl]
  rw [hpre]
  by_cases hbit : ppmMaskBit mask bit = true
  · have hnz : (ppmL1Hooks oracle).isZero? (.i32 (mask &&& bit)) = some false := by
      unfold ppmMaskBit at hbit
      change some ((mask &&& bit) == 0) = some false
      simp_all
    have hvEq : defVal = vNew := by simpa [ppmSelectVal, hbit] using hsel
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_ifeq_nonzero h3 hnz]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl h4 hno4 hdef]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl h5 hno5 hstore, hvEq]
    rw [ppmSetLocal_argsLocs selfVal a mask marker slot vNew hslot]
    exact hcont (k + minFuel) (by omega) hd'
  · have hbf : ppmMaskBit mask bit = false := Bool.eq_false_iff.mpr hbit
    have hz : (ppmL1Hooks oracle).isZero? (.i32 (mask &&& bit)) = some true := by
      unfold ppmMaskBit at hbf
      change some ((mask &&& bit) == 0) = some true
      simp_all
    have hvEq : locs slot = vNew := by simpa [ppmSelectVal, hbf] using hsel
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_ifeq_zero h3 hz]
    have hlocsEq : locs = ppmArgsLocs selfVal (a.setAt slot vNew) mask marker := by
      rw [← ppmSetLocal_argsLocs selfVal a mask marker slot vNew hslot, ← hvEq, ppmSetLocal_self_eq]
    rw [hlocsEq]
    exact hcont (k + minFuel + 2) (by omega) hd'

private theorem ppmStep_getstatic_none {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {pc : Nat} {cls field desc : String} {v : PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hnone : jh.getStatic? cls field = none)
    (hres : hooks.resolveStatic ⟨pc, [], locs, jh, hp⟩ cls field desc = some v) :
    Jvm.stepInstr hooks (.getstatic cls field desc) ⟨pc, [], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [v], locs, jh, hp⟩) := by
  unfold Jvm.stepInstr; simp only [hnone, hres]

private theorem ppmInit1_run (oracle : PpmOracle) (m : PpmModel)
    (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : PpmVal)
    (mask : UInt32) (marker : PpmVal) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hs1 : ppmSelectVal mask 1 v1 (.ext (.alg 0)) = .ext (.alg m.algorithm))
    (hs2 : ppmSelectVal mask 2 v2 (.ext (.shapeType 0)) = .ext (.shapeType m.currentShapeType))
    (hs3 : ppmSelectVal mask 4 v3 .null = ppmOptRoundRectVal m.roundRectangle)
    (hs4 : ppmSelectVal mask 8 v4 .null = ppmOptUuidVal m.roundRectangleSessionId)
    (hs5 : ppmSelectVal mask 16 v5 .null = ppmOptUuidVal m.roundRectangleValueId)
    (hs6 : ppmSelectVal mask 32 v6 (.ext (.darkTheme 0)) = .ext (.darkTheme m.darkThemeConfig))
    (hs7 : ppmSelectVal mask 64 v7 (.ext (.qaList [])) = .ext (.qaList m.quickAccessSettings))
    (hs8 : ppmSelectVal mask 128 v8 (.i32 0) = .i32 (ppmBoolToI32 m.disableAgsl))
    (hs9 : ppmSelectVal mask 256 v9 (.i32 0) = .i32 (ppmBoolToI32 m.disableOpengl))
    (hs10 : ppmSelectVal mask 512 v10 (.i32 0) = .i32 (ppmBoolToI32 m.doNotKeepProcess))
    (hs11 : ppmSelectVal mask 1024 v11 (.ext (.toolConfig 0)) = .ext (.toolConfig m.touchToolConfig))
    (hs12 : ppmSelectVal mask 2048 v12 (.ext (.toolConfig 0)) = .ext (.toolConfig m.stylusToolConfig))
    (hs13 : ppmSelectVal mask 4096 v13 (.ext (.toolConfig 0)) = .ext (.toolConfig m.mouseToolConfig))
    (hs14 : ppmSelectVal mask 8192 v14 (.i32 0) = .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding))
    (hs15 : ppmSelectVal mask 16384 v15 (.i32 0) = .i32 (ppmBoolToI32 m.enableClipboardWatching))
    (hs16 : ppmSelectVal mask 32768 v16 (.i32 0) = .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork))
    (hs17 : ppmSelectVal mask 65536 v17 .null = ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod)
    (hs18 : ppmSelectVal mask 131072 v18 .null = ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId)
    (hs19 : ppmSelectVal mask 262144 v19 .null = ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId)
    (hs20 : ppmSelectVal mask 524288 v20 (.i32 0) = .i32 (ppmBoolToI32 m.enableWindowShapeClipping))
    (hs21 : ppmSelectVal mask 1048576 v21 .null = ppmOptPeriodVal m.cellStatePruningPeriod)
    (hs22 : ppmSelectVal mask 2097152 v22 .null = ppmOptUuidVal m.cellStatePruningPeriodSessionId)
    (hs23 : ppmSelectVal mask 4194304 v23 .null = ppmOptUuidVal m.cellStatePruningPeriodValueId)
    (hs24 : ppmSelectVal mask 8388608 v24 (.ext (.byteString 0)) = .ext (.byteString m.unknownFields)) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsProto [])).2
    ∃ endSt,
      Jvm.runJvmRes (ppmL1Hooks oracle) 180 PreferencesProto_init_1_prog
        (ppmInitState
          [(0, .heapRef selfAddr), (1, v1), (2, v2), (3, v3), (4, v4), (5, v5), (6, v6), (7, v7),
           (8, v8), (9, v9), (10, v10), (11, v11), (12, v12), (13, v13), (14, v14), (15, v15),
           (16, v16), (17, v17), (18, v18), (19, v19), (20, v20), (21, v21), (22, v22),
           (23, v23), (24, v24), (25, .i32 mask), (26, marker)]
          jh0 hp) = some (.unit, endSt) ∧
      endSt.jvmHeap = (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2 ∧
      endSt.heap = hp := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance ppmClsProto [])).2
  let a0 : PpmArgs := ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16,
    v17, v18, v19, v20, v21, v22, v23, v24⟩
  have hstat0 : ∀ c f, jh0.getStatic? c f = none := hstat
  have hinitLocs : ppmInitState
      [(0, .heapRef selfAddr), (1, v1), (2, v2), (3, v3), (4, v4), (5, v5), (6, v6), (7, v7),
       (8, v8), (9, v9), (10, v10), (11, v11), (12, v12), (13, v13), (14, v14), (15, v15),
       (16, v16), (17, v17), (18, v18), (19, v19), (20, v20), (21, v21), (22, v22),
       (23, v23), (24, v24), (25, .i32 mask), (26, marker)] jh0 hp =
      ⟨0, [], ppmArgsLocs (.heapRef selfAddr) a0 mask marker, jh0, hp⟩ := by
    show (⟨0, [], _, jh0, hp⟩ : PpmState) = _
    congr 1
    exact ppmInitState_eq_argsLocs (.heapRef selfAddr) a0 mask marker jh0 hp
  rw [hinitLocs]
  suffices hgoal : ∃ res,
      Jvm.runJvmRes (ppmL1Hooks oracle) 180 PreferencesProto_init_1_prog
        ⟨0, [], ppmArgsLocs (.heapRef selfAddr) a0 mask marker, jh0, hp⟩ = some res ∧
      (res.1 = .unit ∧ res.2.jvmHeap = (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2 ∧ res.2.heap = hp) by
    obtain ⟨⟨rv, endSt⟩, hrun, hrv, hjh, hhp⟩ := hgoal
    subst hrv; exact ⟨endSt, hrun, hjh, hhp⟩
  have hcall : ∀ (locs : Nat → PpmVal),
      Jvm.stepInstr (ppmL1Hooks oracle) (.invokespecial ppmClsProto "<init>" ppmInitDesc)
        ⟨169,
          [.ext (.byteString m.unknownFields), ppmOptUuidVal m.cellStatePruningPeriodValueId,
           ppmOptUuidVal m.cellStatePruningPeriodSessionId, ppmOptPeriodVal m.cellStatePruningPeriod,
           .i32 (ppmBoolToI32 m.enableWindowShapeClipping),
           ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId,
           ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId,
           ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod,
           .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork),
           .i32 (ppmBoolToI32 m.enableClipboardWatching),
           .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding),
           .ext (.toolConfig m.mouseToolConfig), .ext (.toolConfig m.stylusToolConfig),
           .ext (.toolConfig m.touchToolConfig), .i32 (ppmBoolToI32 m.doNotKeepProcess),
           .i32 (ppmBoolToI32 m.disableOpengl), .i32 (ppmBoolToI32 m.disableAgsl),
           .ext (.qaList m.quickAccessSettings), .ext (.darkTheme m.darkThemeConfig),
           ppmOptUuidVal m.roundRectangleValueId, ppmOptUuidVal m.roundRectangleSessionId,
           ppmOptRoundRectVal m.roundRectangle, .ext (.shapeType m.currentShapeType),
           .ext (.alg m.algorithm), .heapRef selfAddr],
          locs, jh0, hp⟩ =
        .inl (some ⟨170, [], locs, (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2, hp⟩) := by
    intro locs
    have hinit := ppmInit_run oracle m jh hp (hstat ppmClsProto "ADAPTER")
    dsimp only [ppmModelSlots] at hinit
    rw [ppmStep_L1_protoInit]
    apply ppmDispatchVoid_eq
    · rfl
    · exact hinit
  have hd0 : PreferencesProto_init_1_prog.drop 0 = PreferencesProto_init_1_prog := rfl
  conv at hd0 => rhs; unfold PreferencesProto_init_1_prog
  refine ppmStep_init1_bit (fuel := 180) (minFuel := 174) (pc := 0) (pc' := 6) (slot := 1) (mask := mask) (bit := 1)
    (vNew := .ext (.alg m.algorithm)) (Nat.le_refl _) (by decide) hd0 (ppmStep_getstatic_none (hstat0 _ _) rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs1
  intro f1 hf1 hd1
  refine ppmStep_init1_bit (minFuel := 168) (pc := 6) (pc' := 12) (slot := 2) (mask := mask) (bit := 2)
    (vNew := .ext (.shapeType m.currentShapeType)) hf1 (by decide) hd1 (ppmStep_getstatic_none (hstat0 _ _) rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs2
  intro f2 hf2 hd2
  refine ppmStep_init1_bit (minFuel := 162) (pc := 12) (pc' := 18) (slot := 3) (mask := mask) (bit := 4)
    (vNew := ppmOptRoundRectVal m.roundRectangle) hf2 (by decide) hd2 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs3
  intro f3 hf3 hd3
  refine ppmStep_init1_bit (minFuel := 156) (pc := 18) (pc' := 24) (slot := 4) (mask := mask) (bit := 8)
    (vNew := ppmOptUuidVal m.roundRectangleSessionId) hf3 (by decide) hd3 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs4
  intro f4 hf4 hd4
  refine ppmStep_init1_bit (minFuel := 150) (pc := 24) (pc' := 30) (slot := 5) (mask := mask) (bit := 16)
    (vNew := ppmOptUuidVal m.roundRectangleValueId) hf4 (by decide) hd4 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs5
  intro f5 hf5 hd5
  refine ppmStep_init1_bit (minFuel := 144) (pc := 30) (pc' := 36) (slot := 6) (mask := mask) (bit := 32)
    (vNew := .ext (.darkTheme m.darkThemeConfig)) hf5 (by decide) hd5 (ppmStep_getstatic_none (hstat0 _ _) rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs6
  intro f6 hf6 hd6
  refine ppmStep_init1_bit (minFuel := 138) (pc := 36) (pc' := 42) (slot := 7) (mask := mask) (bit := 64)
    (vNew := .ext (.qaList m.quickAccessSettings)) hf6 (by decide) hd6 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs7
  intro f7 hf7 hd7
  refine ppmStep_init1_bit (minFuel := 132) (pc := 42) (pc' := 48) (slot := 8) (mask := mask) (bit := 128)
    (vNew := .i32 (ppmBoolToI32 m.disableAgsl)) hf7 (by decide) hd7 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs8
  intro f8 hf8 hd8
  refine ppmStep_init1_bit (minFuel := 126) (pc := 48) (pc' := 54) (slot := 9) (mask := mask) (bit := 256)
    (vNew := .i32 (ppmBoolToI32 m.disableOpengl)) hf8 (by decide) hd8 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs9
  intro f9 hf9 hd9
  refine ppmStep_init1_bit (minFuel := 120) (pc := 54) (pc' := 60) (slot := 10) (mask := mask) (bit := 512)
    (vNew := .i32 (ppmBoolToI32 m.doNotKeepProcess)) hf9 (by decide) hd9 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs10
  intro f10 hf10 hd10
  refine ppmStep_init1_bit (minFuel := 114) (pc := 60) (pc' := 66) (slot := 11) (mask := mask) (bit := 1024)
    (vNew := .ext (.toolConfig m.touchToolConfig)) hf10 (by decide) hd10 (ppmStep_getstatic_none (hstat0 _ _) rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs11
  intro f11 hf11 hd11
  refine ppmStep_init1_bit (minFuel := 108) (pc := 66) (pc' := 72) (slot := 12) (mask := mask) (bit := 2048)
    (vNew := .ext (.toolConfig m.stylusToolConfig)) hf11 (by decide) hd11 (ppmStep_getstatic_none (hstat0 _ _) rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs12
  intro f12 hf12 hd12
  refine ppmStep_init1_bit (minFuel := 102) (pc := 72) (pc' := 78) (slot := 13) (mask := mask) (bit := 4096)
    (vNew := .ext (.toolConfig m.mouseToolConfig)) hf12 (by decide) hd12 (ppmStep_getstatic_none (hstat0 _ _) rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs13
  intro f13 hf13 hd13
  refine ppmStep_init1_bit (minFuel := 96) (pc := 78) (pc' := 84) (slot := 14) (mask := mask) (bit := 8192)
    (vNew := .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding)) hf13 (by decide) hd13 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs14
  intro f14 hf14 hd14
  refine ppmStep_init1_bit (minFuel := 90) (pc := 84) (pc' := 90) (slot := 15) (mask := mask) (bit := 16384)
    (vNew := .i32 (ppmBoolToI32 m.enableClipboardWatching)) hf14 (by decide) hd14 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs15
  intro f15 hf15 hd15
  refine ppmStep_init1_bit (minFuel := 84) (pc := 90) (pc' := 96) (slot := 16) (mask := mask) (bit := 32768)
    (vNew := .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork)) hf15 (by decide) hd15 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs16
  intro f16 hf16 hd16
  refine ppmStep_init1_bit (minFuel := 78) (pc := 96) (pc' := 102) (slot := 17) (mask := mask) (bit := 65536)
    (vNew := ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod) hf16 (by decide) hd16 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs17
  intro f17 hf17 hd17
  refine ppmStep_init1_bit (minFuel := 72) (pc := 102) (pc' := 108) (slot := 18) (mask := mask) (bit := 131072)
    (vNew := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId) hf17 (by decide) hd17 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs18
  intro f18 hf18 hd18
  refine ppmStep_init1_bit (minFuel := 66) (pc := 108) (pc' := 114) (slot := 19) (mask := mask) (bit := 262144)
    (vNew := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId) hf18 (by decide) hd18 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs19
  intro f19 hf19 hd19
  refine ppmStep_init1_bit (minFuel := 60) (pc := 114) (pc' := 120) (slot := 20) (mask := mask) (bit := 524288)
    (vNew := .i32 (ppmBoolToI32 m.enableWindowShapeClipping)) hf19 (by decide) hd19 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs20
  intro f20 hf20 hd20
  refine ppmStep_init1_bit (minFuel := 54) (pc := 120) (pc' := 126) (slot := 21) (mask := mask) (bit := 1048576)
    (vNew := ppmOptPeriodVal m.cellStatePruningPeriod) hf20 (by decide) hd20 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs21
  intro f21 hf21 hd21
  refine ppmStep_init1_bit (minFuel := 48) (pc := 126) (pc' := 132) (slot := 22) (mask := mask) (bit := 2097152)
    (vNew := ppmOptUuidVal m.cellStatePruningPeriodSessionId) hf21 (by decide) hd21 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs22
  intro f22 hf22 hd22
  refine ppmStep_init1_bit (minFuel := 42) (pc := 132) (pc' := 138) (slot := 23) (mask := mask) (bit := 4194304)
    (vNew := ppmOptUuidVal m.cellStatePruningPeriodValueId) hf22 (by decide) hd22 rfl rfl ?_ rfl rfl rfl rfl ?_; · exact hs23
  intro f23 hf23 hd23
  refine ppmStep_init1_bit (minFuel := 36) (pc := 138) (pc' := 144) (slot := 24) (mask := mask) (bit := 8388608)
    (vNew := .ext (.byteString m.unknownFields)) hf23 (by decide) hd23 (ppmStep_getstatic_none (hstat0 _ _) rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs24
  intro f24 hf24 hd24
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf24
  rw [ppmArgs_setAt_all]
  refine ⟨(.unit, ⟨170, [], ppmArgsLocs (.heapRef selfAddr)
    ⟨.ext (.alg m.algorithm), .ext (.shapeType m.currentShapeType),
     ppmOptRoundRectVal m.roundRectangle, ppmOptUuidVal m.roundRectangleSessionId,
     ppmOptUuidVal m.roundRectangleValueId, .ext (.darkTheme m.darkThemeConfig),
     .ext (.qaList m.quickAccessSettings), .i32 (ppmBoolToI32 m.disableAgsl),
     .i32 (ppmBoolToI32 m.disableOpengl), .i32 (ppmBoolToI32 m.doNotKeepProcess),
     .ext (.toolConfig m.touchToolConfig), .ext (.toolConfig m.stylusToolConfig),
     .ext (.toolConfig m.mouseToolConfig),
     .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding),
     .i32 (ppmBoolToI32 m.enableClipboardWatching),
     .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork),
     ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod,
     ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId,
     ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId,
     .i32 (ppmBoolToI32 m.enableWindowShapeClipping),
     ppmOptPeriodVal m.cellStatePruningPeriod,
     ppmOptUuidVal m.cellStatePruningPeriodSessionId,
     ppmOptUuidVal m.cellStatePruningPeriodValueId,
     .ext (.byteString m.unknownFields)⟩ mask marker,
    (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2, hp⟩), ?_, rfl, rfl, rfl⟩
  rw [ppmStep_aload (fuel := rem + 35) (v := .heapRef selfAddr) (ppmDrop_get_k hd24 (k := 0) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 34) (v := .ext (.alg m.algorithm)) (ppmDrop_get_k hd24 (k := 1) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 33) (v := .ext (.shapeType m.currentShapeType)) (ppmDrop_get_k hd24 (k := 2) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 32) (v := ppmOptRoundRectVal m.roundRectangle) (ppmDrop_get_k hd24 (k := 3) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 31) (v := ppmOptUuidVal m.roundRectangleSessionId) (ppmDrop_get_k hd24 (k := 4) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 30) (v := ppmOptUuidVal m.roundRectangleValueId) (ppmDrop_get_k hd24 (k := 5) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 29) (v := .ext (.darkTheme m.darkThemeConfig)) (ppmDrop_get_k hd24 (k := 6) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 28) (v := .ext (.qaList m.quickAccessSettings)) (ppmDrop_get_k hd24 (k := 7) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 27) (v := .i32 (ppmBoolToI32 m.disableAgsl)) (ppmDrop_get_k hd24 (k := 8) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 26) (v := .i32 (ppmBoolToI32 m.disableOpengl)) (ppmDrop_get_k hd24 (k := 9) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 25) (v := .i32 (ppmBoolToI32 m.doNotKeepProcess)) (ppmDrop_get_k hd24 (k := 10) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 24) (v := .ext (.toolConfig m.touchToolConfig)) (ppmDrop_get_k hd24 (k := 11) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 23) (v := .ext (.toolConfig m.stylusToolConfig)) (ppmDrop_get_k hd24 (k := 12) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 22) (v := .ext (.toolConfig m.mouseToolConfig)) (ppmDrop_get_k hd24 (k := 13) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 21) (v := .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding)) (ppmDrop_get_k hd24 (k := 14) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 20) (v := .i32 (ppmBoolToI32 m.enableClipboardWatching)) (ppmDrop_get_k hd24 (k := 15) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 19) (v := .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork)) (ppmDrop_get_k hd24 (k := 16) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 18) (v := ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod) (ppmDrop_get_k hd24 (k := 17) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 17) (v := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId) (ppmDrop_get_k hd24 (k := 18) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 16) (v := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId) (ppmDrop_get_k hd24 (k := 19) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 15) (v := .i32 (ppmBoolToI32 m.enableWindowShapeClipping)) (ppmDrop_get_k hd24 (k := 20) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 14) (v := ppmOptPeriodVal m.cellStatePruningPeriod) (ppmDrop_get_k hd24 (k := 21) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 13) (v := ppmOptUuidVal m.cellStatePruningPeriodSessionId) (ppmDrop_get_k hd24 (k := 22) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 12) (v := ppmOptUuidVal m.cellStatePruningPeriodValueId) (ppmDrop_get_k hd24 (k := 23) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 11) (v := .ext (.byteString m.unknownFields)) (ppmDrop_get_k hd24 (k := 24) rfl) rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 10) (instr := .invokespecial ppmClsProto "<init>" ppmInitDesc) (ppmDrop_get_k hd24 (k := 25) rfl) rfl (hcall _)]
  exact ppmRunRes_step_inr (fuel := rem + 9) (instr := .vreturn) (ppmDrop_get_k hd24 (k := 26) rfl) rfl rfl

theorem preferencesProto_init_1_equiv (oracle : PpmOracle) (ovr : PpmModel) (mask : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsProto [])).2
    let m := ppmApplyInitDefault ovr mask
    ∃ endSt,
      Jvm.runJvmRes (ppmL1Hooks oracle) 180 PreferencesProto_init_1_prog
        (ppmInitState
          (ppmModelSlots (.heapRef selfAddr) ovr ++ [(25, .i32 mask), (26, .null)])
          jh0 hp) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance ppmClsProto (ppmFields m 0)) := by
  dsimp only
  have hrun := ppmInit1_run oracle (ppmApplyInitDefault ovr mask)
    (.ext (.alg ovr.algorithm)) (.ext (.shapeType ovr.currentShapeType))
    (ppmOptRoundRectVal ovr.roundRectangle) (ppmOptUuidVal ovr.roundRectangleSessionId)
    (ppmOptUuidVal ovr.roundRectangleValueId) (.ext (.darkTheme ovr.darkThemeConfig))
    (.ext (.qaList ovr.quickAccessSettings)) (.i32 (ppmBoolToI32 ovr.disableAgsl))
    (.i32 (ppmBoolToI32 ovr.disableOpengl)) (.i32 (ppmBoolToI32 ovr.doNotKeepProcess))
    (.ext (.toolConfig ovr.touchToolConfig)) (.ext (.toolConfig ovr.stylusToolConfig))
    (.ext (.toolConfig ovr.mouseToolConfig))
    (.i32 (ppmBoolToI32 ovr.completedClipboardWatchingOnboarding))
    (.i32 (ppmBoolToI32 ovr.enableClipboardWatching))
    (.i32 (ppmBoolToI32 ovr.synchronizePatternCollectionsOnMeteredNetwork))
    (ppmOptPeriodVal ovr.patternCollectionsSynchronizationPeriod)
    (ppmOptUuidVal ovr.patternCollectionsSynchronizationPeriodSessionId)
    (ppmOptUuidVal ovr.patternCollectionsSynchronizationPeriodValueId)
    (.i32 (ppmBoolToI32 ovr.enableWindowShapeClipping))
    (ppmOptPeriodVal ovr.cellStatePruningPeriod)
    (ppmOptUuidVal ovr.cellStatePruningPeriodSessionId)
    (ppmOptUuidVal ovr.cellStatePruningPeriodValueId)
    (.ext (.byteString ovr.unknownFields))
    mask .null jh hp hstat
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.alg x)) mask 1 ovr.algorithm 0)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.shapeType x)) mask 2 ovr.currentShapeType 0)
    (ppmSelectVal_ite ppmOptRoundRectVal mask 4 ovr.roundRectangle none)
    (ppmSelectVal_ite ppmOptUuidVal mask 8 ovr.roundRectangleSessionId none)
    (ppmSelectVal_ite ppmOptUuidVal mask 16 ovr.roundRectangleValueId none)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.darkTheme x)) mask 32 ovr.darkThemeConfig 0)
    (ppmSelectVal_ite (fun x : List Nat => Jvm.JvmVal.ext (PpmExt.qaList x)) mask 64 ovr.quickAccessSettings [])
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 128 ovr.disableAgsl false)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 256 ovr.disableOpengl false)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 512 ovr.doNotKeepProcess false)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.toolConfig x)) mask 1024 ovr.touchToolConfig 0)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.toolConfig x)) mask 2048 ovr.stylusToolConfig 0)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.toolConfig x)) mask 4096 ovr.mouseToolConfig 0)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 8192 ovr.completedClipboardWatchingOnboarding false)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 16384 ovr.enableClipboardWatching false)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 32768 ovr.synchronizePatternCollectionsOnMeteredNetwork false)
    (ppmSelectVal_ite ppmOptPeriodVal mask 65536 ovr.patternCollectionsSynchronizationPeriod none)
    (ppmSelectVal_ite ppmOptUuidVal mask 131072 ovr.patternCollectionsSynchronizationPeriodSessionId none)
    (ppmSelectVal_ite ppmOptUuidVal mask 262144 ovr.patternCollectionsSynchronizationPeriodValueId none)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 524288 ovr.enableWindowShapeClipping false)
    (ppmSelectVal_ite ppmOptPeriodVal mask 1048576 ovr.cellStatePruningPeriod none)
    (ppmSelectVal_ite ppmOptUuidVal mask 2097152 ovr.cellStatePruningPeriodSessionId none)
    (ppmSelectVal_ite ppmOptUuidVal mask 4194304 ovr.cellStatePruningPeriodValueId none)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.byteString x)) mask 8388608 ovr.unknownFields 0)
  dsimp only at hrun
  obtain ⟨endSt, hEnd, hJh, _⟩ := hrun
  refine ⟨endSt, hEnd, ?_⟩
  rw [hJh]
  exact Jvm.jvmHeap_get?_alloc_self jh _

/-! ### `PreferencesProto.copy` (#33) -/

private theorem ppmCopy_run (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : jh.getStatic? ppmClsProto "ADAPTER" = none) :
    let newAddr := jh.objects.size
    Jvm.runJvmRes (ppmL1Hooks oracle) 60 PreferencesProto_copy_prog
      (ppmInitState (ppmModelSlots (.heapRef selfAddr) m) jh hp) =
    some (.heapRef newAddr, ⟨51, [.heapRef newAddr],
      (ppmInitState (ppmModelSlots (.heapRef selfAddr) m) jh hp).locals,
      (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2, hp⟩) := by
  dsimp only
  let newAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance ppmClsProto [])).2
  let locs := (ppmInitState (ppmModelSlots (.heapRef selfAddr) m) jh hp).locals
  have hcall : Jvm.stepInstr (ppmL1Hooks oracle) (.invokespecial ppmClsProto "<init>" ppmInitDesc)
      ⟨50,
        [.ext (.byteString m.unknownFields), ppmOptUuidVal m.cellStatePruningPeriodValueId,
         ppmOptUuidVal m.cellStatePruningPeriodSessionId, ppmOptPeriodVal m.cellStatePruningPeriod,
         .i32 (ppmBoolToI32 m.enableWindowShapeClipping),
         ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId,
         ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId,
         ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod,
         .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork),
         .i32 (ppmBoolToI32 m.enableClipboardWatching),
         .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding),
         .ext (.toolConfig m.mouseToolConfig), .ext (.toolConfig m.stylusToolConfig),
         .ext (.toolConfig m.touchToolConfig), .i32 (ppmBoolToI32 m.doNotKeepProcess),
         .i32 (ppmBoolToI32 m.disableOpengl), .i32 (ppmBoolToI32 m.disableAgsl),
         .ext (.qaList m.quickAccessSettings), .ext (.darkTheme m.darkThemeConfig),
         ppmOptUuidVal m.roundRectangleValueId, ppmOptUuidVal m.roundRectangleSessionId,
         ppmOptRoundRectVal m.roundRectangle, .ext (.shapeType m.currentShapeType),
         .ext (.alg m.algorithm), .heapRef newAddr, .heapRef newAddr],
        locs, jh0, hp⟩ =
      .inl (some ⟨51, [.heapRef newAddr], locs, (jh.alloc (.instance ppmClsProto (ppmFields m 0))).2, hp⟩) := by
    have hinit := ppmInit_run oracle m jh hp hstat
    dsimp only [ppmModelSlots] at hinit
    rw [ppmStep_L1_protoInit]
    apply ppmDispatchVoid_eq
    · rfl
    · exact hinit
  change Jvm.runJvmRes (ppmL1Hooks oracle) 60 PreferencesProto_copy_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_checkNotNull (fuel := 57) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 54) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 51) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 48) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 45) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 42) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 39) rfl rfl rfl rfl rfl]
  rw [ppmStep_checkNotNull (fuel := 36) rfl rfl rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 35) (instr := .newClass ppmClsProto)
    (st' := ⟨25, [.heapRef newAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 34) (instr := .dup)
    (st' := ⟨26, [.heapRef newAddr, .heapRef newAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmStep_aload (fuel := 33) (v := .ext (.alg m.algorithm)) rfl rfl]
  rw [ppmStep_aload (fuel := 32) (v := .ext (.shapeType m.currentShapeType)) rfl rfl]
  rw [ppmStep_aload (fuel := 31) (v := ppmOptRoundRectVal m.roundRectangle) rfl rfl]
  rw [ppmStep_aload (fuel := 30) (v := ppmOptUuidVal m.roundRectangleSessionId) rfl rfl]
  rw [ppmStep_aload (fuel := 29) (v := ppmOptUuidVal m.roundRectangleValueId) rfl rfl]
  rw [ppmStep_aload (fuel := 28) (v := .ext (.darkTheme m.darkThemeConfig)) rfl rfl]
  rw [ppmStep_aload (fuel := 27) (v := .ext (.qaList m.quickAccessSettings)) rfl rfl]
  rw [ppmStep_iload (fuel := 26) (v := .i32 (ppmBoolToI32 m.disableAgsl)) rfl rfl]
  rw [ppmStep_iload (fuel := 25) (v := .i32 (ppmBoolToI32 m.disableOpengl)) rfl rfl]
  rw [ppmStep_iload (fuel := 24) (v := .i32 (ppmBoolToI32 m.doNotKeepProcess)) rfl rfl]
  rw [ppmStep_aload (fuel := 23) (v := .ext (.toolConfig m.touchToolConfig)) rfl rfl]
  rw [ppmStep_aload (fuel := 22) (v := .ext (.toolConfig m.stylusToolConfig)) rfl rfl]
  rw [ppmStep_aload (fuel := 21) (v := .ext (.toolConfig m.mouseToolConfig)) rfl rfl]
  rw [ppmStep_iload (fuel := 20) (v := .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding)) rfl rfl]
  rw [ppmStep_iload (fuel := 19) (v := .i32 (ppmBoolToI32 m.enableClipboardWatching)) rfl rfl]
  rw [ppmStep_iload (fuel := 18) (v := .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork)) rfl rfl]
  rw [ppmStep_aload (fuel := 17) (v := ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod) rfl rfl]
  rw [ppmStep_aload (fuel := 16) (v := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId) rfl rfl]
  rw [ppmStep_aload (fuel := 15) (v := ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId) rfl rfl]
  rw [ppmStep_iload (fuel := 14) (v := .i32 (ppmBoolToI32 m.enableWindowShapeClipping)) rfl rfl]
  rw [ppmStep_aload (fuel := 13) (v := ppmOptPeriodVal m.cellStatePruningPeriod) rfl rfl]
  rw [ppmStep_aload (fuel := 12) (v := ppmOptUuidVal m.cellStatePruningPeriodSessionId) rfl rfl]
  rw [ppmStep_aload (fuel := 11) (v := ppmOptUuidVal m.cellStatePruningPeriodValueId) rfl rfl]
  rw [ppmStep_aload (fuel := 10) (v := .ext (.byteString m.unknownFields)) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 9) (instr := .invokespecial ppmClsProto "<init>" ppmInitDesc) rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 8) (instr := .areturn) rfl rfl rfl

theorem preferencesProto_copy_equiv (oracle : PpmOracle) (selfAddr : Nat) (m : PpmModel)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : jh.getStatic? ppmClsProto "ADAPTER" = none) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes (ppmL1Hooks oracle) 60 PreferencesProto_copy_prog
        (ppmInitState (ppmModelSlots (.heapRef selfAddr) m) jh hp) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields m 0)) := by
  dsimp only
  refine ⟨_, ppmCopy_run oracle selfAddr m jh hp hstat, Jvm.jvmHeap_get?_alloc_self jh _⟩

/-! ### `PreferencesProto$Companion.<init>(DefaultConstructorMarker)` (#34) -/

private theorem ppmCompanionInit1_run (oracle : PpmOracle) (selfAddr : Nat)
    (fields : List (String × PpmVal)) (marker : PpmVal) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsCompanion fields)) :
    Jvm.runJvmRes (ppmL1Hooks oracle) 10 PreferencesProto_Companion_init_1_prog
      (ppmInitState [(0, .heapRef selfAddr), (1, marker)] jh hp) =
    some (.unit, ⟨2, [], (ppmInitState [(0, .heapRef selfAddr), (1, marker)] jh hp).locals, jh, hp⟩) := by
  let locs := (ppmInitState [(0, .heapRef selfAddr), (1, marker)] jh hp).locals
  have hcall : Jvm.stepInstr (ppmL1Hooks oracle) (.invokespecial ppmClsCompanion "<init>" "()V")
      ⟨1, [.heapRef selfAddr], locs, jh, hp⟩ = .inl (some ⟨2, [], locs, jh, hp⟩) := by
    have hc := ppmCompanionInit_run oracle selfAddr fields jh hp hget
    rw [ppmStep_L1_compInit, ppmDispatchVoid_eq (hpop := rfl) (hrun := hc)]
  change Jvm.runJvmRes (ppmL1Hooks oracle) 10 PreferencesProto_Companion_init_1_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 9) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 8) (instr := .invokespecial ppmClsCompanion "<init>" "()V") rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 7) (instr := .vreturn) rfl rfl rfl

theorem preferencesProto_companion_init_1_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (fields : List (String × PpmVal)) (marker : PpmVal) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsCompanion fields)) :
    ∃ endSt,
      Jvm.runJvmRes (ppmL1Hooks oracle) 10 PreferencesProto_Companion_init_1_prog
        (ppmInitState [(0, .heapRef selfAddr), (1, marker)] jh hp) = some (.unit, endSt) ∧
      endSt.jvmHeap = jh :=
  ⟨_, ppmCompanionInit1_run oracle selfAddr fields marker jh hp hget, rfl⟩

/-! ### Level-2 Hooks (Delegating to Level-1 Lifted Bytecode) -/

def ppmL2StepInvokeSpecial (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  if cls == ppmClsProto && method == "<init>" && desc == ppmInitDefaultDesc then
    ppmDispatchVoid 27 180 (ppmL1Hooks oracle) PreferencesProto_init_1_prog st
  else if cls == ppmClsCompanion && method == "<init>" &&
      desc == "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V" then
    ppmDispatchVoid 2 10 (ppmL1Hooks oracle) PreferencesProto_Companion_init_1_prog st
  else ppmL1StepInvokeSpecial oracle st cls method desc

def ppmL2StepInvokeVirtual (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  if cls == ppmClsProto && method == "copy" && desc == ppmCopyDesc then
    ppmDispatchRet 25 60 (ppmL1Hooks oracle) PreferencesProto_copy_prog st
  else ppmBaseStepInvokeVirtual oracle st cls method desc

def ppmL2Hooks (oracle : PpmOracle) : Jvm.JvmHooks PpmExt PpmHeap :=
  { ppmL1Hooks oracle with
    stepInvokeSpecial := ppmL2StepInvokeSpecial oracle
    stepInvokeVirtual := ppmL2StepInvokeVirtual oracle }

private theorem ppmStep_L2_protoInit1 (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL2Hooks oracle) (.invokespecial ppmClsProto "<init>" ppmInitDefaultDesc) st =
    ppmDispatchVoid 27 180 (ppmL1Hooks oracle) PreferencesProto_init_1_prog st := by
  rw [ppmStep_invokespecial_proto]; dsimp only [ppmL2Hooks]; unfold ppmL2StepInvokeSpecial
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem ppmStep_L2_compInit1 (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL2Hooks oracle)
      (.invokespecial ppmClsCompanion "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V") st =
    ppmDispatchVoid 2 10 (ppmL1Hooks oracle) PreferencesProto_Companion_init_1_prog st := by
  rw [ppmStep_invokespecial_comp]; dsimp only [ppmL2Hooks]; unfold ppmL2StepInvokeSpecial
  simp only [ppmCls_comp_ne_proto, beq_self_eq_true, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem ppmStep_L2_adapterInit (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL2Hooks oracle)
      (.invokespecial ppmClsAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V") st =
    ppmDispatchVoid 4 20 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_init_prog st := by
  rw [ppmStep_invokespecial_adapter]; dsimp only [ppmL2Hooks]; unfold ppmL2StepInvokeSpecial ppmL1StepInvokeSpecial
  simp only [ppmCls_ad_ne_proto, ppmCls_ad_ne_comp, beq_self_eq_true, Bool.false_and, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte]

private theorem ppmStep_L2_protoCopy (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL2Hooks oracle) (.invokevirtual ppmClsProto "copy" ppmCopyDesc) st =
    ppmDispatchRet 25 60 (ppmL1Hooks oracle) PreferencesProto_copy_prog st := by
  rw [ppmStep_invokevirtual_proto]; dsimp only [ppmL2Hooks]; unfold ppmL2StepInvokeVirtual
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

/-! ### `PreferencesProto.<init>()` 0-Arg Default Constructor (#35) -/

theorem preferencesProto_init_2_equiv (oracle : PpmOracle)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance ppmClsProto [])).2
    ∃ endSt,
      Jvm.runJvmRes (ppmL2Hooks oracle) 40 PreferencesProto_init_2_prog
        (ppmInitState [(0, .heapRef selfAddr)] jh0 hp) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance ppmClsProto (ppmFields ppmDefaultModel 0)) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance ppmClsProto [])).2
  let locs := (ppmInitState [(0, .heapRef selfAddr)] jh0 hp).locals
  have hinit1 := ppmInit1_run oracle ppmDefaultModel
    .null .null .null .null .null .null .null (.i32 0) (.i32 0) (.i32 0)
    .null .null .null (.i32 0) (.i32 0) (.i32 0) .null .null .null (.i32 0)
    .null .null .null .null (16777215 : UInt32) .null jh hp hstat
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  dsimp only at hinit1
  obtain ⟨endSt1, hRun1, hJh1, hHp1⟩ := hinit1
  have hcall : Jvm.stepInstr (ppmL2Hooks oracle) (.invokespecial ppmClsProto "<init>" ppmInitDefaultDesc)
      ⟨27,
        [.null, .i32 16777215, .null, .null, .null, .null, .i32 0, .null, .null, .null,
         .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0,
         .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr],
        locs, jh0, hp⟩ =
      .inl (some ⟨28, [], locs, (jh.alloc (.instance ppmClsProto (ppmFields ppmDefaultModel 0))).2, hp⟩) := by
    rw [ppmStep_L2_protoInit1, ppmDispatchVoid_eq rfl hRun1, hJh1, hHp1]
  refine ⟨⟨28, [], locs, (jh.alloc (.instance ppmClsProto (ppmFields ppmDefaultModel 0))).2, hp⟩, ?_,
    Jvm.jvmHeap_get?_alloc_self jh _⟩
  change Jvm.runJvmRes (ppmL2Hooks oracle) 40 PreferencesProto_init_2_prog ⟨0, [], locs, jh0, hp⟩ = _
  rw [ppmStep_aload (fuel := 39) (locs := locs) (v := .heapRef selfAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 38) (instr := .aconstNull) (st' := ⟨2, [.null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 37) (instr := .aconstNull) (st' := ⟨3, [.null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 36) (instr := .aconstNull) (st' := ⟨4, [.null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 35) (instr := .aconstNull) (st' := ⟨5, [.null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 34) (instr := .aconstNull) (st' := ⟨6, [.null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 33) (instr := .aconstNull) (st' := ⟨7, [.null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 32) (instr := .aconstNull) (st' := ⟨8, [.null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 31) (instr := .iconst 0) (st' := ⟨9, [.i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 30) (instr := .iconst 0) (st' := ⟨10, [.i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 29) (instr := .iconst 0) (st' := ⟨11, [.i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 28) (instr := .aconstNull) (st' := ⟨12, [.null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 27) (instr := .aconstNull) (st' := ⟨13, [.null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 26) (instr := .aconstNull) (st' := ⟨14, [.null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 25) (instr := .iconst 0) (st' := ⟨15, [.i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 24) (instr := .iconst 0) (st' := ⟨16, [.i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 23) (instr := .iconst 0) (st' := ⟨17, [.i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 22) (instr := .aconstNull) (st' := ⟨18, [.null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 21) (instr := .aconstNull) (st' := ⟨19, [.null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 20) (instr := .aconstNull) (st' := ⟨20, [.null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 19) (instr := .iconst 0) (st' := ⟨21, [.i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 18) (instr := .aconstNull) (st' := ⟨22, [.null, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 17) (instr := .aconstNull) (st' := ⟨23, [.null, .null, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 16) (instr := .aconstNull) (st' := ⟨24, [.null, .null, .null, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 15) (instr := .aconstNull) (st' := ⟨25, [.null, .null, .null, .null, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 14) (instr := .iconst 16777215) (st' := ⟨26, [.i32 16777215, .null, .null, .null, .null, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 13) (instr := .aconstNull) (st' := ⟨27, [.null, .i32 16777215, .null, .null, .null, .null, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null, .null, .null, .null, .null, .null, .heapRef selfAddr], locs, jh0, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 12) (instr := .invokespecial ppmClsProto "<init>" ppmInitDefaultDesc) rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 11) (instr := .vreturn) rfl rfl rfl

/-! ### `PreferencesProto.copy$default` (#36) -/

def ppmApplyCopyDefault (m ovr : PpmModel) (mask : UInt32) : PpmModel :=
  { algorithm := if ppmMaskBit mask 1 then m.algorithm else ovr.algorithm
  , currentShapeType := if ppmMaskBit mask 2 then m.currentShapeType else ovr.currentShapeType
  , roundRectangle := if ppmMaskBit mask 4 then m.roundRectangle else ovr.roundRectangle
  , roundRectangleSessionId :=
      if ppmMaskBit mask 8 then m.roundRectangleSessionId else ovr.roundRectangleSessionId
  , roundRectangleValueId :=
      if ppmMaskBit mask 16 then m.roundRectangleValueId else ovr.roundRectangleValueId
  , darkThemeConfig := if ppmMaskBit mask 32 then m.darkThemeConfig else ovr.darkThemeConfig
  , quickAccessSettings := if ppmMaskBit mask 64 then m.quickAccessSettings else ovr.quickAccessSettings
  , disableAgsl := if ppmMaskBit mask 128 then m.disableAgsl else ovr.disableAgsl
  , disableOpengl := if ppmMaskBit mask 256 then m.disableOpengl else ovr.disableOpengl
  , doNotKeepProcess := if ppmMaskBit mask 512 then m.doNotKeepProcess else ovr.doNotKeepProcess
  , touchToolConfig := if ppmMaskBit mask 1024 then m.touchToolConfig else ovr.touchToolConfig
  , stylusToolConfig := if ppmMaskBit mask 2048 then m.stylusToolConfig else ovr.stylusToolConfig
  , mouseToolConfig := if ppmMaskBit mask 4096 then m.mouseToolConfig else ovr.mouseToolConfig
  , completedClipboardWatchingOnboarding :=
      if ppmMaskBit mask 8192 then m.completedClipboardWatchingOnboarding
      else ovr.completedClipboardWatchingOnboarding
  , enableClipboardWatching :=
      if ppmMaskBit mask 16384 then m.enableClipboardWatching else ovr.enableClipboardWatching
  , synchronizePatternCollectionsOnMeteredNetwork :=
      if ppmMaskBit mask 32768 then m.synchronizePatternCollectionsOnMeteredNetwork
      else ovr.synchronizePatternCollectionsOnMeteredNetwork
  , patternCollectionsSynchronizationPeriod :=
      if ppmMaskBit mask 65536 then m.patternCollectionsSynchronizationPeriod
      else ovr.patternCollectionsSynchronizationPeriod
  , patternCollectionsSynchronizationPeriodSessionId :=
      if ppmMaskBit mask 131072 then m.patternCollectionsSynchronizationPeriodSessionId
      else ovr.patternCollectionsSynchronizationPeriodSessionId
  , patternCollectionsSynchronizationPeriodValueId :=
      if ppmMaskBit mask 262144 then m.patternCollectionsSynchronizationPeriodValueId
      else ovr.patternCollectionsSynchronizationPeriodValueId
  , enableWindowShapeClipping :=
      if ppmMaskBit mask 524288 then m.enableWindowShapeClipping else ovr.enableWindowShapeClipping
  , cellStatePruningPeriod :=
      if ppmMaskBit mask 1048576 then m.cellStatePruningPeriod else ovr.cellStatePruningPeriod
  , cellStatePruningPeriodSessionId :=
      if ppmMaskBit mask 2097152 then m.cellStatePruningPeriodSessionId
      else ovr.cellStatePruningPeriodSessionId
  , cellStatePruningPeriodValueId :=
      if ppmMaskBit mask 4194304 then m.cellStatePruningPeriodValueId
      else ovr.cellStatePruningPeriodValueId
  , unknownFields := if ppmMaskBit mask 8388608 then m.unknownFields else ovr.unknownFields }

private theorem ppmStep_copyDefault_bit {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' slot selfAddr : Nat} {marker : PpmVal} {a a' : PpmArgs} {mask bit : UInt32}
    {readInstr storeInstr : JvmInstr} {fieldVal vNew : PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {P : PpmVal × PpmState → Prop} {rest : List JvmInstr}
    (hfuel : minFuel + 7 ≤ fuel)
    (hslot : 1 ≤ slot ∧ slot ≤ 24)
    (hdrop : prog.drop pc =
      .iload 25 :: .iconst bit :: .iand :: .ifeq pc' :: .aload 0 :: readInstr :: storeInstr :: rest)
    (hread : Jvm.stepInstr (ppmL2Hooks oracle) readInstr
        ⟨pc + 5, [.heapRef selfAddr], ppmArgsLocs (.heapRef selfAddr) a mask marker, jh, hp⟩ =
      .inl (some ⟨pc + 6, [fieldVal], ppmArgsLocs (.heapRef selfAddr) a mask marker, jh, hp⟩))
    (hstore : Jvm.stepInstr (ppmL2Hooks oracle) storeInstr
        ⟨pc + 6, [fieldVal], ppmArgsLocs (.heapRef selfAddr) a mask marker, jh, hp⟩ =
      .inl (some ⟨pc', [], setLocal (ppmArgsLocs (.heapRef selfAddr) a mask marker) slot fieldVal, jh, hp⟩))
    (hsel : ppmSelectVal mask bit (ppmArgsLocs (.heapRef selfAddr) a mask marker slot) fieldVal = vNew)
    (ha' : a.setAt slot vNew = a')
    (hpc : pc + 7 = pc')
    (hno5 : Jvm.isBranchInstr readInstr = false)
    (hno6 : Jvm.isBranchInstr storeInstr = false)
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      ∃ res, Jvm.runJvmRes (ppmL2Hooks oracle) f prog
        ⟨pc', [], ppmArgsLocs (.heapRef selfAddr) a' mask marker, jh, hp⟩ = some res ∧ P res) :
    ∃ res, Jvm.runJvmRes (ppmL2Hooks oracle) fuel prog
        ⟨pc, [], ppmArgsLocs (.heapRef selfAddr) a mask marker, jh, hp⟩ = some res ∧ P res := by
  subst hpc; subst ha'
  have h0 : prog[pc]? = some (.iload 25) := ppmDrop_get_k hdrop (k := 0) rfl
  have h1 : prog[pc + 1]? = some (.iconst bit) := ppmDrop_get_k hdrop (k := 1) rfl
  have h2 : prog[pc + 2]? = some .iand := ppmDrop_get_k hdrop (k := 2) rfl
  have h3 : prog[pc + 3]? = some (.ifeq (pc + 7)) := ppmDrop_get_k hdrop (k := 3) rfl
  have h4 : prog[pc + 4]? = some (.aload 0) := ppmDrop_get_k hdrop (k := 4) rfl
  have h5 : prog[pc + 5]? = some readInstr := ppmDrop_get_k hdrop (k := 5) rfl
  have h6 : prog[pc + 6]? = some storeInstr := ppmDrop_get_k hdrop (k := 6) rfl
  have hd' : prog.drop (pc + 7) = rest := ppmDrop_advance hdrop (k := 7) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let locs := ppmArgsLocs (.heapRef selfAddr) a mask marker
  have hpre : Jvm.runJvmRes (ppmL2Hooks oracle) (k + (minFuel + 7)) prog
        ⟨pc, [], locs, jh, hp⟩ =
      Jvm.runJvmRes (ppmL2Hooks oracle) (k + minFuel + 4) prog
        ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩ := by
    rw [show k + (minFuel + 7) = (k + minFuel + 6) + 1 by omega, ppmStep_iload h0 (v := .i32 mask) rfl]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega,
      ppmRunRes_step_inl h1 (st' := ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, hp⟩) rfl rfl]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega,
      ppmRunRes_step_inl h2 (st' := ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩) rfl rfl]
  rw [hpre]
  by_cases hbit : ppmMaskBit mask bit = true
  · have hnz : (ppmL2Hooks oracle).isZero? (.i32 (mask &&& bit)) = some false := by
      unfold ppmMaskBit at hbit
      change some ((mask &&& bit) == 0) = some false
      simp_all
    have hvEq : fieldVal = vNew := by simpa [ppmSelectVal, hbit] using hsel
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_ifeq_nonzero h3 hnz]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmStep_aload h4 (v := .heapRef selfAddr) rfl]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl h5 hno5 hread]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl h6 hno6 hstore, hvEq]
    rw [ppmSetLocal_argsLocs (.heapRef selfAddr) a mask marker slot vNew hslot]
    exact hcont (k + minFuel) (by omega) hd'
  · have hbf : ppmMaskBit mask bit = false := Bool.eq_false_iff.mpr hbit
    have hz : (ppmL2Hooks oracle).isZero? (.i32 (mask &&& bit)) = some true := by
      unfold ppmMaskBit at hbf
      change some ((mask &&& bit) == 0) = some true
      simp_all
    have hvEq : locs slot = vNew := by simpa [ppmSelectVal, hbf] using hsel
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_ifeq_zero h3 hz]
    have hlocsEq : locs = ppmArgsLocs (.heapRef selfAddr) (a.setAt slot vNew) mask marker := by
      rw [← ppmSetLocal_argsLocs (.heapRef selfAddr) a mask marker slot vNew hslot, ← hvEq, ppmSetLocal_self_eq]
    rw [hlocsEq]
    exact hcont (k + minFuel + 3) (by omega) hd'

private theorem ppmCopyDefault_run (oracle : PpmOracle) (selfAddr : Nat)
    (m res : PpmModel) (ch : UInt32)
    (v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 : PpmVal)
    (mask : UInt32) (marker : PpmVal) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : jh.getStatic? ppmClsProto "ADAPTER" = none)
    (hs1 : ppmSelectVal mask 1 v1 (.ext (.alg m.algorithm)) = .ext (.alg res.algorithm))
    (hs2 : ppmSelectVal mask 2 v2 (.ext (.shapeType m.currentShapeType)) = .ext (.shapeType res.currentShapeType))
    (hs3 : ppmSelectVal mask 4 v3 (ppmOptRoundRectVal m.roundRectangle) = ppmOptRoundRectVal res.roundRectangle)
    (hs4 : ppmSelectVal mask 8 v4 (ppmOptUuidVal m.roundRectangleSessionId) = ppmOptUuidVal res.roundRectangleSessionId)
    (hs5 : ppmSelectVal mask 16 v5 (ppmOptUuidVal m.roundRectangleValueId) = ppmOptUuidVal res.roundRectangleValueId)
    (hs6 : ppmSelectVal mask 32 v6 (.ext (.darkTheme m.darkThemeConfig)) = .ext (.darkTheme res.darkThemeConfig))
    (hs7 : ppmSelectVal mask 64 v7 (.ext (.qaList m.quickAccessSettings)) = .ext (.qaList res.quickAccessSettings))
    (hs8 : ppmSelectVal mask 128 v8 (.i32 (ppmBoolToI32 m.disableAgsl)) = .i32 (ppmBoolToI32 res.disableAgsl))
    (hs9 : ppmSelectVal mask 256 v9 (.i32 (ppmBoolToI32 m.disableOpengl)) = .i32 (ppmBoolToI32 res.disableOpengl))
    (hs10 : ppmSelectVal mask 512 v10 (.i32 (ppmBoolToI32 m.doNotKeepProcess)) = .i32 (ppmBoolToI32 res.doNotKeepProcess))
    (hs11 : ppmSelectVal mask 1024 v11 (.ext (.toolConfig m.touchToolConfig)) = .ext (.toolConfig res.touchToolConfig))
    (hs12 : ppmSelectVal mask 2048 v12 (.ext (.toolConfig m.stylusToolConfig)) = .ext (.toolConfig res.stylusToolConfig))
    (hs13 : ppmSelectVal mask 4096 v13 (.ext (.toolConfig m.mouseToolConfig)) = .ext (.toolConfig res.mouseToolConfig))
    (hs14 : ppmSelectVal mask 8192 v14 (.i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding)) =
      .i32 (ppmBoolToI32 res.completedClipboardWatchingOnboarding))
    (hs15 : ppmSelectVal mask 16384 v15 (.i32 (ppmBoolToI32 m.enableClipboardWatching)) =
      .i32 (ppmBoolToI32 res.enableClipboardWatching))
    (hs16 : ppmSelectVal mask 32768 v16 (.i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork)) =
      .i32 (ppmBoolToI32 res.synchronizePatternCollectionsOnMeteredNetwork))
    (hs17 : ppmSelectVal mask 65536 v17 (ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod) =
      ppmOptPeriodVal res.patternCollectionsSynchronizationPeriod)
    (hs18 : ppmSelectVal mask 131072 v18 (ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId) =
      ppmOptUuidVal res.patternCollectionsSynchronizationPeriodSessionId)
    (hs19 : ppmSelectVal mask 262144 v19 (ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId) =
      ppmOptUuidVal res.patternCollectionsSynchronizationPeriodValueId)
    (hs20 : ppmSelectVal mask 524288 v20 (.i32 (ppmBoolToI32 m.enableWindowShapeClipping)) =
      .i32 (ppmBoolToI32 res.enableWindowShapeClipping))
    (hs21 : ppmSelectVal mask 1048576 v21 (ppmOptPeriodVal m.cellStatePruningPeriod) =
      ppmOptPeriodVal res.cellStatePruningPeriod)
    (hs22 : ppmSelectVal mask 2097152 v22 (ppmOptUuidVal m.cellStatePruningPeriodSessionId) =
      ppmOptUuidVal res.cellStatePruningPeriodSessionId)
    (hs23 : ppmSelectVal mask 4194304 v23 (ppmOptUuidVal m.cellStatePruningPeriodValueId) =
      ppmOptUuidVal res.cellStatePruningPeriodValueId)
    (hs24 : ppmSelectVal mask 8388608 v24 (.ext (.byteString m.unknownFields)) = .ext (.byteString res.unknownFields)) :
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes (ppmL2Hooks oracle) 210 PreferencesProto_copy_default_prog
        (ppmInitState
          [(0, .heapRef selfAddr), (1, v1), (2, v2), (3, v3), (4, v4), (5, v5), (6, v6), (7, v7),
           (8, v8), (9, v9), (10, v10), (11, v11), (12, v12), (13, v13), (14, v14), (15, v15),
           (16, v16), (17, v17), (18, v18), (19, v19), (20, v20), (21, v21), (22, v22),
           (23, v23), (24, v24), (25, .i32 mask), (26, marker)]
          jh hp) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap = (jh.alloc (.instance ppmClsProto (ppmFields res 0))).2 ∧
      endSt.heap = hp := by
  dsimp only
  let newAddr := jh.objects.size
  let a0 : PpmArgs := ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16,
    v17, v18, v19, v20, v21, v22, v23, v24⟩
  have hinitLocs : ppmInitState
      [(0, .heapRef selfAddr), (1, v1), (2, v2), (3, v3), (4, v4), (5, v5), (6, v6), (7, v7),
       (8, v8), (9, v9), (10, v10), (11, v11), (12, v12), (13, v13), (14, v14), (15, v15),
       (16, v16), (17, v17), (18, v18), (19, v19), (20, v20), (21, v21), (22, v22),
       (23, v23), (24, v24), (25, .i32 mask), (26, marker)] jh hp =
      ⟨0, [], ppmArgsLocs (.heapRef selfAddr) a0 mask marker, jh, hp⟩ := by
    show (⟨0, [], _, jh, hp⟩ : PpmState) = _
    congr 1
    exact ppmInitState_eq_argsLocs (.heapRef selfAddr) a0 mask marker jh hp
  rw [hinitLocs]
  have hunk : ∀ (locs : Nat → PpmVal),
      Jvm.stepInstr (ppmL2Hooks oracle) (.invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;")
        ⟨166, [.heapRef selfAddr], locs, jh, hp⟩ =
        .inl (some ⟨167, [.ext (.byteString m.unknownFields)], locs, jh, hp⟩) := by
    intro locs
    rw [ppmStep_invokevirtual_proto]; dsimp only [ppmL2Hooks]; unfold ppmL2StepInvokeVirtual
    simp only [show ("unknownFields" == "copy") = false by decide, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    have hbase : ppmBaseStepInvokeVirtual oracle ⟨166, [.heapRef selfAddr], locs, jh, hp⟩
        ppmClsProto "unknownFields" "()Lokio/ByteString;" =
        match ppmReadProtoField jh selfAddr "unknownFields" with
        | some v => .inl (some ⟨167, [v], locs, jh, hp⟩)
        | none => .inr none := rfl
    rw [hbase]; unfold ppmReadProtoField; rw [hget]; rfl
  suffices hgoal : ∃ r,
      Jvm.runJvmRes (ppmL2Hooks oracle) 210 PreferencesProto_copy_default_prog
        ⟨0, [], ppmArgsLocs (.heapRef selfAddr) a0 mask marker, jh, hp⟩ = some r ∧
      (r.1 = .heapRef newAddr ∧ r.2.jvmHeap = (jh.alloc (.instance ppmClsProto (ppmFields res 0))).2 ∧ r.2.heap = hp) by
    obtain ⟨⟨rv, endSt⟩, hrun, hrv, hjh, hhp⟩ := hgoal
    subst hrv; exact ⟨endSt, hrun, hjh, hhp⟩
  have hcall : ∀ (locs : Nat → PpmVal),
      Jvm.stepInstr (ppmL2Hooks oracle) (.invokevirtual ppmClsProto "copy" ppmCopyDesc)
        ⟨193,
          [.ext (.byteString res.unknownFields), ppmOptUuidVal res.cellStatePruningPeriodValueId,
           ppmOptUuidVal res.cellStatePruningPeriodSessionId, ppmOptPeriodVal res.cellStatePruningPeriod,
           .i32 (ppmBoolToI32 res.enableWindowShapeClipping),
           ppmOptUuidVal res.patternCollectionsSynchronizationPeriodValueId,
           ppmOptUuidVal res.patternCollectionsSynchronizationPeriodSessionId,
           ppmOptPeriodVal res.patternCollectionsSynchronizationPeriod,
           .i32 (ppmBoolToI32 res.synchronizePatternCollectionsOnMeteredNetwork),
           .i32 (ppmBoolToI32 res.enableClipboardWatching),
           .i32 (ppmBoolToI32 res.completedClipboardWatchingOnboarding),
           .ext (.toolConfig res.mouseToolConfig), .ext (.toolConfig res.stylusToolConfig),
           .ext (.toolConfig res.touchToolConfig), .i32 (ppmBoolToI32 res.doNotKeepProcess),
           .i32 (ppmBoolToI32 res.disableOpengl), .i32 (ppmBoolToI32 res.disableAgsl),
           .ext (.qaList res.quickAccessSettings), .ext (.darkTheme res.darkThemeConfig),
           ppmOptUuidVal res.roundRectangleValueId, ppmOptUuidVal res.roundRectangleSessionId,
           ppmOptRoundRectVal res.roundRectangle, .ext (.shapeType res.currentShapeType),
           .ext (.alg res.algorithm), .heapRef selfAddr],
          locs, jh, hp⟩ =
        .inl (some ⟨194, [.heapRef newAddr], locs,
          (jh.alloc (.instance ppmClsProto (ppmFields res 0))).2, hp⟩) := by
    intro locs
    have hcopy := ppmCopy_run oracle selfAddr res jh hp hstat
    dsimp only at hcopy
    dsimp only [ppmModelSlots] at hcopy
    rw [ppmStep_L2_protoCopy]
    apply ppmDispatchRet_eq
    · rfl
    · exact hcopy
  have hd0 : PreferencesProto_copy_default_prog.drop 0 = PreferencesProto_copy_default_prog := rfl
  conv at hd0 => rhs; unfold PreferencesProto_copy_default_prog
  refine ppmStep_copyDefault_bit (fuel := 210) (minFuel := 203) (pc := 0) (pc' := 7) (slot := 1) (mask := mask) (bit := 1)
    (vNew := .ext (.alg res.algorithm)) (Nat.le_refl _) (by decide) hd0 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs1
  intro f1 hf1 hd1
  refine ppmStep_copyDefault_bit (minFuel := 196) (pc := 7) (pc' := 14) (slot := 2) (mask := mask) (bit := 2)
    (vNew := .ext (.shapeType res.currentShapeType)) hf1 (by decide) hd1 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs2
  intro f2 hf2 hd2
  refine ppmStep_copyDefault_bit (minFuel := 189) (pc := 14) (pc' := 21) (slot := 3) (mask := mask) (bit := 4)
    (vNew := ppmOptRoundRectVal res.roundRectangle) hf2 (by decide) hd2 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs3
  intro f3 hf3 hd3
  refine ppmStep_copyDefault_bit (minFuel := 182) (pc := 21) (pc' := 28) (slot := 4) (mask := mask) (bit := 8)
    (vNew := ppmOptUuidVal res.roundRectangleSessionId) hf3 (by decide) hd3 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs4
  intro f4 hf4 hd4
  refine ppmStep_copyDefault_bit (minFuel := 175) (pc := 28) (pc' := 35) (slot := 5) (mask := mask) (bit := 16)
    (vNew := ppmOptUuidVal res.roundRectangleValueId) hf4 (by decide) hd4 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs5
  intro f5 hf5 hd5
  refine ppmStep_copyDefault_bit (minFuel := 168) (pc := 35) (pc' := 42) (slot := 6) (mask := mask) (bit := 32)
    (vNew := .ext (.darkTheme res.darkThemeConfig)) hf5 (by decide) hd5 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs6
  intro f6 hf6 hd6
  refine ppmStep_copyDefault_bit (minFuel := 161) (pc := 42) (pc' := 49) (slot := 7) (mask := mask) (bit := 64)
    (vNew := .ext (.qaList res.quickAccessSettings)) hf6 (by decide) hd6 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs7
  intro f7 hf7 hd7
  refine ppmStep_copyDefault_bit (minFuel := 154) (pc := 49) (pc' := 56) (slot := 8) (mask := mask) (bit := 128)
    (vNew := .i32 (ppmBoolToI32 res.disableAgsl)) hf7 (by decide) hd7 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs8
  intro f8 hf8 hd8
  refine ppmStep_copyDefault_bit (minFuel := 147) (pc := 56) (pc' := 63) (slot := 9) (mask := mask) (bit := 256)
    (vNew := .i32 (ppmBoolToI32 res.disableOpengl)) hf8 (by decide) hd8 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs9
  intro f9 hf9 hd9
  refine ppmStep_copyDefault_bit (minFuel := 140) (pc := 63) (pc' := 70) (slot := 10) (mask := mask) (bit := 512)
    (vNew := .i32 (ppmBoolToI32 res.doNotKeepProcess)) hf9 (by decide) hd9 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs10
  intro f10 hf10 hd10
  refine ppmStep_copyDefault_bit (minFuel := 133) (pc := 70) (pc' := 77) (slot := 11) (mask := mask) (bit := 1024)
    (vNew := .ext (.toolConfig res.touchToolConfig)) hf10 (by decide) hd10 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs11
  intro f11 hf11 hd11
  refine ppmStep_copyDefault_bit (minFuel := 126) (pc := 77) (pc' := 84) (slot := 12) (mask := mask) (bit := 2048)
    (vNew := .ext (.toolConfig res.stylusToolConfig)) hf11 (by decide) hd11 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs12
  intro f12 hf12 hd12
  refine ppmStep_copyDefault_bit (minFuel := 119) (pc := 84) (pc' := 91) (slot := 13) (mask := mask) (bit := 4096)
    (vNew := .ext (.toolConfig res.mouseToolConfig)) hf12 (by decide) hd12 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs13
  intro f13 hf13 hd13
  refine ppmStep_copyDefault_bit (minFuel := 112) (pc := 91) (pc' := 98) (slot := 14) (mask := mask) (bit := 8192)
    (vNew := .i32 (ppmBoolToI32 res.completedClipboardWatchingOnboarding)) hf13 (by decide) hd13 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs14
  intro f14 hf14 hd14
  refine ppmStep_copyDefault_bit (minFuel := 105) (pc := 98) (pc' := 105) (slot := 15) (mask := mask) (bit := 16384)
    (vNew := .i32 (ppmBoolToI32 res.enableClipboardWatching)) hf14 (by decide) hd14 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs15
  intro f15 hf15 hd15
  refine ppmStep_copyDefault_bit (minFuel := 98) (pc := 105) (pc' := 112) (slot := 16) (mask := mask) (bit := 32768)
    (vNew := .i32 (ppmBoolToI32 res.synchronizePatternCollectionsOnMeteredNetwork)) hf15 (by decide) hd15 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs16
  intro f16 hf16 hd16
  refine ppmStep_copyDefault_bit (minFuel := 91) (pc := 112) (pc' := 119) (slot := 17) (mask := mask) (bit := 65536)
    (vNew := ppmOptPeriodVal res.patternCollectionsSynchronizationPeriod) hf16 (by decide) hd16 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs17
  intro f17 hf17 hd17
  refine ppmStep_copyDefault_bit (minFuel := 84) (pc := 119) (pc' := 126) (slot := 18) (mask := mask) (bit := 131072)
    (vNew := ppmOptUuidVal res.patternCollectionsSynchronizationPeriodSessionId) hf17 (by decide) hd17 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs18
  intro f18 hf18 hd18
  refine ppmStep_copyDefault_bit (minFuel := 77) (pc := 126) (pc' := 133) (slot := 19) (mask := mask) (bit := 262144)
    (vNew := ppmOptUuidVal res.patternCollectionsSynchronizationPeriodValueId) hf18 (by decide) hd18 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs19
  intro f19 hf19 hd19
  refine ppmStep_copyDefault_bit (minFuel := 70) (pc := 133) (pc' := 140) (slot := 20) (mask := mask) (bit := 524288)
    (vNew := .i32 (ppmBoolToI32 res.enableWindowShapeClipping)) hf19 (by decide) hd19 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs20
  intro f20 hf20 hd20
  refine ppmStep_copyDefault_bit (minFuel := 63) (pc := 140) (pc' := 147) (slot := 21) (mask := mask) (bit := 1048576)
    (vNew := ppmOptPeriodVal res.cellStatePruningPeriod) hf20 (by decide) hd20 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs21
  intro f21 hf21 hd21
  refine ppmStep_copyDefault_bit (minFuel := 56) (pc := 147) (pc' := 154) (slot := 22) (mask := mask) (bit := 2097152)
    (vNew := ppmOptUuidVal res.cellStatePruningPeriodSessionId) hf21 (by decide) hd21 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs22
  intro f22 hf22 hd22
  refine ppmStep_copyDefault_bit (minFuel := 49) (pc := 154) (pc' := 161) (slot := 23) (mask := mask) (bit := 4194304)
    (vNew := ppmOptUuidVal res.cellStatePruningPeriodValueId) hf22 (by decide) hd22 (ppmStep_getfield _ _ _ hget rfl) rfl ?_ rfl rfl rfl rfl ?_; · exact hs23
  intro f23 hf23 hd23
  refine ppmStep_copyDefault_bit (minFuel := 42) (pc := 161) (pc' := 168) (slot := 24) (mask := mask) (bit := 8388608)
    (vNew := .ext (.byteString res.unknownFields)) hf23 (by decide) hd23 (hunk _) rfl ?_ rfl rfl rfl rfl ?_; · exact hs24
  intro f24 hf24 hd24
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf24
  rw [ppmArgs_setAt_all]
  refine ⟨(.heapRef newAddr, ⟨194, [.heapRef newAddr], ppmArgsLocs (.heapRef selfAddr)
    ⟨.ext (.alg res.algorithm), .ext (.shapeType res.currentShapeType),
     ppmOptRoundRectVal res.roundRectangle, ppmOptUuidVal res.roundRectangleSessionId,
     ppmOptUuidVal res.roundRectangleValueId, .ext (.darkTheme res.darkThemeConfig),
     .ext (.qaList res.quickAccessSettings), .i32 (ppmBoolToI32 res.disableAgsl),
     .i32 (ppmBoolToI32 res.disableOpengl), .i32 (ppmBoolToI32 res.doNotKeepProcess),
     .ext (.toolConfig res.touchToolConfig), .ext (.toolConfig res.stylusToolConfig),
     .ext (.toolConfig res.mouseToolConfig),
     .i32 (ppmBoolToI32 res.completedClipboardWatchingOnboarding),
     .i32 (ppmBoolToI32 res.enableClipboardWatching),
     .i32 (ppmBoolToI32 res.synchronizePatternCollectionsOnMeteredNetwork),
     ppmOptPeriodVal res.patternCollectionsSynchronizationPeriod,
     ppmOptUuidVal res.patternCollectionsSynchronizationPeriodSessionId,
     ppmOptUuidVal res.patternCollectionsSynchronizationPeriodValueId,
     .i32 (ppmBoolToI32 res.enableWindowShapeClipping),
     ppmOptPeriodVal res.cellStatePruningPeriod,
     ppmOptUuidVal res.cellStatePruningPeriodSessionId,
     ppmOptUuidVal res.cellStatePruningPeriodValueId,
     .ext (.byteString res.unknownFields)⟩ mask marker,
    (jh.alloc (.instance ppmClsProto (ppmFields res 0))).2, hp⟩), ?_, rfl, rfl, rfl⟩
  rw [ppmStep_aload (fuel := rem + 41) (v := .heapRef selfAddr) (ppmDrop_get_k hd24 (k := 0) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 40) (v := .ext (.alg res.algorithm)) (ppmDrop_get_k hd24 (k := 1) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 39) (v := .ext (.shapeType res.currentShapeType)) (ppmDrop_get_k hd24 (k := 2) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 38) (v := ppmOptRoundRectVal res.roundRectangle) (ppmDrop_get_k hd24 (k := 3) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 37) (v := ppmOptUuidVal res.roundRectangleSessionId) (ppmDrop_get_k hd24 (k := 4) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 36) (v := ppmOptUuidVal res.roundRectangleValueId) (ppmDrop_get_k hd24 (k := 5) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 35) (v := .ext (.darkTheme res.darkThemeConfig)) (ppmDrop_get_k hd24 (k := 6) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 34) (v := .ext (.qaList res.quickAccessSettings)) (ppmDrop_get_k hd24 (k := 7) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 33) (v := .i32 (ppmBoolToI32 res.disableAgsl)) (ppmDrop_get_k hd24 (k := 8) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 32) (v := .i32 (ppmBoolToI32 res.disableOpengl)) (ppmDrop_get_k hd24 (k := 9) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 31) (v := .i32 (ppmBoolToI32 res.doNotKeepProcess)) (ppmDrop_get_k hd24 (k := 10) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 30) (v := .ext (.toolConfig res.touchToolConfig)) (ppmDrop_get_k hd24 (k := 11) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 29) (v := .ext (.toolConfig res.stylusToolConfig)) (ppmDrop_get_k hd24 (k := 12) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 28) (v := .ext (.toolConfig res.mouseToolConfig)) (ppmDrop_get_k hd24 (k := 13) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 27) (v := .i32 (ppmBoolToI32 res.completedClipboardWatchingOnboarding)) (ppmDrop_get_k hd24 (k := 14) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 26) (v := .i32 (ppmBoolToI32 res.enableClipboardWatching)) (ppmDrop_get_k hd24 (k := 15) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 25) (v := .i32 (ppmBoolToI32 res.synchronizePatternCollectionsOnMeteredNetwork)) (ppmDrop_get_k hd24 (k := 16) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 24) (v := ppmOptPeriodVal res.patternCollectionsSynchronizationPeriod) (ppmDrop_get_k hd24 (k := 17) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 23) (v := ppmOptUuidVal res.patternCollectionsSynchronizationPeriodSessionId) (ppmDrop_get_k hd24 (k := 18) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 22) (v := ppmOptUuidVal res.patternCollectionsSynchronizationPeriodValueId) (ppmDrop_get_k hd24 (k := 19) rfl) rfl]
  rw [ppmStep_iload (fuel := rem + 21) (v := .i32 (ppmBoolToI32 res.enableWindowShapeClipping)) (ppmDrop_get_k hd24 (k := 20) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 20) (v := ppmOptPeriodVal res.cellStatePruningPeriod) (ppmDrop_get_k hd24 (k := 21) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 19) (v := ppmOptUuidVal res.cellStatePruningPeriodSessionId) (ppmDrop_get_k hd24 (k := 22) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 18) (v := ppmOptUuidVal res.cellStatePruningPeriodValueId) (ppmDrop_get_k hd24 (k := 23) rfl) rfl]
  rw [ppmStep_aload (fuel := rem + 17) (v := .ext (.byteString res.unknownFields)) (ppmDrop_get_k hd24 (k := 24) rfl) rfl]
  rw [ppmRunRes_step_inl (fuel := rem + 16) (instr := .invokevirtual ppmClsProto "copy" ppmCopyDesc) (ppmDrop_get_k hd24 (k := 25) rfl) rfl (hcall _)]
  exact ppmRunRes_step_inr (fuel := rem + 15) (instr := .areturn) (ppmDrop_get_k hd24 (k := 26) rfl) rfl rfl

theorem preferencesProto_copy_default_equiv (oracle : PpmOracle) (selfAddr : Nat)
    (m ovr : PpmModel) (ch : UInt32) (mask : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? selfAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : jh.getStatic? ppmClsProto "ADAPTER" = none) :
    let newAddr := jh.objects.size
    let res := ppmApplyCopyDefault m ovr mask
    ∃ endSt,
      Jvm.runJvmRes (ppmL2Hooks oracle) 210 PreferencesProto_copy_default_prog
        (ppmInitState
          (ppmModelSlots (.heapRef selfAddr) ovr ++ [(25, .i32 mask), (26, .null)])
          jh hp) = some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields res 0)) := by
  dsimp only
  have hrun := ppmCopyDefault_run oracle selfAddr m (ppmApplyCopyDefault m ovr mask) ch
    (.ext (.alg ovr.algorithm)) (.ext (.shapeType ovr.currentShapeType))
    (ppmOptRoundRectVal ovr.roundRectangle) (ppmOptUuidVal ovr.roundRectangleSessionId)
    (ppmOptUuidVal ovr.roundRectangleValueId) (.ext (.darkTheme ovr.darkThemeConfig))
    (.ext (.qaList ovr.quickAccessSettings)) (.i32 (ppmBoolToI32 ovr.disableAgsl))
    (.i32 (ppmBoolToI32 ovr.disableOpengl)) (.i32 (ppmBoolToI32 ovr.doNotKeepProcess))
    (.ext (.toolConfig ovr.touchToolConfig)) (.ext (.toolConfig ovr.stylusToolConfig))
    (.ext (.toolConfig ovr.mouseToolConfig))
    (.i32 (ppmBoolToI32 ovr.completedClipboardWatchingOnboarding))
    (.i32 (ppmBoolToI32 ovr.enableClipboardWatching))
    (.i32 (ppmBoolToI32 ovr.synchronizePatternCollectionsOnMeteredNetwork))
    (ppmOptPeriodVal ovr.patternCollectionsSynchronizationPeriod)
    (ppmOptUuidVal ovr.patternCollectionsSynchronizationPeriodSessionId)
    (ppmOptUuidVal ovr.patternCollectionsSynchronizationPeriodValueId)
    (.i32 (ppmBoolToI32 ovr.enableWindowShapeClipping))
    (ppmOptPeriodVal ovr.cellStatePruningPeriod)
    (ppmOptUuidVal ovr.cellStatePruningPeriodSessionId)
    (ppmOptUuidVal ovr.cellStatePruningPeriodValueId)
    (.ext (.byteString ovr.unknownFields))
    mask .null jh hp hget hstat
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.alg x)) mask 1 ovr.algorithm m.algorithm)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.shapeType x)) mask 2 ovr.currentShapeType m.currentShapeType)
    (ppmSelectVal_ite ppmOptRoundRectVal mask 4 ovr.roundRectangle m.roundRectangle)
    (ppmSelectVal_ite ppmOptUuidVal mask 8 ovr.roundRectangleSessionId m.roundRectangleSessionId)
    (ppmSelectVal_ite ppmOptUuidVal mask 16 ovr.roundRectangleValueId m.roundRectangleValueId)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.darkTheme x)) mask 32 ovr.darkThemeConfig m.darkThemeConfig)
    (ppmSelectVal_ite (fun x : List Nat => Jvm.JvmVal.ext (PpmExt.qaList x)) mask 64 ovr.quickAccessSettings m.quickAccessSettings)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 128 ovr.disableAgsl m.disableAgsl)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 256 ovr.disableOpengl m.disableOpengl)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 512 ovr.doNotKeepProcess m.doNotKeepProcess)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.toolConfig x)) mask 1024 ovr.touchToolConfig m.touchToolConfig)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.toolConfig x)) mask 2048 ovr.stylusToolConfig m.stylusToolConfig)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.toolConfig x)) mask 4096 ovr.mouseToolConfig m.mouseToolConfig)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 8192 ovr.completedClipboardWatchingOnboarding m.completedClipboardWatchingOnboarding)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 16384 ovr.enableClipboardWatching m.enableClipboardWatching)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 32768 ovr.synchronizePatternCollectionsOnMeteredNetwork m.synchronizePatternCollectionsOnMeteredNetwork)
    (ppmSelectVal_ite ppmOptPeriodVal mask 65536 ovr.patternCollectionsSynchronizationPeriod m.patternCollectionsSynchronizationPeriod)
    (ppmSelectVal_ite ppmOptUuidVal mask 131072 ovr.patternCollectionsSynchronizationPeriodSessionId m.patternCollectionsSynchronizationPeriodSessionId)
    (ppmSelectVal_ite ppmOptUuidVal mask 262144 ovr.patternCollectionsSynchronizationPeriodValueId m.patternCollectionsSynchronizationPeriodValueId)
    (ppmSelectVal_ite (fun b : Bool => Jvm.JvmVal.i32 (ppmBoolToI32 b)) mask 524288 ovr.enableWindowShapeClipping m.enableWindowShapeClipping)
    (ppmSelectVal_ite ppmOptPeriodVal mask 1048576 ovr.cellStatePruningPeriod m.cellStatePruningPeriod)
    (ppmSelectVal_ite ppmOptUuidVal mask 2097152 ovr.cellStatePruningPeriodSessionId m.cellStatePruningPeriodSessionId)
    (ppmSelectVal_ite ppmOptUuidVal mask 4194304 ovr.cellStatePruningPeriodValueId m.cellStatePruningPeriodValueId)
    (ppmSelectVal_ite (fun x : Nat => Jvm.JvmVal.ext (PpmExt.byteString x)) mask 8388608 ovr.unknownFields m.unknownFields)
  dsimp only at hrun
  obtain ⟨endSt, hEnd, hJh, _⟩ := hrun
  refine ⟨endSt, hEnd, ?_⟩
  rw [hJh]
  exact Jvm.jvmHeap_get?_alloc_self jh _

private theorem ppmGetStatic_setStatic_ne {jh : Jvm.JvmHeap PpmExt} {c1 f1 c2 f2 : String} {v : PpmVal}
    (h : jh.getStatic? c2 f2 = none) (hne : (c1 == c2 && f1 == f2) = false) :
    (jh.setStatic c1 f1 v).getStatic? c2 f2 = none := by
  unfold Jvm.JvmHeap.setStatic Jvm.JvmHeap.getStatic? at *
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h ⊢
  intro x hx
  simp only [List.mem_cons, List.mem_filter] at hx
  rcases hx with rfl | ⟨hx, _⟩
  · simp [hne]
  · exact h x hx

/-! ### `PreferencesProto.<clinit>` (#37) -/

theorem preferencesProto_clinit_equiv (oracle : PpmOracle)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let compAddr := jh.objects.size
    let adapterAddr := jh.objects.size + 1
    ∃ endSt,
      Jvm.runJvmRes (ppmL2Hooks oracle) 30 PreferencesProto_clinit_prog
        (ppmInitState [] jh hp) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? ppmClsProto "Companion" = some (.heapRef compAddr) ∧
      endSt.jvmHeap.getStatic? ppmClsProto "ADAPTER" = some (.heapRef adapterAddr) ∧
      endSt.jvmHeap.get? adapterAddr = some (.instance ppmClsAdapter
        (ppmAdapterFields (.ext (.fieldEncoding true)) (.ext (.kclass ppmClsProto)) (.ext .syntaxProto3))) := by
  dsimp only
  let compAddr := jh.objects.size
  let jh1 := (jh.alloc (.instance ppmClsCompanion [])).2
  let jh2 := jh1.setStatic ppmClsProto "Companion" (.heapRef compAddr)
  let adapterAddr := jh2.objects.size
  let jh3 := (jh2.alloc (.instance ppmClsAdapter [])).2
  let jh4 := (jh2.alloc (.instance ppmClsAdapter
    (ppmAdapterFields (.ext (.fieldEncoding true)) (.ext (.kclass ppmClsProto)) (.ext .syntaxProto3)))).2
  let jh5 := jh4.setStatic ppmClsProto "ADAPTER" (.heapRef adapterAddr)
  let l0 := (ppmInitState [] jh hp).locals
  let l1 := setLocal l0 0 (.ext (.fieldEncoding true))
  let l2 := setLocal l1 1 (.ext (.kclass ppmClsProto))
  let l3 := setLocal l2 2 (.ext .syntaxProto3)
  have hAdEq : adapterAddr = jh.objects.size + 1 := by
    simp [adapterAddr, jh2, jh1, Jvm.JvmHeap.setStatic, Jvm.JvmHeap.alloc]
  have hgetComp : jh1.get? compAddr = some (.instance ppmClsCompanion []) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hcallComp : Jvm.stepInstr (ppmL2Hooks oracle)
      (.invokespecial ppmClsCompanion "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
      ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], l0, jh1, hp⟩ =
      .inl (some ⟨4, [.heapRef compAddr], l0, jh1, hp⟩) := by
    have hc := ppmCompanionInit1_run oracle compAddr [] .null jh1 hp hgetComp
    rw [ppmStep_L2_compInit1, ppmDispatchVoid_eq (hpop := rfl) (hrun := hc)]
  have hstat2_fe : jh2.getStatic? "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" = none :=
    ppmGetStatic_setStatic_ne (hstat "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED") (by decide)
  have hstat2_syn : jh2.getStatic? "com/squareup/wire/Syntax" "PROTO_3" = none :=
    ppmGetStatic_setStatic_ne (hstat "com/squareup/wire/Syntax" "PROTO_3") (by decide)
  have hcallAd : Jvm.stepInstr (ppmL2Hooks oracle)
      (.invokespecial ppmClsAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V")
      ⟨17, [.ext .syntaxProto3, .ext (.kclass ppmClsProto), .ext (.fieldEncoding true),
            .heapRef adapterAddr, .heapRef adapterAddr], l3, jh3, hp⟩ =
      .inl (some ⟨18, [.heapRef adapterAddr], l3, jh4, hp⟩) := by
    have ha := ppmAdapterInit_run oracle (.ext (.fieldEncoding true))
      (.ext (.kclass ppmClsProto)) (.ext .syntaxProto3) jh2 hp
    dsimp only at ha
    rw [ppmStep_L2_adapterInit, ppmDispatchVoid_eq (hpop := rfl) (hrun := ha)]
  have hgetAd4 : jh4.get? adapterAddr = some (.instance ppmClsAdapter
      (ppmAdapterFields (.ext (.fieldEncoding true)) (.ext (.kclass ppmClsProto)) (.ext .syntaxProto3))) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  have hcast18 : Jvm.stepInstr (ppmL2Hooks oracle) (.checkcast "com/squareup/wire/ProtoAdapter")
      ⟨18, [.heapRef adapterAddr], l3, jh4, hp⟩ =
      .inl (some ⟨19, [.heapRef adapterAddr], l3, jh4, hp⟩) := by
    unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only; rw [hgetAd4]
    simp [Jvm.HeapObj.matchesType, ppmL2Hooks, ppmL1Hooks, ppmBaseHooks, ppmIsSubtypeOf, ppmClsAdapter]
  refine ⟨⟨20, [], l3, jh5, hp⟩, ?_, ?_, ?_, ?_⟩
  · change Jvm.runJvmRes (ppmL2Hooks oracle) 30 PreferencesProto_clinit_prog ⟨0, [], l0, jh, hp⟩ = _
    rw [ppmRunRes_step_inl (fuel := 29) (instr := .newClass ppmClsCompanion)
      (st' := ⟨1, [.heapRef compAddr], l0, jh1, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 28) (instr := .dup)
      (st' := ⟨2, [.heapRef compAddr, .heapRef compAddr], l0, jh1, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 27) (instr := .aconstNull)
      (st' := ⟨3, [.null, .heapRef compAddr, .heapRef compAddr], l0, jh1, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 26)
      (instr := .invokespecial ppmClsCompanion "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
      rfl rfl hcallComp]
    rw [ppmRunRes_step_inl (fuel := 25)
      (instr := .putstatic ppmClsProto "Companion" "Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto$Companion;")
      (st' := ⟨5, [], l0, jh2, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 24)
      (instr := .getstatic "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" "Lcom/squareup/wire/FieldEncoding;")
      rfl rfl (ppmStep_getstatic_none hstat2_fe rfl)]
    rw [ppmRunRes_step_inl (fuel := 23) (instr := .astore 0) (st' := ⟨7, [], l1, jh2, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 22) (instr := .ldcClass ppmClsProto)
      (st' := ⟨8, [.classRef ppmClsProto], l1, jh2, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 21)
      (instr := .invokestatic "kotlin/jvm/internal/Reflection" "getOrCreateKotlinClass" "(Ljava/lang/Class;)Lkotlin/reflect/KClass;")
      (st' := ⟨9, [.ext (.kclass ppmClsProto)], l1, jh2, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 20) (instr := .astore 1) (st' := ⟨10, [], l2, jh2, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 19)
      (instr := .getstatic "com/squareup/wire/Syntax" "PROTO_3" "Lcom/squareup/wire/Syntax;")
      rfl rfl (ppmStep_getstatic_none hstat2_syn rfl)]
    rw [ppmRunRes_step_inl (fuel := 18) (instr := .astore 2) (st' := ⟨12, [], l3, jh2, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 17) (instr := .newClass ppmClsAdapter)
      (st' := ⟨13, [.heapRef adapterAddr], l3, jh3, hp⟩) rfl rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 16) (instr := .dup)
      (st' := ⟨14, [.heapRef adapterAddr, .heapRef adapterAddr], l3, jh3, hp⟩) rfl rfl rfl]
    rw [ppmStep_aload (fuel := 15) (locs := l3) (v := .ext (.fieldEncoding true)) rfl rfl]
    rw [ppmStep_aload (fuel := 14) (locs := l3) (v := .ext (.kclass ppmClsProto)) rfl rfl]
    rw [ppmStep_aload (fuel := 13) (locs := l3) (v := .ext .syntaxProto3) rfl rfl]
    rw [ppmRunRes_step_inl (fuel := 12)
      (instr := .invokespecial ppmClsAdapter "<init>"
        "(Lcom/squareup/wire/FieldEncoding;Lkotlin/reflect/KClass;Lcom/squareup/wire/Syntax;)V")
      rfl rfl hcallAd]
    rw [ppmRunRes_step_inl (fuel := 11) (instr := .checkcast "com/squareup/wire/ProtoAdapter") rfl rfl hcast18]
    rw [ppmRunRes_step_inl (fuel := 10)
      (instr := .putstatic ppmClsProto "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      (st' := ⟨20, [], l3, jh5, hp⟩) rfl rfl rfl]
    exact ppmRunRes_step_inr (fuel := 9) (instr := .vreturn) rfl rfl rfl
  · unfold jh5 jh4 jh2 Jvm.JvmHeap.setStatic Jvm.JvmHeap.alloc Jvm.JvmHeap.getStatic?
    simp [ppmClsProto, compAddr]
  · unfold jh5 Jvm.JvmHeap.setStatic Jvm.JvmHeap.getStatic?
    simp [ppmClsProto, hAdEq]
  · rw [← hAdEq]; exact hgetAd4

/-! ### Milestone 4: `PreferencesProto$Companion$ADAPTER$1` (`encodedSize`, `encode`, `encode_1`, & 3 Bridges — #38..#43) -/

private theorem ppmStep_base_protoGetter {oracle : PpmOracle} {pc addr : Nat}
    {getter desc field : String} {v : PpmVal} {rest : List PpmVal} {locs : Nat → PpmVal}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hget : jh.get? addr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some v)
    (hmatch : ppmBaseStepInvokeVirtual oracle ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩
      ppmClsProto getter desc =
      match ppmReadProtoField jh addr field with
      | some w => .inl (some ⟨pc + 1, w :: rest, locs, jh, hp⟩)
      | none => .inr none) :
    Jvm.stepInstr (ppmBaseHooks oracle) (.invokevirtual ppmClsProto getter desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  rw [ppmStep_invokevirtual_proto]; dsimp only [ppmBaseHooks]; rw [hmatch]
  unfold ppmReadProtoField; rw [hget]; dsimp only
  simp only [beq_self_eq_true, ↓reduceIte, hfind]

private theorem ppmStep_base_boolValueOf_true {oracle : PpmOracle} {pc : Nat}
    {rest : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;")
      ⟨pc, .i32 (ppmBoolToI32 true) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .boxedBool true :: rest, locs, jh, hp⟩) := Eq.refl _

private theorem ppmStep_base_encSizeWithTag {oracle : PpmOracle} {pc : Nat}
    {kind : PpmAdapterKind} {tag : UInt32} {valArg : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "encodedSizeWithTag" "(ILjava/lang/Object;)I")
      ⟨pc, valArg :: .i32 tag :: .ext (.adapter kind) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (oracle.encodedSizeWithTag kind tag valArg) :: rest, locs, jh, hp⟩) := Eq.refl _

private theorem ppmStep_base_encodeWithTag_fwd {oracle : PpmOracle} {pc : Nat}
    {kind : PpmAdapterKind} {tag : UInt32} {valArg : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {log : List PpmEncodedEntry} :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag"
        "(Lcom/squareup/wire/ProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, valArg :: .i32 tag :: .ext .protoWriter :: .ext (.adapter kind) :: rest, locs, jh,
        { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, { hp with writerLog := log ++ [.tagVal kind tag valArg] }⟩) := Eq.refl _

private theorem ppmStep_base_encodeWithTag_rev {oracle : PpmOracle} {pc : Nat}
    {kind : PpmAdapterKind} {tag : UInt32} {valArg : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {log : List PpmEncodedEntry} :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag"
        "(Lcom/squareup/wire/ReverseProtoWriter;ILjava/lang/Object;)V")
      ⟨pc, valArg :: .i32 tag :: .ext .reverseProtoWriter :: .ext (.adapter kind) :: rest, locs, jh,
        { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, { hp with writerLog := log ++ [.tagVal kind tag valArg] }⟩) := Eq.refl _

private def ppmOptSize (oracle : PpmOracle) (kind : PpmAdapterKind) (tag : UInt32)
    (wrap : Nat → PpmExt) : Option Nat → UInt32
  | none => 0
  | some id => oracle.encodedSizeWithTag kind tag (.ext (wrap id))

private def ppmEnumSize (oracle : PpmOracle) (kind : PpmAdapterKind) (tag : UInt32)
    (wrap : Nat → PpmExt) (id : Nat) : UInt32 :=
  if id = 0 then 0 else oracle.encodedSizeWithTag kind tag (.ext (wrap id))

private def ppmBoolSize (oracle : PpmOracle) (tag : UInt32) (b : Bool) : UInt32 :=
  if b then oracle.encodedSizeWithTag .bool tag (.boxedBool true) else 0

def ppmEncodedSize (oracle : PpmOracle) (m : PpmModel) : UInt32 :=
  let s0 := oracle.byteStringSize m.unknownFields
  let s1 := s0 + ppmEnumSize oracle .algorithm 1 PpmExt.alg m.algorithm
  let s2 := s1 + ppmEnumSize oracle .currentShapeType 2 PpmExt.shapeType m.currentShapeType
  let s3 := s2 + ppmOptSize oracle .roundRectangle 3 PpmExt.roundRect m.roundRectangle
  let s4 := s3 + ppmOptSize oracle .uuid 14 PpmExt.uuid m.roundRectangleSessionId
  let s5 := s4 + ppmOptSize oracle .uuid 15 PpmExt.uuid m.roundRectangleValueId
  let s6 := s5 + ppmEnumSize oracle .darkThemeConfig 4 PpmExt.darkTheme m.darkThemeConfig
  let s7 := s6 + oracle.encodedSizeWithTag .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings))
  let s8 := s7 + ppmBoolSize oracle 6 m.disableAgsl
  let s9 := s8 + ppmBoolSize oracle 7 m.disableOpengl
  let s10 := s9 + ppmBoolSize oracle 8 m.doNotKeepProcess
  let s11 := s10 + ppmEnumSize oracle .toolConfig 9 PpmExt.toolConfig m.touchToolConfig
  let s12 := s11 + ppmEnumSize oracle .toolConfig 10 PpmExt.toolConfig m.stylusToolConfig
  let s13 := s12 + ppmEnumSize oracle .toolConfig 11 PpmExt.toolConfig m.mouseToolConfig
  let s14 := s13 + ppmBoolSize oracle 12 m.completedClipboardWatchingOnboarding
  let s15 := s14 + ppmBoolSize oracle 13 m.enableClipboardWatching
  let s16 := s15 + ppmBoolSize oracle 16 m.synchronizePatternCollectionsOnMeteredNetwork
  let s17 := s16 + ppmOptSize oracle .dateTimePeriod 17 PpmExt.period m.patternCollectionsSynchronizationPeriod
  let s18 := s17 + ppmOptSize oracle .uuid 18 PpmExt.uuid m.patternCollectionsSynchronizationPeriodSessionId
  let s19 := s18 + ppmOptSize oracle .uuid 19 PpmExt.uuid m.patternCollectionsSynchronizationPeriodValueId
  let s20 := s19 + ppmBoolSize oracle 20 m.enableWindowShapeClipping
  let s21 := s20 + ppmOptSize oracle .dateTimePeriod 21 PpmExt.period m.cellStatePruningPeriod
  let s22 := s21 + ppmOptSize oracle .uuid 22 PpmExt.uuid m.cellStatePruningPeriodSessionId
  s22 + ppmOptSize oracle .uuid 23 PpmExt.uuid m.cellStatePruningPeriodValueId

private def ppmEncSizeLocs (selfVal valueVal : PpmVal) (sz : UInt32) : Nat → PpmVal
  | 0 => selfVal
  | 1 => valueVal
  | 2 => .i32 sz
  | _ => .i32 0

private theorem ppmSetLocal_encSizeLocs (selfVal valueVal : PpmVal) (sz sz' : UInt32) :
    setLocal (ppmEncSizeLocs selfVal valueVal sz) 2 (.i32 sz') = ppmEncSizeLocs selfVal valueVal sz' := by
  funext i; unfold setLocal ppmEncSizeLocs; rcases i with _ | _ | _ | i <;> rfl

private theorem ppmInitState_encSizeLocs (selfVal valueVal : PpmVal) (sz : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap) :
    setLocal (ppmInitState [(0, selfVal), (1, valueVal)] jh hp).locals 2 (.i32 sz) =
      ppmEncSizeLocs selfVal valueVal sz := by
  funext i
  dsimp only [ppmInitState, Jvm.initJvmState, List.foldl, setLocal, ppmEncSizeLocs]
  rcases i with _ | _ | _ | i <;> rfl

private theorem ppmStep_encSize_enum {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' valueAddr : Nat} {selfVal : PpmVal}
    {getter getterDesc field enumCls unkField fieldDesc : String} {kind : PpmAdapterKind} {tag : UInt32}
    {id : Nat} {wrap : Nat → PpmExt} {sz : UInt32}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 12 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 1 :: .invokevirtual ppmClsProto getter getterDesc ::
      .getstatic enumCls unkField fieldDesc :: .if_acmpeq pc' ::
      .iload 2 :: .getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .iconst tag :: .aload 1 :: .invokevirtual ppmClsProto getter getterDesc ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodedSizeWithTag" "(ILjava/lang/Object;)I" ::
      .iadd :: .istore 2 :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresUnk : (ppmBaseHooks oracle).resolveStatic ⟨pc + 2, [.ext (wrap id)], ppmEncSizeLocs selfVal (.heapRef valueAddr) sz, jh, hp⟩ enumCls unkField fieldDesc = some (.ext (wrap 0)))
    (hresAd : (ppmBaseHooks oracle).resolveStatic ⟨pc + 5, [.i32 sz], ppmEncSizeLocs selfVal (.heapRef valueAddr) sz, jh, hp⟩ enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext (wrap id)))
    (hmatch : ∀ p s l, ppmBaseStepInvokeVirtual oracle ⟨p, .heapRef valueAddr :: s, l, jh, hp⟩ ppmClsProto getter getterDesc =
      match ppmReadProtoField jh valueAddr field with
      | some w => .inl (some ⟨p + 1, w :: s, l, jh, hp⟩)
      | none => .inr none)
    (hinj : ∀ a b, wrap a = wrap b → a = b)
    (hpc : pc + 12 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], ppmEncSizeLocs selfVal (.heapRef valueAddr) (sz + ppmEnumSize oracle kind tag wrap id), jh, hp⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc, [], ppmEncSizeLocs selfVal (.heapRef valueAddr) sz, jh, hp⟩ = some res := by
  subst hpc
  have hd' : prog.drop (pc + 12) = rest :=
    ppmDrop_advance hdrop (k := 12) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let locs := ppmEncSizeLocs selfVal (.heapRef valueAddr) sz
  have hg1 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 1) [] locs)
  have hstUnk : Jvm.stepInstr (ppmBaseHooks oracle) (.getstatic enumCls unkField fieldDesc)
      ⟨pc + 2, [.ext (wrap id)], locs, jh, hp⟩ = .inl (some ⟨pc + 3, [.ext (wrap 0), .ext (wrap id)], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hstat enumCls unkField, hresUnk]
  rw [show k + (minFuel + 12) = (k + minFuel + 11) + 1 by omega,
    ppmStep_aload (ppmDrop_get0 hdrop) (v := .heapRef valueAddr) rfl]
  rw [show k + minFuel + 11 = (k + minFuel + 10) + 1 by omega,
    ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hg1]
  rw [show k + minFuel + 10 = (k + minFuel + 9) + 1 by omega,
    ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 2) rfl) rfl hstUnk]
  by_cases hid : id = 0
  · subst hid
    have href : Jvm.JvmVal.refEq? (ppmBaseHooks oracle).beqRefExt (.ext (wrap 0)) (.ext (wrap 0))
        (ppmBaseHooks oracle).extDisjointFromHeap = some true := by
      change some (decide (wrap 0 = wrap 0)) = some true; simp
    rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega,
      ppmRunRes_step_if_acmpeq_true (ppmDrop_get_k hdrop (k := 3) rfl) href]
    have hsz : sz + ppmEnumSize oracle kind tag wrap 0 = sz := by simp [ppmEnumSize]
    dsimp only [locs]; rw [← hsz]; exact hcont (k + minFuel + 8) (by omega) hd'
  · have href : Jvm.JvmVal.refEq? (ppmBaseHooks oracle).beqRefExt (.ext (wrap id)) (.ext (wrap 0))
        (ppmBaseHooks oracle).extDisjointFromHeap = some false := by
      change some (decide (wrap id = wrap 0)) = some false
      have hne : wrap id ≠ wrap 0 := fun h => hid (hinj _ _ h)
      simp [hne]
    have hstAd : Jvm.stepInstr (ppmBaseHooks oracle) (.getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨pc + 5, [.i32 sz], locs, jh, hp⟩ =
        .inl (some ⟨pc + 6, [.ext (.adapter kind), .i32 sz], locs, jh, hp⟩) := by
      unfold Jvm.stepInstr; dsimp only; rw [hstat enumCls "ADAPTER", hresAd]
    have hg2 := ppmStep_base_protoGetter hget hfind
      (hmatch (pc + 8) [.i32 tag, .ext (.adapter kind), .i32 sz] locs)
    have hst2 : Jvm.stepInstr (ppmBaseHooks oracle) (.istore 2)
        ⟨pc + 11, [.i32 (sz + oracle.encodedSizeWithTag kind tag (.ext (wrap id)))], locs, jh, hp⟩ =
        .inl (some ⟨pc + 12, [], ppmEncSizeLocs selfVal (.heapRef valueAddr)
          (sz + oracle.encodedSizeWithTag kind tag (.ext (wrap id))), jh, hp⟩) := by
      unfold Jvm.stepInstr; dsimp only; rw [ppmSetLocal_encSizeLocs]
    rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega,
      ppmRunRes_step_if_acmpeq_false (ppmDrop_get_k hdrop (k := 3) rfl) href]
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega,
      ppmStep_iload (ppmDrop_get_k hdrop (k := 4) rfl) (v := .i32 sz) rfl]
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 5) rfl) rfl hstAd]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega,
      ppmStep_iconst (ppmDrop_get_k hdrop (k := 6) rfl)]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega,
      ppmStep_aload (ppmDrop_get_k hdrop (k := 7) rfl) (v := .heapRef valueAddr) rfl]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 8) rfl) rfl hg2]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 9) rfl) rfl ppmStep_base_encSizeWithTag]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega,
      ppmStep_iadd (ppmDrop_get_k hdrop (k := 10) rfl)]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 11) rfl) rfl hst2]
    have hsz : sz + ppmEnumSize oracle kind tag wrap id =
        sz + oracle.encodedSizeWithTag kind tag (.ext (wrap id)) := by simp [ppmEnumSize, hid]
    rw [← hsz]; exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_encSize_nullable {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' valueAddr : Nat} {selfVal : PpmVal}
    {getter desc field msgCls : String} {kind : PpmAdapterKind} {tag : UInt32}
    {opt : Option Nat} {wrap : Nat → PpmExt} {optVal : PpmVal} {sz : UInt32}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 11 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 1 :: .invokevirtual ppmClsProto getter desc :: .ifnull pc' ::
      .iload 2 :: .getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .iconst tag :: .aload 1 :: .invokevirtual ppmClsProto getter desc ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodedSizeWithTag" "(ILjava/lang/Object;)I" ::
      .iadd :: .istore 2 :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresAd : (ppmBaseHooks oracle).resolveStatic ⟨pc + 4, [.i32 sz], ppmEncSizeLocs selfVal (.heapRef valueAddr) sz, jh, hp⟩ msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some optVal)
    (hoptVal : optVal = match opt with | none => .null | some id => .ext (wrap id))
    (hmatch : ∀ p s l, ppmBaseStepInvokeVirtual oracle ⟨p, .heapRef valueAddr :: s, l, jh, hp⟩ ppmClsProto getter desc =
      match ppmReadProtoField jh valueAddr field with
      | some w => .inl (some ⟨p + 1, w :: s, l, jh, hp⟩)
      | none => .inr none)
    (hpc : pc + 11 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], ppmEncSizeLocs selfVal (.heapRef valueAddr) (sz + ppmOptSize oracle kind tag wrap opt), jh, hp⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc, [], ppmEncSizeLocs selfVal (.heapRef valueAddr) sz, jh, hp⟩ = some res := by
  subst hpc; subst hoptVal
  have hd' : prog.drop (pc + 11) = rest :=
    ppmDrop_advance hdrop (k := 11) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let locs := ppmEncSizeLocs selfVal (.heapRef valueAddr) sz
  have hg1 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 1) [] locs)
  rw [show k + (minFuel + 11) = (k + minFuel + 10) + 1 by omega,
    ppmStep_aload (ppmDrop_get0 hdrop) (v := .heapRef valueAddr) rfl]
  rw [show k + minFuel + 10 = (k + minFuel + 9) + 1 by omega,
    ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hg1]
  cases opt with
  | none =>
    rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega,
      ppmRunRes_step_ifnull_true (ppmDrop_get_k hdrop (k := 2) rfl)]
    have hsz : sz + ppmOptSize oracle kind tag wrap none = sz := by simp [ppmOptSize]
    dsimp only [locs]; rw [← hsz]; exact hcont (k + minFuel + 8) (by omega) hd'
  | some id =>
    have hstAd : Jvm.stepInstr (ppmBaseHooks oracle) (.getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨pc + 4, [.i32 sz], locs, jh, hp⟩ =
        .inl (some ⟨pc + 5, [.ext (.adapter kind), .i32 sz], locs, jh, hp⟩) := by
      unfold Jvm.stepInstr; dsimp only; rw [hstat msgCls "ADAPTER", hresAd]
    have hg2 := ppmStep_base_protoGetter hget hfind
      (hmatch (pc + 7) [.i32 tag, .ext (.adapter kind), .i32 sz] locs)
    have hst2 : Jvm.stepInstr (ppmBaseHooks oracle) (.istore 2)
        ⟨pc + 10, [.i32 (sz + oracle.encodedSizeWithTag kind tag (.ext (wrap id)))], locs, jh, hp⟩ =
        .inl (some ⟨pc + 11, [], ppmEncSizeLocs selfVal (.heapRef valueAddr)
          (sz + oracle.encodedSizeWithTag kind tag (.ext (wrap id))), jh, hp⟩) := by
      unfold Jvm.stepInstr; dsimp only; rw [ppmSetLocal_encSizeLocs]
    rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega,
      ppmRunRes_step_ifnull_false (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega,
      ppmStep_iload (ppmDrop_get_k hdrop (k := 3) rfl) (v := .i32 sz) rfl]
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 4) rfl) rfl hstAd]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega,
      ppmStep_iconst (ppmDrop_get_k hdrop (k := 5) rfl)]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega,
      ppmStep_aload (ppmDrop_get_k hdrop (k := 6) rfl) (v := .heapRef valueAddr) rfl]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 7) rfl) rfl hg2]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 8) rfl) rfl ppmStep_base_encSizeWithTag]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega,
      ppmStep_iadd (ppmDrop_get_k hdrop (k := 9) rfl)]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 10) rfl) rfl hst2]
    exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_encSize_bool {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' valueAddr : Nat} {selfVal : PpmVal}
    {getter field : String} {tag : UInt32} {b : Bool} {sz : UInt32}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 12 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 1 :: .invokevirtual ppmClsProto getter "()Z" :: .ifeq pc' ::
      .iload 2 :: .getstatic "com/squareup/wire/ProtoAdapter" "BOOL" "Lcom/squareup/wire/ProtoAdapter;" ::
      .iconst tag :: .aload 1 :: .invokevirtual ppmClsProto getter "()Z" ::
      .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;" ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodedSizeWithTag" "(ILjava/lang/Object;)I" ::
      .iadd :: .istore 2 :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (ppmBoolToI32 b)))
    (hmatch : ∀ p s l, ppmBaseStepInvokeVirtual oracle ⟨p, .heapRef valueAddr :: s, l, jh, hp⟩ ppmClsProto getter "()Z" =
      match ppmReadProtoField jh valueAddr field with
      | some w => .inl (some ⟨p + 1, w :: s, l, jh, hp⟩)
      | none => .inr none)
    (hpc : pc + 12 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], ppmEncSizeLocs selfVal (.heapRef valueAddr) (sz + ppmBoolSize oracle tag b), jh, hp⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc, [], ppmEncSizeLocs selfVal (.heapRef valueAddr) sz, jh, hp⟩ = some res := by
  subst hpc
  have hd' : prog.drop (pc + 12) = rest :=
    ppmDrop_advance hdrop (k := 12) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let locs := ppmEncSizeLocs selfVal (.heapRef valueAddr) sz
  have hg1 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 1) [] locs)
  rw [show k + (minFuel + 12) = (k + minFuel + 11) + 1 by omega,
    ppmStep_aload (ppmDrop_get0 hdrop) (v := .heapRef valueAddr) rfl]
  rw [show k + minFuel + 11 = (k + minFuel + 10) + 1 by omega,
    ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hg1]
  cases b with
  | false =>
    rw [show k + minFuel + 10 = (k + minFuel + 9) + 1 by omega,
      ppmRunRes_step_ifeq_zero (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    have hsz : sz + ppmBoolSize oracle tag false = sz := by simp [ppmBoolSize]
    dsimp only [locs]; rw [← hsz]; exact hcont (k + minFuel + 9) (by omega) hd'
  | true =>
    have hstBool : Jvm.stepInstr (ppmBaseHooks oracle)
        (.getstatic "com/squareup/wire/ProtoAdapter" "BOOL" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨pc + 4, [.i32 sz], locs, jh, hp⟩ =
        .inl (some ⟨pc + 5, [.ext (.adapter .bool), .i32 sz], locs, jh, hp⟩) := by
      unfold Jvm.stepInstr; simp only [hstat "com/squareup/wire/ProtoAdapter" "BOOL"]; rfl
    have hg2 := ppmStep_base_protoGetter hget hfind
      (hmatch (pc + 7) [.i32 tag, .ext (.adapter .bool), .i32 sz] locs)
    have hst2 : Jvm.stepInstr (ppmBaseHooks oracle) (.istore 2)
        ⟨pc + 11, [.i32 (sz + oracle.encodedSizeWithTag .bool tag (.boxedBool true))], locs, jh, hp⟩ =
        .inl (some ⟨pc + 12, [], ppmEncSizeLocs selfVal (.heapRef valueAddr)
          (sz + oracle.encodedSizeWithTag .bool tag (.boxedBool true)), jh, hp⟩) := by
      unfold Jvm.stepInstr; dsimp only; rw [ppmSetLocal_encSizeLocs]
    rw [show k + minFuel + 10 = (k + minFuel + 9) + 1 by omega,
      ppmRunRes_step_ifeq_nonzero (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega,
      ppmStep_iload (ppmDrop_get_k hdrop (k := 3) rfl) (v := .i32 sz) rfl]
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 4) rfl) rfl hstBool]
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega,
      ppmStep_iconst (ppmDrop_get_k hdrop (k := 5) rfl)]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega,
      ppmStep_aload (ppmDrop_get_k hdrop (k := 6) rfl) (v := .heapRef valueAddr) rfl]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 7) rfl) rfl hg2]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 8) rfl) rfl ppmStep_base_boolValueOf_true]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 9) rfl) rfl ppmStep_base_encSizeWithTag]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega,
      ppmStep_iadd (ppmDrop_get_k hdrop (k := 10) rfl)]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 11) rfl) rfl hst2]
    exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_encSize_qa {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pc' valueAddr : Nat} {selfVal : PpmVal} {sz : UInt32}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 9 ≤ fuel)
    (hdrop : prog.drop pc =
      .iload 2 :: .getstatic "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "asPacked" "()Lcom/squareup/wire/ProtoAdapter;" ::
      .iconst 5 :: .aload 1 ::
      .invokevirtual ppmClsProto "getQuick_access_settings" "()Ljava/util/List;" ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodedSizeWithTag" "(ILjava/lang/Object;)I" ::
      .iadd :: .istore 2 :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hpc : pc + 9 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], ppmEncSizeLocs selfVal (.heapRef valueAddr)
          (sz + oracle.encodedSizeWithTag .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings))), jh, hp⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog
      ⟨pc, [], ppmEncSizeLocs selfVal (.heapRef valueAddr) sz, jh, hp⟩ = some res := by
  subst hpc
  have hd' : prog.drop (pc + 9) = rest :=
    ppmDrop_advance hdrop (k := 9) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  let locs := ppmEncSizeLocs selfVal (.heapRef valueAddr) sz
  have hstAd : Jvm.stepInstr (ppmBaseHooks oracle)
      (.getstatic "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨pc + 1, [.i32 sz], locs, jh, hp⟩ =
      .inl (some ⟨pc + 2, [.ext (.adapter .quickAccess), .i32 sz], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr; simp only [hstat _ _]; rfl
  have hpack : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "asPacked" "()Lcom/squareup/wire/ProtoAdapter;")
      ⟨pc + 2, [.ext (.adapter .quickAccess), .i32 sz], locs, jh, hp⟩ =
      .inl (some ⟨pc + 3, [.ext (.adapter .quickAccessPacked), .i32 sz], locs, jh, hp⟩) := rfl
  have hgQa := ppmStep_base_protoGetter (oracle := oracle) hget (field := "quick_access_settings")
    (v := .ext (.qaList m.quickAccessSettings)) rfl
    (getter := "getQuick_access_settings") (desc := "()Ljava/util/List;")
    (pc := pc + 5) (rest := [.i32 5, .ext (.adapter .quickAccessPacked), .i32 sz]) (locs := locs) (hp := hp) rfl
  have hst2 : Jvm.stepInstr (ppmBaseHooks oracle) (.istore 2)
      ⟨pc + 8, [.i32 (sz + oracle.encodedSizeWithTag .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings)))], locs, jh, hp⟩ =
      .inl (some ⟨pc + 9, [], ppmEncSizeLocs selfVal (.heapRef valueAddr)
        (sz + oracle.encodedSizeWithTag .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings))), jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [ppmSetLocal_encSizeLocs]
  rw [show k + (minFuel + 9) = (k + minFuel + 8) + 1 by omega, ppmStep_iload (ppmDrop_get0 hdrop) (v := .i32 sz) rfl]
  rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hstAd]
  rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 2) rfl) rfl hpack]
  rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmStep_iconst (ppmDrop_get_k hdrop (k := 3) rfl)]
  rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 4) rfl) (v := .heapRef valueAddr) rfl]
  rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 5) rfl) rfl hgQa]
  rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 6) rfl) rfl ppmStep_base_encSizeWithTag]
  rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmStep_iadd (ppmDrop_get_k hdrop (k := 7) rfl)]
  rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 8) rfl) rfl hst2]
  exact hcont (k + minFuel) (by omega) hd'

private theorem ppmEncodedSize_run (oracle : PpmOracle) (selfVal : PpmVal) (valueAddr : Nat)
    (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    Jvm.runJvmRes (ppmBaseHooks oracle) 280 PreferencesProto_Companion_ADAPTER_1_encodedSize_prog
      (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp) =
    some (.i32 (ppmEncodedSize oracle m),
      ⟨272, [.i32 (ppmEncodedSize oracle m)],
        ppmEncSizeLocs selfVal (.heapRef valueAddr) (ppmEncodedSize oracle m), jh, hp⟩) := by
  let l0 := (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp).locals
  have hunk := ppmStep_base_protoGetter (oracle := oracle) hget (field := "unknownFields")
    (v := .ext (.byteString m.unknownFields)) rfl
    (getter := "unknownFields") (desc := "()Lokio/ByteString;")
    (pc := 4) (rest := []) (locs := l0) (hp := hp) rfl
  have hst6 : Jvm.stepInstr (ppmBaseHooks oracle) (.istore 2)
      ⟨6, [.i32 (oracle.byteStringSize m.unknownFields)], l0, jh, hp⟩ =
      .inl (some ⟨7, [], ppmEncSizeLocs selfVal (.heapRef valueAddr) (oracle.byteStringSize m.unknownFields), jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [ppmInitState_encSizeLocs]
  change Jvm.runJvmRes (ppmBaseHooks oracle) 280 PreferencesProto_Companion_ADAPTER_1_encodedSize_prog
    ⟨0, [], l0, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 279) (locs := l0) (v := .heapRef valueAddr) rfl rfl]
  rw [ppmStep_ldcStr (fuel := 278) rfl]
  rw [ppmStep_checkNotNullParam (fuel := 277) rfl rfl]
  rw [ppmStep_aload (fuel := 276) (locs := l0) (v := .heapRef valueAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 275) (instr := .invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;") rfl rfl hunk]
  rw [ppmRunRes_step_inl (fuel := 274) (instr := .invokevirtual "okio/ByteString" "size" "()I")
    (st' := ⟨6, [.i32 (oracle.byteStringSize m.unknownFields)], l0, jh, hp⟩) rfl rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 273) (instr := .istore 2) rfl rfl hst6]
  have hd7 : PreferencesProto_Companion_ADAPTER_1_encodedSize_prog.drop 7 =
      PreferencesProto_Companion_ADAPTER_1_encodedSize_prog.drop 7 := rfl
  conv at hd7 => rhs; dsimp only [PreferencesProto_Companion_ADAPTER_1_encodedSize_prog, List.drop]
  refine ppmStep_encSize_enum (minFuel := 261) (pc' := 19) (kind := .algorithm) (tag := 1) (wrap := PpmExt.alg)
    (Nat.le_refl _) hd7 hstat rfl rfl hget rfl (fun _ _ _ => rfl) (fun _ _ h => PpmExt.alg.inj h) rfl ?_; intro f1 hf1 hd1
  refine ppmStep_encSize_enum (minFuel := 249) (pc' := 31) (kind := .currentShapeType) (tag := 2) (wrap := PpmExt.shapeType)
    hf1 hd1 hstat rfl rfl hget rfl (fun _ _ _ => rfl) (fun _ _ h => PpmExt.shapeType.inj h) rfl ?_; intro f2 hf2 hd2
  refine ppmStep_encSize_nullable (minFuel := 238) (pc' := 42) (kind := .roundRectangle) (tag := 3) (opt := m.roundRectangle) (wrap := PpmExt.roundRect)
    hf2 hd2 hstat rfl hget rfl (ppmOptRoundRectVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f3 hf3 hd3
  refine ppmStep_encSize_nullable (minFuel := 227) (pc' := 53) (kind := .uuid) (tag := 14) (opt := m.roundRectangleSessionId) (wrap := PpmExt.uuid)
    hf3 hd3 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f4 hf4 hd4
  refine ppmStep_encSize_nullable (minFuel := 216) (pc' := 64) (kind := .uuid) (tag := 15) (opt := m.roundRectangleValueId) (wrap := PpmExt.uuid)
    hf4 hd4 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f5 hf5 hd5
  refine ppmStep_encSize_enum (minFuel := 204) (pc' := 76) (kind := .darkThemeConfig) (tag := 4) (wrap := PpmExt.darkTheme)
    hf5 hd5 hstat rfl rfl hget rfl (fun _ _ _ => rfl) (fun _ _ h => PpmExt.darkTheme.inj h) rfl ?_; intro f6 hf6 hd6
  refine ppmStep_encSize_qa (minFuel := 195) (pc' := 85) hf6 hd6 hstat hget rfl ?_; intro f7 hf7 hd7'
  refine ppmStep_encSize_bool (minFuel := 183) (pc' := 97) (tag := 6) hf7 hd7' hstat hget rfl (fun _ _ _ => rfl) rfl ?_; intro f8 hf8 hd8
  refine ppmStep_encSize_bool (minFuel := 171) (pc' := 109) (tag := 7) hf8 hd8 hstat hget rfl (fun _ _ _ => rfl) rfl ?_; intro f9 hf9 hd9
  refine ppmStep_encSize_bool (minFuel := 159) (pc' := 121) (tag := 8) hf9 hd9 hstat hget rfl (fun _ _ _ => rfl) rfl ?_; intro f10 hf10 hd10
  refine ppmStep_encSize_enum (minFuel := 147) (pc' := 133) (kind := .toolConfig) (tag := 9) (wrap := PpmExt.toolConfig)
    hf10 hd10 hstat rfl rfl hget rfl (fun _ _ _ => rfl) (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f11 hf11 hd11
  refine ppmStep_encSize_enum (minFuel := 135) (pc' := 145) (kind := .toolConfig) (tag := 10) (wrap := PpmExt.toolConfig)
    hf11 hd11 hstat rfl rfl hget rfl (fun _ _ _ => rfl) (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f12 hf12 hd12
  refine ppmStep_encSize_enum (minFuel := 123) (pc' := 157) (kind := .toolConfig) (tag := 11) (wrap := PpmExt.toolConfig)
    hf12 hd12 hstat rfl rfl hget rfl (fun _ _ _ => rfl) (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f13 hf13 hd13
  refine ppmStep_encSize_bool (minFuel := 111) (pc' := 169) (tag := 12) hf13 hd13 hstat hget rfl (fun _ _ _ => rfl) rfl ?_; intro f14 hf14 hd14
  refine ppmStep_encSize_bool (minFuel := 99) (pc' := 181) (tag := 13) hf14 hd14 hstat hget rfl (fun _ _ _ => rfl) rfl ?_; intro f15 hf15 hd15
  refine ppmStep_encSize_bool (minFuel := 87) (pc' := 193) (tag := 16) hf15 hd15 hstat hget rfl (fun _ _ _ => rfl) rfl ?_; intro f16 hf16 hd16
  refine ppmStep_encSize_nullable (minFuel := 76) (pc' := 204) (kind := .dateTimePeriod) (tag := 17)
    (opt := m.patternCollectionsSynchronizationPeriod) (wrap := PpmExt.period)
    hf16 hd16 hstat rfl hget rfl (ppmOptPeriodVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f17 hf17 hd17
  refine ppmStep_encSize_nullable (minFuel := 65) (pc' := 215) (kind := .uuid) (tag := 18)
    (opt := m.patternCollectionsSynchronizationPeriodSessionId) (wrap := PpmExt.uuid)
    hf17 hd17 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f18 hf18 hd18
  refine ppmStep_encSize_nullable (minFuel := 54) (pc' := 226) (kind := .uuid) (tag := 19)
    (opt := m.patternCollectionsSynchronizationPeriodValueId) (wrap := PpmExt.uuid)
    hf18 hd18 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f19 hf19 hd19
  refine ppmStep_encSize_bool (minFuel := 42) (pc' := 238) (tag := 20) hf19 hd19 hstat hget rfl (fun _ _ _ => rfl) rfl ?_; intro f20 hf20 hd20
  refine ppmStep_encSize_nullable (minFuel := 31) (pc' := 249) (kind := .dateTimePeriod) (tag := 21)
    (opt := m.cellStatePruningPeriod) (wrap := PpmExt.period)
    hf20 hd20 hstat rfl hget rfl (ppmOptPeriodVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f21 hf21 hd21
  refine ppmStep_encSize_nullable (minFuel := 20) (pc' := 260) (kind := .uuid) (tag := 22)
    (opt := m.cellStatePruningPeriodSessionId) (wrap := PpmExt.uuid)
    hf21 hd21 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f22 hf22 hd22
  refine ppmStep_encSize_nullable (minFuel := 9) (pc' := 271) (kind := .uuid) (tag := 23)
    (opt := m.cellStatePruningPeriodValueId) (wrap := PpmExt.uuid)
    hf22 hd22 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ _ => rfl) rfl ?_; intro f23 hf23 hd23
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf23
  rw [ppmStep_iload (fuel := rem + 8) (ppmDrop_get0 hd23) (v := .i32 (ppmEncodedSize oracle m)) rfl]
  exact ppmRunRes_step_inr (fuel := rem + 7) (instr := .ireturn) (ppmDrop_get_k hd23 (k := 1) rfl) rfl rfl

theorem preferencesProto_companion_adapter_encodedSize_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 280 PreferencesProto_Companion_ADAPTER_1_encodedSize_prog
        (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp) =
        some (.i32 (ppmEncodedSize oracle m), endSt) ∧
      endSt.jvmHeap = jh :=
  ⟨_, ppmEncodedSize_run oracle selfVal valueAddr m ch jh hp hget hstat, rfl⟩

/-! ### `ADAPTER$1.encode` (Forward `ProtoWriter` — #39) & `encode_1` (`ReverseProtoWriter` — #40) -/

private def ppmEnumEntries (kind : PpmAdapterKind) (tag : UInt32) (wrap : Nat → PpmExt) (id : Nat) :
    List PpmEncodedEntry :=
  if id = 0 then [] else [.tagVal kind tag (.ext (wrap id))]

private def ppmOptEntries (kind : PpmAdapterKind) (tag : UInt32) (wrap : Nat → PpmExt) :
    Option Nat → List PpmEncodedEntry
  | none => []
  | some id => [.tagVal kind tag (.ext (wrap id))]

private def ppmBoolEntries (tag : UInt32) (b : Bool) : List PpmEncodedEntry :=
  if b then [.tagVal .bool tag (.boxedBool true)] else []

def ppmEncodeEntries (m : PpmModel) : List PpmEncodedEntry :=
  let l1 : List PpmEncodedEntry := ppmEnumEntries .algorithm 1 PpmExt.alg m.algorithm
  let l2 := l1 ++ ppmEnumEntries .currentShapeType 2 PpmExt.shapeType m.currentShapeType
  let l3 := l2 ++ ppmOptEntries .roundRectangle 3 PpmExt.roundRect m.roundRectangle
  let l4 := l3 ++ ppmOptEntries .uuid 14 PpmExt.uuid m.roundRectangleSessionId
  let l5 := l4 ++ ppmOptEntries .uuid 15 PpmExt.uuid m.roundRectangleValueId
  let l6 := l5 ++ ppmEnumEntries .darkThemeConfig 4 PpmExt.darkTheme m.darkThemeConfig
  let l7 := l6 ++ [PpmEncodedEntry.tagVal .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings))]
  let l8 := l7 ++ ppmBoolEntries 6 m.disableAgsl
  let l9 := l8 ++ ppmBoolEntries 7 m.disableOpengl
  let l10 := l9 ++ ppmBoolEntries 8 m.doNotKeepProcess
  let l11 := l10 ++ ppmEnumEntries .toolConfig 9 PpmExt.toolConfig m.touchToolConfig
  let l12 := l11 ++ ppmEnumEntries .toolConfig 10 PpmExt.toolConfig m.stylusToolConfig
  let l13 := l12 ++ ppmEnumEntries .toolConfig 11 PpmExt.toolConfig m.mouseToolConfig
  let l14 := l13 ++ ppmBoolEntries 12 m.completedClipboardWatchingOnboarding
  let l15 := l14 ++ ppmBoolEntries 13 m.enableClipboardWatching
  let l16 := l15 ++ ppmBoolEntries 16 m.synchronizePatternCollectionsOnMeteredNetwork
  let l17 := l16 ++ ppmOptEntries .dateTimePeriod 17 PpmExt.period m.patternCollectionsSynchronizationPeriod
  let l18 := l17 ++ ppmOptEntries .uuid 18 PpmExt.uuid m.patternCollectionsSynchronizationPeriodSessionId
  let l19 := l18 ++ ppmOptEntries .uuid 19 PpmExt.uuid m.patternCollectionsSynchronizationPeriodValueId
  let l20 := l19 ++ ppmBoolEntries 20 m.enableWindowShapeClipping
  let l21 := l20 ++ ppmOptEntries .dateTimePeriod 21 PpmExt.period m.cellStatePruningPeriod
  let l22 := l21 ++ ppmOptEntries .uuid 22 PpmExt.uuid m.cellStatePruningPeriodSessionId
  let l23 := l22 ++ ppmOptEntries .uuid 23 PpmExt.uuid m.cellStatePruningPeriodValueId
  l23 ++ [PpmEncodedEntry.unknownBytes m.unknownFields]

def ppmReverseEncodeEntries (m : PpmModel) : List PpmEncodedEntry :=
  let l1 : List PpmEncodedEntry := [PpmEncodedEntry.unknownBytes m.unknownFields]
  let l2 := l1 ++ ppmOptEntries .uuid 23 PpmExt.uuid m.cellStatePruningPeriodValueId
  let l3 := l2 ++ ppmOptEntries .uuid 22 PpmExt.uuid m.cellStatePruningPeriodSessionId
  let l4 := l3 ++ ppmOptEntries .dateTimePeriod 21 PpmExt.period m.cellStatePruningPeriod
  let l5 := l4 ++ ppmBoolEntries 20 m.enableWindowShapeClipping
  let l6 := l5 ++ ppmOptEntries .uuid 19 PpmExt.uuid m.patternCollectionsSynchronizationPeriodValueId
  let l7 := l6 ++ ppmOptEntries .uuid 18 PpmExt.uuid m.patternCollectionsSynchronizationPeriodSessionId
  let l8 := l7 ++ ppmOptEntries .dateTimePeriod 17 PpmExt.period m.patternCollectionsSynchronizationPeriod
  let l9 := l8 ++ ppmBoolEntries 16 m.synchronizePatternCollectionsOnMeteredNetwork
  let l10 := l9 ++ ppmBoolEntries 13 m.enableClipboardWatching
  let l11 := l10 ++ ppmBoolEntries 12 m.completedClipboardWatchingOnboarding
  let l12 := l11 ++ ppmEnumEntries .toolConfig 11 PpmExt.toolConfig m.mouseToolConfig
  let l13 := l12 ++ ppmEnumEntries .toolConfig 10 PpmExt.toolConfig m.stylusToolConfig
  let l14 := l13 ++ ppmEnumEntries .toolConfig 9 PpmExt.toolConfig m.touchToolConfig
  let l15 := l14 ++ ppmBoolEntries 8 m.doNotKeepProcess
  let l16 := l15 ++ ppmBoolEntries 7 m.disableOpengl
  let l17 := l16 ++ ppmBoolEntries 6 m.disableAgsl
  let l18 := l17 ++ [PpmEncodedEntry.tagVal .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings))]
  let l19 := l18 ++ ppmEnumEntries .darkThemeConfig 4 PpmExt.darkTheme m.darkThemeConfig
  let l20 := l19 ++ ppmOptEntries .uuid 15 PpmExt.uuid m.roundRectangleValueId
  let l21 := l20 ++ ppmOptEntries .uuid 14 PpmExt.uuid m.roundRectangleSessionId
  let l22 := l21 ++ ppmOptEntries .roundRectangle 3 PpmExt.roundRect m.roundRectangle
  let l23 := l22 ++ ppmEnumEntries .currentShapeType 2 PpmExt.shapeType m.currentShapeType
  l23 ++ ppmEnumEntries .algorithm 1 PpmExt.alg m.algorithm

private theorem ppmStep_encode_enum {oracle : PpmOracle} {prog : List JvmInstr}
    {writerExt : PpmExt} {encDesc : String}
    {fuel minFuel pc pc' valueAddr : Nat}
    {getter getterDesc field enumCls unkField fieldDesc : String} {kind : PpmAdapterKind} {tag : UInt32}
    {id : Nat} {wrap : Nat → PpmExt} {locs : Nat → PpmVal}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {log : List PpmEncodedEntry}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 10 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 2 :: .invokevirtual ppmClsProto getter getterDesc ::
      .getstatic enumCls unkField fieldDesc :: .if_acmpeq pc' ::
      .getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .iconst tag :: .aload 2 :: .invokevirtual ppmClsProto getter getterDesc ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc :: rest)
    (hl1 : locs 1 = .ext writerExt)
    (hl2 : locs 2 = .heapRef valueAddr)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresUnk : (ppmBaseHooks oracle).resolveStatic ⟨pc + 2, [.ext (wrap id)], locs, jh, { hp with writerLog := log }⟩ enumCls unkField fieldDesc = some (.ext (wrap 0)))
    (hresAd : (ppmBaseHooks oracle).resolveStatic ⟨pc + 4, [], locs, jh, { hp with writerLog := log }⟩ enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some (.ext (wrap id)))
    (hmatch : ∀ p s, ppmBaseStepInvokeVirtual oracle ⟨p, .heapRef valueAddr :: s, locs, jh, { hp with writerLog := log }⟩ ppmClsProto getter getterDesc =
      match ppmReadProtoField jh valueAddr field with
      | some w => .inl (some ⟨p + 1, w :: s, locs, jh, { hp with writerLog := log }⟩)
      | none => .inr none)
    (henc : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc)
      ⟨pc + 9, [.ext (wrap id), .i32 tag, .ext writerExt, .ext (.adapter kind)], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 10, [], locs, jh, { hp with writerLog := log ++ [.tagVal kind tag (.ext (wrap id))] }⟩))
    (hinj : ∀ a b, wrap a = wrap b → a = b)
    (hpc : pc + 10 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], locs, jh, { hp with writerLog := log ++ ppmEnumEntries kind tag wrap id }⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, { hp with writerLog := log }⟩ = some res := by
  subst hpc
  have hd' : prog.drop (pc + 10) = rest := ppmDrop_advance hdrop (k := 10) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hg1 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 1) [])
  have hstUnk : Jvm.stepInstr (ppmBaseHooks oracle) (.getstatic enumCls unkField fieldDesc)
      ⟨pc + 2, [.ext (wrap id)], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 3, [.ext (wrap 0), .ext (wrap id)], locs, jh, { hp with writerLog := log }⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hstat enumCls unkField, hresUnk]
  rw [show k + (minFuel + 10) = (k + minFuel + 9) + 1 by omega, ppmStep_aload (ppmDrop_get0 hdrop) hl2]
  rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hg1]
  rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 2) rfl) rfl hstUnk]
  by_cases hid : id = 0
  · subst hid
    have href : Jvm.JvmVal.refEq? (ppmBaseHooks oracle).beqRefExt (.ext (wrap 0)) (.ext (wrap 0))
        (ppmBaseHooks oracle).extDisjointFromHeap = some true := by
      change some (decide (wrap 0 = wrap 0)) = some true; simp
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega,
      ppmRunRes_step_if_acmpeq_true (ppmDrop_get_k hdrop (k := 3) rfl) href]
    have hlog : log ++ ppmEnumEntries kind tag wrap 0 = log := by simp [ppmEnumEntries]
    rw [← hlog]; exact hcont (k + minFuel + 6) (by omega) hd'
  · have href : Jvm.JvmVal.refEq? (ppmBaseHooks oracle).beqRefExt (.ext (wrap id)) (.ext (wrap 0))
        (ppmBaseHooks oracle).extDisjointFromHeap = some false := by
      change some (decide (wrap id = wrap 0)) = some false
      have hne : wrap id ≠ wrap 0 := fun h => hid (hinj _ _ h)
      simp [hne]
    have hstAd : Jvm.stepInstr (ppmBaseHooks oracle) (.getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨pc + 4, [], locs, jh, { hp with writerLog := log }⟩ =
        .inl (some ⟨pc + 5, [.ext (.adapter kind)], locs, jh, { hp with writerLog := log }⟩) := by
      unfold Jvm.stepInstr; dsimp only; rw [hstat enumCls "ADAPTER", hresAd]
    have hg2 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 8) [.i32 tag, .ext writerExt, .ext (.adapter kind)])
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega,
      ppmRunRes_step_if_acmpeq_false (ppmDrop_get_k hdrop (k := 3) rfl) href]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 4) rfl) rfl hstAd]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 5) rfl) hl1]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmStep_iconst (ppmDrop_get_k hdrop (k := 6) rfl)]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 7) rfl) hl2]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 8) rfl) rfl hg2]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 9) rfl) rfl henc]
    have hlog : ppmEnumEntries kind tag wrap id = [.tagVal kind tag (.ext (wrap id))] := by simp [ppmEnumEntries, hid]
    rw [← hlog]; exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_encode_nullable {oracle : PpmOracle} {prog : List JvmInstr}
    {writerExt : PpmExt} {encDesc : String}
    {fuel minFuel pc pc' valueAddr : Nat}
    {getter desc field msgCls : String} {kind : PpmAdapterKind} {tag : UInt32}
    {opt : Option Nat} {wrap : Nat → PpmExt} {optVal : PpmVal} {locs : Nat → PpmVal}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {log : List PpmEncodedEntry}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 9 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 2 :: .invokevirtual ppmClsProto getter desc :: .ifnull pc' ::
      .getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .iconst tag :: .aload 2 :: .invokevirtual ppmClsProto getter desc ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc :: rest)
    (hl1 : locs 1 = .ext writerExt)
    (hl2 : locs 2 = .heapRef valueAddr)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresAd : (ppmBaseHooks oracle).resolveStatic ⟨pc + 3, [], locs, jh, { hp with writerLog := log }⟩ msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some optVal)
    (hoptVal : optVal = match opt with | none => .null | some id => .ext (wrap id))
    (hmatch : ∀ p s, ppmBaseStepInvokeVirtual oracle ⟨p, .heapRef valueAddr :: s, locs, jh, { hp with writerLog := log }⟩ ppmClsProto getter desc =
      match ppmReadProtoField jh valueAddr field with
      | some w => .inl (some ⟨p + 1, w :: s, locs, jh, { hp with writerLog := log }⟩)
      | none => .inr none)
    (henc : ∀ id, Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc)
      ⟨pc + 8, [.ext (wrap id), .i32 tag, .ext writerExt, .ext (.adapter kind)], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 9, [], locs, jh, { hp with writerLog := log ++ [.tagVal kind tag (.ext (wrap id))] }⟩))
    (hpc : pc + 9 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], locs, jh, { hp with writerLog := log ++ ppmOptEntries kind tag wrap opt }⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, { hp with writerLog := log }⟩ = some res := by
  subst hpc; subst hoptVal
  have hd' : prog.drop (pc + 9) = rest := ppmDrop_advance hdrop (k := 9) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hg1 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 1) [])
  rw [show k + (minFuel + 9) = (k + minFuel + 8) + 1 by omega, ppmStep_aload (ppmDrop_get0 hdrop) hl2]
  rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hg1]
  cases opt with
  | none =>
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_ifnull_true (ppmDrop_get_k hdrop (k := 2) rfl)]
    have hlog : log ++ ppmOptEntries kind tag wrap none = log := by simp [ppmOptEntries]
    rw [← hlog]; exact hcont (k + minFuel + 6) (by omega) hd'
  | some id =>
    have hstAd : Jvm.stepInstr (ppmBaseHooks oracle) (.getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨pc + 3, [], locs, jh, { hp with writerLog := log }⟩ =
        .inl (some ⟨pc + 4, [.ext (.adapter kind)], locs, jh, { hp with writerLog := log }⟩) := by
      unfold Jvm.stepInstr; dsimp only; rw [hstat msgCls "ADAPTER", hresAd]
    have hg2 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 7) [.i32 tag, .ext writerExt, .ext (.adapter kind)])
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_ifnull_false (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 3) rfl) rfl hstAd]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 4) rfl) hl1]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmStep_iconst (ppmDrop_get_k hdrop (k := 5) rfl)]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 6) rfl) hl2]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 7) rfl) rfl hg2]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 8) rfl) rfl (henc id)]
    exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_encode_bool {oracle : PpmOracle} {prog : List JvmInstr}
    {writerExt : PpmExt} {encDesc : String}
    {fuel minFuel pc pc' valueAddr : Nat}
    {getter field : String} {tag : UInt32} {b : Bool} {locs : Nat → PpmVal}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {log : List PpmEncodedEntry}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 10 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 2 :: .invokevirtual ppmClsProto getter "()Z" :: .ifeq pc' ::
      .getstatic "com/squareup/wire/ProtoAdapter" "BOOL" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .iconst tag :: .aload 2 :: .invokevirtual ppmClsProto getter "()Z" ::
      .invokestatic "java/lang/Boolean" "valueOf" "(Z)Ljava/lang/Boolean;" ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc :: rest)
    (hl1 : locs 1 = .ext writerExt)
    (hl2 : locs 2 = .heapRef valueAddr)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some (.i32 (ppmBoolToI32 b)))
    (hmatch : ∀ p s, ppmBaseStepInvokeVirtual oracle ⟨p, .heapRef valueAddr :: s, locs, jh, { hp with writerLog := log }⟩ ppmClsProto getter "()Z" =
      match ppmReadProtoField jh valueAddr field with
      | some w => .inl (some ⟨p + 1, w :: s, locs, jh, { hp with writerLog := log }⟩)
      | none => .inr none)
    (henc : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc)
      ⟨pc + 9, [.boxedBool true, .i32 tag, .ext writerExt, .ext (.adapter .bool)], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 10, [], locs, jh, { hp with writerLog := log ++ [.tagVal .bool tag (.boxedBool true)] }⟩))
    (hpc : pc + 10 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], locs, jh, { hp with writerLog := log ++ ppmBoolEntries tag b }⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, { hp with writerLog := log }⟩ = some res := by
  subst hpc
  have hd' : prog.drop (pc + 10) = rest := ppmDrop_advance hdrop (k := 10) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hg1 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 1) [])
  rw [show k + (minFuel + 10) = (k + minFuel + 9) + 1 by omega, ppmStep_aload (ppmDrop_get0 hdrop) hl2]
  rw [show k + minFuel + 9 = (k + minFuel + 8) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hg1]
  cases b with
  | false =>
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_ifeq_zero (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    have hlog : log ++ ppmBoolEntries tag false = log := by simp [ppmBoolEntries]
    rw [← hlog]; exact hcont (k + minFuel + 7) (by omega) hd'
  | true =>
    have hstBool : Jvm.stepInstr (ppmBaseHooks oracle)
        (.getstatic "com/squareup/wire/ProtoAdapter" "BOOL" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨pc + 3, [], locs, jh, { hp with writerLog := log }⟩ =
        .inl (some ⟨pc + 4, [.ext (.adapter .bool)], locs, jh, { hp with writerLog := log }⟩) := by
      unfold Jvm.stepInstr; simp only [hstat "com/squareup/wire/ProtoAdapter" "BOOL"]; rfl
    have hg2 := ppmStep_base_protoGetter hget hfind (hmatch (pc + 7) [.i32 tag, .ext writerExt, .ext (.adapter .bool)])
    rw [show k + minFuel + 8 = (k + minFuel + 7) + 1 by omega, ppmRunRes_step_ifeq_nonzero (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    rw [show k + minFuel + 7 = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 3) rfl) rfl hstBool]
    rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 4) rfl) hl1]
    rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmStep_iconst (ppmDrop_get_k hdrop (k := 5) rfl)]
    rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 6) rfl) hl2]
    rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 7) rfl) rfl hg2]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 8) rfl) rfl ppmStep_base_boolValueOf_true]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 9) rfl) rfl henc]
    exact hcont (k + minFuel) (by omega) hd'

private theorem ppmStep_encode_qa {oracle : PpmOracle} {prog : List JvmInstr}
    {writerExt : PpmExt} {encDesc : String}
    {fuel minFuel pc pc' valueAddr : Nat} {locs : Nat → PpmVal}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {log : List PpmEncodedEntry}
    {res : PpmVal × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 7 ≤ fuel)
    (hdrop : prog.drop pc =
      .getstatic "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "asPacked" "()Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .iconst 5 :: .aload 2 ::
      .invokevirtual ppmClsProto "getQuick_access_settings" "()Ljava/util/List;" ::
      .invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc :: rest)
    (hl1 : locs 1 = .ext writerExt)
    (hl2 : locs 2 = .heapRef valueAddr)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (henc : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "encodeWithTag" encDesc)
      ⟨pc + 6, [.ext (.qaList m.quickAccessSettings), .i32 5, .ext writerExt, .ext (.adapter .quickAccessPacked)], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 7, [], locs, jh, { hp with writerLog := log ++ [.tagVal .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings))] }⟩))
    (hpc : pc + 7 = pc')
    (hcont : ∀ f, minFuel ≤ f → prog.drop pc' = rest →
      Jvm.runJvmRes (ppmBaseHooks oracle) f prog
        ⟨pc', [], locs, jh, { hp with writerLog := log ++ [.tagVal .quickAccessPacked 5 (.ext (.qaList m.quickAccessSettings))] }⟩ = some res) :
    Jvm.runJvmRes (ppmBaseHooks oracle) fuel prog ⟨pc, [], locs, jh, { hp with writerLog := log }⟩ = some res := by
  subst hpc
  have hd' : prog.drop (pc + 7) = rest := ppmDrop_advance hdrop (k := 7) rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hstAd : Jvm.stepInstr (ppmBaseHooks oracle)
      (.getstatic "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨pc, [], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 1, [.ext (.adapter .quickAccess)], locs, jh, { hp with writerLog := log }⟩) := by
    unfold Jvm.stepInstr; simp only [hstat _ _]; rfl
  have hpack : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "asPacked" "()Lcom/squareup/wire/ProtoAdapter;")
      ⟨pc + 1, [.ext (.adapter .quickAccess)], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨pc + 2, [.ext (.adapter .quickAccessPacked)], locs, jh, { hp with writerLog := log }⟩) := rfl
  have hgQa := ppmStep_base_protoGetter (oracle := oracle) hget (field := "quick_access_settings")
    (v := .ext (.qaList m.quickAccessSettings)) rfl
    (getter := "getQuick_access_settings") (desc := "()Ljava/util/List;")
    (pc := pc + 5) (rest := [.i32 5, .ext writerExt, .ext (.adapter .quickAccessPacked)])
    (locs := locs) (hp := { hp with writerLog := log }) rfl
  rw [show k + (minFuel + 7) = (k + minFuel + 6) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get0 hdrop) rfl hstAd]
  rw [show k + minFuel + 6 = (k + minFuel + 5) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hpack]
  rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 2) rfl) hl1]
  rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmStep_iconst (ppmDrop_get_k hdrop (k := 3) rfl)]
  rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmStep_aload (ppmDrop_get_k hdrop (k := 4) rfl) hl2]
  rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 5) rfl) rfl hgQa]
  rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 6) rfl) rfl henc]
  exact hcont (k + minFuel) (by omega) hd'

private theorem ppmEncode_run (oracle : PpmOracle) (selfVal : PpmVal) (valueAddr : Nat)
    (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    Jvm.runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_prog
      (ppmInitState [(0, selfVal), (1, .ext .protoWriter), (2, .heapRef valueAddr)] jh hp) =
    some (.unit, ⟨228, [],
      (ppmInitState [(0, selfVal), (1, .ext .protoWriter), (2, .heapRef valueAddr)] jh hp).locals,
      jh, { hp with writerLog := hp.writerLog ++ ppmEncodeEntries m }⟩) := by
  let locs := (ppmInitState [(0, selfVal), (1, .ext .protoWriter), (2, .heapRef valueAddr)] jh hp).locals
  have hl1 : locs 1 = .ext .protoWriter := rfl
  have hl2 : locs 2 = .heapRef valueAddr := rfl
  change Jvm.runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_prog
    ⟨0, [], locs, jh, { hp with writerLog := hp.writerLog }⟩ = _
  rw [ppmStep_aload (fuel := 239) rfl hl1]
  rw [ppmStep_ldcStr (fuel := 238) rfl]
  rw [ppmStep_checkNotNullParam (fuel := 237) rfl rfl]
  rw [ppmStep_aload (fuel := 236) rfl hl2]
  rw [ppmStep_ldcStr (fuel := 235) rfl]
  rw [ppmStep_checkNotNullParam (fuel := 234) rfl rfl]
  have hd6 : PreferencesProto_Companion_ADAPTER_1_encode_prog.drop 6 =
      PreferencesProto_Companion_ADAPTER_1_encode_prog.drop 6 := rfl
  conv at hd6 => rhs; dsimp only [PreferencesProto_Companion_ADAPTER_1_encode_prog, List.drop]
  refine ppmStep_encode_enum (minFuel := 224) (pc' := 16) (kind := .algorithm) (tag := 1) (wrap := PpmExt.alg)
    (Nat.le_refl _) hd6 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd (fun _ _ h => PpmExt.alg.inj h) rfl ?_; intro f1 hf1 hd1
  refine ppmStep_encode_enum (minFuel := 214) (pc' := 26) (kind := .currentShapeType) (tag := 2) (wrap := PpmExt.shapeType)
    hf1 hd1 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd (fun _ _ h => PpmExt.shapeType.inj h) rfl ?_; intro f2 hf2 hd2
  refine ppmStep_encode_nullable (minFuel := 205) (pc' := 35) (kind := .roundRectangle) (tag := 3) (opt := m.roundRectangle) (wrap := PpmExt.roundRect)
    hf2 hd2 hl1 hl2 hstat rfl hget rfl (ppmOptRoundRectVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f3 hf3 hd3
  refine ppmStep_encode_nullable (minFuel := 196) (pc' := 44) (kind := .uuid) (tag := 14) (opt := m.roundRectangleSessionId) (wrap := PpmExt.uuid)
    hf3 hd3 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f4 hf4 hd4
  refine ppmStep_encode_nullable (minFuel := 187) (pc' := 53) (kind := .uuid) (tag := 15) (opt := m.roundRectangleValueId) (wrap := PpmExt.uuid)
    hf4 hd4 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f5 hf5 hd5
  refine ppmStep_encode_enum (minFuel := 177) (pc' := 63) (kind := .darkThemeConfig) (tag := 4) (wrap := PpmExt.darkTheme)
    hf5 hd5 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd (fun _ _ h => PpmExt.darkTheme.inj h) rfl ?_; intro f6 hf6 hd6'
  refine ppmStep_encode_qa (minFuel := 170) (pc' := 70) hf6 hd6' hl1 hl2 hstat hget ppmStep_base_encodeWithTag_fwd rfl ?_; intro f7 hf7 hd7
  refine ppmStep_encode_bool (minFuel := 160) (pc' := 80) (tag := 6) hf7 hd7 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd rfl ?_; intro f8 hf8 hd8
  refine ppmStep_encode_bool (minFuel := 150) (pc' := 90) (tag := 7) hf8 hd8 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd rfl ?_; intro f9 hf9 hd9
  refine ppmStep_encode_bool (minFuel := 140) (pc' := 100) (tag := 8) hf9 hd9 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd rfl ?_; intro f10 hf10 hd10
  refine ppmStep_encode_enum (minFuel := 130) (pc' := 110) (kind := .toolConfig) (tag := 9) (wrap := PpmExt.toolConfig)
    hf10 hd10 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f11 hf11 hd11
  refine ppmStep_encode_enum (minFuel := 120) (pc' := 120) (kind := .toolConfig) (tag := 10) (wrap := PpmExt.toolConfig)
    hf11 hd11 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f12 hf12 hd12
  refine ppmStep_encode_enum (minFuel := 110) (pc' := 130) (kind := .toolConfig) (tag := 11) (wrap := PpmExt.toolConfig)
    hf12 hd12 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f13 hf13 hd13
  refine ppmStep_encode_bool (minFuel := 100) (pc' := 140) (tag := 12) hf13 hd13 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd rfl ?_; intro f14 hf14 hd14
  refine ppmStep_encode_bool (minFuel := 90) (pc' := 150) (tag := 13) hf14 hd14 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd rfl ?_; intro f15 hf15 hd15
  refine ppmStep_encode_bool (minFuel := 80) (pc' := 160) (tag := 16) hf15 hd15 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd rfl ?_; intro f16 hf16 hd16
  refine ppmStep_encode_nullable (minFuel := 71) (pc' := 169) (kind := .dateTimePeriod) (tag := 17)
    (opt := m.patternCollectionsSynchronizationPeriod) (wrap := PpmExt.period)
    hf16 hd16 hl1 hl2 hstat rfl hget rfl (ppmOptPeriodVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f17 hf17 hd17
  refine ppmStep_encode_nullable (minFuel := 62) (pc' := 178) (kind := .uuid) (tag := 18)
    (opt := m.patternCollectionsSynchronizationPeriodSessionId) (wrap := PpmExt.uuid)
    hf17 hd17 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f18 hf18 hd18
  refine ppmStep_encode_nullable (minFuel := 53) (pc' := 187) (kind := .uuid) (tag := 19)
    (opt := m.patternCollectionsSynchronizationPeriodValueId) (wrap := PpmExt.uuid)
    hf18 hd18 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f19 hf19 hd19
  refine ppmStep_encode_bool (minFuel := 43) (pc' := 197) (tag := 20) hf19 hd19 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_fwd rfl ?_; intro f20 hf20 hd20
  refine ppmStep_encode_nullable (minFuel := 34) (pc' := 206) (kind := .dateTimePeriod) (tag := 21)
    (opt := m.cellStatePruningPeriod) (wrap := PpmExt.period)
    hf20 hd20 hl1 hl2 hstat rfl hget rfl (ppmOptPeriodVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f21 hf21 hd21
  refine ppmStep_encode_nullable (minFuel := 25) (pc' := 215) (kind := .uuid) (tag := 22)
    (opt := m.cellStatePruningPeriodSessionId) (wrap := PpmExt.uuid)
    hf21 hd21 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f22 hf22 hd22
  refine ppmStep_encode_nullable (minFuel := 16) (pc' := 224) (kind := .uuid) (tag := 23)
    (opt := m.cellStatePruningPeriodValueId) (wrap := PpmExt.uuid)
    hf22 hd22 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_fwd) rfl ?_; intro f23 hf23 hd23
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf23
  have hunk : ∀ log, Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;")
      ⟨226, [.heapRef valueAddr, .ext .protoWriter], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨227, [.ext (.byteString m.unknownFields), .ext .protoWriter], locs, jh, { hp with writerLog := log }⟩) :=
    fun log => ppmStep_base_protoGetter (oracle := oracle) hget (field := "unknownFields")
      (v := .ext (.byteString m.unknownFields)) rfl
      (getter := "unknownFields") (desc := "()Lokio/ByteString;")
      (pc := 226) (rest := [.ext .protoWriter]) (locs := locs) (hp := { hp with writerLog := log }) rfl
  have hwb : ∀ log, Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoWriter" "writeBytes" "(Lokio/ByteString;)V")
      ⟨227, [.ext (.byteString m.unknownFields), .ext .protoWriter], locs, jh, { hp with writerLog := log }⟩ =
      .inl (some ⟨228, [], locs, jh, { hp with writerLog := log ++ [.unknownBytes m.unknownFields] }⟩) := fun _ => rfl
  rw [ppmStep_aload (fuel := rem + 15) (ppmDrop_get0 hd23) hl1]
  rw [ppmStep_aload (fuel := rem + 14) (ppmDrop_get_k hd23 (k := 1) rfl) hl2]
  rw [ppmRunRes_step_inl (fuel := rem + 13) (ppmDrop_get_k hd23 (k := 2) rfl) rfl (hunk _)]
  rw [ppmRunRes_step_inl (fuel := rem + 12) (ppmDrop_get_k hd23 (k := 3) rfl) rfl (hwb _)]
  rw [ppmRunRes_step_inr (fuel := rem + 11) (instr := .vreturn) (ppmDrop_get_k hd23 (k := 4) rfl) rfl rfl]
  refine congrArg (fun (l : List PpmEncodedEntry) =>
      some ((Jvm.JvmVal.unit : PpmVal), (⟨228, [], locs, jh, { hp with writerLog := l }⟩ : PpmState))) ?_
  unfold ppmEncodeEntries; simp only [List.append_assoc]

theorem preferencesProto_companion_adapter_encode_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_prog
        (ppmInitState [(0, selfVal), (1, .ext .protoWriter), (2, .heapRef valueAddr)] jh hp) =
        some (.unit, endSt) ∧
      endSt.heap.writerLog = hp.writerLog ++ ppmEncodeEntries m :=
  ⟨_, ppmEncode_run oracle selfVal valueAddr m ch jh hp hget hstat, rfl⟩

private theorem ppmEncode1_run (oracle : PpmOracle) (selfVal : PpmVal) (valueAddr : Nat)
    (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    Jvm.runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_1_prog
      (ppmInitState [(0, selfVal), (1, .ext .reverseProtoWriter), (2, .heapRef valueAddr)] jh hp) =
    some (.unit, ⟨228, [],
      (ppmInitState [(0, selfVal), (1, .ext .reverseProtoWriter), (2, .heapRef valueAddr)] jh hp).locals,
      jh, { hp with writerLog := hp.writerLog ++ ppmReverseEncodeEntries m }⟩) := by
  let locs := (ppmInitState [(0, selfVal), (1, .ext .reverseProtoWriter), (2, .heapRef valueAddr)] jh hp).locals
  have hl1 : locs 1 = .ext .reverseProtoWriter := rfl
  have hl2 : locs 2 = .heapRef valueAddr := rfl
  have hunk := ppmStep_base_protoGetter (oracle := oracle) hget (field := "unknownFields")
    (v := .ext (.byteString m.unknownFields)) rfl
    (getter := "unknownFields") (desc := "()Lokio/ByteString;")
    (pc := 8) (rest := [.ext .reverseProtoWriter]) (locs := locs) (hp := hp) rfl
  change Jvm.runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_1_prog
    ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 239) rfl hl1]
  rw [ppmStep_ldcStr (fuel := 238) rfl]
  rw [ppmStep_checkNotNullParam (fuel := 237) rfl rfl]
  rw [ppmStep_aload (fuel := 236) rfl hl2]
  rw [ppmStep_ldcStr (fuel := 235) rfl]
  rw [ppmStep_checkNotNullParam (fuel := 234) rfl rfl]
  rw [ppmStep_aload (fuel := 233) rfl hl1]
  rw [ppmStep_aload (fuel := 232) rfl hl2]
  rw [ppmRunRes_step_inl (fuel := 231) (instr := .invokevirtual ppmClsProto "unknownFields" "()Lokio/ByteString;") rfl rfl hunk]
  rw [ppmRunRes_step_inl (fuel := 230) (instr := .invokevirtual "com/squareup/wire/ReverseProtoWriter" "writeBytes" "(Lokio/ByteString;)V")
    (st' := ⟨10, [], locs, jh, { hp with writerLog := hp.writerLog ++ [.unknownBytes m.unknownFields] }⟩) rfl rfl rfl]
  have hd10 : PreferencesProto_Companion_ADAPTER_1_encode_1_prog.drop 10 =
      PreferencesProto_Companion_ADAPTER_1_encode_1_prog.drop 10 := rfl
  conv at hd10 => rhs; dsimp only [PreferencesProto_Companion_ADAPTER_1_encode_1_prog, List.drop]
  refine ppmStep_encode_nullable (minFuel := 221) (pc' := 19) (kind := .uuid) (tag := 23)
    (opt := m.cellStatePruningPeriodValueId) (wrap := PpmExt.uuid)
    (Nat.le_refl _) hd10 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f1 hf1 hd1
  refine ppmStep_encode_nullable (minFuel := 212) (pc' := 28) (kind := .uuid) (tag := 22)
    (opt := m.cellStatePruningPeriodSessionId) (wrap := PpmExt.uuid)
    hf1 hd1 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f2 hf2 hd2
  refine ppmStep_encode_nullable (minFuel := 203) (pc' := 37) (kind := .dateTimePeriod) (tag := 21)
    (opt := m.cellStatePruningPeriod) (wrap := PpmExt.period)
    hf2 hd2 hl1 hl2 hstat rfl hget rfl (ppmOptPeriodVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f3 hf3 hd3
  refine ppmStep_encode_bool (minFuel := 193) (pc' := 47) (tag := 20) hf3 hd3 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev rfl ?_; intro f4 hf4 hd4
  refine ppmStep_encode_nullable (minFuel := 184) (pc' := 56) (kind := .uuid) (tag := 19)
    (opt := m.patternCollectionsSynchronizationPeriodValueId) (wrap := PpmExt.uuid)
    hf4 hd4 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f5 hf5 hd5
  refine ppmStep_encode_nullable (minFuel := 175) (pc' := 65) (kind := .uuid) (tag := 18)
    (opt := m.patternCollectionsSynchronizationPeriodSessionId) (wrap := PpmExt.uuid)
    hf5 hd5 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f6 hf6 hd6
  refine ppmStep_encode_nullable (minFuel := 166) (pc' := 74) (kind := .dateTimePeriod) (tag := 17)
    (opt := m.patternCollectionsSynchronizationPeriod) (wrap := PpmExt.period)
    hf6 hd6 hl1 hl2 hstat rfl hget rfl (ppmOptPeriodVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f7 hf7 hd7
  refine ppmStep_encode_bool (minFuel := 156) (pc' := 84) (tag := 16) hf7 hd7 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev rfl ?_; intro f8 hf8 hd8
  refine ppmStep_encode_bool (minFuel := 146) (pc' := 94) (tag := 13) hf8 hd8 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev rfl ?_; intro f9 hf9 hd9
  refine ppmStep_encode_bool (minFuel := 136) (pc' := 104) (tag := 12) hf9 hd9 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev rfl ?_; intro f10 hf10 hd10'
  refine ppmStep_encode_enum (minFuel := 126) (pc' := 114) (kind := .toolConfig) (tag := 11) (wrap := PpmExt.toolConfig)
    hf10 hd10' hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f11 hf11 hd11
  refine ppmStep_encode_enum (minFuel := 116) (pc' := 124) (kind := .toolConfig) (tag := 10) (wrap := PpmExt.toolConfig)
    hf11 hd11 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f12 hf12 hd12
  refine ppmStep_encode_enum (minFuel := 106) (pc' := 134) (kind := .toolConfig) (tag := 9) (wrap := PpmExt.toolConfig)
    hf12 hd12 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev (fun _ _ h => PpmExt.toolConfig.inj h) rfl ?_; intro f13 hf13 hd13
  refine ppmStep_encode_bool (minFuel := 96) (pc' := 144) (tag := 8) hf13 hd13 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev rfl ?_; intro f14 hf14 hd14
  refine ppmStep_encode_bool (minFuel := 86) (pc' := 154) (tag := 7) hf14 hd14 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev rfl ?_; intro f15 hf15 hd15
  refine ppmStep_encode_bool (minFuel := 76) (pc' := 164) (tag := 6) hf15 hd15 hl1 hl2 hstat hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev rfl ?_; intro f16 hf16 hd16
  refine ppmStep_encode_qa (minFuel := 69) (pc' := 171) hf16 hd16 hl1 hl2 hstat hget ppmStep_base_encodeWithTag_rev rfl ?_; intro f17 hf17 hd17
  refine ppmStep_encode_enum (minFuel := 59) (pc' := 181) (kind := .darkThemeConfig) (tag := 4) (wrap := PpmExt.darkTheme)
    hf17 hd17 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev (fun _ _ h => PpmExt.darkTheme.inj h) rfl ?_; intro f18 hf18 hd18
  refine ppmStep_encode_nullable (minFuel := 50) (pc' := 190) (kind := .uuid) (tag := 15)
    (opt := m.roundRectangleValueId) (wrap := PpmExt.uuid)
    hf18 hd18 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f19 hf19 hd19
  refine ppmStep_encode_nullable (minFuel := 41) (pc' := 199) (kind := .uuid) (tag := 14)
    (opt := m.roundRectangleSessionId) (wrap := PpmExt.uuid)
    hf19 hd19 hl1 hl2 hstat rfl hget rfl (ppmOptUuidVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f20 hf20 hd20
  refine ppmStep_encode_nullable (minFuel := 32) (pc' := 208) (kind := .roundRectangle) (tag := 3)
    (opt := m.roundRectangle) (wrap := PpmExt.roundRect)
    hf20 hd20 hl1 hl2 hstat rfl hget rfl (ppmOptRoundRectVal_eq _) (fun _ _ => rfl) (fun _ => ppmStep_base_encodeWithTag_rev) rfl ?_; intro f21 hf21 hd21
  refine ppmStep_encode_enum (minFuel := 22) (pc' := 218) (kind := .currentShapeType) (tag := 2) (wrap := PpmExt.shapeType)
    hf21 hd21 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev (fun _ _ h => PpmExt.shapeType.inj h) rfl ?_; intro f22 hf22 hd22
  refine ppmStep_encode_enum (minFuel := 12) (pc' := 228) (kind := .algorithm) (tag := 1) (wrap := PpmExt.alg)
    hf22 hd22 hl1 hl2 hstat rfl rfl hget rfl (fun _ _ => rfl) ppmStep_base_encodeWithTag_rev (fun _ _ h => PpmExt.alg.inj h) rfl ?_; intro f23 hf23 hd23
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le' hf23
  rw [ppmRunRes_step_inr (fuel := rem + 11) (instr := .vreturn) (ppmDrop_get_k hd23 (k := 0) rfl) rfl rfl]
  refine congrArg (fun (l : List PpmEncodedEntry) =>
      some ((Jvm.JvmVal.unit : PpmVal), (⟨228, [], locs, jh, { hp with writerLog := l }⟩ : PpmState))) ?_
  unfold ppmReverseEncodeEntries; simp only [List.append_assoc]

theorem preferencesProto_companion_adapter_encode_1_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    ∃ endSt,
      Jvm.runJvmRes (ppmBaseHooks oracle) 240 PreferencesProto_Companion_ADAPTER_1_encode_1_prog
        (ppmInitState [(0, selfVal), (1, .ext .reverseProtoWriter), (2, .heapRef valueAddr)] jh hp) =
        some (.unit, endSt) ∧
      endSt.heap.writerLog = hp.writerLog ++ ppmReverseEncodeEntries m :=
  ⟨_, ppmEncode1_run oracle selfVal valueAddr m ch jh hp hget hstat, rfl⟩

/-! ### `ADAPTER$1` Bridge Overloads (`encodedSize_1`, `encode_2`, `encode_3` — #41..#43) -/

def ppmAdapterL1StepInvokeVirtual (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  if cls == ppmClsAdapter && method == "encodedSize" &&
      desc == "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)I" then
    ppmDispatchRet 2 280 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_encodedSize_prog st
  else if cls == ppmClsAdapter && method == "encode" &&
      desc == "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V" then
    ppmDispatchVoid 3 240 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_encode_prog st
  else if cls == ppmClsAdapter && method == "encode" &&
      desc == "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V" then
    ppmDispatchVoid 3 240 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_encode_1_prog st
  else ppmBaseStepInvokeVirtual oracle st cls method desc

def ppmAdapterL1Hooks (oracle : PpmOracle) : Jvm.JvmHooks PpmExt PpmHeap :=
  { ppmBaseHooks oracle with stepInvokeVirtual := ppmAdapterL1StepInvokeVirtual oracle }

private theorem ppmStep_adL1_encodedSize (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmAdapterL1Hooks oracle)
      (.invokevirtual ppmClsAdapter "encodedSize"
        "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)I") st =
    ppmDispatchRet 2 280 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_encodedSize_prog st := by
  rw [ppmStep_invokevirtual_adapter]; dsimp only [ppmAdapterL1Hooks]; unfold ppmAdapterL1StepInvokeVirtual
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem ppmStep_adL1_encode (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmAdapterL1Hooks oracle)
      (.invokevirtual ppmClsAdapter "encode"
        "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V") st =
    ppmDispatchVoid 3 240 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_encode_prog st := by
  rw [ppmStep_invokevirtual_adapter]; dsimp only [ppmAdapterL1Hooks]; unfold ppmAdapterL1StepInvokeVirtual
  simp only [show ("encode" == "encodedSize") = false by decide, beq_self_eq_true,
    Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

private theorem ppmStep_adL1_encode1 (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmAdapterL1Hooks oracle)
      (.invokevirtual ppmClsAdapter "encode"
        "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V") st =
    ppmDispatchVoid 3 240 (ppmBaseHooks oracle) PreferencesProto_Companion_ADAPTER_1_encode_1_prog st := by
  rw [ppmStep_invokevirtual_adapter]; dsimp only [ppmAdapterL1Hooks]; unfold ppmAdapterL1StepInvokeVirtual
  simp only [show ("encode" == "encodedSize") = false by decide,
    show ("(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V" ==
          "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V") = false by decide,
    beq_self_eq_true, Bool.and_false, Bool.false_and, Bool.and_self, Bool.false_eq_true, ↓reduceIte]

theorem preferencesProto_companion_adapter_encodedSize_1_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    ∃ endSt,
      Jvm.runJvmRes (ppmAdapterL1Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_encodedSize_1_prog
        (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp) =
        some (.i32 (ppmEncodedSize oracle m), endSt) ∧
      endSt.jvmHeap = jh := by
  let locs := (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp).locals
  have hcast := ppmStep_checkcast_self (ppmAdapterL1Hooks oracle) (pc := 2) (rest := [selfVal]) (locs := locs) (hp := hp) hget
  have hcall : Jvm.stepInstr (ppmAdapterL1Hooks oracle)
      (.invokevirtual ppmClsAdapter "encodedSize"
        "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)I")
      ⟨3, [.heapRef valueAddr, selfVal], locs, jh, hp⟩ =
      .inl (some ⟨4, [.i32 (ppmEncodedSize oracle m)], locs, jh, hp⟩) := by
    rw [ppmStep_adL1_encodedSize]
    apply ppmDispatchRet_eq
    · rfl
    · exact ppmEncodedSize_run oracle selfVal valueAddr m ch jh hp hget hstat
  refine ⟨⟨4, [.i32 (ppmEncodedSize oracle m)], locs, jh, hp⟩, ?_, rfl⟩
  change Jvm.runJvmRes (ppmAdapterL1Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_encodedSize_1_prog
    ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 14) (locs := locs) (v := selfVal) rfl rfl]
  rw [ppmStep_aload (fuel := 13) (locs := locs) (v := .heapRef valueAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 12) (instr := .checkcast ppmClsProto) rfl rfl hcast]
  rw [ppmRunRes_step_inl (fuel := 11)
    (instr := .invokevirtual ppmClsAdapter "encodedSize" "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)I")
    rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 10) (instr := .ireturn) rfl rfl rfl

theorem preferencesProto_companion_adapter_encode_2_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    ∃ endSt,
      Jvm.runJvmRes (ppmAdapterL1Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_encode_2_prog
        (ppmInitState [(0, selfVal), (1, .ext .protoWriter), (2, .heapRef valueAddr)] jh hp) =
        some (.unit, endSt) ∧
      endSt.heap.writerLog = hp.writerLog ++ ppmEncodeEntries m := by
  let locs := (ppmInitState [(0, selfVal), (1, .ext .protoWriter), (2, .heapRef valueAddr)] jh hp).locals
  have hcast := ppmStep_checkcast_self (ppmAdapterL1Hooks oracle) (pc := 3) (rest := [.ext .protoWriter, selfVal]) (locs := locs) (hp := hp) hget
  have hcall : Jvm.stepInstr (ppmAdapterL1Hooks oracle)
      (.invokevirtual ppmClsAdapter "encode"
        "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V")
      ⟨4, [.heapRef valueAddr, .ext .protoWriter, selfVal], locs, jh, hp⟩ =
      .inl (some ⟨5, [], locs, jh, { hp with writerLog := hp.writerLog ++ ppmEncodeEntries m }⟩) := by
    rw [ppmStep_adL1_encode]
    apply ppmDispatchVoid_eq
    · rfl
    · exact ppmEncode_run oracle selfVal valueAddr m ch jh hp hget hstat
  refine ⟨⟨5, [], locs, jh, { hp with writerLog := hp.writerLog ++ ppmEncodeEntries m }⟩, ?_, rfl⟩
  change Jvm.runJvmRes (ppmAdapterL1Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_encode_2_prog
    ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 14) (locs := locs) (v := selfVal) rfl rfl]
  rw [ppmStep_aload (fuel := 13) (locs := locs) (v := .ext .protoWriter) rfl rfl]
  rw [ppmStep_aload (fuel := 12) (locs := locs) (v := .heapRef valueAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 11) (instr := .checkcast ppmClsProto) rfl rfl hcast]
  rw [ppmRunRes_step_inl (fuel := 10)
    (instr := .invokevirtual ppmClsAdapter "encode"
      "(Lcom/squareup/wire/ProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V")
    rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 9) (instr := .vreturn) rfl rfl rfl

theorem preferencesProto_companion_adapter_encode_3_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    ∃ endSt,
      Jvm.runJvmRes (ppmAdapterL1Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_encode_3_prog
        (ppmInitState [(0, selfVal), (1, .ext .reverseProtoWriter), (2, .heapRef valueAddr)] jh hp) =
        some (.unit, endSt) ∧
      endSt.heap.writerLog = hp.writerLog ++ ppmReverseEncodeEntries m := by
  let locs := (ppmInitState [(0, selfVal), (1, .ext .reverseProtoWriter), (2, .heapRef valueAddr)] jh hp).locals
  have hcast := ppmStep_checkcast_self (ppmAdapterL1Hooks oracle) (pc := 3) (rest := [.ext .reverseProtoWriter, selfVal]) (locs := locs) (hp := hp) hget
  have hcall : Jvm.stepInstr (ppmAdapterL1Hooks oracle)
      (.invokevirtual ppmClsAdapter "encode"
        "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V")
      ⟨4, [.heapRef valueAddr, .ext .reverseProtoWriter, selfVal], locs, jh, hp⟩ =
      .inl (some ⟨5, [], locs, jh, { hp with writerLog := hp.writerLog ++ ppmReverseEncodeEntries m }⟩) := by
    rw [ppmStep_adL1_encode1]
    apply ppmDispatchVoid_eq
    · rfl
    · exact ppmEncode1_run oracle selfVal valueAddr m ch jh hp hget hstat
  refine ⟨⟨5, [], locs, jh, { hp with writerLog := hp.writerLog ++ ppmReverseEncodeEntries m }⟩, ?_, rfl⟩
  change Jvm.runJvmRes (ppmAdapterL1Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_encode_3_prog
    ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 14) (locs := locs) (v := selfVal) rfl rfl]
  rw [ppmStep_aload (fuel := 13) (locs := locs) (v := .ext .reverseProtoWriter) rfl rfl]
  rw [ppmStep_aload (fuel := 12) (locs := locs) (v := .heapRef valueAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 11) (instr := .checkcast ppmClsProto) rfl rfl hcast]
  rw [ppmRunRes_step_inl (fuel := 10)
    (instr := .invokevirtual ppmClsAdapter "encode"
      "(Lcom/squareup/wire/ReverseProtoWriter;Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)V")
    rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 9) (instr := .vreturn) rfl rfl rfl

/-! ### Milestone 5A: `ADAPTER$1.redact` (#46) & `redact_1` Bridge (#47) -/

def ppmRedact (oracle : PpmOracle) (m : PpmModel) : PpmModel :=
  { m with
    roundRectangle := m.roundRectangle.map oracle.redactRoundRect
    roundRectangleSessionId := m.roundRectangleSessionId.map oracle.redactUuid
    roundRectangleValueId := m.roundRectangleValueId.map oracle.redactUuid
    patternCollectionsSynchronizationPeriod :=
      m.patternCollectionsSynchronizationPeriod.map oracle.redactPeriod
    patternCollectionsSynchronizationPeriodSessionId :=
      m.patternCollectionsSynchronizationPeriodSessionId.map oracle.redactUuid
    patternCollectionsSynchronizationPeriodValueId :=
      m.patternCollectionsSynchronizationPeriodValueId.map oracle.redactUuid
    cellStatePruningPeriod := m.cellStatePruningPeriod.map oracle.redactPeriod
    cellStatePruningPeriodSessionId := m.cellStatePruningPeriodSessionId.map oracle.redactUuid
    cellStatePruningPeriodValueId := m.cellStatePruningPeriodValueId.map oracle.redactUuid
    unknownFields := 0 }

def ppmL3StepInvokeStatic (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  if cls == ppmClsProto && method == "copy$default" && desc == ppmCopyDefaultDesc then
    ppmDispatchRet 27 210 (ppmL2Hooks oracle) PreferencesProto_copy_default_prog st
  else ppmBaseStepInvokeStatic oracle st cls method desc

def ppmL3Hooks (oracle : PpmOracle) : Jvm.JvmHooks PpmExt PpmHeap :=
  { ppmL2Hooks oracle with stepInvokeStatic := ppmL3StepInvokeStatic oracle }

private theorem ppmStep_invokestatic_proto (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (method desc : String) (st : PpmState) :
    Jvm.stepInstr hooks (.invokestatic ppmClsProto method desc) st =
    hooks.stepInvokeStatic st ppmClsProto method desc := Eq.refl _

private theorem ppmStep_L3_copyDefault (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL3Hooks oracle) (.invokestatic ppmClsProto "copy$default" ppmCopyDefaultDesc) st =
    ppmDispatchRet 27 210 (ppmL2Hooks oracle) PreferencesProto_copy_default_prog st := by
  rw [ppmStep_invokestatic_proto]; dsimp only [ppmL3Hooks]; unfold ppmL3StepInvokeStatic
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

private theorem ppmStep_L3_protoGetter {oracle : PpmOracle} {pc addr : Nat}
    {getter desc field : String} {v : PpmVal} {rest : List PpmVal} {locs : Nat → PpmVal}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hget : jh.get? addr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some v)
    (hnotCopy : (getter == "copy") = false)
    (hmatch : ppmBaseStepInvokeVirtual oracle ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩
      ppmClsProto getter desc =
      match ppmReadProtoField jh addr field with
      | some w => .inl (some ⟨pc + 1, w :: rest, locs, jh, hp⟩)
      | none => .inr none) :
    Jvm.stepInstr (ppmL3Hooks oracle) (.invokevirtual ppmClsProto getter desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  rw [ppmStep_invokevirtual_proto]; dsimp only [ppmL3Hooks, ppmL2Hooks]
  unfold ppmL2StepInvokeVirtual
  simp only [hnotCopy, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hmatch]; unfold ppmReadProtoField; rw [hget]; dsimp only
  simp only [beq_self_eq_true, ↓reduceIte, hfind]

private theorem ppmStep_L3_redact {oracle : PpmOracle} {pc : Nat}
    {kind : PpmAdapterKind} {vIn vOut : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hstep : Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, vIn :: .ext (.adapter kind) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, vOut :: rest, locs, jh, hp⟩)) :
    Jvm.stepInstr (ppmL3Hooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, vIn :: .ext (.adapter kind) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, vOut :: rest, locs, jh, hp⟩) := hstep

private theorem ppmStep_base_redact_rr {oracle : PpmOracle} {pc id : Nat}
    {rest : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, .ext (.roundRect id) :: .ext (.adapter .roundRectangle) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.roundRect (oracle.redactRoundRect id)) :: rest, locs, jh, hp⟩) := Eq.refl _

private theorem ppmStep_base_redact_uuid {oracle : PpmOracle} {pc id : Nat}
    {rest : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, .ext (.uuid id) :: .ext (.adapter .uuid) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.uuid (oracle.redactUuid id)) :: rest, locs, jh, hp⟩) := Eq.refl _

private theorem ppmStep_base_redact_period {oracle : PpmOracle} {pc id : Nat}
    {rest : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, .ext (.period id) :: .ext (.adapter .dateTimePeriod) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.period (oracle.redactPeriod id)) :: rest, locs, jh, hp⟩) := Eq.refl _

private def ppmSpillInstrs (base : Nat) : List Bool → List JvmInstr
  | [] => []
  | true :: rest => .istore (base + rest.length) :: ppmSpillInstrs base rest
  | false :: rest => .astore (base + rest.length) :: ppmSpillInstrs base rest

private def ppmReloadInstrs (base : Nat) : List Bool → List JvmInstr
  | [] => []
  | true :: rest => ppmReloadInstrs base rest ++ [.iload (base + rest.length)]
  | false :: rest => ppmReloadInstrs base rest ++ [.aload (base + rest.length)]

private theorem ppmSpillInstrs_length (base : Nat) (spec : List Bool) :
    (ppmSpillInstrs base spec).length = spec.length := by
  induction spec with
  | nil => rfl
  | cons b tl ih => cases b <;> simp only [ppmSpillInstrs, List.length_cons, ih]

private theorem ppmReloadInstrs_length (base : Nat) (spec : List Bool) :
    (ppmReloadInstrs base spec).length = spec.length := by
  induction spec with
  | nil => rfl
  | cons b tl ih => cases b <;> simp only [ppmReloadInstrs, List.length_append, List.length_cons, List.length_nil, ih]

private def ppmSpillLocsMatch (base : Nat) (locs : Nat → PpmVal) : List Bool → List PpmVal → Prop
  | [], [] => True
  | _ :: sRest, v :: vRest => locs (base + sRest.length) = v ∧ ppmSpillLocsMatch base locs sRest vRest
  | _, _ => False

private theorem ppmSpillLocsMatch_setLocal_outside {base idx : Nat} {locs : Nat → PpmVal}
    {w : PpmVal} {spec : List Bool} {vals : List PpmVal}
    (hout : idx < base ∨ base + spec.length ≤ idx)
    (hm : ppmSpillLocsMatch base locs spec vals) :
    ppmSpillLocsMatch base (setLocal locs idx w) spec vals := by
  induction spec generalizing vals with
  | nil => cases vals <;> exact hm
  | cons b sRest ih =>
    cases vals with
    | nil => exact False.elim hm
    | cons v vRest =>
      have hne : base + sRest.length ≠ idx := by simp only [List.length_cons] at hout; omega
      have hout' : idx < base ∨ base + sRest.length ≤ idx := by simp only [List.length_cons] at hout; omega
      exact ⟨by rw [ppmSetLocal_ne locs w hne]; exact hm.1, ih hout' hm.2⟩

private theorem ppmStep_astore {hooks : Jvm.JvmHooks PpmExt PpmHeap} {prog : List JvmInstr}
    {fuel pc slot : Nat} {v : PpmVal} {stk : List PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.astore slot)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, stk, setLocal locs slot v, jh, hp⟩ :=
  ppmRunRes_step_inl hf rfl rfl

private theorem ppmStep_istore {hooks : Jvm.JvmHooks PpmExt PpmHeap} {prog : List JvmInstr}
    {fuel pc slot : Nat} {v : PpmVal} {stk : List PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.istore slot)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + 1, stk, setLocal locs slot v, jh, hp⟩ :=
  ppmRunRes_step_inl hf rfl rfl

private theorem ppmStep_spill {hooks : Jvm.JvmHooks PpmExt PpmHeap} {prog : List JvmInstr}
    {base : Nat} (spec : List Bool) (vals : List PpmVal) (hlen : vals.length = spec.length)
    {fuel pc : Nat} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {rest : List JvmInstr}
    (hdrop : prog.drop pc = ppmSpillInstrs base spec ++ rest) :
    ∃ locs',
      (∀ i, i < base ∨ base + spec.length ≤ i → locs' i = locs i) ∧
      ppmSpillLocsMatch base locs' spec vals ∧
      Jvm.runJvmRes hooks (fuel + spec.length) prog ⟨pc, vals, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨pc + spec.length, [], locs', jh, hp⟩ := by
  induction spec generalizing vals pc locs with
  | nil =>
    cases vals with
    | nil => exact ⟨locs, fun _ _ => rfl, trivial, rfl⟩
    | cons _ _ => simp at hlen
  | cons b sRest ih =>
    cases vals with
    | nil => simp at hlen
    | cons v vRest =>
      have hlen' : vRest.length = sRest.length := Nat.succ.inj hlen
      have hd1 : prog.drop (pc + 1) = ppmSpillInstrs base sRest ++ rest := by
        cases b <;> exact ppmDrop_advance hdrop (k := 1) rfl
      obtain ⟨locs', hpres, hmatch, hrun⟩ := ih vRest hlen' (pc := pc + 1)
        (locs := setLocal locs (base + sRest.length) v) hd1
      have hself : locs' (base + sRest.length) = v := by
        rw [hpres (base + sRest.length) (Or.inr (Nat.le_refl _)), ppmSetLocal_eq]
      have hpres' : ∀ i, i < base ∨ base + (b :: sRest).length ≤ i → locs' i = locs i := by
        intro i hi
        have hi' : i < base ∨ base + sRest.length ≤ i := by simp only [List.length_cons] at hi; omega
        have hne : i ≠ base + sRest.length := by simp only [List.length_cons] at hi; omega
        rw [hpres i hi', ppmSetLocal_ne locs v hne]
      have hstep : Jvm.runJvmRes hooks (fuel + (b :: sRest).length) prog ⟨pc, v :: vRest, locs, jh, hp⟩ =
          Jvm.runJvmRes hooks (fuel + sRest.length) prog ⟨pc + 1, vRest, setLocal locs (base + sRest.length) v, jh, hp⟩ := by
        rw [List.length_cons, ← Nat.add_assoc]
        cases b
        · exact ppmStep_astore (ppmDrop_get0 hdrop)
        · exact ppmStep_istore (ppmDrop_get0 hdrop)
      have hpcEq : pc + 1 + sRest.length = pc + (b :: sRest).length := by simp only [List.length_cons]; omega
      rw [hpcEq] at hrun
      refine ⟨locs', hpres', ⟨hself, hmatch⟩, hstep.trans hrun⟩

private theorem ppmDrop_append_exact {α : Type} (l1 l2 : List α) {n : Nat} (h : l1.length = n) :
    (l1 ++ l2).drop n = l2 := by
  subst h; simp only [List.drop_left]

private theorem ppmDrop_append_add {α : Type} (l1 l2 : List α) {n m : Nat} (h : l1.length = n) :
    (l1 ++ l2).drop (n + m) = l2.drop m := by
  rw [← List.drop_drop, ppmDrop_append_exact l1 l2 h]

private theorem ppmStep_reload {hooks : Jvm.JvmHooks PpmExt PpmHeap} {prog : List JvmInstr}
    {base : Nat} (spec : List Bool) (vals : List PpmVal)
    {fuel pc : Nat} {stk : List PpmVal} {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {rest : List JvmInstr}
    (hm : ppmSpillLocsMatch base locs spec vals)
    (hdrop : prog.drop pc = ppmReloadInstrs base spec ++ rest) :
    Jvm.runJvmRes hooks (fuel + spec.length) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmRes hooks fuel prog ⟨pc + spec.length, vals ++ stk, locs, jh, hp⟩ := by
  induction spec generalizing vals fuel rest with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons b sRest ih =>
    cases vals with
    | nil => exact False.elim hm
    | cons v vRest =>
      cases b with
      | false =>
        have hdrop' : prog.drop pc = ppmReloadInstrs base sRest ++ (JvmInstr.aload (base + sRest.length) :: rest) := by
          simpa only [ppmReloadInstrs, List.append_assoc, List.singleton_append] using hdrop
        have h1 := ih vRest (fuel := fuel + 1) (rest := JvmInstr.aload (base + sRest.length) :: rest) hm.2 hdrop'
        have hdEnd : prog.drop (pc + sRest.length) = JvmInstr.aload (base + sRest.length) :: rest := by
          rw [← List.drop_drop, hdrop', ppmDrop_append_exact _ _ (ppmReloadInstrs_length base sRest)]
        have h2 : Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc + sRest.length, vRest ++ stk, locs, jh, hp⟩ =
            Jvm.runJvmRes hooks fuel prog ⟨pc + sRest.length + 1, v :: (vRest ++ stk), locs, jh, hp⟩ :=
          ppmStep_aload (ppmDrop_get0 hdEnd) hm.1
        have hfEq : fuel + (false :: sRest).length = (fuel + 1) + sRest.length := by simp only [List.length_cons]; omega
        have hpcEq : pc + sRest.length + 1 = pc + (false :: sRest).length := by simp only [List.length_cons]; omega
        rw [hfEq, h1, h2, hpcEq]; rfl
      | true =>
        have hdrop' : prog.drop pc = ppmReloadInstrs base sRest ++ (JvmInstr.iload (base + sRest.length) :: rest) := by
          simpa only [ppmReloadInstrs, List.append_assoc, List.singleton_append] using hdrop
        have h1 := ih vRest (fuel := fuel + 1) (rest := JvmInstr.iload (base + sRest.length) :: rest) hm.2 hdrop'
        have hdEnd : prog.drop (pc + sRest.length) = JvmInstr.iload (base + sRest.length) :: rest := by
          rw [← List.drop_drop, hdrop', ppmDrop_append_exact _ _ (ppmReloadInstrs_length base sRest)]
        have h2 : Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc + sRest.length, vRest ++ stk, locs, jh, hp⟩ =
            Jvm.runJvmRes hooks fuel prog ⟨pc + sRest.length + 1, v :: (vRest ++ stk), locs, jh, hp⟩ :=
          ppmStep_iload (ppmDrop_get0 hdEnd) hm.1
        have hfEq : fuel + (true :: sRest).length = (fuel + 1) + sRest.length := by simp only [List.length_cons]; omega
        have hpcEq : pc + sRest.length + 1 = pc + (true :: sRest).length := by simp only [List.length_cons]; omega
        rw [hfEq, h1, h2, hpcEq]; rfl

private theorem ppmStep_redact_nullable {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc pcNull pcEnd valueAddr : Nat}
    {getter desc field msgCls : String} {kind : PpmAdapterKind}
    {opt : Option Nat} {wrap : Nat → PpmExt} {redFn : Nat → Nat} {optVal outVal : PpmVal}
    {spec : List Bool} {stk : List PpmVal} {locs : Nat → PpmVal}
    {m : PpmModel} {ch : UInt32} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {P : PpmVal × PpmState → Prop} {rest : List JvmInstr}
    (hlen : stk.length = spec.length)
    (hfuel : minFuel + (18 + 2 * spec.length) ≤ fuel)
    (hdrop : prog.drop pc =
      ([JvmInstr.aload 1, JvmInstr.invokevirtual ppmClsProto getter desc, JvmInstr.dup, JvmInstr.ifnull pcNull,
        JvmInstr.astore 2, JvmInstr.getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;",
        JvmInstr.astore 3, JvmInstr.aload 2, JvmInstr.astore 4] : List JvmInstr) ++
      ppmSpillInstrs 6 spec ++
      ([JvmInstr.iconst 0, JvmInstr.istore 5, JvmInstr.aload 3, JvmInstr.aload 4,
        JvmInstr.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;",
        JvmInstr.checkcast msgCls, JvmInstr.astore (6 + spec.length)] : List JvmInstr) ++
      ppmReloadInstrs 6 spec ++
      ([JvmInstr.aload (6 + spec.length), JvmInstr.goto pcEnd, JvmInstr.pop, JvmInstr.aconstNull] : List JvmInstr) ++ rest)
    (hl1 : locs 1 = .heapRef valueAddr)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresAd : ∀ l, (ppmBaseHooks oracle).resolveStatic ⟨pc + 5, stk, l, jh, hp⟩ msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hfind : ((ppmFields m ch).find? (fun (f, _) => f == field)).map Prod.snd = some optVal)
    (hoptVal : optVal = match opt with | none => .null | some id => .ext (wrap id))
    (houtVal : outVal = match opt.map redFn with | none => .null | some id => .ext (wrap id))
    (hnotCopy : (getter == "copy") = false)
    (hmatch : ppmBaseStepInvokeVirtual oracle ⟨pc + 1, .heapRef valueAddr :: stk, locs, jh, hp⟩ ppmClsProto getter desc =
      match ppmReadProtoField jh valueAddr field with
      | some w => .inl (some ⟨pc + 2, w :: stk, locs, jh, hp⟩)
      | none => .inr none)
    (hred : ∀ id l, Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc + 13 + spec.length, [.ext (wrap id), .ext (.adapter kind)], l, jh, hp⟩ =
      .inl (some ⟨pc + 13 + spec.length + 1, [.ext (wrap (redFn id))], l, jh, hp⟩))
    (hcast : ∀ id, ppmCheckInstanceOfExt msgCls (wrap id) = true)
    (hnullPc : pc + 18 + 2 * spec.length = pcNull)
    (hendPc : pc + 20 + 2 * spec.length = pcEnd)
    (hcont : ∀ f locs', minFuel ≤ f → prog.drop pcEnd = rest → locs' 1 = .heapRef valueAddr →
      ∃ res, Jvm.runJvmRes (ppmL3Hooks oracle) f prog ⟨pcEnd, outVal :: stk, locs', jh, hp⟩ = some res ∧ P res) :
    ∃ res, Jvm.runJvmRes (ppmL3Hooks oracle) fuel prog ⟨pc, stk, locs, jh, hp⟩ = some res ∧ P res := by
  subst hoptVal; subst houtVal; subst hnullPc; subst hendPc
  have hdSpill : prog.drop (pc + 9) = ppmSpillInstrs 6 spec ++
      (([JvmInstr.iconst 0, JvmInstr.istore 5, JvmInstr.aload 3, JvmInstr.aload 4,
         JvmInstr.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;",
         JvmInstr.checkcast msgCls, JvmInstr.astore (6 + spec.length)] : List JvmInstr) ++
       ppmReloadInstrs 6 spec ++
       ([JvmInstr.aload (6 + spec.length), JvmInstr.goto (pc + 20 + 2 * spec.length), JvmInstr.pop, JvmInstr.aconstNull] : List JvmInstr) ++ rest) := by
    rw [← List.drop_drop, hdrop]
    simp only [List.append_assoc]
    exact ppmDrop_append_exact _ _ rfl
  have hdMid : prog.drop (pc + 9 + spec.length) =
      JvmInstr.iconst 0 :: JvmInstr.istore 5 :: JvmInstr.aload 3 :: JvmInstr.aload 4 ::
      JvmInstr.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
      JvmInstr.checkcast msgCls :: JvmInstr.astore (6 + spec.length) ::
      (ppmReloadInstrs 6 spec ++
       ([JvmInstr.aload (6 + spec.length), JvmInstr.goto (pc + 20 + 2 * spec.length), JvmInstr.pop, JvmInstr.aconstNull] : List JvmInstr) ++ rest) := by
    rw [← List.drop_drop, hdSpill, ppmDrop_append_exact _ _ (ppmSpillInstrs_length 6 spec)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hdRel : prog.drop (pc + 16 + spec.length) =
      ppmReloadInstrs 6 spec ++
      (([JvmInstr.aload (6 + spec.length), JvmInstr.goto (pc + 20 + 2 * spec.length), JvmInstr.pop, JvmInstr.aconstNull] : List JvmInstr) ++ rest) := by
    have h1 : pc + 16 + spec.length = (pc + 9 + spec.length) + 7 := by omega
    rw [h1, ← List.drop_drop, hdMid]
    simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc]
  have hdTail : prog.drop (pc + 16 + 2 * spec.length) =
      JvmInstr.aload (6 + spec.length) :: JvmInstr.goto (pc + 20 + 2 * spec.length) ::
      JvmInstr.pop :: JvmInstr.aconstNull :: rest := by
    have h1 : pc + 16 + 2 * spec.length = (pc + 16 + spec.length) + spec.length := by omega
    rw [h1, ← List.drop_drop, hdRel, ppmDrop_append_exact _ _ (ppmReloadInstrs_length 6 spec)]
    rfl
  have hdNull : prog.drop (pc + 18 + 2 * spec.length) = JvmInstr.pop :: JvmInstr.aconstNull :: rest := by
    have h1 : pc + 18 + 2 * spec.length = (pc + 16 + 2 * spec.length) + 2 := by omega
    rw [h1, ← List.drop_drop, hdTail]; rfl
  have hdEnd : prog.drop (pc + 20 + 2 * spec.length) = rest := by
    have h1 : pc + 20 + 2 * spec.length = (pc + 18 + 2 * spec.length) + 2 := by omega
    rw [h1, ← List.drop_drop, hdNull]; rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hg1 := ppmStep_L3_protoGetter hget hfind hnotCopy hmatch
  rw [show k + (minFuel + (18 + 2 * spec.length)) = (k + minFuel + 17 + 2 * spec.length) + 1 by omega,
    ppmStep_aload (ppmDrop_get0 hdrop) hl1]
  rw [show k + minFuel + 17 + 2 * spec.length = (k + minFuel + 16 + 2 * spec.length) + 1 by omega,
    ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 1) rfl) rfl hg1]
  cases opt with
  | none =>
    rw [show k + minFuel + 16 + 2 * spec.length = (k + minFuel + 15 + 2 * spec.length) + 1 by omega,
      ppmStep_dup (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    rw [show k + minFuel + 15 + 2 * spec.length = (k + minFuel + 14 + 2 * spec.length) + 1 by omega,
      ppmRunRes_step_ifnull_true (ppmDrop_get_k hdrop (k := 3) rfl)]
    rw [show k + minFuel + 14 + 2 * spec.length = (k + minFuel + 13 + 2 * spec.length) + 1 by omega,
      ppmStep_pop (ppmDrop_get0 hdNull) rfl]
    rw [show k + minFuel + 13 + 2 * spec.length = (k + minFuel + 12 + 2 * spec.length) + 1 by omega,
      ppmStep_aconstNull (ppmDrop_get_k hdNull (k := 1) rfl)]
    have hpc20 : pc + 18 + 2 * spec.length + 1 + 1 = pc + 20 + 2 * spec.length := by omega
    rw [hpc20]
    exact hcont (k + minFuel + 12 + 2 * spec.length) locs (by omega) hdEnd hl1
  | some id =>
    rw [show k + minFuel + 16 + 2 * spec.length = (k + minFuel + 15 + 2 * spec.length) + 1 by omega,
      ppmStep_dup (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
    rw [show k + minFuel + 15 + 2 * spec.length = (k + minFuel + 14 + 2 * spec.length) + 1 by omega,
      ppmRunRes_step_ifnull_false (ppmDrop_get_k hdrop (k := 3) rfl) rfl]
    rw [show k + minFuel + 14 + 2 * spec.length = (k + minFuel + 13 + 2 * spec.length) + 1 by omega,
      ppmStep_astore (ppmDrop_get_k hdrop (k := 4) rfl)]
    let l2 := setLocal locs 2 (.ext (wrap id))
    have hstAd : Jvm.stepInstr (ppmL3Hooks oracle) (.getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨pc + 5, stk, l2, jh, hp⟩ = .inl (some ⟨pc + 6, .ext (.adapter kind) :: stk, l2, jh, hp⟩) := by
      unfold Jvm.stepInstr; dsimp only [ppmL3Hooks, ppmL2Hooks, ppmL1Hooks]
      rw [hstat msgCls "ADAPTER", hresAd l2]
    rw [show k + minFuel + 13 + 2 * spec.length = (k + minFuel + 12 + 2 * spec.length) + 1 by omega,
      ppmRunRes_step_inl (ppmDrop_get_k hdrop (k := 5) rfl) rfl hstAd]
    rw [show k + minFuel + 12 + 2 * spec.length = (k + minFuel + 11 + 2 * spec.length) + 1 by omega,
      ppmStep_astore (ppmDrop_get_k hdrop (k := 6) rfl)]
    let l3 := setLocal l2 3 (.ext (.adapter kind))
    have hl3_2 : l3 2 = .ext (wrap id) := by
      dsimp only [l3, l2]; rw [ppmSetLocal_ne _ _ (by decide), ppmSetLocal_eq]
    rw [show k + minFuel + 11 + 2 * spec.length = (k + minFuel + 10 + 2 * spec.length) + 1 by omega,
      ppmStep_aload (ppmDrop_get_k hdrop (k := 7) rfl) hl3_2]
    rw [show k + minFuel + 10 + 2 * spec.length = (k + minFuel + 9 + 2 * spec.length) + 1 by omega,
      ppmStep_astore (ppmDrop_get_k hdrop (k := 8) rfl)]
    let l4 := setLocal l3 4 (.ext (wrap id))
    obtain ⟨lS, hpresS, hmS, hrunS⟩ := ppmStep_spill (hooks := ppmL3Hooks oracle) (base := 6) spec stk hlen
      (fuel := k + minFuel + 9 + spec.length) (pc := pc + 9) (locs := l4) (jh := jh) (hp := hp) hdSpill
    rw [show k + minFuel + 9 + 2 * spec.length = (k + minFuel + 9 + spec.length) + spec.length by omega, hrunS]
    rw [show k + minFuel + 9 + spec.length = (k + minFuel + 8 + spec.length) + 1 by omega,
      ppmStep_iconst (ppmDrop_get0 hdMid)]
    rw [show k + minFuel + 8 + spec.length = (k + minFuel + 7 + spec.length) + 1 by omega,
      ppmStep_istore (ppmDrop_get_k hdMid (k := 1) rfl)]
    let l5 := setLocal lS 5 (.i32 0)
    have hl5_3 : l5 3 = .ext (.adapter kind) := by
      dsimp only [l5]; rw [ppmSetLocal_ne _ _ (by decide), hpresS 3 (Or.inl (by decide))]
      dsimp only [l4, l3]; rw [ppmSetLocal_ne _ _ (by decide), ppmSetLocal_eq]
    have hl5_4 : l5 4 = .ext (wrap id) := by
      dsimp only [l5]; rw [ppmSetLocal_ne _ _ (by decide), hpresS 4 (Or.inl (by decide))]
      dsimp only [l4]; rw [ppmSetLocal_eq]
    rw [show k + minFuel + 7 + spec.length = (k + minFuel + 6 + spec.length) + 1 by omega,
      ppmStep_aload (ppmDrop_get_k hdMid (k := 2) rfl) hl5_3]
    rw [show k + minFuel + 6 + spec.length = (k + minFuel + 5 + spec.length) + 1 by omega,
      ppmStep_aload (ppmDrop_get_k hdMid (k := 3) rfl) hl5_4]
    have hpc13 : pc + 9 + spec.length + 1 + 1 + 1 + 1 = pc + 13 + spec.length := by omega
    rw [hpc13]
    have hred' := ppmStep_L3_redact (hred id l5)
    have hf13 : prog[pc + 13 + spec.length]? =
        some (.invokevirtual "com/squareup/wire/ProtoAdapter" "redact" "(Ljava/lang/Object;)Ljava/lang/Object;") := by
      rw [← hpc13]; exact ppmDrop_get_k hdMid (k := 4) rfl
    rw [show k + minFuel + 5 + spec.length = (k + minFuel + 4 + spec.length) + 1 by omega,
      ppmRunRes_step_inl hf13 rfl hred']
    have hcc : Jvm.stepInstr (ppmL3Hooks oracle) (.checkcast msgCls)
        ⟨pc + 13 + spec.length + 1, [.ext (wrap (redFn id))], l5, jh, hp⟩ =
        .inl (some ⟨pc + 13 + spec.length + 1 + 1, [.ext (wrap (redFn id))], l5, jh, hp⟩) := by
      unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast
      dsimp only [ppmL3Hooks, ppmL2Hooks, ppmL1Hooks, ppmBaseHooks, Jvm.defaultCheckCast]
      rw [hcast (redFn id)]; rfl
    have hf14 : prog[pc + 13 + spec.length + 1]? = some (.checkcast msgCls) := by
      have h1 : pc + 13 + spec.length + 1 = pc + 9 + spec.length + 5 := by omega
      rw [h1]; exact ppmDrop_get_k hdMid (k := 5) rfl
    rw [show k + minFuel + 4 + spec.length = (k + minFuel + 3 + spec.length) + 1 by omega,
      ppmRunRes_step_inl hf14 rfl hcc]
    have hf15 : prog[pc + 13 + spec.length + 1 + 1]? = some (.astore (6 + spec.length)) := by
      have h1 : pc + 13 + spec.length + 1 + 1 = pc + 9 + spec.length + 6 := by omega
      rw [h1]; exact ppmDrop_get_k hdMid (k := 6) rfl
    rw [show k + minFuel + 3 + spec.length = (k + minFuel + 2 + spec.length) + 1 by omega,
      ppmStep_astore hf15]
    let l6 := setLocal l5 (6 + spec.length) (.ext (wrap (redFn id)))
    have hm6 : ppmSpillLocsMatch 6 l6 spec stk :=
      ppmSpillLocsMatch_setLocal_outside (Or.inr (Nat.le_refl _))
        (ppmSpillLocsMatch_setLocal_outside (Or.inl (by decide)) hmS)
    have hpc16 : pc + 13 + spec.length + 1 + 1 + 1 = pc + 16 + spec.length := by omega
    rw [hpc16]
    rw [show k + minFuel + 2 + spec.length = (k + minFuel + 2) + spec.length by omega,
      ppmStep_reload (base := 6) spec stk hm6 hdRel]
    have hpcTail : pc + 16 + spec.length + spec.length = pc + 16 + 2 * spec.length := by omega
    rw [hpcTail]
    have hl6_res : l6 (6 + spec.length) = .ext (wrap (redFn id)) := ppmSetLocal_eq _ _ _
    have hl6_1 : l6 1 = .heapRef valueAddr := by
      dsimp only [l6, l5]
      rw [ppmSetLocal_ne _ _ (by omega), ppmSetLocal_ne _ _ (by decide), hpresS 1 (Or.inl (by decide))]
      dsimp only [l4, l3, l2]
      rw [ppmSetLocal_ne _ _ (by decide), ppmSetLocal_ne _ _ (by decide), ppmSetLocal_ne _ _ (by decide), hl1]
    rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega,
      ppmStep_aload (ppmDrop_get0 hdTail) hl6_res]
    rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega,
      ppmRunRes_step_goto (ppmDrop_get_k hdTail (k := 1) rfl)]
    simpa only [List.append_nil, Option.map_some] using hcont (k + minFuel) l6 (by omega) hdEnd hl6_1

private theorem ppmRedact_run (oracle : PpmOracle) (selfVal : PpmVal) (valueAddr : Nat)
    (m : PpmModel) (ch : UInt32) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let newAddr := jh.objects.size
    let m' := ppmRedact oracle m
    ∃ endSt,
      Jvm.runJvmRes (ppmL3Hooks oracle) 500 PreferencesProto_Companion_ADAPTER_1_redact_prog
        (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap = (jh.alloc (.instance ppmClsProto (ppmFields m' 0))).2 ∧
      endSt.heap = hp := by
  dsimp only
  let newAddr := jh.objects.size
  let m' := ppmRedact oracle m
  let l0 := (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp).locals
  have hl0_1 : l0 1 = .heapRef valueAddr := rfl
  have hcopyCall : ∀ locs, Jvm.stepInstr (ppmL3Hooks oracle)
      (.invokestatic ppmClsProto "copy$default" ppmCopyDefaultDesc)
      ⟨465,
        [.null, .i32 589795, .ext (.byteString 0),
         ppmOptUuidVal (m.cellStatePruningPeriodValueId.map oracle.redactUuid),
         ppmOptUuidVal (m.cellStatePruningPeriodSessionId.map oracle.redactUuid),
         ppmOptPeriodVal (m.cellStatePruningPeriod.map oracle.redactPeriod),
         .i32 0,
         ppmOptUuidVal (m.patternCollectionsSynchronizationPeriodValueId.map oracle.redactUuid),
         ppmOptUuidVal (m.patternCollectionsSynchronizationPeriodSessionId.map oracle.redactUuid),
         ppmOptPeriodVal (m.patternCollectionsSynchronizationPeriod.map oracle.redactPeriod),
         .i32 0, .i32 0, .i32 0, .null, .null, .null, .i32 0, .i32 0, .i32 0, .null, .null,
         ppmOptUuidVal (m.roundRectangleValueId.map oracle.redactUuid),
         ppmOptUuidVal (m.roundRectangleSessionId.map oracle.redactUuid),
         ppmOptRoundRectVal (m.roundRectangle.map oracle.redactRoundRect),
         .null, .null, .heapRef valueAddr],
        locs, jh, hp⟩ =
      .inl (some ⟨466, [.heapRef newAddr], locs,
        (jh.alloc (.instance ppmClsProto (ppmFields m' 0))).2, hp⟩) := by
    intro locs
    have hcd := ppmCopyDefault_run oracle valueAddr m m' ch
      .null .null
      (ppmOptRoundRectVal (m.roundRectangle.map oracle.redactRoundRect))
      (ppmOptUuidVal (m.roundRectangleSessionId.map oracle.redactUuid))
      (ppmOptUuidVal (m.roundRectangleValueId.map oracle.redactUuid))
      .null .null (.i32 0) (.i32 0) (.i32 0) .null .null .null
      (.i32 0) (.i32 0) (.i32 0)
      (ppmOptPeriodVal (m.patternCollectionsSynchronizationPeriod.map oracle.redactPeriod))
      (ppmOptUuidVal (m.patternCollectionsSynchronizationPeriodSessionId.map oracle.redactUuid))
      (ppmOptUuidVal (m.patternCollectionsSynchronizationPeriodValueId.map oracle.redactUuid))
      (.i32 0)
      (ppmOptPeriodVal (m.cellStatePruningPeriod.map oracle.redactPeriod))
      (ppmOptUuidVal (m.cellStatePruningPeriodSessionId.map oracle.redactUuid))
      (ppmOptUuidVal (m.cellStatePruningPeriodValueId.map oracle.redactUuid))
      (.ext (.byteString 0))
      589795 .null jh hp hget (hstat ppmClsProto "ADAPTER")
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    dsimp only at hcd
    obtain ⟨⟨epc, estk, elocs, ejh, ehp⟩, hRun, hJh, hHp⟩ := hcd
    dsimp only at hJh hHp; subst hJh; subst hHp
    rw [ppmStep_L3_copyDefault]
    apply ppmDispatchRet_eq
    · rfl
    · exact hRun
  suffices hgoal : ∃ res,
      Jvm.runJvmRes (ppmL3Hooks oracle) 500 PreferencesProto_Companion_ADAPTER_1_redact_prog
        ⟨0, [], l0, jh, hp⟩ = some res ∧
      (res.1 = .heapRef newAddr ∧ res.2.jvmHeap = (jh.alloc (.instance ppmClsProto (ppmFields m' 0))).2 ∧ res.2.heap = hp) by
    obtain ⟨⟨rv, endSt⟩, hrun, hrv, hjh, hhp⟩ := hgoal
    subst hrv; exact ⟨endSt, hrun, hjh, hhp⟩
  rw [ppmStep_aload (fuel := 499) rfl hl0_1]
  rw [ppmStep_ldcStr (fuel := 498) rfl]
  rw [ppmStep_checkNotNullParam (fuel := 497) rfl rfl]
  rw [ppmStep_aload (fuel := 496) rfl hl0_1]
  rw [ppmStep_aconstNull (fuel := 495) rfl]
  rw [ppmStep_aconstNull (fuel := 494) rfl]
  have hd6 : PreferencesProto_Companion_ADAPTER_1_redact_prog.drop 6 =
      PreferencesProto_Companion_ADAPTER_1_redact_prog.drop 6 := rfl
  conv at hd6 => rhs; dsimp only [PreferencesProto_Companion_ADAPTER_1_redact_prog, List.drop]
  -- Block 1: round_rectangle (pc 6..32, spill 3)
  refine ppmStep_redact_nullable (minFuel := 470) (pcNull := 30) (pcEnd := 32)
    (kind := .roundRectangle) (opt := m.roundRectangle) (wrap := PpmExt.roundRect) (redFn := oracle.redactRoundRect)
    (spec := [false, false, false]) rfl (Nat.le_refl _) hd6 hl0_1 hstat (fun _ => rfl) hget rfl
    (ppmOptRoundRectVal_eq _) (ppmOptRoundRectVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_rr) (fun _ => rfl) rfl rfl ?_
  intro f1 l1 hf1 hd1 hl1
  -- Block 2: round_rectangle_session_id (pc 32..60, spill 4)
  refine ppmStep_redact_nullable (minFuel := 444) (pcNull := 58) (pcEnd := 60)
    (kind := .uuid) (opt := m.roundRectangleSessionId) (wrap := PpmExt.uuid) (redFn := oracle.redactUuid)
    (spec := [false, false, false, false]) rfl hf1 hd1 hl1 hstat (fun _ => rfl) hget rfl
    (ppmOptUuidVal_eq _) (ppmOptUuidVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_uuid) (fun _ => rfl) rfl rfl ?_
  intro f2 l2 hf2 hd2 hl2
  -- Block 3: round_rectangle_value_id (pc 60..90, spill 5)
  refine ppmStep_redact_nullable (minFuel := 416) (pcNull := 88) (pcEnd := 90)
    (kind := .uuid) (opt := m.roundRectangleValueId) (wrap := PpmExt.uuid) (redFn := oracle.redactUuid)
    (spec := [false, false, false, false, false]) rfl hf2 hd2 hl2 hstat (fun _ => rfl) hget rfl
    (ppmOptUuidVal_eq _) (ppmOptUuidVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_uuid) (fun _ => rfl) rfl rfl ?_
  intro f3 l3 hf3 hd3 hl3
  obtain ⟨r3, rfl⟩ := Nat.exists_eq_add_of_le' hf3
  -- pc 90..100: 11 default constants
  rw [ppmStep_aconstNull (fuel := r3 + 415) (ppmDrop_get0 hd3)]
  rw [ppmStep_aconstNull (fuel := r3 + 414) (ppmDrop_get_k hd3 (k := 1) rfl)]
  rw [ppmStep_iconst (fuel := r3 + 413) (ppmDrop_get_k hd3 (k := 2) rfl)]
  rw [ppmStep_iconst (fuel := r3 + 412) (ppmDrop_get_k hd3 (k := 3) rfl)]
  rw [ppmStep_iconst (fuel := r3 + 411) (ppmDrop_get_k hd3 (k := 4) rfl)]
  rw [ppmStep_aconstNull (fuel := r3 + 410) (ppmDrop_get_k hd3 (k := 5) rfl)]
  rw [ppmStep_aconstNull (fuel := r3 + 409) (ppmDrop_get_k hd3 (k := 6) rfl)]
  rw [ppmStep_aconstNull (fuel := r3 + 408) (ppmDrop_get_k hd3 (k := 7) rfl)]
  rw [ppmStep_iconst (fuel := r3 + 407) (ppmDrop_get_k hd3 (k := 8) rfl)]
  rw [ppmStep_iconst (fuel := r3 + 406) (ppmDrop_get_k hd3 (k := 9) rfl)]
  rw [ppmStep_iconst (fuel := r3 + 405) (ppmDrop_get_k hd3 (k := 10) rfl)]
  have hd101 : PreferencesProto_Companion_ADAPTER_1_redact_prog.drop 101 = _ := ppmDrop_advance hd3 (k := 11) rfl
  -- Block 4: pattern_collections_synchronization_period (pc 101..155, spill 17)
  refine ppmStep_redact_nullable (minFuel := 353) (pcNull := 153) (pcEnd := 155)
    (kind := .dateTimePeriod) (opt := m.patternCollectionsSynchronizationPeriod) (wrap := PpmExt.period) (redFn := oracle.redactPeriod)
    (spec := [true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false])
    rfl (Nat.le_add_left _ _) hd101 hl3 hstat (fun _ => rfl) hget rfl
    (ppmOptPeriodVal_eq _) (ppmOptPeriodVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_period) (fun _ => rfl) rfl rfl ?_
  intro f4 l4 hf4 hd4 hl4
  -- Block 5: pattern_collections_synchronization_period_session_id (pc 155..211, spill 18)
  refine ppmStep_redact_nullable (minFuel := 299) (pcNull := 209) (pcEnd := 211)
    (kind := .uuid) (opt := m.patternCollectionsSynchronizationPeriodSessionId) (wrap := PpmExt.uuid) (redFn := oracle.redactUuid)
    (spec := [false, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false])
    rfl hf4 hd4 hl4 hstat (fun _ => rfl) hget rfl
    (ppmOptUuidVal_eq _) (ppmOptUuidVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_uuid) (fun _ => rfl) rfl rfl ?_
  intro f5 l5 hf5 hd5 hl5
  -- Block 6: pattern_collections_synchronization_period_value_id (pc 211..269, spill 19)
  refine ppmStep_redact_nullable (minFuel := 243) (pcNull := 267) (pcEnd := 269)
    (kind := .uuid) (opt := m.patternCollectionsSynchronizationPeriodValueId) (wrap := PpmExt.uuid) (redFn := oracle.redactUuid)
    (spec := [false, false, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false])
    rfl hf5 hd5 hl5 hstat (fun _ => rfl) hget rfl
    (ppmOptUuidVal_eq _) (ppmOptUuidVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_uuid) (fun _ => rfl) rfl rfl ?_
  intro f6 l6 hf6 hd6' hl6
  obtain ⟨r6, rfl⟩ := Nat.exists_eq_add_of_le' hf6
  -- pc 269: iconst 0
  rw [ppmStep_iconst (fuel := r6 + 242) (ppmDrop_get0 hd6')]
  have hd270 : PreferencesProto_Companion_ADAPTER_1_redact_prog.drop 270 = _ := ppmDrop_advance hd6' (k := 1) rfl
  -- Block 7: cell_state_pruning_period (pc 270..332, spill 21)
  refine ppmStep_redact_nullable (minFuel := 182) (pcNull := 330) (pcEnd := 332)
    (kind := .dateTimePeriod) (opt := m.cellStatePruningPeriod) (wrap := PpmExt.period) (redFn := oracle.redactPeriod)
    (spec := [true, false, false, false, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false])
    rfl (Nat.le_add_left _ _) hd270 hl6 hstat (fun _ => rfl) hget rfl
    (ppmOptPeriodVal_eq _) (ppmOptPeriodVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_period) (fun _ => rfl) rfl rfl ?_
  intro f7 l7 hf7 hd7 hl7
  -- Block 8: cell_state_pruning_period_session_id (pc 332..396, spill 22)
  refine ppmStep_redact_nullable (minFuel := 120) (pcNull := 394) (pcEnd := 396)
    (kind := .uuid) (opt := m.cellStatePruningPeriodSessionId) (wrap := PpmExt.uuid) (redFn := oracle.redactUuid)
    (spec := [false, true, false, false, false, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false])
    rfl hf7 hd7 hl7 hstat (fun _ => rfl) hget rfl
    (ppmOptUuidVal_eq _) (ppmOptUuidVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_uuid) (fun _ => rfl) rfl rfl ?_
  intro f8 l8 hf8 hd8 hl8
  -- Block 9: cell_state_pruning_period_value_id (pc 396..462, spill 23)
  refine ppmStep_redact_nullable (minFuel := 56) (pcNull := 460) (pcEnd := 462)
    (kind := .uuid) (opt := m.cellStatePruningPeriodValueId) (wrap := PpmExt.uuid) (redFn := oracle.redactUuid)
    (spec := [false, false, true, false, false, false, true, true, true, false, false, false, true, true, true, false, false, false, false, false, false, false, false])
    rfl hf8 hd8 hl8 hstat (fun _ => rfl) hget rfl
    (ppmOptUuidVal_eq _) (ppmOptUuidVal_eq _) rfl rfl (fun _ _ => ppmStep_base_redact_uuid) (fun _ => rfl) rfl rfl ?_
  intro f9 l9 hf9 hd9 _
  obtain ⟨r9, rfl⟩ := Nat.exists_eq_add_of_le' hf9
  have hstEmp : ∀ s, Jvm.stepInstr (ppmL3Hooks oracle) (.getstatic "okio/ByteString" "EMPTY" "Lokio/ByteString;")
      ⟨462, s, l9, jh, hp⟩ = .inl (some ⟨463, .ext (.byteString 0) :: s, l9, jh, hp⟩) := by
    intro s; unfold Jvm.stepInstr; dsimp only [ppmL3Hooks, ppmL2Hooks, ppmL1Hooks]
    rw [hstat "okio/ByteString" "EMPTY"]; rfl
  refine ⟨(.heapRef newAddr, ⟨466, [.heapRef newAddr], l9,
    (jh.alloc (.instance ppmClsProto (ppmFields m' 0))).2, hp⟩), ?_, rfl, rfl, rfl⟩
  rw [ppmRunRes_step_inl (fuel := r9 + 55) (ppmDrop_get0 hd9) rfl (hstEmp _)]
  rw [ppmStep_iconst (fuel := r9 + 54) (ppmDrop_get_k hd9 (k := 1) rfl)]
  rw [ppmStep_aconstNull (fuel := r9 + 53) (ppmDrop_get_k hd9 (k := 2) rfl)]
  rw [ppmRunRes_step_inl (fuel := r9 + 52) (ppmDrop_get_k hd9 (k := 3) rfl) rfl (hcopyCall l9)]
  exact ppmRunRes_step_inr (fuel := r9 + 51) (instr := .areturn) (ppmDrop_get_k hd9 (k := 4) rfl) rfl rfl

theorem preferencesProto_companion_adapter_redact_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let newAddr := jh.objects.size
    let m' := ppmRedact oracle m
    ∃ endSt,
      Jvm.runJvmRes (ppmL3Hooks oracle) 500 PreferencesProto_Companion_ADAPTER_1_redact_prog
        (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields m' 0)) := by
  dsimp only
  obtain ⟨endSt, hRun, hJh, _⟩ := ppmRedact_run oracle selfVal valueAddr m ch jh hp hget hstat
  refine ⟨endSt, hRun, ?_⟩
  rw [hJh]; exact Jvm.jvmHeap_get?_alloc_self jh _

def ppmL4StepInvokeVirtual (oracle : PpmOracle) (st : PpmState) (cls method desc : String) :
    Option PpmState ⊕ Option PpmVal :=
  if cls == ppmClsAdapter && method == "redact" &&
      desc == "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;" then
    ppmDispatchRet 2 500 (ppmL3Hooks oracle) PreferencesProto_Companion_ADAPTER_1_redact_prog st
  else ppmL2StepInvokeVirtual oracle st cls method desc

def ppmL4Hooks (oracle : PpmOracle) : Jvm.JvmHooks PpmExt PpmHeap :=
  { ppmL3Hooks oracle with stepInvokeVirtual := ppmL4StepInvokeVirtual oracle }

private theorem ppmStep_L4_redact (oracle : PpmOracle) (st : PpmState) :
    Jvm.stepInstr (ppmL4Hooks oracle)
      (.invokevirtual ppmClsAdapter "redact"
        "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;") st =
    ppmDispatchRet 2 500 (ppmL3Hooks oracle) PreferencesProto_Companion_ADAPTER_1_redact_prog st := by
  rw [ppmStep_invokevirtual_adapter]; dsimp only [ppmL4Hooks]; unfold ppmL4StepInvokeVirtual
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

theorem preferencesProto_companion_adapter_redact_1_equiv (oracle : PpmOracle)
    (selfVal : PpmVal) (valueAddr : Nat) (m : PpmModel) (ch : UInt32)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? valueAddr = some (.instance ppmClsProto (ppmFields m ch)))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let newAddr := jh.objects.size
    let m' := ppmRedact oracle m
    ∃ endSt,
      Jvm.runJvmRes (ppmL4Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_redact_1_prog
        (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields m' 0)) := by
  dsimp only
  let newAddr := jh.objects.size
  let m' := ppmRedact oracle m
  let locs := (ppmInitState [(0, selfVal), (1, .heapRef valueAddr)] jh hp).locals
  have hcast := ppmStep_checkcast_self (ppmL4Hooks oracle) (pc := 2) (rest := [selfVal]) (locs := locs) (hp := hp) hget
  have hcall : Jvm.stepInstr (ppmL4Hooks oracle)
      (.invokevirtual ppmClsAdapter "redact"
        "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;")
      ⟨3, [.heapRef valueAddr, selfVal], locs, jh, hp⟩ =
      .inl (some ⟨4, [.heapRef newAddr], locs,
        (jh.alloc (.instance ppmClsProto (ppmFields m' 0))).2, hp⟩) := by
    obtain ⟨⟨epc, estk, elocs, ejh, ehp⟩, hRun, hJh, hHp⟩ := ppmRedact_run oracle selfVal valueAddr m ch jh hp hget hstat
    dsimp only at hJh hHp; subst hJh; subst hHp
    rw [ppmStep_L4_redact]
    apply ppmDispatchRet_eq
    · rfl
    · exact hRun
  refine ⟨⟨4, [.heapRef newAddr], locs,
    (jh.alloc (.instance ppmClsProto (ppmFields m' 0))).2, hp⟩, ?_, Jvm.jvmHeap_get?_alloc_self jh _⟩
  change Jvm.runJvmRes (ppmL4Hooks oracle) 15 PreferencesProto_Companion_ADAPTER_1_redact_1_prog
    ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 14) (locs := locs) (v := selfVal) rfl rfl]
  rw [ppmStep_aload (fuel := 13) (locs := locs) (v := .heapRef valueAddr) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 12) (instr := .checkcast ppmClsProto) rfl rfl hcast]
  rw [ppmRunRes_step_inl (fuel := 11)
    (instr := .invokevirtual ppmClsAdapter "redact"
      "(Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;")
    rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 10) (instr := .areturn) rfl rfl rfl

/-! ### Milestone 5B: `ADAPTER$1.decode` (#44) & `decode_1` Bridge (#45) -/

def ppmSignExtendI32 (v : UInt32) : UInt64 :=
  UInt64.ofBitVec (v.toBitVec.signExtend 64)

structure PpmDecodeAcc where
  model : PpmModel
  unknownAdded : List (UInt32 × UInt64)
  unknownRead : List UInt32

def ppmDecodeStep (oracle : PpmOracle) (acc : PpmDecodeAcc) : PpmDecodeEvent → PpmDecodeAcc
  | .alg v => { acc with model := { acc.model with algorithm := v } }
  | .algUnknownEnum r => { acc with unknownAdded := acc.unknownAdded ++ [(1, ppmSignExtendI32 r)] }
  | .shapeType v => { acc with model := { acc.model with currentShapeType := v } }
  | .shapeTypeUnknownEnum r => { acc with unknownAdded := acc.unknownAdded ++ [(2, ppmSignExtendI32 r)] }
  | .roundRect v =>
    { acc with model := { acc.model with roundRectangle := some (oracle.mergeSubmessage 3 acc.model.roundRectangle v) } }
  | .roundRectSessionId v =>
    { acc with model := { acc.model with roundRectangleSessionId := some (oracle.mergeSubmessage 14 acc.model.roundRectangleSessionId v) } }
  | .roundRectValueId v =>
    { acc with model := { acc.model with roundRectangleValueId := some (oracle.mergeSubmessage 15 acc.model.roundRectangleValueId v) } }
  | .darkTheme v => { acc with model := { acc.model with darkThemeConfig := v } }
  | .darkThemeUnknownEnum r => { acc with unknownAdded := acc.unknownAdded ++ [(4, ppmSignExtendI32 r)] }
  | .quickAccess v =>
    { acc with model := { acc.model with quickAccessSettings := acc.model.quickAccessSettings ++ [v] } }
  | .quickAccessUnknownEnum r => { acc with unknownAdded := acc.unknownAdded ++ [(5, ppmSignExtendI32 r)] }
  | .disableAgsl b => { acc with model := { acc.model with disableAgsl := b } }
  | .disableOpengl b => { acc with model := { acc.model with disableOpengl := b } }
  | .doNotKeepProcess b => { acc with model := { acc.model with doNotKeepProcess := b } }
  | .touchTool v => { acc with model := { acc.model with touchToolConfig := v } }
  | .touchToolUnknownEnum r => { acc with unknownAdded := acc.unknownAdded ++ [(9, ppmSignExtendI32 r)] }
  | .stylusTool v => { acc with model := { acc.model with stylusToolConfig := v } }
  | .stylusToolUnknownEnum r => { acc with unknownAdded := acc.unknownAdded ++ [(10, ppmSignExtendI32 r)] }
  | .mouseTool v => { acc with model := { acc.model with mouseToolConfig := v } }
  | .mouseToolUnknownEnum r => { acc with unknownAdded := acc.unknownAdded ++ [(11, ppmSignExtendI32 r)] }
  | .completedOnboarding b => { acc with model := { acc.model with completedClipboardWatchingOnboarding := b } }
  | .enableClipboard b => { acc with model := { acc.model with enableClipboardWatching := b } }
  | .syncMetered b => { acc with model := { acc.model with synchronizePatternCollectionsOnMeteredNetwork := b } }
  | .syncPeriod v =>
    { acc with model := { acc.model with
        patternCollectionsSynchronizationPeriod :=
          some (oracle.mergeSubmessage 17 acc.model.patternCollectionsSynchronizationPeriod v) } }
  | .syncPeriodSessionId v =>
    { acc with model := { acc.model with
        patternCollectionsSynchronizationPeriodSessionId :=
          some (oracle.mergeSubmessage 18 acc.model.patternCollectionsSynchronizationPeriodSessionId v) } }
  | .syncPeriodValueId v =>
    { acc with model := { acc.model with
        patternCollectionsSynchronizationPeriodValueId :=
          some (oracle.mergeSubmessage 19 acc.model.patternCollectionsSynchronizationPeriodValueId v) } }
  | .windowShapeClipping b => { acc with model := { acc.model with enableWindowShapeClipping := b } }
  | .pruningPeriod v =>
    { acc with model := { acc.model with
        cellStatePruningPeriod :=
          some (oracle.mergeSubmessage 21 acc.model.cellStatePruningPeriod v) } }
  | .pruningPeriodSessionId v =>
    { acc with model := { acc.model with
        cellStatePruningPeriodSessionId :=
          some (oracle.mergeSubmessage 22 acc.model.cellStatePruningPeriodSessionId v) } }
  | .pruningPeriodValueId v =>
    { acc with model := { acc.model with
        cellStatePruningPeriodValueId :=
          some (oracle.mergeSubmessage 23 acc.model.cellStatePruningPeriodValueId v) } }
  | .unknownTag extra _ _ => { acc with unknownRead := acc.unknownRead ++ [UInt32.ofNat (24 + extra)] }
  | .lenDelimMismatch st => { acc with unknownRead := acc.unknownRead ++ [st.toTag] }

def ppmDecodeFinishMerges (oracle : PpmOracle) (hasMerges : Bool) (m : PpmModel) : PpmModel :=
  if hasMerges then
    { m with
      roundRectangle := oracle.finishMergeSubmessage 3 m.roundRectangle
      roundRectangleSessionId := oracle.finishMergeSubmessage 14 m.roundRectangleSessionId
      roundRectangleValueId := oracle.finishMergeSubmessage 15 m.roundRectangleValueId
      patternCollectionsSynchronizationPeriod :=
        oracle.finishMergeSubmessage 17 m.patternCollectionsSynchronizationPeriod
      patternCollectionsSynchronizationPeriodSessionId :=
        oracle.finishMergeSubmessage 18 m.patternCollectionsSynchronizationPeriodSessionId
      patternCollectionsSynchronizationPeriodValueId :=
        oracle.finishMergeSubmessage 19 m.patternCollectionsSynchronizationPeriodValueId
      cellStatePruningPeriod := oracle.finishMergeSubmessage 21 m.cellStatePruningPeriod
      cellStatePruningPeriodSessionId := oracle.finishMergeSubmessage 22 m.cellStatePruningPeriodSessionId
      cellStatePruningPeriodValueId := oracle.finishMergeSubmessage 23 m.cellStatePruningPeriodValueId }
  else m

def ppmDecodeModel (oracle : PpmOracle) (hp : PpmHeap) : PpmDecodeAcc :=
  let folded := hp.readerEvents.foldl (ppmDecodeStep oracle)
    ⟨ppmDefaultModel, hp.readerUnknownAdded, hp.readerUnknownRead⟩
  { folded with
    model := ppmDecodeFinishMerges oracle hp.readerHasMerges { folded.model with unknownFields := hp.readerUnknown } }

def ppmDecodeThrowHook : Jvm.JvmThrowHook PpmExt PpmHeap := fun st instr =>
  match instr with
  | .invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" =>
    match st.heap.readerEvents, st.stack with
    | .algUnknownEnum rawVal :: evRest, .ext .protoReader :: .ext (.adapter .algorithm) :: _
    | .shapeTypeUnknownEnum rawVal :: evRest, .ext .protoReader :: .ext (.adapter .currentShapeType) :: _
    | .darkThemeUnknownEnum rawVal :: evRest, .ext .protoReader :: .ext (.adapter .darkThemeConfig) :: _
    | .touchToolUnknownEnum rawVal :: evRest, .ext .protoReader :: .ext (.adapter .toolConfig) :: _
    | .stylusToolUnknownEnum rawVal :: evRest, .ext .protoReader :: .ext (.adapter .toolConfig) :: _
    | .mouseToolUnknownEnum rawVal :: evRest, .ext .protoReader :: .ext (.adapter .toolConfig) :: _ =>
      let (exAddr, jh') := st.jvmHeap.alloc
        (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 rawVal)])
      some (.heapRef exAddr, jh', { st.heap with readerEvents := evRest })
    | _, _ => none
  | .invokevirtual "com/squareup/wire/ProtoAdapter" "tryDecode" "(Lcom/squareup/wire/ProtoReader;Ljava/util/List;)V" =>
    match st.heap.readerEvents, st.stack with
    | .quickAccessUnknownEnum rawVal :: evRest, .heapRef _ :: .ext .protoReader :: .ext (.adapter .quickAccess) :: _ =>
      let (exAddr, jh') := st.jvmHeap.alloc
        (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 rawVal)])
      some (.heapRef exAddr, jh', { st.heap with readerEvents := evRest })
    | _, _ => none
  | _ => none

private theorem ppmHStep_throw_caught {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel : Nat} {prog : List JvmInstr} {st st' : PpmState} {cls method desc : String}
    {exVal : PpmVal} {jh' : Jvm.JvmHeap PpmExt} {hp' : PpmHeap}
    (hfetch : prog[st.pc]? = some (.invokevirtual cls method desc))
    (hthrow : throwHook st (.invokevirtual cls method desc) = some (exVal, jh', hp'))
    (hdisp : Jvm.dispatchException hooks handlers st.pc { st with jvmHeap := jh', heap := hp' } exVal =
      some (.inl st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only
  rw [hfetch]; simp only [Jvm.canThrowInstr, ↓reduceIte, hthrow, hdisp]

private theorem ppmDecStep_inl {oracle : PpmOracle} {fuel : Nat} {prog : List JvmInstr}
    {st st' : PpmState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hnoathrow : ppmIsAthrow instr = false)
    (hnothrow : (if Jvm.canThrowInstr instr then ppmDecodeThrowHook st instr else none) = none)
    (hstep : Jvm.stepInstr (ppmL1Hooks oracle) instr st = .inl (some st')) :
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook (fuel + 1) prog st =
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook fuel prog st' :=
  ppmRunHandlers_step_inl hfetch hnobr hnoathrow hnothrow hstep

private theorem ppmHStep_goto {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.goto target)) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; rfl

private theorem ppmHStep_ifeq_zero {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.ifeq target)) (hz : hooks.isZero? v = some true) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; dsimp only; rw [hz]

private theorem ppmHStep_ifeq_nonzero {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {v : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.ifeq target)) (hnz : hooks.isZero? v = some false) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; dsimp only; rw [hnz]

private theorem ppmHStep_if_icmpeq_true {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {av bv : UInt32} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.if_icmpeq target)) (heq : (av == bv) = true) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; dsimp only [Jvm.JvmVal.asI32?]; rw [heq]; rfl

private theorem ppmHStep_if_icmpeq_false {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {av bv : UInt32} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.if_icmpeq target)) (hne : (av == bv) = false) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; dsimp only [Jvm.JvmVal.asI32?]; rw [hne]; rfl

private theorem ppmHStep_if_acmpne_true {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.if_acmpne target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some true) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; dsimp only; rw [href]

private theorem ppmHStep_if_acmpne_false {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {prog : List JvmInstr} {a b : PpmVal} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.if_acmpne target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; dsimp only; rw [href]

private theorem ppmHStep_tableswitch {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc target : Nat} {low : Int32} {targets : List Nat} {defT : Nat}
    {prog : List JvmInstr} {kv : UInt32} {rest : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.tableswitch low targets defT))
    (ht : Jvm.tableswitchTarget kv low targets defT = target) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, .i32 kv :: rest, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨target, rest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResWithHandlers.eq_def]; dsimp only; rw [hf]; dsimp only [Jvm.JvmVal.asI32?]; rw [ht]

private theorem ppmHStep_aload {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc slot : Nat} {prog : List JvmInstr} {v : PpmVal} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.aload slot)) (hl : locs slot = v) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  refine ppmRunHandlers_step_inl hf rfl rfl rfl ?_
  unfold Jvm.stepInstr; dsimp only; rw [hl]

private theorem ppmHStep_iload {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc slot : Nat} {prog : List JvmInstr} {v : PpmVal} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.iload slot)) (hl : locs slot = v) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  refine ppmRunHandlers_step_inl hf rfl rfl rfl ?_
  unfold Jvm.stepInstr; dsimp only; rw [hl]

private theorem ppmHStep_lload {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc slot : Nat} {prog : List JvmInstr} {v : PpmVal} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.lload slot)) (hl : locs slot = v) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  refine ppmRunHandlers_step_inl hf rfl rfl rfl ?_
  unfold Jvm.stepInstr; dsimp only; rw [hl]

private theorem ppmHStep_astore {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc slot : Nat} {prog : List JvmInstr} {v : PpmVal} {stk : List PpmVal}
    {locs locs' : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.astore slot)) (hl : setLocal locs slot v = locs') :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, stk, locs', jh, hp⟩ := by
  subst hl; exact ppmRunHandlers_step_inl hf rfl rfl rfl rfl

private theorem ppmHStep_istore {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc slot : Nat} {prog : List JvmInstr} {v : PpmVal} {stk : List PpmVal}
    {locs locs' : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.istore slot)) (hl : setLocal locs slot v = locs') :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, stk, locs', jh, hp⟩ := by
  subst hl; exact ppmRunHandlers_step_inl hf rfl rfl rfl rfl

private theorem ppmHStep_iconst {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {n : UInt32} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some (.iconst n)) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, .i32 n :: stk, locs, jh, hp⟩ :=
  ppmRunHandlers_step_inl hf rfl rfl rfl rfl

private theorem ppmHStep_aconstNull {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some .aconstNull) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, .null :: stk, locs, jh, hp⟩ :=
  ppmRunHandlers_step_inl hf rfl rfl rfl rfl

private theorem ppmHStep_nop {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some .nop) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, stk, locs, jh, hp⟩ :=
  ppmRunHandlers_step_inl hf rfl rfl rfl rfl

private theorem ppmHStep_i2l {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {fuel pc : Nat} {prog : List JvmInstr} {v : UInt32} {stk : List PpmVal}
    {locs : Nat → PpmVal} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hf : prog[pc]? = some .i2l) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog ⟨pc + 1, .i64 (ppmSignExtendI32 v) :: stk, locs, jh, hp⟩ :=
  ppmRunHandlers_step_inl hf rfl rfl rfl rfl

private def ppmDecodeLocs (selfVal : PpmVal) (m : PpmModel) (listAddr : Nat)
    (l25 : PpmVal) (tok : UInt64) (l30 l31 l32 l33 : PpmVal) : Nat → PpmVal
  | 0 => selfVal
  | 1 => .ext .protoReader
  | 2 => .ext (.alg m.algorithm)
  | 3 => .ext (.shapeType m.currentShapeType)
  | 4 => ppmOptRoundRectVal m.roundRectangle
  | 5 => ppmOptUuidVal m.roundRectangleSessionId
  | 6 => ppmOptUuidVal m.roundRectangleValueId
  | 7 => .ext (.darkTheme m.darkThemeConfig)
  | 8 => .heapRef listAddr
  | 9 => .i32 (ppmBoolToI32 m.disableAgsl)
  | 10 => .i32 (ppmBoolToI32 m.disableOpengl)
  | 11 => .i32 (ppmBoolToI32 m.doNotKeepProcess)
  | 12 => .ext (.toolConfig m.touchToolConfig)
  | 13 => .ext (.toolConfig m.stylusToolConfig)
  | 14 => .ext (.toolConfig m.mouseToolConfig)
  | 15 => .i32 (ppmBoolToI32 m.completedClipboardWatchingOnboarding)
  | 16 => .i32 (ppmBoolToI32 m.enableClipboardWatching)
  | 17 => .i32 (ppmBoolToI32 m.synchronizePatternCollectionsOnMeteredNetwork)
  | 18 => ppmOptPeriodVal m.patternCollectionsSynchronizationPeriod
  | 19 => ppmOptUuidVal m.patternCollectionsSynchronizationPeriodSessionId
  | 20 => ppmOptUuidVal m.patternCollectionsSynchronizationPeriodValueId
  | 21 => .i32 (ppmBoolToI32 m.enableWindowShapeClipping)
  | 22 => ppmOptPeriodVal m.cellStatePruningPeriod
  | 23 => ppmOptUuidVal m.cellStatePruningPeriodSessionId
  | 24 => ppmOptUuidVal m.cellStatePruningPeriodValueId
  | 25 => l25
  | 26 => .ext .protoReader
  | 27 => .i32 0
  | 28 => .i64 tok
  | 30 => l30
  | 31 => l31
  | 32 => l32
  | 33 => l33
  | _ => .i32 0

private theorem ppmDecodeLocs_set (selfVal : PpmVal) (m m' : PpmModel) (listAddr : Nat)
    (l25 l25' : PpmVal) (tok : UInt64) (l30 l31 l32 l33 l30' l31' l32' l33' : PpmVal) (slot : Nat) (v : PpmVal)
    (h : ∀ i, i ≤ 33 → setLocal (ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33) slot v i =
      ppmDecodeLocs selfVal m' listAddr l25' tok l30' l31' l32' l33' i)
    (hs : slot ≤ 33) :
    setLocal (ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33) slot v =
      ppmDecodeLocs selfVal m' listAddr l25' tok l30' l31' l32' l33' := by
  funext i
  by_cases hi : i ≤ 33
  · exact h i hi
  · have hne : i ≠ slot := by omega
    rw [ppmSetLocal_ne _ _ hne]
    unfold ppmDecodeLocs
    match i with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => omega
    | _ + 34 => rfl

private theorem ppmDecodeLocs_set_25 (s : PpmVal) (m : PpmModel) (la : Nat) (l25 : PpmVal) (tok : UInt64)
    (l30 l31 l32 l33 v : PpmVal) :
    setLocal (ppmDecodeLocs s m la l25 tok l30 l31 l32 l33) 25 v =
      ppmDecodeLocs s m la v tok l30 l31 l32 l33 :=
  ppmDecodeLocs_set s m m la l25 v tok l30 l31 l32 l33 l30 l31 l32 l33 25 v
    (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)

private theorem ppmDecodeLocs_set_30 (s : PpmVal) (m : PpmModel) (la : Nat) (l25 : PpmVal) (tok : UInt64)
    (l30 l31 l32 l33 v : PpmVal) :
    setLocal (ppmDecodeLocs s m la l25 tok l30 l31 l32 l33) 30 v =
      ppmDecodeLocs s m la l25 tok v l31 l32 l33 :=
  ppmDecodeLocs_set s m m la l25 l25 tok l30 l31 l32 l33 v l31 l32 l33 30 v
    (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)

private theorem ppmDecodeLocs_set_31 (s : PpmVal) (m : PpmModel) (la : Nat) (l25 : PpmVal) (tok : UInt64)
    (l30 l31 l32 l33 v : PpmVal) :
    setLocal (ppmDecodeLocs s m la l25 tok l30 l31 l32 l33) 31 v =
      ppmDecodeLocs s m la l25 tok l30 v l32 l33 :=
  ppmDecodeLocs_set s m m la l25 l25 tok l30 l31 l32 l33 l30 v l32 l33 31 v
    (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)

private theorem ppmDecodeLocs_set_32 (s : PpmVal) (m : PpmModel) (la : Nat) (l25 : PpmVal) (tok : UInt64)
    (l30 l31 l32 l33 v : PpmVal) :
    setLocal (ppmDecodeLocs s m la l25 tok l30 l31 l32 l33) 32 v =
      ppmDecodeLocs s m la l25 tok l30 l31 v l33 :=
  ppmDecodeLocs_set s m m la l25 l25 tok l30 l31 l32 l33 l30 l31 v l33 32 v
    (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)

private theorem ppmDecodeLocs_set_33 (s : PpmVal) (m : PpmModel) (la : Nat) (l25 : PpmVal) (tok : UInt64)
    (l30 l31 l32 l33 v : PpmVal) :
    setLocal (ppmDecodeLocs s m la l25 tok l30 l31 l32 l33) 33 v =
      ppmDecodeLocs s m la l25 tok l30 l31 l32 v :=
  ppmDecodeLocs_set s m m la l25 l25 tok l30 l31 l32 l33 l30 l31 l32 v 33 v
    (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)

private theorem ppmExtractQaElems_map (xs : List Nat) :
    ppmExtractQaElems (xs.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))) = some xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp only [List.map_cons, ppmExtractQaElems, ih, Option.map_some]

private theorem ppmStep_immutableCopyOf_arrayList {oracle : PpmOracle} {pc listAddr arrAddr : Nat}
    {name : String} {xs : List Nat} {rest : List PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr =
      some (.objArray "java/lang/Object" (xs.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray)) :
    Jvm.stepInstr (ppmBaseHooks oracle)
      (.invokestatic "com/squareup/wire/internal/Internal" "immutableCopyOf"
        "(Ljava/lang/String;Ljava/util/List;)Ljava/util/List;")
      ⟨pc, .heapRef listAddr :: .str name :: rest, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .ext (.qaList xs) :: rest, locs, jh, hp⟩) := by
  change (match jh.get? listAddr with
    | some (.instance "java/util/ArrayList" fields) =>
      match (fields.find? (fun (p : String × PpmVal) => p.1 == "arr")).map Prod.snd with
      | some (.heapRef a) =>
        match jh.get? a with
        | some (.objArray _ elems) =>
          match ppmExtractQaElems elems.toList with
          | some ys => Sum.inl (some ⟨pc + 1, Jvm.JvmVal.ext (PpmExt.qaList ys) :: rest, locs, jh, hp⟩)
          | none => Sum.inr none
        | _ => Sum.inr none
      | _ => Sum.inr none
    | _ => Sum.inr none : Option PpmState ⊕ Option PpmVal) = _
  rw [hgetList]
  change (match jh.get? arrAddr with
    | some (.objArray _ elems) =>
      match ppmExtractQaElems elems.toList with
      | some ys => Sum.inl (some ⟨pc + 1, Jvm.JvmVal.ext (PpmExt.qaList ys) :: rest, locs, jh, hp⟩)
      | none => Sum.inr none
    | _ => Sum.inr none : Option PpmState ⊕ Option PpmVal) = _
  rw [hgetArr]; dsimp only
  rw [ppmExtractQaElems_map]

private theorem ppmStep_tryDecode_quickAccess {oracle : PpmOracle} {pc listAddr arrAddr v : Nat}
    {elemCls : String} {elems : Array PpmVal} {rest : List PpmVal} {locs : Nat → PpmVal}
    {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {evRest : List PpmDecodeEvent}
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr = some (.objArray elemCls elems)) :
    Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "tryDecode" "(Lcom/squareup/wire/ProtoReader;Ljava/util/List;)V")
      ⟨pc, .heapRef listAddr :: .ext .protoReader :: .ext (.adapter .quickAccess) :: rest,
        locs, jh, { hp with readerEvents := .quickAccess v :: evRest }⟩ =
    .inl (some ⟨pc + 1, rest, locs,
      jh.set arrAddr (.objArray elemCls (elems.push (.ext (.qaElem v)))),
      { hp with readerEvents := evRest }⟩) := by
  change (match (.quickAccess v :: evRest : List PpmDecodeEvent), jh.get? listAddr with
    | .quickAccess v' :: evRest', some (.instance "java/util/ArrayList" fields) =>
      match (fields.find? (fun (p : String × PpmVal) => p.1 == "arr")).map Prod.snd with
      | some (.heapRef a) =>
        match jh.get? a with
        | some (.objArray c es) =>
          Sum.inl (some ⟨pc + 1, rest, locs,
            jh.set a (.objArray c (es.push (.ext (.qaElem v')))),
            { hp with readerEvents := evRest' }⟩)
        | _ => Sum.inr none
      | _ => Sum.inr none
    | _, _ => Sum.inr none : Option PpmState ⊕ Option PpmVal) = _
  rw [hgetList]
  change (match jh.get? arrAddr with
    | some (.objArray c es) =>
      Sum.inl (some ⟨pc + 1, rest, locs,
        jh.set arrAddr (.objArray c (es.push (.ext (.qaElem v)))),
        { hp with readerEvents := evRest }⟩)
    | _ => Sum.inr none : Option PpmState ⊕ Option PpmVal) = _
  rw [hgetArr]

private theorem ppmUnknownTag_ne_neg1 (extra : Nat) (hBound : extra < 1000000) :
    (UInt32.ofNat (24 + extra) == 4294967295) = false := by
  have hne : UInt32.ofNat (24 + extra) ≠ 4294967295 := by
    intro h
    have hval := congrArg UInt32.toNat h
    have hlt : 24 + extra < 2 ^ 32 := by omega
    have hlhs : (UInt32.ofNat (24 + extra)).toNat = 24 + extra := by
      change (24 + extra) % 2 ^ 32 = 24 + extra
      exact Nat.mod_eq_of_lt hlt
    have hrhs : (4294967295 : UInt32).toNat = 4294967295 := rfl
    omega
  exact beq_false_of_ne hne

private theorem ppmUnknownTag_tableswitch (extra : Nat) (hBound : extra < 1000000)
    (targets : List Nat) (hlen : targets.length ≤ 23) (defT : Nat) :
    Jvm.tableswitchTarget (UInt32.ofNat (24 + extra)) 1 targets defT = defT := by
  unfold Jvm.tableswitchTarget
  have h1 : (UInt32.ofNat (24 + extra)).toBitVec.toInt = ((24 + extra : Nat) : Int) := by
    have hnat : (UInt32.ofNat (24 + extra)).toBitVec.toNat = 24 + extra := by
      change (24 + extra) % 2 ^ 32 = 24 + extra
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [hnat]; omega), hnat]
  have hlow : (1 : Int32).toInt = 1 := rfl
  rw [h1, hlow]
  have hnot : ¬(0 ≤ ((24 + extra : Nat) : Int) - 1 ∧ ((24 + extra : Nat) : Int) - 1 < ↑targets.length) := by omega
  simp only [hnot, ↓reduceIte]

private theorem ppmDecodeDispatch_catch (oracle : PpmOracle) (pc hPc exAddr : Nat)
    (rawVal : UInt32) (stk : List PpmVal) (locs : Nat → PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hget : jh.get? exAddr = some (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 rawVal)]))
    (hmatch : (pc = 97 ∧ hPc = 100) ∨ (pc = 113 ∧ hPc = 116) ∨ (pc = 150 ∧ hPc = 153) ∨
              (pc = 167 ∧ hPc = 169) ∨ (pc = 203 ∧ hPc = 206) ∨ (pc = 219 ∧ hPc = 222) ∨
              (pc = 235 ∧ hPc = 238)) :
    Jvm.dispatchException (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers pc
      ⟨pc, stk, locs, jh, hp⟩ (.heapRef exAddr) =
    some (.inl ⟨hPc, [.heapRef exAddr], locs, jh, hp⟩) := by
  have hval : Jvm.isValidThrowableRef jh (.heapRef exAddr) = true := by
    unfold Jvm.isValidThrowableRef; dsimp only; rw [hget]; rfl
  have hm : Jvm.handlerMatches (ppmL1Hooks oracle) jh (.heapRef exAddr)
      ⟨0, 0, 0, some "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException"⟩ = some true := by
    unfold Jvm.handlerMatches Jvm.evalInstanceOf?
    dsimp only; rw [hget]; rfl
  have hm' : ∀ a b c, Jvm.handlerMatches (ppmL1Hooks oracle) jh (.heapRef exAddr)
      ⟨a, b, c, some "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException"⟩ = some true :=
    fun _ _ _ => hm
  rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (unfold Jvm.dispatchException PreferencesProto_Companion_ADAPTER_1_decode_handlers
     rw [hval]; dsimp only [Jvm.dispatchException.go]; simp only [hm', Bool.not_true, Bool.false_eq_true, ↓reduceIte]; rfl)

private theorem ppmDecodeArm_enum_catch {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel armPc hPc slot : Nat} {enumCls : String} {kind : PpmAdapterKind}
    {tag rawVal : UInt32} {selfVal l25 l30 l31 l32 l33 : PpmVal} {listAddr : Nat} {tok : UInt64}
    {m : PpmModel} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {ev : PpmDecodeEvent} {evs : List PpmDecodeEvent}
    {rest : List JvmInstr}
    (hdrop : prog.drop armPc =
      .nop :: .getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" ::
      .astore slot :: .goto 321 ::
      .astore 33 :: .aload 1 :: .iload 31 ::
      .getstatic "com/squareup/wire/FieldEncoding" "VARINT" "Lcom/squareup/wire/FieldEncoding;" ::
      .aload 33 :: .getfield "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" "value" "I" ::
      .i2l :: .invokestatic "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;" ::
      .invokevirtual "com/squareup/wire/ProtoReader" "addUnknownField" "(ILcom/squareup/wire/FieldEncoding;Ljava/lang/Object;)V" ::
      .goto 321 :: rest)
    (hl31 : l31 = .i32 tag)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresAd : (ppmL1Hooks oracle).resolveStatic ⟨armPc + 1, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hth : ppmDecodeThrowHook ⟨armPc + 3, [.ext .protoReader, .ext (.adapter kind)], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;") =
      some (.heapRef jh.objects.size,
        (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 rawVal)])).2,
        { hp with readerEvents := evs }))
    (hhpc : armPc + 6 = hPc)
    (hdisp : ((armPc + 3 = 97 ∧ hPc = 100) ∨ (armPc + 3 = 113 ∧ hPc = 116) ∨ (armPc + 3 = 150 ∧ hPc = 153) ∨
              (armPc + 3 = 167 ∧ hPc = 169) ∨ (armPc + 3 = 203 ∧ hPc = 206) ∨ (armPc + 3 = 219 ∧ hPc = 222) ∨
              (armPc + 3 = 235 ∧ hPc = 238))) :
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      (fuel + 14) prog ⟨armPc, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ =
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      fuel prog ⟨321, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 (.heapRef jh.objects.size),
        (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 rawVal)])).2,
        { hp with readerEvents := evs, readerUnknownAdded := hp.readerUnknownAdded ++ [(tag, ppmSignExtendI32 rawVal)] }⟩ := by
  subst hhpc; subst hl31
  let locs := ppmDecodeLocs selfVal m listAddr l25 tok l30 (.i32 tag) l32 l33
  let exAddr := jh.objects.size
  let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 rawVal)])).2
  let locs' := ppmDecodeLocs selfVal m listAddr l25 tok l30 (.i32 tag) l32 (.heapRef exAddr)
  have hstAd : Jvm.stepInstr (ppmL1Hooks oracle) (.getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨armPc + 1, [], locs, jh, { hp with readerEvents := ev :: evs }⟩ =
      .inl (some ⟨armPc + 2, [.ext (.adapter kind)], locs, jh, { hp with readerEvents := ev :: evs }⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hstat enumCls "ADAPTER", hresAd]
  have hgetEx : jh'.get? exAddr = some (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 rawVal)]) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hdp := ppmDecodeDispatch_catch oracle (armPc + 3) (armPc + 6) exAddr rawVal
    [.ext .protoReader, .ext (.adapter kind)] locs jh' { hp with readerEvents := evs } hgetEx hdisp
  have hstVar : Jvm.stepInstr (ppmL1Hooks oracle)
      (.getstatic "com/squareup/wire/FieldEncoding" "VARINT" "Lcom/squareup/wire/FieldEncoding;")
      ⟨armPc + 9, [.i32 tag, .ext .protoReader], locs', jh', { hp with readerEvents := evs }⟩ =
      .inl (some ⟨armPc + 10, [.ext (.fieldEncoding false), .i32 tag, .ext .protoReader], locs', jh', { hp with readerEvents := evs }⟩) := by
    unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]
    have hst' : jh'.getStatic? "com/squareup/wire/FieldEncoding" "VARINT" = none := hstat _ _
    rw [hst']; rfl
  have hgf := ppmStep_getfield (ppmL1Hooks oracle) "value" "I" (pc := armPc + 11)
    (rest := [.ext (.fieldEncoding false), .i32 tag, .ext .protoReader]) (locs := locs')
    (hp := { hp with readerEvents := evs }) hgetEx rfl
  have hlong : Jvm.stepInstr (ppmL1Hooks oracle) (.invokestatic "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;")
      ⟨armPc + 13, [.i64 (ppmSignExtendI32 rawVal), .ext (.fieldEncoding false), .i32 tag, .ext .protoReader],
        locs', jh', { hp with readerEvents := evs }⟩ =
      .inl (some ⟨armPc + 14, [.boxedLong (ppmSignExtendI32 rawVal), .ext (.fieldEncoding false), .i32 tag, .ext .protoReader],
        locs', jh', { hp with readerEvents := evs }⟩) := rfl
  have hadd : Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoReader" "addUnknownField" "(ILcom/squareup/wire/FieldEncoding;Ljava/lang/Object;)V")
      ⟨armPc + 14, [.boxedLong (ppmSignExtendI32 rawVal), .ext (.fieldEncoding false), .i32 tag, .ext .protoReader],
        locs', jh', { hp with readerEvents := evs }⟩ =
      .inl (some ⟨armPc + 15, [], locs', jh',
        { hp with readerEvents := evs, readerUnknownAdded := hp.readerUnknownAdded ++ [(tag, ppmSignExtendI32 rawVal)] }⟩) := rfl
  rw [ppmHStep_nop (fuel := fuel + 13) (ppmDrop_get0 hdrop)]
  rw [ppmDecStep_inl (fuel := fuel + 12) (ppmDrop_get_k hdrop (k := 1) rfl) rfl rfl rfl hstAd]
  rw [ppmHStep_aload (fuel := fuel + 11) (v := .ext .protoReader) (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
  rw [ppmHStep_throw_caught (fuel := fuel + 10) (ppmDrop_get_k hdrop (k := 3) rfl) hth hdp]
  rw [ppmHStep_astore (fuel := fuel + 9) (ppmDrop_get_k hdrop (k := 6) rfl) (ppmDecodeLocs_set_33 ..)]
  rw [ppmHStep_aload (fuel := fuel + 8) (v := .ext .protoReader) (ppmDrop_get_k hdrop (k := 7) rfl) rfl]
  rw [ppmHStep_iload (fuel := fuel + 7) (v := .i32 tag) (ppmDrop_get_k hdrop (k := 8) rfl) rfl]
  rw [ppmDecStep_inl (fuel := fuel + 6) (ppmDrop_get_k hdrop (k := 9) rfl) rfl rfl rfl hstVar]
  rw [ppmHStep_aload (fuel := fuel + 5) (v := .heapRef exAddr) (ppmDrop_get_k hdrop (k := 10) rfl) rfl]
  rw [ppmDecStep_inl (fuel := fuel + 4) (ppmDrop_get_k hdrop (k := 11) rfl) rfl rfl rfl hgf]
  rw [ppmHStep_i2l (fuel := fuel + 3) (ppmDrop_get_k hdrop (k := 12) rfl)]
  rw [ppmDecStep_inl (fuel := fuel + 2) (ppmDrop_get_k hdrop (k := 13) rfl) rfl rfl rfl hlong]
  rw [ppmDecStep_inl (fuel := fuel + 1) (ppmDrop_get_k hdrop (k := 14) rfl) rfl rfl rfl hadd]
  exact ppmHStep_goto (fuel := fuel) (ppmDrop_get_k hdrop (k := 15) rfl)

private theorem ppmDecodeArm_enum_ok {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel armPc slot : Nat} {enumCls : String} {kind : PpmAdapterKind} {vDec : PpmVal}
    {selfVal l25 l30 l31 l32 l33 : PpmVal} {listAddr : Nat} {tok : UInt64}
    {m m' : PpmModel} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {ev : PpmDecodeEvent} {evs : List PpmDecodeEvent}
    {rest : List JvmInstr}
    (hdrop : prog.drop armPc =
      .nop :: .getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" ::
      .astore slot :: .goto 321 :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresAd : (ppmL1Hooks oracle).resolveStatic ⟨armPc + 1, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hnoth : ppmDecodeThrowHook ⟨armPc + 3, [.ext .protoReader, .ext (.adapter kind)], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;") = none)
    (hdec : Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
      ⟨armPc + 3, [.ext .protoReader, .ext (.adapter kind)], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ =
      .inl (some ⟨armPc + 4, [vDec], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := evs }⟩))
    (hset : setLocal (ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33) slot vDec =
      ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33) :
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      (fuel + 6) prog ⟨armPc, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ =
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      fuel prog ⟨321, [], ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := evs }⟩ := by
  let locs := ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33
  have hstAd : Jvm.stepInstr (ppmL1Hooks oracle) (.getstatic enumCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨armPc + 1, [], locs, jh, { hp with readerEvents := ev :: evs }⟩ =
      .inl (some ⟨armPc + 2, [.ext (.adapter kind)], locs, jh, { hp with readerEvents := ev :: evs }⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hstat enumCls "ADAPTER", hresAd]
  rw [ppmHStep_nop (fuel := fuel + 5) (ppmDrop_get0 hdrop)]
  rw [ppmDecStep_inl (fuel := fuel + 4) (ppmDrop_get_k hdrop (k := 1) rfl) rfl rfl rfl hstAd]
  rw [ppmHStep_aload (fuel := fuel + 3) (v := .ext .protoReader) (ppmDrop_get_k hdrop (k := 2) rfl) rfl]
  rw [ppmDecStep_inl (fuel := fuel + 2) (ppmDrop_get_k hdrop (k := 3) rfl) rfl rfl (by simpa only [Jvm.canThrowInstr, ↓reduceIte] using hnoth) hdec]
  rw [ppmHStep_astore (fuel := fuel + 1) (ppmDrop_get_k hdrop (k := 4) rfl) hset]
  exact ppmHStep_goto (fuel := fuel) (ppmDrop_get_k hdrop (k := 5) rfl)

private theorem ppmDecodeArm_submsg {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel armPc slot : Nat} {msgCls : String} {kind : PpmAdapterKind} {tag : UInt32}
    {curVal newVal : PpmVal} {selfVal l25 l30 l31 l32 l33 : PpmVal} {listAddr : Nat} {tok : UInt64}
    {m m' : PpmModel} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {ev : PpmDecodeEvent} {evs : List PpmDecodeEvent}
    {rest : List JvmInstr}
    (hdrop : prog.drop armPc =
      .getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .iconst tag :: .aload slot ::
      .invokestatic "com/squareup/wire/internal/Internal" "decodeMessageOrDefer"
        "(Lcom/squareup/wire/ProtoAdapter;Lcom/squareup/wire/ProtoReader;ILjava/lang/Object;)Ljava/lang/Object;" ::
      .astore slot :: .goto 321 :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresAd : (ppmL1Hooks oracle).resolveStatic ⟨armPc, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hcur : ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33 slot = curVal)
    (hdec : Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokestatic "com/squareup/wire/internal/Internal" "decodeMessageOrDefer"
        "(Lcom/squareup/wire/ProtoAdapter;Lcom/squareup/wire/ProtoReader;ILjava/lang/Object;)Ljava/lang/Object;")
      ⟨armPc + 4, [curVal, .i32 tag, .ext .protoReader, .ext (.adapter kind)],
        ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ =
      .inl (some ⟨armPc + 5, [newVal],
        ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := evs }⟩))
    (hset : setLocal (ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33) slot newVal =
      ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33) :
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      (fuel + 7) prog ⟨armPc, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ =
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      fuel prog ⟨321, [], ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := evs }⟩ := by
  let locs := ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33
  have hstAd : Jvm.stepInstr (ppmL1Hooks oracle) (.getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨armPc, [], locs, jh, { hp with readerEvents := ev :: evs }⟩ =
      .inl (some ⟨armPc + 1, [.ext (.adapter kind)], locs, jh, { hp with readerEvents := ev :: evs }⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hstat msgCls "ADAPTER", hresAd]
  rw [ppmDecStep_inl (fuel := fuel + 6) (ppmDrop_get0 hdrop) rfl rfl rfl hstAd]
  rw [ppmHStep_aload (fuel := fuel + 5) (v := .ext .protoReader) (ppmDrop_get_k hdrop (k := 1) rfl) rfl]
  rw [ppmHStep_iconst (fuel := fuel + 4) (ppmDrop_get_k hdrop (k := 2) rfl)]
  rw [ppmHStep_aload (fuel := fuel + 3) (v := curVal) (ppmDrop_get_k hdrop (k := 3) rfl) hcur]
  rw [ppmDecStep_inl (fuel := fuel + 2) (ppmDrop_get_k hdrop (k := 4) rfl) rfl rfl rfl hdec]
  rw [ppmHStep_astore (fuel := fuel + 1) (ppmDrop_get_k hdrop (k := 5) rfl) hset]
  exact ppmHStep_goto (fuel := fuel) (ppmDrop_get_k hdrop (k := 6) rfl)

private theorem ppmDecodeArm_bool {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel armPc slot : Nat} {b : Bool}
    {selfVal l25 l30 l31 l32 l33 : PpmVal} {listAddr : Nat} {tok : UInt64}
    {m m' : PpmModel} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap} {ev : PpmDecodeEvent} {evs : List PpmDecodeEvent}
    {rest : List JvmInstr}
    (hdrop : prog.drop armPc =
      .getstatic "com/squareup/wire/ProtoAdapter" "BOOL" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload 1 :: .invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;" ::
      .checkcast "java/lang/Boolean" :: .invokevirtual "java/lang/Boolean" "booleanValue" "()Z" ::
      .istore slot :: .goto 321 :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hnoth : ppmDecodeThrowHook ⟨armPc + 2, [.ext .protoReader, .ext (.adapter .bool)], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;") = none)
    (hdec : Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoAdapter" "decode" "(Lcom/squareup/wire/ProtoReader;)Ljava/lang/Object;")
      ⟨armPc + 2, [.ext .protoReader, .ext (.adapter .bool)], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ =
      .inl (some ⟨armPc + 3, [.boxedBool b], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := evs }⟩))
    (hset : setLocal (ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33) slot (.i32 (ppmBoolToI32 b)) =
      ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33) :
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      (fuel + 7) prog ⟨armPc, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evs }⟩ =
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      fuel prog ⟨321, [], ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33, jh, { hp with readerEvents := evs }⟩ := by
  let locs := ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33
  have hstBool : Jvm.stepInstr (ppmL1Hooks oracle) (.getstatic "com/squareup/wire/ProtoAdapter" "BOOL" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨armPc, [], locs, jh, { hp with readerEvents := ev :: evs }⟩ =
      .inl (some ⟨armPc + 1, [.ext (.adapter .bool)], locs, jh, { hp with readerEvents := ev :: evs }⟩) := by
    unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]; rw [hstat "com/squareup/wire/ProtoAdapter" "BOOL"]; rfl
  have hcc : Jvm.stepInstr (ppmL1Hooks oracle) (.checkcast "java/lang/Boolean")
      ⟨armPc + 3, [.boxedBool b], locs, jh, { hp with readerEvents := evs }⟩ =
      .inl (some ⟨armPc + 4, [.boxedBool b], locs, jh, { hp with readerEvents := evs }⟩) := rfl
  have hbv : Jvm.stepInstr (ppmL1Hooks oracle) (.invokevirtual "java/lang/Boolean" "booleanValue" "()Z")
      ⟨armPc + 4, [.boxedBool b], locs, jh, { hp with readerEvents := evs }⟩ =
      .inl (some ⟨armPc + 5, [.i32 (ppmBoolToI32 b)], locs, jh, { hp with readerEvents := evs }⟩) := by
    cases b <;> rfl
  rw [ppmDecStep_inl (fuel := fuel + 6) (ppmDrop_get0 hdrop) rfl rfl rfl hstBool]
  rw [ppmHStep_aload (fuel := fuel + 5) (v := .ext .protoReader) (ppmDrop_get_k hdrop (k := 1) rfl) rfl]
  rw [ppmDecStep_inl (fuel := fuel + 4) (ppmDrop_get_k hdrop (k := 2) rfl) rfl rfl (by simpa only [Jvm.canThrowInstr, ↓reduceIte] using hnoth) hdec]
  rw [ppmDecStep_inl (fuel := fuel + 3) (ppmDrop_get_k hdrop (k := 3) rfl) rfl rfl rfl hcc]
  rw [ppmDecStep_inl (fuel := fuel + 2) (ppmDrop_get_k hdrop (k := 4) rfl) rfl rfl rfl hbv]
  rw [ppmHStep_istore (fuel := fuel + 1) (ppmDrop_get_k hdrop (k := 5) rfl) hset]
  exact ppmHStep_goto (fuel := fuel) (ppmDrop_get_k hdrop (k := 6) rfl)

private theorem ppmDecodeFinishMerge_step {oracle : PpmOracle} {prog : List JvmInstr}
    {fuel minFuel pc slot : Nat} {msgCls : String} {kind : PpmAdapterKind} {tag : UInt32}
    {curVal newVal : PpmVal} {selfVal l25 l30 l31 l32 l33 : PpmVal} {listAddr : Nat} {tok : UInt64}
    {m m' : PpmModel} {jh : Jvm.JvmHeap PpmExt} {hp : PpmHeap}
    {res : Jvm.JvmExecOutcome PpmExt × PpmState} {rest : List JvmInstr}
    (hfuel : minFuel + 6 ≤ fuel)
    (hdrop : prog.drop pc =
      .aload 1 :: .iconst tag :: .getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" ::
      .aload slot ::
      .invokestatic "com/squareup/wire/internal/Internal" "finishMerge"
        "(Lcom/squareup/wire/ProtoReader;ILcom/squareup/wire/ProtoAdapter;Ljava/lang/Object;)Ljava/lang/Object;" ::
      .astore slot :: rest)
    (hstat : ∀ c f, jh.getStatic? c f = none)
    (hresAd : (ppmL1Hooks oracle).resolveStatic ⟨pc + 2, [.i32 tag, .ext .protoReader], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, hp⟩ msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;" = some (.ext (.adapter kind)))
    (hcur : ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33 slot = curVal)
    (hfm : Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokestatic "com/squareup/wire/internal/Internal" "finishMerge"
        "(Lcom/squareup/wire/ProtoReader;ILcom/squareup/wire/ProtoAdapter;Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc + 4, [curVal, .ext (.adapter kind), .i32 tag, .ext .protoReader],
        ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, hp⟩ =
      .inl (some ⟨pc + 5, [newVal],
        ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, hp⟩))
    (hset : setLocal (ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33) slot newVal =
      ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33)
    (hcont : ∀ f, minFuel ≤ f → prog.drop (pc + 6) = rest →
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        f prog ⟨pc + 6, [], ppmDecodeLocs selfVal m' listAddr l25 tok l30 l31 l32 l33, jh, hp⟩ = some res) :
    Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      fuel prog ⟨pc, [], ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33, jh, hp⟩ = some res := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hd' : prog.drop (pc + 6) = rest := ppmDrop_advance hdrop (k := 6) rfl
  let locs := ppmDecodeLocs selfVal m listAddr l25 tok l30 l31 l32 l33
  have hstAd : Jvm.stepInstr (ppmL1Hooks oracle) (.getstatic msgCls "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
      ⟨pc + 2, [.i32 tag, .ext .protoReader], locs, jh, hp⟩ =
      .inl (some ⟨pc + 3, [.ext (.adapter kind), .i32 tag, .ext .protoReader], locs, jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hstat msgCls "ADAPTER", hresAd]
  rw [show k + (minFuel + 6) = (k + minFuel + 5) + 1 by omega, ppmHStep_aload (v := .ext .protoReader) (ppmDrop_get0 hdrop) rfl]
  rw [show k + minFuel + 5 = (k + minFuel + 4) + 1 by omega, ppmHStep_iconst (ppmDrop_get_k hdrop (k := 1) rfl)]
  rw [show k + minFuel + 4 = (k + minFuel + 3) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hdrop (k := 2) rfl) rfl rfl rfl hstAd]
  rw [show k + minFuel + 3 = (k + minFuel + 2) + 1 by omega, ppmHStep_aload (v := curVal) (ppmDrop_get_k hdrop (k := 3) rfl) hcur]
  rw [show k + minFuel + 2 = (k + minFuel + 1) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hdrop (k := 4) rfl) rfl rfl rfl hfm]
  rw [show k + minFuel + 1 = (k + minFuel) + 1 by omega, ppmHStep_astore (ppmDrop_get_k hdrop (k := 5) rfl) hset]
  exact hcont (k + minFuel) (by omega) hd'

private theorem ppmDecodeEpilogue_run (oracle : PpmOracle) (selfVal l25 l30 l31 l32 l33 : PpmVal)
    (arrAddr listAddr fuel : Nat) (m : PpmModel) (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hfuel : 120 ≤ fuel)
    (hArrLt : arrAddr < jh.objects.size)
    (hListLt : listAddr < jh.objects.size)
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr =
      some (.objArray "java/lang/Object" (m.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let mFin := ppmDecodeFinishMerges oracle hp.readerHasMerges { m with unknownFields := hp.readerUnknown }
    let hpFin : PpmHeap := { hp with readerMergesEnded := if hp.readerHasMerges then true else hp.readerMergesEnded }
    let newAddr := jh.objects.size
    ∃ endSt,
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        fuel PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨324, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33, jh, hp⟩ =
        some (.returned (.heapRef newAddr), endSt) ∧
      endSt.jvmHeap = (jh.alloc (.instance ppmClsProto (ppmFields mFin 0))).2 ∧
      endSt.heap = hpFin := by
  dsimp only
  let m0 : PpmModel := { m with unknownFields := hp.readerUnknown }
  let mFin := ppmDecodeFinishMerges oracle hp.readerHasMerges m0
  let hpFin : PpmHeap := { hp with readerMergesEnded := if hp.readerHasMerges then true else hp.readerMergesEnded }
  let newAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance ppmClsProto [])).2
  let jhEnd := (jh.alloc (.instance ppmClsProto (ppmFields mFin 0))).2
  have hd324 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 324 =
      PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 324 := rfl
  conv at hd324 => rhs; dsimp only [PreferencesProto_Companion_ADAPTER_1_decode_prog, List.drop]
  -- Shared continuation from pc 387 (alloc PreferencesProto + push 24 args + <init> + areturn)
  have hTail : ∀ (f : Nat) (hge : 50 ≤ f),
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        f PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨387, [], ppmDecodeLocs selfVal mFin listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33, jh, hpFin⟩ =
      some (.returned (.heapRef newAddr),
        ⟨429, [.heapRef newAddr], ppmDecodeLocs selfVal mFin listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33, jhEnd, hpFin⟩) := by
    intro f hge
    obtain ⟨rf, rfl⟩ := Nat.exists_eq_add_of_le' hge
    have hd387 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 387 = _ :=
      ppmDrop_advance hd324 (k := 63) rfl
    let locsF := ppmDecodeLocs selfVal mFin listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33
    have hcopy : Jvm.stepInstr (ppmBaseHooks oracle)
        (.invokestatic "com/squareup/wire/internal/Internal" "immutableCopyOf"
          "(Ljava/lang/String;Ljava/util/List;)Ljava/util/List;")
        ⟨97, [.heapRef listAddr, .str "quick_access_settings", .heapRef newAddr],
          (ppmInitState (ppmModelSlotsQa (.heapRef newAddr) mFin (.heapRef listAddr)) jh0 hpFin).locals,
          (jh.alloc (.instance ppmClsProto (ppmFields mFin 0).tail)).2, hpFin⟩ =
        .inl (some ⟨98, [.ext (.qaList mFin.quickAccessSettings), .heapRef newAddr],
          (ppmInitState (ppmModelSlotsQa (.heapRef newAddr) mFin (.heapRef listAddr)) jh0 hpFin).locals,
          (jh.alloc (.instance ppmClsProto (ppmFields mFin 0).tail)).2, hpFin⟩) := by
      have hQaEq : mFin.quickAccessSettings = m.quickAccessSettings := by
        dsimp only [mFin, m0, ppmDecodeFinishMerges]; split <;> rfl
      have hgetList' : (jh.alloc (.instance ppmClsProto (ppmFields mFin 0).tail)).2.get? listAddr =
          some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
        (ppmHeap_get?_alloc_ne (by omega)).trans hgetList
      have hgetArr' : (jh.alloc (.instance ppmClsProto (ppmFields mFin 0).tail)).2.get? arrAddr =
          some (.objArray "java/lang/Object" (mFin.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray) := by
        rw [hQaEq]; exact (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr
      exact ppmStep_immutableCopyOf_arrayList hgetList' hgetArr'
    have hcall : Jvm.stepInstr (ppmL1Hooks oracle) (.invokespecial ppmClsProto "<init>" ppmInitDesc)
        ⟨428,
          [.ext (.byteString mFin.unknownFields), ppmOptUuidVal mFin.cellStatePruningPeriodValueId,
           ppmOptUuidVal mFin.cellStatePruningPeriodSessionId, ppmOptPeriodVal mFin.cellStatePruningPeriod,
           .i32 (ppmBoolToI32 mFin.enableWindowShapeClipping),
           ppmOptUuidVal mFin.patternCollectionsSynchronizationPeriodValueId,
           ppmOptUuidVal mFin.patternCollectionsSynchronizationPeriodSessionId,
           ppmOptPeriodVal mFin.patternCollectionsSynchronizationPeriod,
           .i32 (ppmBoolToI32 mFin.synchronizePatternCollectionsOnMeteredNetwork),
           .i32 (ppmBoolToI32 mFin.enableClipboardWatching),
           .i32 (ppmBoolToI32 mFin.completedClipboardWatchingOnboarding),
           .ext (.toolConfig mFin.mouseToolConfig), .ext (.toolConfig mFin.stylusToolConfig),
           .ext (.toolConfig mFin.touchToolConfig), .i32 (ppmBoolToI32 mFin.doNotKeepProcess),
           .i32 (ppmBoolToI32 mFin.disableOpengl), .i32 (ppmBoolToI32 mFin.disableAgsl),
           .heapRef listAddr, .ext (.darkTheme mFin.darkThemeConfig),
           ppmOptUuidVal mFin.roundRectangleValueId, ppmOptUuidVal mFin.roundRectangleSessionId,
           ppmOptRoundRectVal mFin.roundRectangle, .ext (.shapeType mFin.currentShapeType),
           .ext (.alg mFin.algorithm), .heapRef newAddr, .heapRef newAddr],
          locsF, jh0, hpFin⟩ =
        .inl (some ⟨429, [.heapRef newAddr], locsF, jhEnd, hpFin⟩) := by
      have hinit := ppmInit_run_qa oracle mFin (.heapRef listAddr) jh hpFin (hstat ppmClsProto "ADAPTER") rfl hcopy
      dsimp only [ppmModelSlotsQa] at hinit
      rw [ppmStep_L1_protoInit]
      apply ppmDispatchVoid_eq
      · rfl
      · exact hinit
    have hccOptRR : ∀ (pc : Nat) (o : Option Nat) (s : List PpmVal),
        Jvm.stepInstr (ppmL1Hooks oracle) (.checkcast "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto")
          ⟨pc, ppmOptRoundRectVal o :: s, locsF, jh0, hpFin⟩ =
          .inl (some ⟨pc + 1, ppmOptRoundRectVal o :: s, locsF, jh0, hpFin⟩) := fun _ o _ => by cases o <;> rfl
    have hccOptUuid : ∀ (pc : Nat) (o : Option Nat) (s : List PpmVal),
        Jvm.stepInstr (ppmL1Hooks oracle) (.checkcast "com/alexvanyo/composelife/preferences/proto/UUIDProto")
          ⟨pc, ppmOptUuidVal o :: s, locsF, jh0, hpFin⟩ =
          .inl (some ⟨pc + 1, ppmOptUuidVal o :: s, locsF, jh0, hpFin⟩) := fun _ o _ => by cases o <;> rfl
    have hccOptPer : ∀ (pc : Nat) (o : Option Nat) (s : List PpmVal),
        Jvm.stepInstr (ppmL1Hooks oracle) (.checkcast "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto")
          ⟨pc, ppmOptPeriodVal o :: s, locsF, jh0, hpFin⟩ =
          .inl (some ⟨pc + 1, ppmOptPeriodVal o :: s, locsF, jh0, hpFin⟩) := fun _ o _ => by cases o <;> rfl
    rw [show rf + 50 = (rf + 49) + 1 by omega, ppmDecStep_inl (ppmDrop_get0 hd387) rfl rfl rfl
      (st' := ⟨388, [.heapRef newAddr], locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 49 = (rf + 48) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 1) rfl) rfl rfl rfl
      (st' := ⟨389, [.heapRef newAddr, .heapRef newAddr], locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 48 = (rf + 47) + 1 by omega, ppmHStep_aload (v := .ext (.alg mFin.algorithm)) (ppmDrop_get_k hd387 (k := 2) rfl) rfl]
    rw [show rf + 47 = (rf + 46) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 3) rfl) rfl rfl rfl
      (st' := ⟨391, _, locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 46 = (rf + 45) + 1 by omega, ppmHStep_aload (v := .ext (.shapeType mFin.currentShapeType)) (ppmDrop_get_k hd387 (k := 4) rfl) rfl]
    rw [show rf + 45 = (rf + 44) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 5) rfl) rfl rfl rfl
      (st' := ⟨393, _, locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 44 = (rf + 43) + 1 by omega, ppmHStep_aload (v := ppmOptRoundRectVal mFin.roundRectangle) (ppmDrop_get_k hd387 (k := 6) rfl) rfl]
    rw [show rf + 43 = (rf + 42) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 7) rfl) rfl rfl rfl (hccOptRR ..)]
    rw [show rf + 42 = (rf + 41) + 1 by omega, ppmHStep_aload (v := ppmOptUuidVal mFin.roundRectangleSessionId) (ppmDrop_get_k hd387 (k := 8) rfl) rfl]
    rw [show rf + 41 = (rf + 40) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 9) rfl) rfl rfl rfl (hccOptUuid ..)]
    rw [show rf + 40 = (rf + 39) + 1 by omega, ppmHStep_aload (v := ppmOptUuidVal mFin.roundRectangleValueId) (ppmDrop_get_k hd387 (k := 10) rfl) rfl]
    rw [show rf + 39 = (rf + 38) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 11) rfl) rfl rfl rfl (hccOptUuid ..)]
    rw [show rf + 38 = (rf + 37) + 1 by omega, ppmHStep_aload (v := .ext (.darkTheme mFin.darkThemeConfig)) (ppmDrop_get_k hd387 (k := 12) rfl) rfl]
    rw [show rf + 37 = (rf + 36) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 13) rfl) rfl rfl rfl
      (st' := ⟨401, _, locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 36 = (rf + 35) + 1 by omega, ppmHStep_aload (v := .heapRef listAddr) (ppmDrop_get_k hd387 (k := 14) rfl) rfl]
    rw [show rf + 35 = (rf + 34) + 1 by omega, ppmHStep_iload (v := .i32 (ppmBoolToI32 mFin.disableAgsl)) (ppmDrop_get_k hd387 (k := 15) rfl) rfl]
    rw [show rf + 34 = (rf + 33) + 1 by omega, ppmHStep_iload (v := .i32 (ppmBoolToI32 mFin.disableOpengl)) (ppmDrop_get_k hd387 (k := 16) rfl) rfl]
    rw [show rf + 33 = (rf + 32) + 1 by omega, ppmHStep_iload (v := .i32 (ppmBoolToI32 mFin.doNotKeepProcess)) (ppmDrop_get_k hd387 (k := 17) rfl) rfl]
    rw [show rf + 32 = (rf + 31) + 1 by omega, ppmHStep_aload (v := .ext (.toolConfig mFin.touchToolConfig)) (ppmDrop_get_k hd387 (k := 18) rfl) rfl]
    rw [show rf + 31 = (rf + 30) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 19) rfl) rfl rfl rfl
      (st' := ⟨407, _, locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 30 = (rf + 29) + 1 by omega, ppmHStep_aload (v := .ext (.toolConfig mFin.stylusToolConfig)) (ppmDrop_get_k hd387 (k := 20) rfl) rfl]
    rw [show rf + 29 = (rf + 28) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 21) rfl) rfl rfl rfl
      (st' := ⟨409, _, locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 28 = (rf + 27) + 1 by omega, ppmHStep_aload (v := .ext (.toolConfig mFin.mouseToolConfig)) (ppmDrop_get_k hd387 (k := 22) rfl) rfl]
    rw [show rf + 27 = (rf + 26) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 23) rfl) rfl rfl rfl
      (st' := ⟨411, _, locsF, jh0, hpFin⟩) rfl]
    rw [show rf + 26 = (rf + 25) + 1 by omega, ppmHStep_iload (v := .i32 (ppmBoolToI32 mFin.completedClipboardWatchingOnboarding)) (ppmDrop_get_k hd387 (k := 24) rfl) rfl]
    rw [show rf + 25 = (rf + 24) + 1 by omega, ppmHStep_iload (v := .i32 (ppmBoolToI32 mFin.enableClipboardWatching)) (ppmDrop_get_k hd387 (k := 25) rfl) rfl]
    rw [show rf + 24 = (rf + 23) + 1 by omega, ppmHStep_iload (v := .i32 (ppmBoolToI32 mFin.synchronizePatternCollectionsOnMeteredNetwork)) (ppmDrop_get_k hd387 (k := 26) rfl) rfl]
    rw [show rf + 23 = (rf + 22) + 1 by omega, ppmHStep_aload (v := ppmOptPeriodVal mFin.patternCollectionsSynchronizationPeriod) (ppmDrop_get_k hd387 (k := 27) rfl) rfl]
    rw [show rf + 22 = (rf + 21) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 28) rfl) rfl rfl rfl (hccOptPer ..)]
    rw [show rf + 21 = (rf + 20) + 1 by omega, ppmHStep_aload (v := ppmOptUuidVal mFin.patternCollectionsSynchronizationPeriodSessionId) (ppmDrop_get_k hd387 (k := 29) rfl) rfl]
    rw [show rf + 20 = (rf + 19) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 30) rfl) rfl rfl rfl (hccOptUuid ..)]
    rw [show rf + 19 = (rf + 18) + 1 by omega, ppmHStep_aload (v := ppmOptUuidVal mFin.patternCollectionsSynchronizationPeriodValueId) (ppmDrop_get_k hd387 (k := 31) rfl) rfl]
    rw [show rf + 18 = (rf + 17) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 32) rfl) rfl rfl rfl (hccOptUuid ..)]
    rw [show rf + 17 = (rf + 16) + 1 by omega, ppmHStep_iload (v := .i32 (ppmBoolToI32 mFin.enableWindowShapeClipping)) (ppmDrop_get_k hd387 (k := 33) rfl) rfl]
    rw [show rf + 16 = (rf + 15) + 1 by omega, ppmHStep_aload (v := ppmOptPeriodVal mFin.cellStatePruningPeriod) (ppmDrop_get_k hd387 (k := 34) rfl) rfl]
    rw [show rf + 15 = (rf + 14) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 35) rfl) rfl rfl rfl (hccOptPer ..)]
    rw [show rf + 14 = (rf + 13) + 1 by omega, ppmHStep_aload (v := ppmOptUuidVal mFin.cellStatePruningPeriodSessionId) (ppmDrop_get_k hd387 (k := 36) rfl) rfl]
    rw [show rf + 13 = (rf + 12) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 37) rfl) rfl rfl rfl (hccOptUuid ..)]
    rw [show rf + 12 = (rf + 11) + 1 by omega, ppmHStep_aload (v := ppmOptUuidVal mFin.cellStatePruningPeriodValueId) (ppmDrop_get_k hd387 (k := 38) rfl) rfl]
    rw [show rf + 11 = (rf + 10) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 39) rfl) rfl rfl rfl (hccOptUuid ..)]
    have hUnkEq : mFin.unknownFields = hp.readerUnknown := by dsimp only [mFin, m0, ppmDecodeFinishMerges]; split <;> rfl
    rw [show rf + 10 = (rf + 9) + 1 by omega, ppmHStep_aload (v := .ext (.byteString mFin.unknownFields)) (ppmDrop_get_k hd387 (k := 40) rfl) (by change Jvm.JvmVal.ext (PpmExt.byteString hp.readerUnknown) = _; rw [hUnkEq])]
    rw [show rf + 9 = (rf + 8) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd387 (k := 41) rfl) rfl rfl rfl hcall]
    exact ppmRunHandlers_step_inr (ppmDrop_get_k hd387 (k := 42) rfl) rfl rfl rfl rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
  have hEndMsg : Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokevirtual "com/squareup/wire/ProtoReader" "endMessageAndGetUnknownFields" "(J)Lokio/ByteString;")
      ⟨326, [.i64 hp.readerToken, .ext .protoReader],
        ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33, jh, hp⟩ =
      .inl (some ⟨327, [.ext (.byteString hp.readerUnknown)],
        ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33, jh, hp⟩) := by
    change (if hp.readerToken == hp.readerToken then
      Sum.inl (some ⟨327, [Jvm.JvmVal.ext (PpmExt.byteString hp.readerUnknown)],
        ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33, jh, hp⟩)
      else Sum.inr none : Option PpmState ⊕ Option PpmVal) = _
    simp only [beq_self_eq_true, ↓reduceIte]
  have hset25 : setLocal (ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33) 25
      (.ext (.byteString hp.readerUnknown)) =
      ppmDecodeLocs selfVal m0 listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33 :=
    ppmDecodeLocs_set selfVal m m0 listAddr l25 (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33 l30 l31 l32 l33 25 _
      (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)
  have hHasM : Jvm.stepInstr (ppmL1Hooks oracle)
      (.invokestatic "com/squareup/wire/internal/Internal" "hasMerges" "(Lcom/squareup/wire/ProtoReader;)Z")
      ⟨329, [.ext .protoReader], ppmDecodeLocs selfVal m0 listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33, jh, hp⟩ =
      .inl (some ⟨330, [.i32 (ppmBoolToI32 hp.readerHasMerges)],
        ppmDecodeLocs selfVal m0 listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33, jh, hp⟩) := rfl
  refine ⟨⟨429, [.heapRef newAddr], ppmDecodeLocs selfVal mFin listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33, jhEnd, hpFin⟩, ?_, rfl, rfl⟩
  rw [show k + 120 = (k + 119) + 1 by omega, ppmHStep_aload (v := .ext .protoReader) (ppmDrop_get0 hd324) rfl]
  rw [show k + 119 = (k + 118) + 1 by omega, ppmHStep_lload (v := .i64 hp.readerToken) (ppmDrop_get_k hd324 (k := 1) rfl) rfl]
  rw [show k + 118 = (k + 117) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd324 (k := 2) rfl) rfl rfl rfl hEndMsg]
  rw [show k + 117 = (k + 116) + 1 by omega, ppmHStep_astore (ppmDrop_get_k hd324 (k := 3) rfl) hset25]
  rw [show k + 116 = (k + 115) + 1 by omega, ppmHStep_aload (v := .ext .protoReader) (ppmDrop_get_k hd324 (k := 4) rfl) rfl]
  rw [show k + 115 = (k + 114) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd324 (k := 5) rfl) rfl rfl rfl hHasM]
  cases hhm : hp.readerHasMerges with
  | false =>
    rw [show k + 114 = (k + 113) + 1 by omega, ppmHStep_ifeq_zero (ppmDrop_get_k hd324 (k := 6) rfl) rfl]
    have hHpEq : hpFin = hp := by cases hp; dsimp only [hpFin] at hhm ⊢; rw [hhm]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hMEq : mFin = m0 := by simp only [mFin, ppmDecodeFinishMerges, hhm, Bool.false_eq_true, ↓reduceIte]
    have hRes := hTail (k + 113) (by omega)
    simpa only [hHpEq, hMEq] using hRes
  | true =>
    rw [show k + 114 = (k + 113) + 1 by omega, ppmHStep_ifeq_nonzero (ppmDrop_get_k hd324 (k := 6) rfl) rfl]
    have hd331 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 331 = _ := ppmDrop_advance hd324 (k := 7) rfl
    have hfmRR : ∀ (pc : Nat) (tag : UInt32) (o : Option Nat) (l : Nat → PpmVal),
        Jvm.stepInstr (ppmL1Hooks oracle)
          (.invokestatic "com/squareup/wire/internal/Internal" "finishMerge"
            "(Lcom/squareup/wire/ProtoReader;ILcom/squareup/wire/ProtoAdapter;Ljava/lang/Object;)Ljava/lang/Object;")
          ⟨pc, [ppmOptRoundRectVal o, .ext (.adapter .roundRectangle), .i32 tag, .ext .protoReader], l, jh, hp⟩ =
          .inl (some ⟨pc + 1, [ppmOptRoundRectVal (oracle.finishMergeSubmessage tag o)], l, jh, hp⟩) :=
      fun _ _ o _ => by cases o <;> rfl
    have hfmUuid : ∀ (pc : Nat) (tag : UInt32) (o : Option Nat) (l : Nat → PpmVal),
        Jvm.stepInstr (ppmL1Hooks oracle)
          (.invokestatic "com/squareup/wire/internal/Internal" "finishMerge"
            "(Lcom/squareup/wire/ProtoReader;ILcom/squareup/wire/ProtoAdapter;Ljava/lang/Object;)Ljava/lang/Object;")
          ⟨pc, [ppmOptUuidVal o, .ext (.adapter .uuid), .i32 tag, .ext .protoReader], l, jh, hp⟩ =
          .inl (some ⟨pc + 1, [ppmOptUuidVal (oracle.finishMergeSubmessage tag o)], l, jh, hp⟩) :=
      fun _ _ o _ => by cases o <;> rfl
    have hfmPer : ∀ (pc : Nat) (tag : UInt32) (o : Option Nat) (l : Nat → PpmVal),
        Jvm.stepInstr (ppmL1Hooks oracle)
          (.invokestatic "com/squareup/wire/internal/Internal" "finishMerge"
            "(Lcom/squareup/wire/ProtoReader;ILcom/squareup/wire/ProtoAdapter;Ljava/lang/Object;)Ljava/lang/Object;")
          ⟨pc, [ppmOptPeriodVal o, .ext (.adapter .dateTimePeriod), .i32 tag, .ext .protoReader], l, jh, hp⟩ =
          .inl (some ⟨pc + 1, [ppmOptPeriodVal (oracle.finishMergeSubmessage tag o)], l, jh, hp⟩) :=
      fun _ _ o _ => by cases o <;> rfl
    have hsetM : ∀ (mx my : PpmModel) (slot : Nat) (v : PpmVal),
        (∀ i, i ≤ 33 → setLocal (ppmDecodeLocs selfVal mx listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33) slot v i =
          ppmDecodeLocs selfVal my listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33 i) → slot ≤ 33 →
        setLocal (ppmDecodeLocs selfVal mx listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33) slot v =
          ppmDecodeLocs selfVal my listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33 :=
      fun mx my slot v h hs => ppmDecodeLocs_set selfVal mx my listAddr (.ext (.byteString hp.readerUnknown)) (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33 l30 l31 l32 l33 slot v h hs
    refine ppmDecodeFinishMerge_step (minFuel := k + 107) (kind := .roundRectangle)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle })
      (by omega) hd331 hstat rfl rfl (hfmRR ..) (hsetM _ _ 4 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f1 hf1 hd1
    refine ppmDecodeFinishMerge_step (minFuel := k + 101) (kind := .uuid)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle,
                       roundRectangleSessionId := oracle.finishMergeSubmessage 14 m0.roundRectangleSessionId })
      (by omega) hd1 hstat rfl rfl (hfmUuid ..) (hsetM _ _ 5 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f2 hf2 hd2
    refine ppmDecodeFinishMerge_step (minFuel := k + 95) (kind := .uuid)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle,
                       roundRectangleSessionId := oracle.finishMergeSubmessage 14 m0.roundRectangleSessionId,
                       roundRectangleValueId := oracle.finishMergeSubmessage 15 m0.roundRectangleValueId })
      (by omega) hd2 hstat rfl rfl (hfmUuid ..) (hsetM _ _ 6 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f3 hf3 hd3
    refine ppmDecodeFinishMerge_step (minFuel := k + 89) (kind := .dateTimePeriod)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle,
                       roundRectangleSessionId := oracle.finishMergeSubmessage 14 m0.roundRectangleSessionId,
                       roundRectangleValueId := oracle.finishMergeSubmessage 15 m0.roundRectangleValueId,
                       patternCollectionsSynchronizationPeriod := oracle.finishMergeSubmessage 17 m0.patternCollectionsSynchronizationPeriod })
      (by omega) hd3 hstat rfl rfl (hfmPer ..) (hsetM _ _ 18 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f4 hf4 hd4
    refine ppmDecodeFinishMerge_step (minFuel := k + 83) (kind := .uuid)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle,
                       roundRectangleSessionId := oracle.finishMergeSubmessage 14 m0.roundRectangleSessionId,
                       roundRectangleValueId := oracle.finishMergeSubmessage 15 m0.roundRectangleValueId,
                       patternCollectionsSynchronizationPeriod := oracle.finishMergeSubmessage 17 m0.patternCollectionsSynchronizationPeriod,
                       patternCollectionsSynchronizationPeriodSessionId := oracle.finishMergeSubmessage 18 m0.patternCollectionsSynchronizationPeriodSessionId })
      (by omega) hd4 hstat rfl rfl (hfmUuid ..) (hsetM _ _ 19 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f5 hf5 hd5
    refine ppmDecodeFinishMerge_step (minFuel := k + 77) (kind := .uuid)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle,
                       roundRectangleSessionId := oracle.finishMergeSubmessage 14 m0.roundRectangleSessionId,
                       roundRectangleValueId := oracle.finishMergeSubmessage 15 m0.roundRectangleValueId,
                       patternCollectionsSynchronizationPeriod := oracle.finishMergeSubmessage 17 m0.patternCollectionsSynchronizationPeriod,
                       patternCollectionsSynchronizationPeriodSessionId := oracle.finishMergeSubmessage 18 m0.patternCollectionsSynchronizationPeriodSessionId,
                       patternCollectionsSynchronizationPeriodValueId := oracle.finishMergeSubmessage 19 m0.patternCollectionsSynchronizationPeriodValueId })
      (by omega) hd5 hstat rfl rfl (hfmUuid ..) (hsetM _ _ 20 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f6 hf6 hd6
    refine ppmDecodeFinishMerge_step (minFuel := k + 71) (kind := .dateTimePeriod)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle,
                       roundRectangleSessionId := oracle.finishMergeSubmessage 14 m0.roundRectangleSessionId,
                       roundRectangleValueId := oracle.finishMergeSubmessage 15 m0.roundRectangleValueId,
                       patternCollectionsSynchronizationPeriod := oracle.finishMergeSubmessage 17 m0.patternCollectionsSynchronizationPeriod,
                       patternCollectionsSynchronizationPeriodSessionId := oracle.finishMergeSubmessage 18 m0.patternCollectionsSynchronizationPeriodSessionId,
                       patternCollectionsSynchronizationPeriodValueId := oracle.finishMergeSubmessage 19 m0.patternCollectionsSynchronizationPeriodValueId,
                       cellStatePruningPeriod := oracle.finishMergeSubmessage 21 m0.cellStatePruningPeriod })
      (by omega) hd6 hstat rfl rfl (hfmPer ..) (hsetM _ _ 22 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f7 hf7 hd7
    refine ppmDecodeFinishMerge_step (minFuel := k + 65) (kind := .uuid)
      (m' := { m0 with roundRectangle := oracle.finishMergeSubmessage 3 m0.roundRectangle,
                       roundRectangleSessionId := oracle.finishMergeSubmessage 14 m0.roundRectangleSessionId,
                       roundRectangleValueId := oracle.finishMergeSubmessage 15 m0.roundRectangleValueId,
                       patternCollectionsSynchronizationPeriod := oracle.finishMergeSubmessage 17 m0.patternCollectionsSynchronizationPeriod,
                       patternCollectionsSynchronizationPeriodSessionId := oracle.finishMergeSubmessage 18 m0.patternCollectionsSynchronizationPeriodSessionId,
                       patternCollectionsSynchronizationPeriodValueId := oracle.finishMergeSubmessage 19 m0.patternCollectionsSynchronizationPeriodValueId,
                       cellStatePruningPeriod := oracle.finishMergeSubmessage 21 m0.cellStatePruningPeriod,
                       cellStatePruningPeriodSessionId := oracle.finishMergeSubmessage 22 m0.cellStatePruningPeriodSessionId })
      (by omega) hd7 hstat rfl rfl (hfmUuid ..) (hsetM _ _ 23 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f8 hf8 hd8
    refine ppmDecodeFinishMerge_step (minFuel := k + 59) (kind := .uuid)
      (m' := ppmDecodeFinishMerges oracle true m0)
      (by omega) hd8 hstat rfl rfl (hfmUuid ..) (hsetM _ _ 24 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)) ?_
    intro f9 hf9 hd9
    obtain ⟨r9, rfl⟩ := Nat.exists_eq_add_of_le' hf9
    rw [show r9 + (k + 59) = (r9 + k + 58) + 1 by omega, ppmHStep_aload (v := .ext .protoReader) (ppmDrop_get0 hd9) rfl]
    rw [show r9 + k + 58 = (r9 + k + 57) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd9 (k := 1) rfl) rfl rfl rfl
      (st' := ⟨387, [], ppmDecodeLocs selfVal (ppmDecodeFinishMerges oracle true m0) listAddr (.ext (.byteString hp.readerUnknown)) hp.readerToken l30 l31 l32 l33, jh, { hp with readerMergesEnded := true }⟩) rfl]
    have hRes := hTail (r9 + k + 57) (by omega)
    simpa only [hhm, ↓reduceIte, mFin, hpFin] using hRes

private theorem ppmDecodeLoop_step (oracle : PpmOracle) (selfVal : PpmVal)
    (arrAddr listAddr : Nat) (hNeArrList : arrAddr ≠ listAddr)
    (ev : PpmDecodeEvent) (evRest : List PpmDecodeEvent)
    (baseFuel : Nat) (m : PpmModel) (l25 l30 l31 l32 l33 : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hArrLt : arrAddr < jh.objects.size)
    (hListLt : listAddr < jh.objects.size)
    (hgetList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hgetArr : jh.get? arrAddr = some (.objArray "java/lang/Object"
      (m.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray))
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let acc' := ppmDecodeStep oracle ⟨m, hp.readerUnknownAdded, hp.readerUnknownRead⟩ ev
    let hp' : PpmHeap := { hp with
      readerEvents := evRest
      readerUnknownAdded := acc'.unknownAdded
      readerUnknownRead := acc'.unknownRead }
    ∃ rem l30' l31' l32' l33' jh',
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (baseFuel + 40) PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨71, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evRest }⟩ =
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (baseFuel + rem) PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨71, [], ppmDecodeLocs selfVal acc'.model listAddr l25 hp.readerToken l30' l31' l32' l33', jh', hp'⟩ ∧
      arrAddr < jh'.objects.size ∧
      listAddr < jh'.objects.size ∧
      jh'.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) ∧
      jh'.get? arrAddr = some (.objArray "java/lang/Object"
        (acc'.model.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray) ∧
      (∀ c f, jh'.getStatic? c f = none) := by
  dsimp only
  have hd71 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 71 =
      PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 71 := rfl
  conv at hd71 => rhs; dsimp only [PreferencesProto_Companion_ADAPTER_1_decode_prog, List.drop]
  have hd88 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 88 = _ := ppmDrop_advance hd71 (k := 17) rfl
  have hd92 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 92 = _ := ppmDrop_advance hd71 (k := 21) rfl
  have hd94 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 94 = _ := ppmDrop_advance hd71 (k := 23) rfl
  have hd110 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 110 = _ := ppmDrop_advance hd71 (k := 39) rfl
  have hd126 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 126 = _ := ppmDrop_advance hd71 (k := 55) rfl
  have hd133 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 133 = _ := ppmDrop_advance hd71 (k := 62) rfl
  have hd140 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 140 = _ := ppmDrop_advance hd71 (k := 69) rfl
  have hd147 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 147 = _ := ppmDrop_advance hd71 (k := 76) rfl
  have hd163 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 163 = _ := ppmDrop_advance hd71 (k := 92) rfl
  have hd179 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 179 = _ := ppmDrop_advance hd71 (k := 108) rfl
  have hd186 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 186 = _ := ppmDrop_advance hd71 (k := 115) rfl
  have hd193 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 193 = _ := ppmDrop_advance hd71 (k := 122) rfl
  have hd200 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 200 = _ := ppmDrop_advance hd71 (k := 129) rfl
  have hd216 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 216 = _ := ppmDrop_advance hd71 (k := 145) rfl
  have hd232 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 232 = _ := ppmDrop_advance hd71 (k := 161) rfl
  have hd248 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 248 = _ := ppmDrop_advance hd71 (k := 177) rfl
  have hd255 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 255 = _ := ppmDrop_advance hd71 (k := 184) rfl
  have hd262 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 262 = _ := ppmDrop_advance hd71 (k := 191) rfl
  have hd269 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 269 = _ := ppmDrop_advance hd71 (k := 198) rfl
  have hd276 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 276 = _ := ppmDrop_advance hd71 (k := 205) rfl
  have hd283 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 283 = _ := ppmDrop_advance hd71 (k := 212) rfl
  have hd290 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 290 = _ := ppmDrop_advance hd71 (k := 219) rfl
  have hd297 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 297 = _ := ppmDrop_advance hd71 (k := 226) rfl
  have hd304 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 304 = _ := ppmDrop_advance hd71 (k := 233) rfl
  have hd311 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 311 = _ := ppmDrop_advance hd71 (k := 240) rfl
  have hd318 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 318 = _ := ppmDrop_advance hd71 (k := 247) rfl
  have hd321 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 321 = _ := ppmDrop_advance hd71 (k := 250) rfl
  have hLoopBack : ∀ (f : Nat) (locs : Nat → PpmVal) (jh' : Jvm.JvmHeap PpmExt) (hp' : PpmHeap),
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (f + 3) PreferencesProto_Companion_ADAPTER_1_decode_prog ⟨321, [], locs, jh', hp'⟩ =
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        f PreferencesProto_Companion_ADAPTER_1_decode_prog ⟨71, [], locs, jh', hp'⟩ := by
    intro f locs jh' hp'
    rw [ppmHStep_nop (fuel := f + 2) (ppmDrop_get0 hd321)]
    rw [ppmHStep_nop (fuel := f + 1) (ppmDrop_get_k hd321 (k := 1) rfl)]
    rw [ppmHStep_goto (fuel := f) (ppmDrop_get_k hd321 (k := 2) rfl)]
  have hLoopBack322 : ∀ (f : Nat) (locs : Nat → PpmVal) (jh' : Jvm.JvmHeap PpmExt) (hp' : PpmHeap),
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (f + 2) PreferencesProto_Companion_ADAPTER_1_decode_prog ⟨322, [], locs, jh', hp'⟩ =
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        f PreferencesProto_Companion_ADAPTER_1_decode_prog ⟨71, [], locs, jh', hp'⟩ := by
    intro f locs jh' hp'
    rw [ppmHStep_nop (fuel := f + 1) (ppmDrop_get_k hd321 (k := 1) rfl)]
    rw [ppmHStep_goto (fuel := f) (ppmDrop_get_k hd321 (k := 2) rfl)]
  let locs32 := ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33
  have hTagNe : (ev.tag == 4294967295) = false := by
    cases ev with
    | unknownTag extra hBound _ => exact ppmUnknownTag_ne_neg1 extra hBound
    | lenDelimMismatch st => cases st <;> rfl
    | _ => rfl
  have hstLD : Jvm.stepInstr (ppmL1Hooks oracle)
      (.getstatic "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED" "Lcom/squareup/wire/FieldEncoding;")
      ⟨84, [.ext (.fieldEncoding ev.isLenDelim)], locs32, jh, { hp with readerEvents := ev :: evRest }⟩ =
      .inl (some ⟨85, [.ext (.fieldEncoding true), .ext (.fieldEncoding ev.isLenDelim)],
        locs32, jh, { hp with readerEvents := ev :: evRest }⟩) := by
    unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]
    rw [hstat "com/squareup/wire/FieldEncoding" "LENGTH_DELIMITED"]; rfl
  have hHdr : ∀ (target : Nat) (nextFuel : Nat)
      (hAfter :
        if ev.isLenDelim = false then
          target = 92 ∧ nextFuel = baseFuel + 25
        else
          target = Jvm.tableswitchTarget ev.tag 1 [88, 88, 92, 88, 92, 88, 88, 88, 88, 88, 88, 88, 88, 92, 92, 88, 92, 92, 92, 88] 92 ∧
          nextFuel = baseFuel + 23),
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (baseFuel + 40) PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨71, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33, jh, { hp with readerEvents := ev :: evRest }⟩ =
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        nextFuel PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨target, [], locs32, jh, { hp with readerEvents := ev :: evRest }⟩ := by
    intro target nextFuel hAfter
    rw [ppmHStep_nop (fuel := baseFuel + 39) (ppmDrop_get0 hd71)]
    rw [ppmHStep_aload (fuel := baseFuel + 38) (v := .ext .protoReader) (ppmDrop_get_k hd71 (k := 1) rfl) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 37) (ppmDrop_get_k hd71 (k := 2) rfl) rfl rfl rfl
      (st' := ⟨74, [.i32 ev.tag], _, jh, { hp with readerEvents := ev :: evRest }⟩) rfl]
    rw [ppmHStep_istore (fuel := baseFuel + 36) (ppmDrop_get_k hd71 (k := 3) rfl) (ppmDecodeLocs_set_30 ..)]
    rw [ppmHStep_iload (fuel := baseFuel + 35) (v := .i32 ev.tag) (ppmDrop_get_k hd71 (k := 4) rfl) rfl]
    rw [ppmHStep_iconst (fuel := baseFuel + 34) (ppmDrop_get_k hd71 (k := 5) rfl)]
    rw [ppmHStep_if_icmpeq_false (fuel := baseFuel + 33) (ppmDrop_get_k hd71 (k := 6) rfl) hTagNe]
    rw [ppmHStep_iload (fuel := baseFuel + 32) (v := .i32 ev.tag) (ppmDrop_get_k hd71 (k := 7) rfl) rfl]
    rw [ppmHStep_istore (fuel := baseFuel + 31) (ppmDrop_get_k hd71 (k := 8) rfl) (ppmDecodeLocs_set_31 ..)]
    rw [ppmHStep_iconst (fuel := baseFuel + 30) (ppmDrop_get_k hd71 (k := 9) rfl)]
    rw [ppmHStep_istore (fuel := baseFuel + 29) (ppmDrop_get_k hd71 (k := 10) rfl) (ppmDecodeLocs_set_32 ..)]
    rw [ppmHStep_aload (fuel := baseFuel + 28) (v := .ext .protoReader) (ppmDrop_get_k hd71 (k := 11) rfl) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 27) (ppmDrop_get_k hd71 (k := 12) rfl) rfl rfl rfl
      (st' := ⟨84, [.ext (.fieldEncoding ev.isLenDelim)], locs32, jh, { hp with readerEvents := ev :: evRest }⟩) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 26) (ppmDrop_get_k hd71 (k := 13) rfl) rfl rfl rfl hstLD]
    cases hld : ev.isLenDelim with
    | false =>
      simp only [hld, ↓reduceIte] at hAfter
      rcases hAfter with ⟨rfl, rfl⟩
      rw [ppmHStep_if_acmpne_false (fuel := baseFuel + 25) (ppmDrop_get_k hd71 (k := 14) rfl) rfl]
    | true =>
      simp only [hld, Bool.true_eq_false, ↓reduceIte] at hAfter
      rcases hAfter with ⟨rfl, rfl⟩
      rw [ppmHStep_if_acmpne_true (fuel := baseFuel + 25) (ppmDrop_get_k hd71 (k := 14) rfl) rfl]
      rw [ppmHStep_iload (fuel := baseFuel + 24) (v := .i32 ev.tag) (ppmDrop_get_k hd71 (k := 15) rfl) rfl]
      rw [ppmHStep_tableswitch (fuel := baseFuel + 23) (ppmDrop_get_k hd71 (k := 16) rfl) rfl]
  have hSw2 : ∀ (armPc f : Nat),
      Jvm.tableswitchTarget ev.tag 1 [94, 110, 126, 147, 163, 179, 186, 193, 200, 216, 232, 248, 255, 133, 140, 262, 269, 276, 283, 290, 297, 304, 311] 318 = armPc →
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (f + 2) PreferencesProto_Companion_ADAPTER_1_decode_prog ⟨92, [], locs32, jh, { hp with readerEvents := ev :: evRest }⟩ =
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        f PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨armPc, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33, jh, { hp with readerEvents := ev :: evRest }⟩ := by
    intro armPc f ht
    rw [ppmHStep_iload (fuel := f + 1) (v := .i32 ev.tag) (ppmDrop_get0 hd92) rfl]
    rw [ppmHStep_tableswitch (fuel := f) (ppmDrop_get_k hd92 (k := 1) rfl) ht]
  have hSetLoc : ∀ (m' : PpmModel) (slot : Nat) (v : PpmVal),
      (∀ i, i ≤ 33 → setLocal (ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33) slot v i =
        ppmDecodeLocs selfVal m' listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33 i) → slot ≤ 33 →
      setLocal (ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33) slot v =
        ppmDecodeLocs selfVal m' listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33 :=
    fun m' slot v h hs => ppmDecodeLocs_set selfVal m m' listAddr l25 l25 hp.readerToken
      (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33 (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33 slot v h hs
  have hMergeRR : ∀ (pc : Nat) (tag : UInt32) (v : Nat), ev = .roundRect v →
      Jvm.stepInstr (ppmL1Hooks oracle)
        (.invokestatic "com/squareup/wire/internal/Internal" "decodeMessageOrDefer"
          "(Lcom/squareup/wire/ProtoAdapter;Lcom/squareup/wire/ProtoReader;ILjava/lang/Object;)Ljava/lang/Object;")
        ⟨pc, [ppmOptRoundRectVal m.roundRectangle, .i32 tag, .ext .protoReader, .ext (.adapter .roundRectangle)],
          ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33, jh, { hp with readerEvents := ev :: evRest }⟩ =
        .inl (some ⟨pc + 1, [.ext (.roundRect (oracle.mergeSubmessage tag m.roundRectangle v))],
          ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33, jh, { hp with readerEvents := evRest }⟩) := by
    intro _ _ _ hev; subst hev; cases m.roundRectangle <;> rfl
  have hMergeUuid : ∀ (pc : Nat) (tag : UInt32) (o : Option Nat) (v : Nat),
      (ev = .roundRectSessionId v ∨ ev = .roundRectValueId v ∨ ev = .syncPeriodSessionId v ∨
       ev = .syncPeriodValueId v ∨ ev = .pruningPeriodSessionId v ∨ ev = .pruningPeriodValueId v) →
      Jvm.stepInstr (ppmL1Hooks oracle)
        (.invokestatic "com/squareup/wire/internal/Internal" "decodeMessageOrDefer"
          "(Lcom/squareup/wire/ProtoAdapter;Lcom/squareup/wire/ProtoReader;ILjava/lang/Object;)Ljava/lang/Object;")
        ⟨pc, [ppmOptUuidVal o, .i32 tag, .ext .protoReader, .ext (.adapter .uuid)],
          ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33, jh, { hp with readerEvents := ev :: evRest }⟩ =
        .inl (some ⟨pc + 1, [.ext (.uuid (oracle.mergeSubmessage tag o v))],
          ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33, jh, { hp with readerEvents := evRest }⟩) := by
    intro _ _ o _ h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> (cases o <;> rfl)
  have hMergePer : ∀ (pc : Nat) (tag : UInt32) (o : Option Nat) (v : Nat),
      (ev = .syncPeriod v ∨ ev = .pruningPeriod v) →
      Jvm.stepInstr (ppmL1Hooks oracle)
        (.invokestatic "com/squareup/wire/internal/Internal" "decodeMessageOrDefer"
          "(Lcom/squareup/wire/ProtoAdapter;Lcom/squareup/wire/ProtoReader;ILjava/lang/Object;)Ljava/lang/Object;")
        ⟨pc, [ppmOptPeriodVal o, .i32 tag, .ext .protoReader, .ext (.adapter .dateTimePeriod)],
          ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33, jh, { hp with readerEvents := ev :: evRest }⟩ =
        .inl (some ⟨pc + 1, [.ext (.period (oracle.mergeSubmessage tag o v))],
          ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 ev.tag) (.i32 ev.tag) (.i32 0) l33, jh, { hp with readerEvents := evRest }⟩) := by
    intro _ _ o _ h; rcases h with rfl | rfl <;> (cases o <;> rfl)
  cases ev with
  | alg v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with algorithm := v }
    refine ⟨14, .i32 1, .i32 1, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 94 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_ok (fuel := baseFuel + 17) (kind := .algorithm) (ev := .alg v) (m' := m') hd94 hstat rfl rfl rfl
      (hSetLoc m' 2 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 14)]
  | algUnknownEnum r =>
    dsimp only [ppmDecodeStep]
    let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)])).2
    refine ⟨6, .i32 1, .i32 1, .i32 0, .heapRef jh.objects.size, jh', ?_,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetList,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 94 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_catch (fuel := baseFuel + 9) (kind := .algorithm) (ev := .algUnknownEnum r) (tag := 1) (rawVal := r)
      hd94 rfl hstat rfl rfl rfl (Or.inl ⟨rfl, rfl⟩), hLoopBack (baseFuel + 6)]
  | shapeType v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with currentShapeType := v }
    refine ⟨14, .i32 2, .i32 2, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 110 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_ok (fuel := baseFuel + 17) (kind := .currentShapeType) (ev := .shapeType v) (m' := m') hd110 hstat rfl rfl rfl
      (hSetLoc m' 3 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 14)]
  | shapeTypeUnknownEnum r =>
    dsimp only [ppmDecodeStep]
    let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)])).2
    refine ⟨6, .i32 2, .i32 2, .i32 0, .heapRef jh.objects.size, jh', ?_,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetList,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 110 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_catch (fuel := baseFuel + 9) (kind := .currentShapeType) (ev := .shapeTypeUnknownEnum r) (tag := 2) (rawVal := r)
      hd110 rfl hstat rfl rfl rfl (Or.inr (Or.inl ⟨rfl, rfl⟩)), hLoopBack (baseFuel + 6)]
  | roundRect v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with roundRectangle := some (oracle.mergeSubmessage 3 m.roundRectangle v) }
    refine ⟨11, .i32 3, .i32 3, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 126 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .roundRectangle) (m' := m') hd126 hstat rfl rfl
      (hMergeRR 130 3 v rfl)
      (hSetLoc m' 4 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | roundRectSessionId v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with roundRectangleSessionId := some (oracle.mergeSubmessage 14 m.roundRectangleSessionId v) }
    refine ⟨11, .i32 14, .i32 14, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 133 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .uuid) (m' := m') hd133 hstat rfl rfl
      (hMergeUuid 137 14 m.roundRectangleSessionId v (Or.inl rfl))
      (hSetLoc m' 5 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | roundRectValueId v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with roundRectangleValueId := some (oracle.mergeSubmessage 15 m.roundRectangleValueId v) }
    refine ⟨11, .i32 15, .i32 15, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 140 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .uuid) (m' := m') hd140 hstat rfl rfl
      (hMergeUuid 144 15 m.roundRectangleValueId v (Or.inr (Or.inl rfl)))
      (hSetLoc m' 6 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | darkTheme v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with darkThemeConfig := v }
    refine ⟨14, .i32 4, .i32 4, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 147 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_ok (fuel := baseFuel + 17) (kind := .darkThemeConfig) (ev := .darkTheme v) (m' := m') hd147 hstat rfl rfl rfl
      (hSetLoc m' 7 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 14)]
  | darkThemeUnknownEnum r =>
    dsimp only [ppmDecodeStep]
    let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)])).2
    refine ⟨6, .i32 4, .i32 4, .i32 0, .heapRef jh.objects.size, jh', ?_,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetList,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 147 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_catch (fuel := baseFuel + 9) (kind := .darkThemeConfig) (ev := .darkThemeUnknownEnum r) (tag := 4) (rawVal := r)
      hd147 rfl hstat rfl rfl rfl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hLoopBack (baseFuel + 6)]
  | quickAccess v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with quickAccessSettings := m.quickAccessSettings ++ [v] }
    let jh' := jh.set arrAddr (.objArray "java/lang/Object"
      ((m.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray.push (.ext (.qaElem v))))
    have hstQa : Jvm.stepInstr (ppmL1Hooks oracle)
        (.getstatic "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨164, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33, jh, { hp with readerEvents := .quickAccess v :: evRest }⟩ =
        .inl (some ⟨165, [.ext (.adapter .quickAccess)], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33, jh, { hp with readerEvents := .quickAccess v :: evRest }⟩) := by
      unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]
      rw [hstat "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER"]; rfl
    have htry := ppmStep_tryDecode_quickAccess (oracle := oracle) (pc := 167) (v := v) (rest := [])
      (locs := ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33)
      (hp := hp) (evRest := evRest) hgetList hgetArr
    have hArrEq : ((m.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray.push (.ext (.qaElem v))) =
        (m'.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray := by
      apply Array.toList_inj.mp; dsimp only [m']
      simp only [Array.toList_push, List.map_append, List.map_singleton]
    have hLocEq : ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33 =
        ppmDecodeLocs selfVal m' listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33 := by
      funext i; unfold ppmDecodeLocs; match i with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl
      | _ + 34 => rfl
    refine ⟨12, .i32 5, .i32 5, .i32 0, l33, jh', ?_,
      by unfold jh' Jvm.JvmHeap.set; split <;> simp [hArrLt],
      by unfold jh' Jvm.JvmHeap.set; split <;> simp [hListLt],
      (ppmHeap_set_preserves_ne hNeArrList).trans hgetList,
      by rw [← hArrEq]; exact ppmHeap_set_self_of_get hgetArr,
      fun c f => by unfold jh' Jvm.JvmHeap.set; split <;> exact hstat c f⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 163 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmHStep_nop (fuel := baseFuel + 20) (ppmDrop_get0 hd163)]
    rw [ppmDecStep_inl (fuel := baseFuel + 19) (ppmDrop_get_k hd163 (k := 1) rfl) rfl rfl rfl hstQa]
    rw [ppmHStep_aload (fuel := baseFuel + 18) (v := .ext .protoReader) (ppmDrop_get_k hd163 (k := 2) rfl) rfl]
    rw [ppmHStep_aload (fuel := baseFuel + 17) (v := .heapRef listAddr) (ppmDrop_get_k hd163 (k := 3) rfl) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 16) (ppmDrop_get_k hd163 (k := 4) rfl) rfl rfl rfl htry]
    rw [ppmHStep_goto (fuel := baseFuel + 15) (ppmDrop_get_k hd163 (k := 5) rfl)]
    rw [hLoopBack (baseFuel + 12), hLocEq]
  | quickAccessUnknownEnum r =>
    dsimp only [ppmDecodeStep]
    let exAddr := jh.objects.size
    let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)])).2
    have hstQa : Jvm.stepInstr (ppmL1Hooks oracle)
        (.getstatic "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER" "Lcom/squareup/wire/ProtoAdapter;")
        ⟨164, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33, jh, { hp with readerEvents := .quickAccessUnknownEnum r :: evRest }⟩ =
        .inl (some ⟨165, [.ext (.adapter .quickAccess)], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33, jh, { hp with readerEvents := .quickAccessUnknownEnum r :: evRest }⟩) := by
      unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]
      rw [hstat "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto" "ADAPTER"]; rfl
    have hgetEx : jh'.get? exAddr = some (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)]) :=
      Jvm.jvmHeap_get?_alloc_self jh _
    have hdp := ppmDecodeDispatch_catch oracle 167 169 exAddr r
      [.heapRef listAddr, .ext .protoReader, .ext (.adapter .quickAccess)]
      (ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) l33) jh' { hp with readerEvents := evRest } hgetEx
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    have hstVar : Jvm.stepInstr (ppmL1Hooks oracle)
        (.getstatic "com/squareup/wire/FieldEncoding" "VARINT" "Lcom/squareup/wire/FieldEncoding;")
        ⟨172, [.i32 5, .ext .protoReader], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) (.heapRef exAddr), jh', { hp with readerEvents := evRest }⟩ =
        .inl (some ⟨173, [.ext (.fieldEncoding false), .i32 5, .ext .protoReader], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) (.heapRef exAddr), jh', { hp with readerEvents := evRest }⟩) := by
      unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]
      have hst' : jh'.getStatic? "com/squareup/wire/FieldEncoding" "VARINT" = none := hstat _ _
      rw [hst']; rfl
    have hgf := ppmStep_getfield (ppmL1Hooks oracle) "value" "I" (pc := 174)
      (rest := [.ext (.fieldEncoding false), .i32 5, .ext .protoReader])
      (locs := ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) (.heapRef exAddr))
      (hp := { hp with readerEvents := evRest }) hgetEx rfl
    refine ⟨3, .i32 5, .i32 5, .i32 0, .heapRef exAddr, jh', ?_,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetList,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 163 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmHStep_nop (fuel := baseFuel + 20) (ppmDrop_get0 hd163)]
    rw [ppmDecStep_inl (fuel := baseFuel + 19) (ppmDrop_get_k hd163 (k := 1) rfl) rfl rfl rfl hstQa]
    rw [ppmHStep_aload (fuel := baseFuel + 18) (v := .ext .protoReader) (ppmDrop_get_k hd163 (k := 2) rfl) rfl]
    rw [ppmHStep_aload (fuel := baseFuel + 17) (v := .heapRef listAddr) (ppmDrop_get_k hd163 (k := 3) rfl) rfl]
    rw [ppmHStep_throw_caught (fuel := baseFuel + 16) (ppmDrop_get_k hd163 (k := 4) rfl) rfl hdp]
    rw [ppmHStep_astore (fuel := baseFuel + 15) (ppmDrop_get_k hd163 (k := 6) rfl) (ppmDecodeLocs_set_33 ..)]
    rw [ppmHStep_aload (fuel := baseFuel + 14) (v := .ext .protoReader) (ppmDrop_get_k hd163 (k := 7) rfl) rfl]
    rw [ppmHStep_iload (fuel := baseFuel + 13) (v := .i32 5) (ppmDrop_get_k hd163 (k := 8) rfl) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 12) (ppmDrop_get_k hd163 (k := 9) rfl) rfl rfl rfl hstVar]
    rw [ppmHStep_aload (fuel := baseFuel + 11) (v := .heapRef exAddr) (ppmDrop_get_k hd163 (k := 10) rfl) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 10) (ppmDrop_get_k hd163 (k := 11) rfl) rfl rfl rfl hgf]
    rw [ppmHStep_i2l (fuel := baseFuel + 9) (ppmDrop_get_k hd163 (k := 12) rfl)]
    rw [ppmDecStep_inl (fuel := baseFuel + 8) (ppmDrop_get_k hd163 (k := 13) rfl) rfl rfl rfl
      (st' := ⟨177, [.boxedLong (ppmSignExtendI32 r), .ext (.fieldEncoding false), .i32 5, .ext .protoReader], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) (.heapRef exAddr), jh', { hp with readerEvents := evRest }⟩) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 7) (ppmDrop_get_k hd163 (k := 14) rfl) rfl rfl rfl
      (st' := ⟨178, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 5) (.i32 5) (.i32 0) (.heapRef exAddr), jh', { hp with readerEvents := evRest, readerUnknownAdded := hp.readerUnknownAdded ++ [(5, ppmSignExtendI32 r)] }⟩) rfl]
    rw [ppmHStep_goto (fuel := baseFuel + 6) (ppmDrop_get_k hd163 (k := 15) rfl)]
    rw [hLoopBack (baseFuel + 3)]
  | disableAgsl b =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with disableAgsl := b }
    refine ⟨13, .i32 6, .i32 6, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 179 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_bool (fuel := baseFuel + 16) (b := b) (ev := .disableAgsl b) (m' := m') hd179 hstat rfl rfl
      (hSetLoc m' 9 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 13)]
  | disableOpengl b =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with disableOpengl := b }
    refine ⟨13, .i32 7, .i32 7, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 186 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_bool (fuel := baseFuel + 16) (b := b) (ev := .disableOpengl b) (m' := m') hd186 hstat rfl rfl
      (hSetLoc m' 10 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 13)]
  | doNotKeepProcess b =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with doNotKeepProcess := b }
    refine ⟨13, .i32 8, .i32 8, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 193 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_bool (fuel := baseFuel + 16) (b := b) (ev := .doNotKeepProcess b) (m' := m') hd193 hstat rfl rfl
      (hSetLoc m' 11 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 13)]
  | touchTool v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with touchToolConfig := v }
    refine ⟨14, .i32 9, .i32 9, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 200 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_ok (fuel := baseFuel + 17) (kind := .toolConfig) (ev := .touchTool v) (m' := m') hd200 hstat rfl rfl rfl
      (hSetLoc m' 12 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 14)]
  | touchToolUnknownEnum r =>
    dsimp only [ppmDecodeStep]
    let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)])).2
    refine ⟨6, .i32 9, .i32 9, .i32 0, .heapRef jh.objects.size, jh', ?_,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetList,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 200 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_catch (fuel := baseFuel + 9) (kind := .toolConfig) (ev := .touchToolUnknownEnum r) (tag := 9) (rawVal := r)
      hd200 rfl hstat rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))), hLoopBack (baseFuel + 6)]
  | stylusTool v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with stylusToolConfig := v }
    refine ⟨14, .i32 10, .i32 10, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 216 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_ok (fuel := baseFuel + 17) (kind := .toolConfig) (ev := .stylusTool v) (m' := m') hd216 hstat rfl rfl rfl
      (hSetLoc m' 13 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 14)]
  | stylusToolUnknownEnum r =>
    dsimp only [ppmDecodeStep]
    let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)])).2
    refine ⟨6, .i32 10, .i32 10, .i32 0, .heapRef jh.objects.size, jh', ?_,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetList,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 216 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_catch (fuel := baseFuel + 9) (kind := .toolConfig) (ev := .stylusToolUnknownEnum r) (tag := 10) (rawVal := r)
      hd216 rfl hstat rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))), hLoopBack (baseFuel + 6)]
  | mouseTool v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with mouseToolConfig := v }
    refine ⟨14, .i32 11, .i32 11, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 232 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_ok (fuel := baseFuel + 17) (kind := .toolConfig) (ev := .mouseTool v) (m' := m') hd232 hstat rfl rfl rfl
      (hSetLoc m' 14 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 14)]
  | mouseToolUnknownEnum r =>
    dsimp only [ppmDecodeStep]
    let jh' := (jh.alloc (.instance "com/squareup/wire/ProtoAdapter$EnumConstantNotFoundException" [("value", .i32 r)])).2
    refine ⟨6, .i32 11, .i32 11, .i32 0, .heapRef jh.objects.size, jh', ?_,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      by simp only [jh', Jvm.JvmHeap.alloc, Array.size_push]; omega,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetList,
      (ppmHeap_get?_alloc_ne (by omega)).trans hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 232 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_enum_catch (fuel := baseFuel + 9) (kind := .toolConfig) (ev := .mouseToolUnknownEnum r) (tag := 11) (rawVal := r)
      hd232 rfl hstat rfl rfl rfl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))), hLoopBack (baseFuel + 6)]
  | completedOnboarding b =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with completedClipboardWatchingOnboarding := b }
    refine ⟨13, .i32 12, .i32 12, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 248 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_bool (fuel := baseFuel + 16) (b := b) (ev := .completedOnboarding b) (m' := m') hd248 hstat rfl rfl
      (hSetLoc m' 15 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 13)]
  | enableClipboard b =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with enableClipboardWatching := b }
    refine ⟨13, .i32 13, .i32 13, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 255 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_bool (fuel := baseFuel + 16) (b := b) (ev := .enableClipboard b) (m' := m') hd255 hstat rfl rfl
      (hSetLoc m' 16 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 13)]
  | syncMetered b =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with synchronizePatternCollectionsOnMeteredNetwork := b }
    refine ⟨13, .i32 16, .i32 16, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 262 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_bool (fuel := baseFuel + 16) (b := b) (ev := .syncMetered b) (m' := m') hd262 hstat rfl rfl
      (hSetLoc m' 17 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 13)]
  | syncPeriod v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with patternCollectionsSynchronizationPeriod := some (oracle.mergeSubmessage 17 m.patternCollectionsSynchronizationPeriod v) }
    refine ⟨11, .i32 17, .i32 17, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 269 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .dateTimePeriod) (m' := m') hd269 hstat rfl rfl
      (hMergePer 273 17 m.patternCollectionsSynchronizationPeriod v (Or.inl rfl))
      (hSetLoc m' 18 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | syncPeriodSessionId v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with patternCollectionsSynchronizationPeriodSessionId := some (oracle.mergeSubmessage 18 m.patternCollectionsSynchronizationPeriodSessionId v) }
    refine ⟨11, .i32 18, .i32 18, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 276 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .uuid) (m' := m') hd276 hstat rfl rfl
      (hMergeUuid 280 18 m.patternCollectionsSynchronizationPeriodSessionId v (Or.inr (Or.inr (Or.inl rfl))))
      (hSetLoc m' 19 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | syncPeriodValueId v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with patternCollectionsSynchronizationPeriodValueId := some (oracle.mergeSubmessage 19 m.patternCollectionsSynchronizationPeriodValueId v) }
    refine ⟨11, .i32 19, .i32 19, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 283 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .uuid) (m' := m') hd283 hstat rfl rfl
      (hMergeUuid 287 19 m.patternCollectionsSynchronizationPeriodValueId v (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      (hSetLoc m' 20 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | windowShapeClipping b =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with enableWindowShapeClipping := b }
    refine ⟨13, .i32 20, .i32 20, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 290 (baseFuel + 23) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_bool (fuel := baseFuel + 16) (b := b) (ev := .windowShapeClipping b) (m' := m') hd290 hstat rfl rfl
      (hSetLoc m' 21 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 13)]
  | pruningPeriod v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with cellStatePruningPeriod := some (oracle.mergeSubmessage 21 m.cellStatePruningPeriod v) }
    refine ⟨11, .i32 21, .i32 21, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 297 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .dateTimePeriod) (m' := m') hd297 hstat rfl rfl
      (hMergePer 301 21 m.cellStatePruningPeriod v (Or.inr rfl))
      (hSetLoc m' 22 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | pruningPeriodSessionId v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with cellStatePruningPeriodSessionId := some (oracle.mergeSubmessage 22 m.cellStatePruningPeriodSessionId v) }
    refine ⟨11, .i32 22, .i32 22, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 304 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .uuid) (m' := m') hd304 hstat rfl rfl
      (hMergeUuid 308 22 m.cellStatePruningPeriodSessionId v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (hSetLoc m' 23 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | pruningPeriodValueId v =>
    dsimp only [ppmDecodeStep]
    let m' : PpmModel := { m with cellStatePruningPeriodValueId := some (oracle.mergeSubmessage 23 m.cellStatePruningPeriodValueId v) }
    refine ⟨11, .i32 23, .i32 23, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 311 (baseFuel + 21) rfl]
    dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
    rw [ppmDecodeArm_submsg (fuel := baseFuel + 14) (kind := .uuid) (m' := m') hd311 hstat rfl rfl
      (hMergeUuid 315 23 m.cellStatePruningPeriodValueId v (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      (hSetLoc m' 24 _ (fun i hi => by match i with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl | _ + 34 => omega) (by decide)),
      hLoopBack (baseFuel + 11)]
  | unknownTag extra hBound isLenDelim =>
    dsimp only [ppmDecodeStep]
    have hSw1 : Jvm.tableswitchTarget (UInt32.ofNat (24 + extra)) 1 [88, 88, 92, 88, 92, 88, 88, 88, 88, 88, 88, 88, 88, 92, 92, 88, 92, 92, 92, 88] 92 = 92 :=
      ppmUnknownTag_tableswitch extra hBound _ (by decide) 92
    have hSw2' : Jvm.tableswitchTarget (UInt32.ofNat (24 + extra)) 1 [94, 110, 126, 147, 163, 179, 186, 193, 200, 216, 232, 248, 255, 133, 140, 262, 269, 276, 283, 290, 297, 304, 311] 318 = 318 :=
      ppmUnknownTag_tableswitch extra hBound _ (by decide) 318
    cases isLenDelim with
    | false =>
      refine ⟨17, .i32 (UInt32.ofNat (24 + extra)), .i32 (UInt32.ofNat (24 + extra)), .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
      rw [hHdr 92 _ ⟨rfl, rfl⟩, hSw2 318 (baseFuel + 23) hSw2']
      dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
      rw [ppmHStep_aload (fuel := baseFuel + 22) (v := .ext .protoReader) (ppmDrop_get0 hd318) rfl]
      rw [ppmHStep_iload (fuel := baseFuel + 21) (v := .i32 (UInt32.ofNat (24 + extra))) (ppmDrop_get_k hd318 (k := 1) rfl) rfl]
      rw [ppmDecStep_inl (fuel := baseFuel + 20) (ppmDrop_get_k hd318 (k := 2) rfl) rfl rfl rfl
        (st' := ⟨321, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 (UInt32.ofNat (24 + extra))) (.i32 (UInt32.ofNat (24 + extra))) (.i32 0) l33, jh, { hp with readerEvents := evRest, readerUnknownRead := hp.readerUnknownRead ++ [UInt32.ofNat (24 + extra)] }⟩) rfl]
      rw [hLoopBack (baseFuel + 17)]
    | true =>
      refine ⟨15, .i32 (UInt32.ofNat (24 + extra)), .i32 (UInt32.ofNat (24 + extra)), .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
      rw [hHdr 92 _ ⟨hSw1.symm, rfl⟩, hSw2 318 (baseFuel + 21) hSw2']
      dsimp only [PpmDecodeEvent.tag] at hSetLoc hMergeRR hMergeUuid hMergePer ⊢
      rw [ppmHStep_aload (fuel := baseFuel + 20) (v := .ext .protoReader) (ppmDrop_get0 hd318) rfl]
      rw [ppmHStep_iload (fuel := baseFuel + 19) (v := .i32 (UInt32.ofNat (24 + extra))) (ppmDrop_get_k hd318 (k := 1) rfl) rfl]
      rw [ppmDecStep_inl (fuel := baseFuel + 18) (ppmDrop_get_k hd318 (k := 2) rfl) rfl rfl rfl
        (st' := ⟨321, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 (UInt32.ofNat (24 + extra))) (.i32 (UInt32.ofNat (24 + extra))) (.i32 0) l33, jh, { hp with readerEvents := evRest, readerUnknownRead := hp.readerUnknownRead ++ [UInt32.ofNat (24 + extra)] }⟩) rfl]
      rw [hLoopBack (baseFuel + 15)]
  | lenDelimMismatch st =>
    dsimp only [ppmDecodeStep]
    have hSw88 : Jvm.tableswitchTarget st.toTag 1 [88, 88, 92, 88, 92, 88, 88, 88, 88, 88, 88, 88, 88, 92, 92, 88, 92, 92, 92, 88] 92 = 88 := by
      cases st <;> rfl
    refine ⟨17, .i32 st.toTag, .i32 st.toTag, .i32 0, l33, jh, ?_, hArrLt, hListLt, hgetList, hgetArr, hstat⟩
    rw [hHdr 88 _ ⟨hSw88.symm, rfl⟩]
    dsimp only [locs32, PpmDecodeEvent.tag]
    rw [ppmHStep_aload (fuel := baseFuel + 22) (v := .ext .protoReader) (ppmDrop_get0 hd88) rfl]
    rw [ppmHStep_iload (fuel := baseFuel + 21) (v := .i32 st.toTag) (ppmDrop_get_k hd88 (k := 1) rfl) rfl]
    rw [ppmDecStep_inl (fuel := baseFuel + 20) (ppmDrop_get_k hd88 (k := 2) rfl) rfl rfl rfl
      (st' := ⟨91, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken (.i32 st.toTag) (.i32 st.toTag) (.i32 0) l33, jh, { hp with readerEvents := evRest, readerUnknownRead := hp.readerUnknownRead ++ [st.toTag] }⟩) rfl]
    rw [ppmHStep_goto (fuel := baseFuel + 19) (ppmDrop_get_k hd88 (k := 3) rfl)]
    rw [hLoopBack322 (baseFuel + 17)]

private theorem ppmDecodeLoop_run (oracle : PpmOracle) (selfVal : PpmVal)
    (arrAddr listAddr : Nat) (hNeArrList : arrAddr ≠ listAddr)
    (evs : List PpmDecodeEvent) :
    ∀ (fuel : Nat) (m : PpmModel) (l25 l30 l31 l32 l33 : PpmVal)
      (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap),
      130 + 40 * evs.length ≤ fuel →
      arrAddr < jh.objects.size →
      listAddr < jh.objects.size →
      jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) →
      jh.get? arrAddr = some (.objArray "java/lang/Object"
        (m.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray) →
      (∀ c f, jh.getStatic? c f = none) →
      let folded := evs.foldl (ppmDecodeStep oracle) ⟨m, hp.readerUnknownAdded, hp.readerUnknownRead⟩
      let mFin := ppmDecodeFinishMerges oracle hp.readerHasMerges { folded.model with unknownFields := hp.readerUnknown }
      ∃ newAddr endSt,
        Jvm.runJvmResWithHandlers (ppmL1Hooks oracle) PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
          fuel PreferencesProto_Companion_ADAPTER_1_decode_prog
          ⟨71, [], ppmDecodeLocs selfVal m listAddr l25 hp.readerToken l30 l31 l32 l33, jh,
            { hp with readerEvents := evs }⟩ =
          some (.returned (.heapRef newAddr), endSt) ∧
        endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields mFin 0)) ∧
        endSt.heap.readerEvents = [] ∧
        endSt.heap.readerUnknownAdded = folded.unknownAdded ∧
        endSt.heap.readerUnknownRead = folded.unknownRead ∧
        endSt.heap.readerMergesEnded = (if hp.readerHasMerges then true else hp.readerMergesEnded) := by
  have hd71 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 71 =
      PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 71 := rfl
  conv at hd71 => rhs; dsimp only [PreferencesProto_Companion_ADAPTER_1_decode_prog, List.drop]
  induction evs with
  | nil =>
    intro fuel m l25 l30 l31 l32 l33 jh hp hfuel hArrLt hListLt hgetList hgetArr hstat
    dsimp only [List.foldl]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    dsimp only [List.length]
    obtain ⟨endSt, hEpi, hJh, hHp⟩ := ppmDecodeEpilogue_run oracle selfVal l25 (.i32 4294967295) l31 l32 l33
      arrAddr listAddr (k + 123) m jh { hp with readerEvents := [] } (by omega) hArrLt hListLt hgetList hgetArr hstat
    refine ⟨jh.objects.size, endSt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show k + (130 + 40 * 0) = (k + 129) + 1 by omega, ppmHStep_nop (ppmDrop_get0 hd71)]
      rw [show k + 129 = (k + 128) + 1 by omega, ppmHStep_aload (v := .ext .protoReader) (ppmDrop_get_k hd71 (k := 1) rfl) rfl]
      rw [show k + 128 = (k + 127) + 1 by omega, ppmDecStep_inl (ppmDrop_get_k hd71 (k := 2) rfl) rfl rfl rfl
        (st' := ⟨74, [.i32 4294967295], _, jh, { hp with readerEvents := [] }⟩) rfl]
      rw [show k + 127 = (k + 126) + 1 by omega, ppmHStep_istore (ppmDrop_get_k hd71 (k := 3) rfl) (ppmDecodeLocs_set_30 ..)]
      rw [show k + 126 = (k + 125) + 1 by omega, ppmHStep_iload (v := .i32 4294967295) (ppmDrop_get_k hd71 (k := 4) rfl) rfl]
      rw [show k + 125 = (k + 124) + 1 by omega, ppmHStep_iconst (ppmDrop_get_k hd71 (k := 5) rfl)]
      rw [show k + 124 = (k + 123) + 1 by omega, ppmHStep_if_icmpeq_true (ppmDrop_get_k hd71 (k := 6) rfl) rfl]
      exact hEpi
    · rw [hJh]; exact Jvm.jvmHeap_get?_alloc_self jh _
    · rw [hHp]
    · rw [hHp]
    · rw [hHp]
    · rw [hHp]
  | cons ev evRest ih =>
    intro fuel m l25 l30 l31 l32 l33 jh hp hfuel hArrLt hListLt hgetList hgetArr hstat
    dsimp only [List.foldl]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    have hFuelEq : k + (130 + 40 * (ev :: evRest).length) = (k + (130 + 40 * evRest.length)) + 40 := by
      simp only [List.length_cons]; omega
    rw [hFuelEq]
    obtain ⟨rem, l30', l31', l32', l33', jh', hStep, hArr', hList', hgetL', hgetA', hstat'⟩ :=
      ppmDecodeLoop_step oracle selfVal arrAddr listAddr hNeArrList ev evRest
        (k + (130 + 40 * evRest.length)) m l25 l30 l31 l32 l33 jh hp hArrLt hListLt hgetList hgetArr hstat
    rw [hStep]
    let acc' := ppmDecodeStep oracle ⟨m, hp.readerUnknownAdded, hp.readerUnknownRead⟩ ev
    exact ih (k + (130 + 40 * evRest.length) + rem) acc'.model l25 l30' l31' l32' l33' jh'
      { hp with readerUnknownAdded := acc'.unknownAdded, readerUnknownRead := acc'.unknownRead }
      (by omega) hArr' hList' hgetL' hgetA' hstat'

private theorem ppmDecode_run (oracle : PpmOracle) (selfVal : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let res := ppmDecodeModel oracle hp
    ∃ newAddr endSt,
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle)
        PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (220 + 40 * hp.readerEvents.length)
        PreferencesProto_Companion_ADAPTER_1_decode_prog
        (ppmInitState [(0, selfVal), (1, .ext .protoReader)] jh hp) =
        some (.returned (.heapRef newAddr), endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields res.model 0)) ∧
      endSt.heap.readerEvents = [] ∧
      endSt.heap.readerUnknownAdded = res.unknownAdded ∧
      endSt.heap.readerUnknownRead = res.unknownRead ∧
      endSt.heap.readerMergesEnded = (if hp.readerHasMerges then true else hp.readerMergesEnded) := by
  dsimp only
  let arrAddr := jh.objects.size
  let jh1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
  let listAddr := jh1.objects.size
  let jh2 := (jh1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])).2
  have hListEq : listAddr = jh.objects.size + 1 := by simp only [listAddr, jh1, Jvm.JvmHeap.alloc, Array.size_push]
  have hNeArrList : arrAddr ≠ listAddr := by omega
  have hArrLt : arrAddr < jh2.objects.size := by simp only [arrAddr, jh2, jh1, Jvm.JvmHeap.alloc, Array.size_push]; omega
  have hListLt : listAddr < jh2.objects.size := by simp only [listAddr, jh2, jh1, Jvm.JvmHeap.alloc, Array.size_push]; omega
  have hgetList2 : jh2.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]) :=
    Jvm.jvmHeap_get?_alloc_self jh1 _
  have hgetArr2 : jh2.get? arrAddr =
      some (.objArray "java/lang/Object" (ppmDefaultModel.quickAccessSettings.map (fun x => Jvm.JvmVal.ext (PpmExt.qaElem x))).toArray) := by
    have h1 : jh1.get? arrAddr = some (.objArray "java/lang/Object" #[]) := Jvm.jvmHeap_get?_alloc_self jh _
    exact (ppmHeap_get?_alloc_ne (by omega)).trans h1
  have hstat2 : ∀ c f, jh2.getStatic? c f = none := hstat
  have hcast24 : ∀ l, Jvm.stepInstr (ppmL1Hooks oracle) (.checkcast "java/util/List")
      ⟨24, [.heapRef listAddr], l, jh2, hp⟩ = .inl (some ⟨25, [.heapRef listAddr], l, jh2, hp⟩) := by
    intro l; unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only; rw [hgetList2]
    simp only [Jvm.HeapObj.matchesType, ppmL1Hooks, ppmBaseHooks, ppmArrayList_is_list, Bool.or_true, ↓reduceIte]
  have hd0 : PreferencesProto_Companion_ADAPTER_1_decode_prog.drop 0 = PreferencesProto_Companion_ADAPTER_1_decode_prog := rfl
  conv at hd0 => rhs; unfold PreferencesProto_Companion_ADAPTER_1_decode_prog
  let f0 := 149 + 40 * hp.readerEvents.length
  -- Step preamble pc 0..70 directly to pc 71
  have hPre :
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle)
        PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (220 + 40 * hp.readerEvents.length)
        PreferencesProto_Companion_ADAPTER_1_decode_prog
        (ppmInitState [(0, selfVal), (1, .ext .protoReader)] jh hp) =
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle)
        PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        f0 PreferencesProto_Companion_ADAPTER_1_decode_prog
        ⟨71, [], ppmDecodeLocs selfVal ppmDefaultModel listAddr (.i32 0) hp.readerToken (.i32 0) (.i32 0) (.i32 0) (.i32 0),
          jh2, { hp with readerEvents := hp.readerEvents }⟩ := by
    have hstAlg : ∀ l, Jvm.stepInstr (ppmL1Hooks oracle)
        (.getstatic "com/alexvanyo/composelife/preferences/proto/AlgorithmProto" "ALGORITHM_UNKNOWN" "Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;")
        ⟨5, [], l, jh, hp⟩ = .inl (some ⟨6, [.ext (.alg 0)], l, jh, hp⟩) := by
      intro l; unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]; rw [hstat _ _]; rfl
    have hstShp : ∀ l, Jvm.stepInstr (ppmL1Hooks oracle)
        (.getstatic "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto" "CURRENT_SHAPE_TYPE_UNKNOWN" "Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;")
        ⟨9, [], l, jh, hp⟩ = .inl (some ⟨10, [.ext (.shapeType 0)], l, jh, hp⟩) := by
      intro l; unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]; rw [hstat _ _]; rfl
    have hstDrk : ∀ l, Jvm.stepInstr (ppmL1Hooks oracle)
        (.getstatic "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto" "DARK_THEME_UNKNOWN" "Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;")
        ⟨19, [], l, jh, hp⟩ = .inl (some ⟨20, [.ext (.darkTheme 0)], l, jh, hp⟩) := by
      intro l; unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]; rw [hstat _ _]; rfl
    have hstTool : ∀ (pc : Nat) l, Jvm.stepInstr (ppmL1Hooks oracle)
        (.getstatic "com/alexvanyo/composelife/preferences/proto/ToolConfigProto" "TOOL_CONFIG_UNKNOWN" "Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;")
        ⟨pc, [], l, jh2, hp⟩ = .inl (some ⟨pc + 1, [.ext (.toolConfig 0)], l, jh2, hp⟩) := by
      intro _ l; unfold Jvm.stepInstr; dsimp only [ppmL1Hooks, ppmBaseHooks]; rw [hstat2 _ _]; rfl
    rw [show 220 + 40 * hp.readerEvents.length = f0 + 71 by omega]
    change Jvm.runJvmResWithHandlers _ _ _ (f0 + 71) _ ⟨0, [], _, jh, hp⟩ = _
    rw [ppmHStep_aload (fuel := f0 + 70) (v := .ext .protoReader) (ppmDrop_get0 hd0) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 69) (ppmDrop_get_k hd0 (k := 1) rfl) rfl rfl rfl (st' := ⟨2, _, _, jh, hp⟩) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 68) (ppmDrop_get_k hd0 (k := 2) rfl) rfl rfl rfl (st' := ⟨3, [], _, jh, hp⟩) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 67) (ppmDrop_get_k hd0 (k := 3) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 66) (ppmDrop_get_k hd0 (k := 4) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 65) (ppmDrop_get_k hd0 (k := 5) rfl) rfl rfl rfl (hstAlg _)]
    rw [ppmHStep_astore (fuel := f0 + 64) (ppmDrop_get_k hd0 (k := 6) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 63) (ppmDrop_get_k hd0 (k := 7) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 62) (ppmDrop_get_k hd0 (k := 8) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 61) (ppmDrop_get_k hd0 (k := 9) rfl) rfl rfl rfl (hstShp _)]
    rw [ppmHStep_astore (fuel := f0 + 60) (ppmDrop_get_k hd0 (k := 10) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 59) (ppmDrop_get_k hd0 (k := 11) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 58) (ppmDrop_get_k hd0 (k := 12) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 57) (ppmDrop_get_k hd0 (k := 13) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 56) (ppmDrop_get_k hd0 (k := 14) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 55) (ppmDrop_get_k hd0 (k := 15) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 54) (ppmDrop_get_k hd0 (k := 16) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 53) (ppmDrop_get_k hd0 (k := 17) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 52) (ppmDrop_get_k hd0 (k := 18) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 51) (ppmDrop_get_k hd0 (k := 19) rfl) rfl rfl rfl (hstDrk _)]
    rw [ppmHStep_astore (fuel := f0 + 50) (ppmDrop_get_k hd0 (k := 20) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 49) (ppmDrop_get_k hd0 (k := 21) rfl) rfl rfl rfl (st' := ⟨22, [.allocRef "java/util/ArrayList"], _, jh, hp⟩) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 48) (ppmDrop_get_k hd0 (k := 22) rfl) rfl rfl rfl (st' := ⟨23, [.allocRef "java/util/ArrayList", .allocRef "java/util/ArrayList"], _, jh, hp⟩) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 47) (ppmDrop_get_k hd0 (k := 23) rfl) rfl rfl rfl (st' := ⟨24, [.heapRef listAddr], _, jh2, hp⟩) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 46) (ppmDrop_get_k hd0 (k := 24) rfl) rfl rfl rfl (hcast24 _)]
    rw [ppmHStep_astore (fuel := f0 + 45) (ppmDrop_get_k hd0 (k := 25) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 44) (ppmDrop_get_k hd0 (k := 26) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 43) (ppmDrop_get_k hd0 (k := 27) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 42) (ppmDrop_get_k hd0 (k := 28) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 41) (ppmDrop_get_k hd0 (k := 29) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 40) (ppmDrop_get_k hd0 (k := 30) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 39) (ppmDrop_get_k hd0 (k := 31) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 38) (ppmDrop_get_k hd0 (k := 32) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 37) (ppmDrop_get_k hd0 (k := 33) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 36) (ppmDrop_get_k hd0 (k := 34) rfl) rfl rfl rfl (hstTool 34 _)]
    rw [ppmHStep_astore (fuel := f0 + 35) (ppmDrop_get_k hd0 (k := 35) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 34) (ppmDrop_get_k hd0 (k := 36) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 33) (ppmDrop_get_k hd0 (k := 37) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 32) (ppmDrop_get_k hd0 (k := 38) rfl) rfl rfl rfl (hstTool 38 _)]
    rw [ppmHStep_astore (fuel := f0 + 31) (ppmDrop_get_k hd0 (k := 39) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 30) (ppmDrop_get_k hd0 (k := 40) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 29) (ppmDrop_get_k hd0 (k := 41) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 28) (ppmDrop_get_k hd0 (k := 42) rfl) rfl rfl rfl (hstTool 42 _)]
    rw [ppmHStep_astore (fuel := f0 + 27) (ppmDrop_get_k hd0 (k := 43) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 26) (ppmDrop_get_k hd0 (k := 44) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 25) (ppmDrop_get_k hd0 (k := 45) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 24) (ppmDrop_get_k hd0 (k := 46) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 23) (ppmDrop_get_k hd0 (k := 47) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 22) (ppmDrop_get_k hd0 (k := 48) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 21) (ppmDrop_get_k hd0 (k := 49) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 20) (ppmDrop_get_k hd0 (k := 50) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 19) (ppmDrop_get_k hd0 (k := 51) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 18) (ppmDrop_get_k hd0 (k := 52) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 17) (ppmDrop_get_k hd0 (k := 53) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 16) (ppmDrop_get_k hd0 (k := 54) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 15) (ppmDrop_get_k hd0 (k := 55) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 14) (ppmDrop_get_k hd0 (k := 56) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 13) (ppmDrop_get_k hd0 (k := 57) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 12) (ppmDrop_get_k hd0 (k := 58) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 11) (ppmDrop_get_k hd0 (k := 59) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 10) (ppmDrop_get_k hd0 (k := 60) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 9) (ppmDrop_get_k hd0 (k := 61) rfl) rfl]
    rw [ppmHStep_aconstNull (fuel := f0 + 8) (ppmDrop_get_k hd0 (k := 62) rfl)]
    rw [ppmHStep_astore (fuel := f0 + 7) (ppmDrop_get_k hd0 (k := 63) rfl) rfl]
    rw [ppmHStep_aload (fuel := f0 + 6) (v := .ext .protoReader) (ppmDrop_get_k hd0 (k := 64) rfl) rfl]
    rw [ppmHStep_astore (fuel := f0 + 5) (ppmDrop_get_k hd0 (k := 65) rfl) rfl]
    rw [ppmHStep_iconst (fuel := f0 + 4) (ppmDrop_get_k hd0 (k := 66) rfl)]
    rw [ppmHStep_istore (fuel := f0 + 3) (ppmDrop_get_k hd0 (k := 67) rfl) rfl]
    rw [ppmHStep_aload (fuel := f0 + 2) (v := .ext .protoReader) (ppmDrop_get_k hd0 (k := 68) rfl) rfl]
    rw [ppmDecStep_inl (fuel := f0 + 1) (ppmDrop_get_k hd0 (k := 69) rfl) rfl rfl rfl
      (st' := ⟨70, [.i64 hp.readerToken], _, jh2, hp⟩) rfl]
    rw [ppmDecStep_inl (fuel := f0) (ppmDrop_get_k hd0 (k := 70) rfl) rfl rfl rfl
      (st' := ⟨71, [], _, jh2, hp⟩) rfl]
    congr 2
    funext i
    dsimp only [ppmInitState, Jvm.initJvmState, List.foldl, setLocal, ppmDecodeLocs, ppmDefaultModel]
    match i with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33 => rfl
    | _ + 34 => rfl
  rw [hPre]
  exact ppmDecodeLoop_run oracle selfVal arrAddr listAddr hNeArrList hp.readerEvents f0
    ppmDefaultModel (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) jh2 hp (by omega) hArrLt hListLt hgetList2 hgetArr2 hstat2

theorem preferencesProto_companion_adapter_decode_equiv (oracle : PpmOracle) (selfVal : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let res := ppmDecodeModel oracle hp
    ∃ newAddr endSt,
      Jvm.runJvmResWithHandlers (ppmL1Hooks oracle)
        PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
        (220 + 40 * hp.readerEvents.length)
        PreferencesProto_Companion_ADAPTER_1_decode_prog
        (ppmInitState [(0, selfVal), (1, .ext .protoReader)] jh hp) =
        some (.returned (.heapRef newAddr), endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields res.model 0)) ∧
      endSt.heap.readerEvents = [] ∧
      endSt.heap.readerUnknownAdded = res.unknownAdded ∧
      endSt.heap.readerUnknownRead = res.unknownRead ∧
      endSt.heap.readerMergesEnded = (if hp.readerHasMerges then true else hp.readerMergesEnded) :=
  ppmDecode_run oracle selfVal jh hp hstat

private def ppmDispatchRetHandlers (n fuel : Nat) (hooks : Jvm.JvmHooks PpmExt PpmHeap)
    (handlers : List Jvm.JvmExceptionHandler) (throwHook : Jvm.JvmThrowHook PpmExt PpmHeap)
    (callee : List JvmInstr) (st : PpmState) : Option PpmState ⊕ Option PpmVal :=
  match ppmPopSlots n st.stack with
  | some (slots, rest) =>
    match Jvm.runJvmResWithHandlers hooks handlers throwHook fuel callee (ppmInitState slots st.jvmHeap st.heap) with
    | some (.returned retVal, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
    | _ => .inr none
  | none => .inr none

private theorem ppmDispatchRetHandlers_eq {n fuel pc endPc : Nat} {hooks : Jvm.JvmHooks PpmExt PpmHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook PpmExt PpmHeap}
    {callee : List JvmInstr} {stk rest endStk : List PpmVal} {locs endLocs : Nat → PpmVal}
    {jh endJh : Jvm.JvmHeap PpmExt} {hp endHp : PpmHeap} {slots : List (Nat × PpmVal)} {retVal : PpmVal}
    (hpop : ppmPopSlots n stk = some (slots, rest))
    (hrun : Jvm.runJvmResWithHandlers hooks handlers throwHook fuel callee (ppmInitState slots jh hp) =
      some (.returned retVal, ⟨endPc, endStk, endLocs, endJh, endHp⟩)) :
    ppmDispatchRetHandlers n fuel hooks handlers throwHook callee ⟨pc, stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, retVal :: rest, locs, endJh, endHp⟩) := by
  unfold ppmDispatchRetHandlers; dsimp only; rw [hpop]; dsimp only; rw [hrun]

def ppmDecodeBridgeStepInvokeVirtual (oracle : PpmOracle) (fuel : Nat) (st : PpmState)
    (cls method desc : String) : Option PpmState ⊕ Option PpmVal :=
  if cls == ppmClsAdapter && method == "decode" &&
      desc == "(Lcom/squareup/wire/ProtoReader;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;" then
    ppmDispatchRetHandlers 2 fuel (ppmL1Hooks oracle)
      PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      PreferencesProto_Companion_ADAPTER_1_decode_prog st
  else ppmBaseStepInvokeVirtual oracle st cls method desc

def ppmDecodeBridgeHooks (oracle : PpmOracle) (fuel : Nat) : Jvm.JvmHooks PpmExt PpmHeap :=
  { ppmL1Hooks oracle with stepInvokeVirtual := ppmDecodeBridgeStepInvokeVirtual oracle fuel }

private theorem ppmStep_decodeBridge (oracle : PpmOracle) (fuel : Nat) (st : PpmState) :
    Jvm.stepInstr (ppmDecodeBridgeHooks oracle fuel)
      (.invokevirtual ppmClsAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;") st =
    ppmDispatchRetHandlers 2 fuel (ppmL1Hooks oracle)
      PreferencesProto_Companion_ADAPTER_1_decode_handlers ppmDecodeThrowHook
      PreferencesProto_Companion_ADAPTER_1_decode_prog st := by
  rw [ppmStep_invokevirtual_adapter]; dsimp only [ppmDecodeBridgeHooks]; unfold ppmDecodeBridgeStepInvokeVirtual
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]

theorem preferencesProto_companion_adapter_decode_1_equiv (oracle : PpmOracle) (selfVal : PpmVal)
    (jh : Jvm.JvmHeap PpmExt) (hp : PpmHeap)
    (hstat : ∀ c f, jh.getStatic? c f = none) :
    let res := ppmDecodeModel oracle hp
    let innerFuel := 220 + 40 * hp.readerEvents.length
    ∃ newAddr endSt,
      Jvm.runJvmRes (ppmDecodeBridgeHooks oracle innerFuel) 15
        PreferencesProto_Companion_ADAPTER_1_decode_1_prog
        (ppmInitState [(0, selfVal), (1, .ext .protoReader)] jh hp) =
        some (.heapRef newAddr, endSt) ∧
      endSt.jvmHeap.get? newAddr = some (.instance ppmClsProto (ppmFields res.model 0)) ∧
      endSt.heap.readerEvents = [] ∧
      endSt.heap.readerUnknownAdded = res.unknownAdded ∧
      endSt.heap.readerUnknownRead = res.unknownRead ∧
      endSt.heap.readerMergesEnded = (if hp.readerHasMerges then true else hp.readerMergesEnded) := by
  dsimp only
  let innerFuel := 220 + 40 * hp.readerEvents.length
  let locs := (ppmInitState [(0, selfVal), (1, .ext .protoReader)] jh hp).locals
  obtain ⟨newAddr, ⟨epc, estk, elocs, ejh, ehp⟩, hRun, hGet, hEv, hAdd, hRd, hMrg⟩ :=
    ppmDecode_run oracle selfVal jh hp hstat
  have hcall : Jvm.stepInstr (ppmDecodeBridgeHooks oracle innerFuel)
      (.invokevirtual ppmClsAdapter "decode"
        "(Lcom/squareup/wire/ProtoReader;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;")
      ⟨2, [.ext .protoReader, selfVal], locs, jh, hp⟩ =
      .inl (some ⟨3, [.heapRef newAddr], locs, ejh, ehp⟩) := by
    rw [ppmStep_decodeBridge]
    apply ppmDispatchRetHandlers_eq
    · rfl
    · exact hRun
  refine ⟨newAddr, ⟨3, [.heapRef newAddr], locs, ejh, ehp⟩, ?_, hGet, hEv, hAdd, hRd, hMrg⟩
  change Jvm.runJvmRes (ppmDecodeBridgeHooks oracle innerFuel) 15
    PreferencesProto_Companion_ADAPTER_1_decode_1_prog ⟨0, [], locs, jh, hp⟩ = _
  rw [ppmStep_aload (fuel := 14) (locs := locs) (v := selfVal) rfl rfl]
  rw [ppmStep_aload (fuel := 13) (locs := locs) (v := .ext .protoReader) rfl rfl]
  rw [ppmRunRes_step_inl (fuel := 12)
    (instr := .invokevirtual ppmClsAdapter "decode"
      "(Lcom/squareup/wire/ProtoReader;)Lcom/alexvanyo/composelife/preferences/proto/PreferencesProto;")
    rfl rfl hcall]
  exact ppmRunRes_step_inr (fuel := 11) (instr := .areturn) rfl rfl rfl

end Preferences.KotlinJvmVerification

