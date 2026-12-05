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

import Jvm
import models.PreferencesModel

namespace Preferences.JvmVerification

export Jvm (JvmInstr setLocal)

open Preferences.Model

/-- Pure model of a `SessionValue<T>` in `:preferences`. -/
structure PrefSessionValue (α : Type) where
  sessionId : String
  valueId : String
  value : α
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `PreferencesProto`. -/
structure PreferencesProtoModel where
  algorithm : AlgorithmProtoModel := .unknown
  currentShapeType : CurrentShapeTypeProtoModel := .unknown
  roundRectangle : Option RoundRectangleModel := none
  roundRectangleSessionId : Option String := none
  roundRectangleValueId : Option String := none
  darkThemeConfig : DarkThemeConfigProtoModel := .unknown
  quickAccessSettings : List QuickAccessSettingProtoModel := []
  disableAGSL : Bool := false
  disableOpenGL : Bool := false
  doNotKeepProcess : Bool := false
  touchToolConfig : ToolConfigProtoModel := .unknown
  stylusToolConfig : ToolConfigProtoModel := .unknown
  mouseToolConfig : ToolConfigProtoModel := .unknown
  completedClipboardWatchingOnboarding : Bool := false
  enableClipboardWatching : Bool := false
  synchronizePatternCollectionsOnMeteredNetwork : Bool := false
  syncPeriod : Option String := none
  syncPeriodSessionId : Option String := none
  syncPeriodValueId : Option String := none
  enableWindowShapeClipping : Bool := false
  pruningPeriod : Option String := none
  pruningPeriodSessionId : Option String := none
  pruningPeriodValueId : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `LoadedComposeLifePreferences`. -/
structure LoadedPrefsModel where
  quickAccessSettings : List QuickAccessSettingModel
  algorithmChoice : AlgorithmTypeModel
  currentShapeType : CurrentShapeTypeModel
  roundRectangleSessionValue : PrefSessionValue RoundRectangleModel
  darkThemeConfig : DarkThemeConfigModel
  disableAGSL : Bool
  disableOpenGL : Bool
  doNotKeepProcess : Bool
  touchToolConfig : ToolConfigModel
  stylusToolConfig : ToolConfigModel
  mouseToolConfig : ToolConfigModel
  completedClipboardWatchingOnboarding : Bool
  enableClipboardWatching : Bool
  synchronizePatternCollectionsOnMeteredNetwork : Bool
  syncPeriodSessionValue : PrefSessionValue String
  enableWindowShapeClipping : Bool
  pruningPeriodSessionValue : PrefSessionValue String
  deriving DecidableEq, Repr, Inhabited

/-- Domain-specific JVM extension values for `:preferences`. -/
inductive PrefExt where
  | rr (r : RoundRectangleModel)
  | rrProto (r : RoundRectangleModel)
  | tool (t : ToolConfigModel)
  | toolProto (t : ToolConfigProtoModel)
  | alg (a : AlgorithmTypeModel)
  | algProto (a : AlgorithmProtoModel)
  | shapeType (c : CurrentShapeTypeModel)
  | shapeTypeProto (c : CurrentShapeTypeProtoModel)
  | dark (d : DarkThemeConfigModel)
  | darkProto (d : DarkThemeConfigProtoModel)
  | qa (q : QuickAccessSettingModel)
  | qaProto (q : QuickAccessSettingProtoModel)
  | qaList (xs : List QuickAccessSettingProtoModel)
  | qaSet (xs : List QuickAccessSettingProtoModel)
  | qaModelSet (xs : List QuickAccessSettingModel)
  | qaProtoIter (xs : List QuickAccessSettingProtoModel)
  | period (s : String)
  | periodProto (s : Option String)
  | periodCompanion
  | uuid (s : String)
  | uuidProto (s : Option String)
  | uuidCompanion
  | svRR (sv : PrefSessionValue RoundRectangleModel)
  | svPeriod (sv : PrefSessionValue String)
  | prefsProto (p : PreferencesProtoModel)
  | loadedPrefs (l : LoadedPrefsModel)
  deriving DecidableEq, Repr, Inhabited

abbrev PVal := Jvm.JvmVal PrefExt
abbrev PState := Jvm.JvmState PrefExt Unit

def initPrefJvmState (slots : List (Nat × PVal)) (jh : Jvm.JvmHeap PrefExt := {}) : PState :=
  Jvm.initJvmState slots (.i32 0) () jh

def prefBeqExt : PrefExt → PrefExt → Bool := fun a b => a == b

def optRRToVal : Option RoundRectangleModel → PVal
  | none => .null
  | some r => .ext (.rrProto r)

def optPeriodToVal : Option String → PVal
  | none => .null
  | some s => .ext (.periodProto (some s))

def optUuidToVal : Option String → PVal
  | none => .null
  | some s => .ext (.uuidProto (some s))

def optSvRRToVal : Option (PrefSessionValue RoundRectangleModel) → PVal
  | none => .null
  | some sv => .ext (.svRR sv)

def optSvPeriodToVal : Option (PrefSessionValue String) → PVal
  | none => .null
  | some sv => .ext (.svPeriod sv)

def qaProtoOrdinal : QuickAccessSettingProtoModel → UInt32
  | .unknown => 0
  | .algorithmImplementation => 1
  | .darkThemeConfig => 2
  | .cellShapeConfig => 3
  | .disableAGSL => 4
  | .disableOpenGL => 5
  | .doNotKeepProcess => 6
  | .enableClipboardWatching => 7
  | .clipboardWatchingOnboardingCompleted => 8
  | .synchronizePatternCollectionsOnMeteredNetwork => 9
  | .patternCollectionsSynchronizationPeriod => 10
  | .enableWindowShapeClipping => 11
  | .cellStatePruningPeriod => 12

def algProtoOrdinal : AlgorithmProtoModel → UInt32
  | .unknown => 0
  | .default => 1
  | .naive => 2
  | .hashLife => 3
  | .leanHashLife => 4
  | .flatLeanHashLife => 5

def shapeTypeProtoOrdinal : CurrentShapeTypeProtoModel → UInt32
  | .unknown => 0
  | .roundRectangle => 1

def darkProtoOrdinal : DarkThemeConfigProtoModel → UInt32
  | .unknown => 0
  | .system => 1
  | .light => 2
  | .dark => 3

def toolProtoOrdinal : ToolConfigProtoModel → UInt32
  | .unknown => 0
  | .pan => 1
  | .draw => 2
  | .erase => 3
  | .select => 4
  | .none => 5

/-- Static `$WhenMappings` switch arrays for `DefaultComposeLifePreferencesKt`.
    `DefaultComposeLifePreferencesKt$WhenMappings.<clinit>` uses JVM `try`/`catch NoSuchFieldError`
    exception handlers (outside `jvm-lean`'s exception-free subset), so these arrays are modeled here
    and asserted against the live JVM class via reflection in `PreferencesVerificationTests`. -/
def prefWhenMappingsHeap : Jvm.JvmHeap PrefExt :=
  { objects := #[
      .intArray #[13, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12],
      .intArray #[1, 2, 6, 3, 4, 5],
      .intArray #[1, 2],
      .intArray #[1, 2, 4, 3],
      .intArray #[1, 2, 3, 4, 5, 6]
    ],
    statics := [
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$0", .heapRef 0),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$1", .heapRef 1),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$2", .heapRef 2),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$3", .heapRef 3),
      ("com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt$WhenMappings", "$EnumSwitchMapping$4", .heapRef 4)
    ] }

def bitClear (mask : UInt32) (bit : UInt32) : Bool :=
  (mask &&& ((1 : UInt32) <<< bit)) == 0

def applyPrefsCopyDefault (p : PreferencesProtoModel)
    (vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl vNoKeep
     vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal
     vWinClip vPruneP vPruneSess vPruneVal : PVal) (mask : UInt32) : PreferencesProtoModel :=
  { algorithm := if bitClear mask 0 then match vAlg with | .ext (.algProto a) => a | _ => p.algorithm else p.algorithm
    currentShapeType := if bitClear mask 1 then match vShape with | .ext (.shapeTypeProto c) => c | _ => p.currentShapeType else p.currentShapeType
    roundRectangle := if bitClear mask 2 then match vRR with | .ext (.rrProto r) => some r | _ => none else p.roundRectangle
    roundRectangleSessionId := if bitClear mask 3 then match vRRSess with | .ext (.uuidProto s) => s | _ => none else p.roundRectangleSessionId
    roundRectangleValueId := if bitClear mask 4 then match vRRVal with | .ext (.uuidProto s) => s | _ => none else p.roundRectangleValueId
    darkThemeConfig := if bitClear mask 5 then match vDark with | .ext (.darkProto d) => d | _ => p.darkThemeConfig else p.darkThemeConfig
    quickAccessSettings := if bitClear mask 6 then match vQA with | .ext (.qaList xs) => xs | _ => p.quickAccessSettings else p.quickAccessSettings
    disableAGSL := if bitClear mask 7 then match vDisAgsl.asI32? with | some b => b != 0 | none => p.disableAGSL else p.disableAGSL
    disableOpenGL := if bitClear mask 8 then match vDisGl.asI32? with | some b => b != 0 | none => p.disableOpenGL else p.disableOpenGL
    doNotKeepProcess := if bitClear mask 9 then match vNoKeep.asI32? with | some b => b != 0 | none => p.doNotKeepProcess else p.doNotKeepProcess
    touchToolConfig := if bitClear mask 10 then match vTouch with | .ext (.toolProto t) => t | _ => p.touchToolConfig else p.touchToolConfig
    stylusToolConfig := if bitClear mask 11 then match vStylus with | .ext (.toolProto t) => t | _ => p.stylusToolConfig else p.stylusToolConfig
    mouseToolConfig := if bitClear mask 12 then match vMouse with | .ext (.toolProto t) => t | _ => p.mouseToolConfig else p.mouseToolConfig
    completedClipboardWatchingOnboarding := if bitClear mask 13 then match vOnb.asI32? with | some b => b != 0 | none => p.completedClipboardWatchingOnboarding else p.completedClipboardWatchingOnboarding
    enableClipboardWatching := if bitClear mask 14 then match vClip.asI32? with | some b => b != 0 | none => p.enableClipboardWatching else p.enableClipboardWatching
    synchronizePatternCollectionsOnMeteredNetwork := if bitClear mask 15 then match vSyncMet.asI32? with | some b => b != 0 | none => p.synchronizePatternCollectionsOnMeteredNetwork else p.synchronizePatternCollectionsOnMeteredNetwork
    syncPeriod := if bitClear mask 16 then match vSyncP with | .ext (.periodProto s) => s | _ => none else p.syncPeriod
    syncPeriodSessionId := if bitClear mask 17 then match vSyncSess with | .ext (.uuidProto s) => s | _ => none else p.syncPeriodSessionId
    syncPeriodValueId := if bitClear mask 18 then match vSyncVal with | .ext (.uuidProto s) => s | _ => none else p.syncPeriodValueId
    enableWindowShapeClipping := if bitClear mask 19 then match vWinClip.asI32? with | some b => b != 0 | none => p.enableWindowShapeClipping else p.enableWindowShapeClipping
    pruningPeriod := if bitClear mask 20 then match vPruneP with | .ext (.periodProto s) => s | _ => none else p.pruningPeriod
    pruningPeriodSessionId := if bitClear mask 21 then match vPruneSess with | .ext (.uuidProto s) => s | _ => none else p.pruningPeriodSessionId
    pruningPeriodValueId := if bitClear mask 22 then match vPruneVal with | .ext (.uuidProto s) => s | _ => none else p.pruningPeriodValueId }

def getField? (jh : Jvm.JvmHeap PrefExt) (addr : Nat) (field : String) : Option PVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def prefBaseHooks : Jvm.JvmHooks PrefExt Unit where
  beqExt := prefBeqExt
  checkCast cls v :=
    match cls, v with
    | "com/alexvanyo/composelife/preferences/CurrentShape", .ext (.rr _) => some v
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", .ext (.rr _) => some v
    | "com/alexvanyo/composelife/preferences/CurrentShapeType", .ext (.shapeType _) => some v
    | "com/alexvanyo/composelife/preferences/AlgorithmType", .ext (.alg _) => some v
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig", .ext (.dark _) => some v
    | "com/alexvanyo/composelife/preferences/ToolConfig", .ext (.tool _) => some v
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting", .ext (.qa _) => some v
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", .ext (.qaProto _) => some v
    | "kotlinx/datetime/DateTimePeriod", .ext (.period _) => some v
    | "java/lang/Iterable", .ext (.qaList _) => some v
    | "java/lang/Iterable", .ext (.qaSet _) => some v
    | "java/lang/Iterable", .ext (.qaModelSet _) => some v
    | "java/lang/Iterable", .heapRef _ => some v
    | "java/util/Collection", .heapRef _ => some v
    | "java/util/List", .heapRef _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "com/alexvanyo/composelife/preferences/ToolConfig$Pan", "INSTANCE" => some (.ext (.tool .pan))
    | "com/alexvanyo/composelife/preferences/ToolConfig$Draw", "INSTANCE" => some (.ext (.tool .draw))
    | "com/alexvanyo/composelife/preferences/ToolConfig$Erase", "INSTANCE" => some (.ext (.tool .erase))
    | "com/alexvanyo/composelife/preferences/ToolConfig$Select", "INSTANCE" => some (.ext (.tool .select))
    | "com/alexvanyo/composelife/preferences/ToolConfig$None", "INSTANCE" => some (.ext (.tool .none))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "PAN" => some (.ext (.toolProto .pan))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "DRAW" => some (.ext (.toolProto .draw))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "ERASE" => some (.ext (.toolProto .erase))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "SELECT" => some (.ext (.toolProto .select))
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "NONE" => some (.ext (.toolProto .none))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm", "INSTANCE" => some (.ext (.alg .hashLife))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm", "INSTANCE" => some (.ext (.alg .leanHashLife))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm", "INSTANCE" => some (.ext (.alg .flatLeanHashLife))
    | "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm", "INSTANCE" => some (.ext (.alg .naive))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "HASHLIFE" => some (.ext (.algProto .hashLife))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "LEAN_HASHLIFE" => some (.ext (.algProto .leanHashLife))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "FLAT_LEAN_HASHLIFE" => some (.ext (.algProto .flatLeanHashLife))
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "NAIVE" => some (.ext (.algProto .naive))
    | "com/alexvanyo/composelife/preferences/CurrentShapeType$RoundRectangle", "INSTANCE" => some (.ext (.shapeType .roundRectangle))
    | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto", "ROUND_RECTANGLE" => some (.ext (.shapeTypeProto .roundRectangle))
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig$FollowSystem", "INSTANCE" => some (.ext (.dark .followSystem))
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Dark", "INSTANCE" => some (.ext (.dark .dark))
    | "com/alexvanyo/composelife/preferences/DarkThemeConfig$Light", "INSTANCE" => some (.ext (.dark .light))
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "SYSTEM" => some (.ext (.darkProto .system))
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "DARK" => some (.ext (.darkProto .dark))
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "LIGHT" => some (.ext (.darkProto .light))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$AlgorithmImplementation", "INSTANCE" => some (.ext (.qa .algorithmImplementation))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellShapeConfig", "INSTANCE" => some (.ext (.qa .cellShapeConfig))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DarkThemeConfig", "INSTANCE" => some (.ext (.qa .darkThemeConfig))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableAGSL", "INSTANCE" => some (.ext (.qa .disableAGSL))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DisableOpenGL", "INSTANCE" => some (.ext (.qa .disableOpenGL))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$DoNotKeepProcess", "INSTANCE" => some (.ext (.qa .doNotKeepProcess))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableClipboardWatching", "INSTANCE" => some (.ext (.qa .enableClipboardWatching))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$ClipboardWatchingOnboardingCompleted", "INSTANCE" => some (.ext (.qa .clipboardWatchingOnboardingCompleted))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$SynchronizePatternCollectionsOnMeteredNetwork", "INSTANCE" => some (.ext (.qa .synchronizePatternCollectionsOnMeteredNetwork))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$PatternCollectionsSynchronizationPeriod", "INSTANCE" => some (.ext (.qa .patternCollectionsSynchronizationPeriod))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$EnableWindowShapeClipping", "INSTANCE" => some (.ext (.qa .enableWindowShapeClipping))
    | "com/alexvanyo/composelife/preferences/QuickAccessSetting$CellStatePruningPeriod", "INSTANCE" => some (.ext (.qa .cellStatePruningPeriod))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ALGORITHM_IMPLEMENTATION" => some (.ext (.qaProto .algorithmImplementation))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "CELL_SHAPE_CONFIG" => some (.ext (.qaProto .cellShapeConfig))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DARK_THEME_CONFIG" => some (.ext (.qaProto .darkThemeConfig))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DISABLE_AGSL" => some (.ext (.qaProto .disableAGSL))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DISABLE_OPENGL" => some (.ext (.qaProto .disableOpenGL))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "DO_NOT_KEEP_PROCESS" => some (.ext (.qaProto .doNotKeepProcess))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ENABLE_CLIPBOARD_WATCHING" => some (.ext (.qaProto .enableClipboardWatching))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "CLIPBOARD_WATCHING_ONBOARDING_COMPLETED" => some (.ext (.qaProto .clipboardWatchingOnboardingCompleted))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "SYNCHRONIZE_PATTERN_COLLECTION_ON_METERED_NETWORK" => some (.ext (.qaProto .synchronizePatternCollectionsOnMeteredNetwork))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "PATTERN_COLLECTIONS_SYNCHRONIZATION_PERIOD" => some (.ext (.qaProto .patternCollectionsSynchronizationPeriod))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ENABLE_WINDOW_SHAPE_CLIPPING" => some (.ext (.qaProto .enableWindowShapeClipping))
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "CELL_STATE_PRUNING_PERIOD" => some (.ext (.qaProto .cellStatePruningPeriod))
    | "kotlinx/datetime/DateTimePeriod", "Companion" => some (.ext .periodCompanion)
    | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/util/ArrayList", "<init>", "()V", .heapRef addr :: rest =>
      let h' := { st.jvmHeap with objects := Array.mk (st.jvmHeap.objects.toList.set addr
        (.instance "java/util/ArrayList" [("elems", .ext (.qaModelSet []))])) }
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "<init>", "(FF)V",
        cf :: sf :: .heapRef addr :: rest =>
      match sf.asF32?, cf.asF32? with
      | some vsf, some vcf =>
        let v : PVal := .ext (.rr { sizeFraction := vsf, cornerFraction := vcf })
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", "<init>",
        "(FFLokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: _ :: _ :: cf :: sf :: .heapRef addr :: rest =>
      match sf.asF32?, cf.asF32? with
      | some vsf, some vcf =>
        let v : PVal := .ext (.rrProto { sizeFraction := vsf, cornerFraction := vcf })
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto", "<init>",
        "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: _ :: _ :: .str s :: .heapRef addr :: rest =>
      let v : PVal := .ext (.periodProto (some s))
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    | "com/alexvanyo/composelife/preferences/proto/UUIDProto", "<init>",
        "(Ljava/lang/String;Lokio/ByteString;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: _ :: _ :: .str s :: .heapRef addr :: rest =>
      let v : PVal := .ext (.uuidProto (some s))
      let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
      .inl (some { st with pc := st.pc + 1, stack := stack' })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "<init>",
        "(Lkotlin/uuid/Uuid;Lkotlin/uuid/Uuid;Ljava/lang/Object;)V",
        val :: .ext (.uuid vid) :: .ext (.uuid sid) :: .heapRef addr :: rest =>
      match val with
      | .ext (.rr r) =>
        let v : PVal := .ext (.svRR ⟨sid, vid, r⟩)
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      | .ext (.period s) =>
        let v : PVal := .ext (.svPeriod ⟨sid, vid, s⟩)
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      | _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "<init>",
        "(Ljava/util/Set;Lcom/alexvanyo/composelife/preferences/AlgorithmType;Lcom/alexvanyo/composelife/preferences/CurrentShapeType;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/preferences/DarkThemeConfig;ZZZLcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;Lcom/alexvanyo/composelife/preferences/ToolConfig;ZZZLcom/alexvanyo/composelife/sessionvalue/SessionValue;ZLcom/alexvanyo/composelife/sessionvalue/SessionValue;)V",
        .ext (.svPeriod pruneSv) :: vWinClip :: .ext (.svPeriod syncSv) :: vSyncMet :: vClip :: vOnb ::
        .ext (.tool mouse) :: .ext (.tool stylus) :: .ext (.tool touch) ::
        vNoKeep :: vDisGl :: vDisAgsl :: .ext (.dark darkCfg) :: .ext (.svRR rrSv) ::
        .ext (.shapeType stype) :: .ext (.alg alg) :: .ext (.qaModelSet qaSet) :: .heapRef addr :: rest =>
      match vDisAgsl.asI32?, vDisGl.asI32?, vNoKeep.asI32?, vOnb.asI32?, vClip.asI32?, vSyncMet.asI32?, vWinClip.asI32? with
      | some b1, some b2, some b3, some b4, some b5, some b6, some b7 =>
        let lp : LoadedPrefsModel := {
          quickAccessSettings := qaSet, algorithmChoice := alg, currentShapeType := stype,
          roundRectangleSessionValue := rrSv, darkThemeConfig := darkCfg,
          disableAGSL := b1 != 0, disableOpenGL := b2 != 0, doNotKeepProcess := b3 != 0,
          touchToolConfig := touch, stylusToolConfig := stylus, mouseToolConfig := mouse,
          completedClipboardWatchingOnboarding := b4 != 0, enableClipboardWatching := b5 != 0,
          synchronizePatternCollectionsOnMeteredNetwork := b6 != 0,
          syncPeriodSessionValue := syncSv, enableWindowShapeClipping := b7 != 0,
          pruningPeriodSessionValue := pruneSv
        }
        let v : PVal := .ext (.loadedPrefs lp)
        let stack' := rest.map fun x => match x with | .heapRef a => if a == addr then v else x | _ => x
        .inl (some { st with pc := st.pc + 1, stack := stack' })
      | _, _, _, _, _, _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/datetime/DateTimePeriodKt", "DateTimePeriod$default",
        "(IIIIIIJILjava/lang/Object;)Lkotlinx/datetime/DateTimePeriod;",
        _ :: _ :: _ :: _ :: _ :: h :: _ :: _ :: _ :: rest =>
      match h.asI32? with
      | some 24 => .inl (some { st with pc := st.pc + 1, stack := .ext (.period "PT24H") :: rest })
      | _ => .inr none
    | "kotlin/collections/CollectionsKt", "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;",
        .ext (.qaList xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaSet xs.eraseDups) :: rest })
    | "kotlin/collections/CollectionsKt", "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;",
        .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "elems" with
      | some (.ext (.qaModelSet qas)) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.qaModelSet qas.eraseDups) :: rest })
      | _ => .inr none
    | "kotlin/collections/SetsKt", "plus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        .ext (.qaProto p) :: .ext (.qaSet xs) :: rest =>
      let xs' := if xs.contains p then xs else xs ++ [p]
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaSet xs') :: rest })
    | "kotlin/collections/SetsKt", "minus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        .ext (.qaProto p) :: .ext (.qaSet xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaSet (xs.filter (· != p))) :: rest })
    | "kotlin/collections/CollectionsKt", "toList", "(Ljava/lang/Iterable;)Ljava/util/List;",
        .ext (.qaSet xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaList xs) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "copy$default", _,
        _ :: vMask :: _ :: vPruneVal :: vPruneSess :: vPruneP :: vWinClip :: vSyncVal :: vSyncSess ::
        vSyncP :: vSyncMet :: vClip :: vOnb :: vMouse :: vStylus :: vTouch :: vNoKeep :: vDisGl ::
        vDisAgsl :: vQA :: vDark :: vRRVal :: vRRSess :: vRR :: vShape :: vAlg :: .ext (.prefsProto p) :: rest =>
      match vMask.asI32? with
      | some mask =>
        let p' := applyPrefsCopyDefault p vAlg vShape vRR vRRSess vRRVal vDark vQA vDisAgsl vDisGl
          vNoKeep vTouch vStylus vMouse vOnb vClip vSyncMet vSyncP vSyncSess vSyncVal vWinClip
          vPruneP vPruneSess vPruneVal mask
        .inl (some { st with pc := st.pc + 1, stack := .ext (.prefsProto p') :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", "getSize_fraction", "()F",
        .ext (.rrProto r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.sizeFraction :: rest })
    | "com/alexvanyo/composelife/preferences/proto/RoundRectangleProto", "getCorner_fraction", "()F",
        .ext (.rrProto r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.cornerFraction :: rest })
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getSizeFraction", "()F",
        .ext (.rr r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.sizeFraction :: rest })
    | "com/alexvanyo/composelife/preferences/CurrentShape$RoundRectangle", "getCornerFraction", "()F",
        .ext (.rr r) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 r.cornerFraction :: rest })
    | "com/alexvanyo/composelife/preferences/proto/DateTimePeriodProto", "getValue_", "()Ljava/lang/String;",
        .ext (.periodProto os) :: rest =>
      let v : PVal := match os with | some s => .str s | none => .null
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "kotlinx/datetime/DateTimePeriod$Companion", "parse", "(Ljava/lang/String;)Lkotlinx/datetime/DateTimePeriod;",
        .str s :: .ext .periodCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.period s) :: rest })
    | "kotlinx/datetime/DateTimePeriod", "toString", "()Ljava/lang/String;", .ext (.period s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "com/alexvanyo/composelife/preferences/proto/UUIDProto", "getValue_", "()Ljava/lang/String;",
        .ext (.uuidProto os) :: rest =>
      let v : PVal := match os with | some s => .str s | none => .null
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "kotlin/uuid/Uuid$Companion", "parse", "(Ljava/lang/String;)Lkotlin/uuid/Uuid;",
        .str s :: .ext .uuidCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid s) :: rest })
    | "kotlin/uuid/Uuid", "toString", "()Ljava/lang/String;", .ext (.uuid s) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getCurrentShapeType",
        "()Lcom/alexvanyo/composelife/preferences/CurrentShapeType;", .ext (.loadedPrefs lp) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.shapeType lp.currentShapeType) :: rest })
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences", "getRoundRectangleSessionValue",
        "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;", .ext (.loadedPrefs lp) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.svRR lp.roundRectangleSessionValue) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValue", "()Ljava/lang/Object;",
        .ext (.svRR sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.rr sv.value) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getSessionId", "()Lkotlin/uuid/Uuid;",
        .ext (.svRR sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.sessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValueId", "()Lkotlin/uuid/Uuid;",
        .ext (.svRR sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.valueId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValue", "()Ljava/lang/Object;",
        .ext (.svPeriod sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.period sv.value) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getSessionId", "()Lkotlin/uuid/Uuid;",
        .ext (.svPeriod sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.sessionId) :: rest })
    | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValueId", "()Lkotlin/uuid/Uuid;",
        .ext (.svPeriod sv) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.uuid sv.valueId) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getQuick_access_settings",
        "()Ljava/util/List;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.qaList p.quickAccessSettings) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getAlgorithm",
        "()Lcom/alexvanyo/composelife/preferences/proto/AlgorithmProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.algProto p.algorithm) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCurrent_shape_type",
        "()Lcom/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.shapeTypeProto p.currentShapeType) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDark_theme_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.darkProto p.darkThemeConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDisable_agsl",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.disableAGSL :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDisable_opengl",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.disableOpenGL :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getDo_not_keep_process",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.doNotKeepProcess :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getTouch_tool_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.toolProto p.touchToolConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getStylus_tool_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.toolProto p.stylusToolConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getMouse_tool_config",
        "()Lcom/alexvanyo/composelife/preferences/proto/ToolConfigProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.toolProto p.mouseToolConfig) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCompleted_clipboard_watching_onboarding",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.completedClipboardWatchingOnboarding :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getEnable_clipboard_watching",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.enableClipboardWatching :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getSynchronize_pattern_collections_on_metered_network",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.synchronizePatternCollectionsOnMeteredNetwork :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getEnable_window_shape_clipping",
        "()Z", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool p.enableWindowShapeClipping :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getRound_rectangle",
        "()Lcom/alexvanyo/composelife/preferences/proto/RoundRectangleProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optRRToVal p.roundRectangle :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getRound_rectangle_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.roundRectangleSessionId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getRound_rectangle_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.roundRectangleValueId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getPattern_collections_synchronization_period",
        "()Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optPeriodToVal p.syncPeriod :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getPattern_collections_synchronization_period_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.syncPeriodSessionId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getPattern_collections_synchronization_period_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.syncPeriodValueId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCell_state_pruning_period",
        "()Lcom/alexvanyo/composelife/preferences/proto/DateTimePeriodProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optPeriodToVal p.pruningPeriod :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCell_state_pruning_period_session_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.pruningPeriodSessionId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/PreferencesProto", "getCell_state_pruning_period_value_id",
        "()Lcom/alexvanyo/composelife/preferences/proto/UUIDProto;", .ext (.prefsProto p) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := optUuidToVal p.pruningPeriodValueId :: rest })
    | "com/alexvanyo/composelife/preferences/proto/QuickAccessSettingProto", "ordinal", "()I",
        .ext (.qaProto q) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (qaProtoOrdinal q) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/AlgorithmProto", "ordinal", "()I",
        .ext (.algProto a) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (algProtoOrdinal a) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/CurrentShapeTypeProto", "ordinal", "()I",
        .ext (.shapeTypeProto c) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (shapeTypeProtoOrdinal c) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/DarkThemeConfigProto", "ordinal", "()I",
        .ext (.darkProto d) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (darkProtoOrdinal d) :: rest })
    | "com/alexvanyo/composelife/preferences/proto/ToolConfigProto", "ordinal", "()I",
        .ext (.toolProto t) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (toolProtoOrdinal t) :: rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.qaList xs) :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance "Iter" [("rem", .ext (.qaProtoIter xs))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "java/util/Iterator", "hasNext", "()Z", .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "rem" with
      | some (.ext (.qaProtoIter xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (!xs.isEmpty) :: rest })
      | _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "rem" with
      | some (.ext (.qaProtoIter (x :: xs))) =>
        let h' := { st.jvmHeap with
          objects := Array.mk (st.jvmHeap.objects.toList.set addr
            (.instance "Iter" [("rem", .ext (.qaProtoIter xs))])) }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.qaProto x) :: rest, jvmHeap := h' })
      | _ => .inr none
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", .ext (.qa q) :: .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "elems" with
      | some (.ext (.qaModelSet qas)) =>
        let h' := { st.jvmHeap with
          objects := Array.mk (st.jvmHeap.objects.toList.set addr
            (.instance "java/util/ArrayList" [("elems", .ext (.qaModelSet (qas ++ [q])))])) }
        .inl (some { st with pc := st.pc + 1, stack := .bool true :: rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _, _ => .inr none

/-- 1-level dispatch hooks for cross-method calls within `:preferences`. -/
def mkPrefHooks (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks PrefExt Unit :=
  { prefBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/PreferencesProtoTransform", "updateQuickAccessSetting",
          "(ZLcom/alexvanyo/composelife/preferences/QuickAccessSetting;)V", q :: inc :: recv :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes prefBaseHooks subFuel prog
            (initPrefJvmState [(0, recv), (1, inc), (2, q)] st.jvmHeap) with
          | some (_, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => prefBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/CurrentShapeKt", "toResolved", _, a :: rest
      | "com/alexvanyo/composelife/preferences/CurrentShapeKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/ToolConfigKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt", "toResolved", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DateTimePeriodExtensionsKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/UUIDExtensionsKt", "toResolved", _, a :: rest
      | "com/alexvanyo/composelife/preferences/UUIDExtensionsKt", "toProto", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getCellStatePruningPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getCellStatePruningPeriodSessionValue", _, a :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes prefBaseHooks subFuel prog (initPrefJvmState [(0, a)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => prefBaseHooks.stepInvokeStatic st cls method desc }

/-- 2-level dispatch hooks (e.g. `setRoundRectangleConfig → access$getRoundRectangleSessionValue → getRoundRectangleSessionValue → toResolved`). -/
def mkPrefHooks2 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks PrefExt Unit :=
  let h1 := mkPrefHooks resolveProg subFuel
  { h1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "getCellStatePruningPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getCellStatePruningPeriodSessionValue", _, a :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h1 subFuel prog (initPrefJvmState [(0, a)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h1.stepInvokeStatic st cls method desc }

/-- 3-level dispatch hooks (e.g. `init → access$toLoaded → toLoaded → getRoundRectangleSessionValue → toResolved`,
and `setRoundRectangleConfig → access$getRoundRectangleSessionValue → getRoundRectangleSessionValue → toResolved`). -/
def mkPrefHooks3 (resolveProg : String → Option (List JvmInstr)) (subFuel : Nat) :
    Jvm.JvmHooks PrefExt Unit :=
  let h2 := mkPrefHooks2 resolveProg subFuel
  { h2 with
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$toLoadedComposeLifePreferences", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getRoundRectangleSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getPatternCollectionsSynchronizationPeriodSessionValue", _, a :: rest
      | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferencesKt", "access$getCellStatePruningPeriodSessionValue", _, a :: rest =>
        match resolveProg (cls ++ "." ++ method ++ ":" ++ desc) with
        | some prog =>
          match Jvm.runJvmRes h2 subFuel prog (initPrefJvmState [(0, a)] st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | none => .inr none
      | _, _, _, _ => h2.stepInvokeStatic st cls method desc }

end Preferences.JvmVerification
