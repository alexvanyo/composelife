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

namespace UiSettings.KotlinJvmVerification
open UiSettings.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Specification model for `SettingsCategory` -/

/-- Pure specification of the 4 `SettingsCategory` sealed-enum variants in declaration order. -/
inductive SettingsCategoryKind where
  | algorithm
  | visual
  | patternCollections
  | featureFlags
  deriving DecidableEq, Repr, Inhabited

def SettingsCategoryKind.all : List SettingsCategoryKind :=
  [.algorithm, .visual, .patternCollections, .featureFlags]

def SettingsCategoryKind.className : SettingsCategoryKind → String
  | .algorithm => "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm"
  | .visual => "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual"
  | .patternCollections => "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections"
  | .featureFlags => "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"

def SettingsCategoryKind.toString : SettingsCategoryKind → String
  | .algorithm => "Algorithm"
  | .visual => "Visual"
  | .patternCollections => "PatternCollections"
  | .featureFlags => "FeatureFlags"

def SettingsCategoryKind.hashCode : SettingsCategoryKind → UInt32
  | .algorithm => 2238784947
  | .visual => 3195812988
  | .patternCollections => 3342713633
  | .featureFlags => 36423021

def SettingsCategoryKind.ordinal : SettingsCategoryKind → UInt32
  | .algorithm => 0
  | .visual => 1
  | .patternCollections => 2
  | .featureFlags => 3

def SettingsCategoryKind.sealedName : SettingsCategoryKind → String
  | .algorithm => "SettingsCategory_Algorithm"
  | .visual => "SettingsCategory_Visual"
  | .patternCollections => "SettingsCategory_PatternCollections"
  | .featureFlags => "SettingsCategory_FeatureFlags"

def SettingsCategoryKind.title : SettingsCategoryKind → String
  | .algorithm => "Algorithm"
  | .visual => "Visual"
  | .patternCollections => "PatternCollections"
  | .featureFlags => "FeatureFlags"

def SettingsCategoryKind.filledIcon : SettingsCategoryKind → String
  | .algorithm => "Filled.Analytics"
  | .visual => "Filled.Palette"
  | .patternCollections => "Filled.Dataset"
  | .featureFlags => "Filled.Flag"

def SettingsCategoryKind.outlinedIcon : SettingsCategoryKind → String
  | .algorithm => "Outlined.Analytics"
  | .visual => "Outlined.Palette"
  | .patternCollections => "Outlined.Dataset"
  | .featureFlags => "Outlined.Flag"

/-- Canonical heap address for each `SettingsCategory` singleton in `settingsCatInitHeap`. -/
def SettingsCategoryKind.heapAddr : SettingsCategoryKind → Nat
  | .algorithm => 1
  | .visual => 2
  | .patternCollections => 3
  | .featureFlags => 4

def SettingsCategoryKind.ofHeapAddr? : Nat → Option SettingsCategoryKind
  | 1 => some .algorithm
  | 2 => some .visual
  | 3 => some .patternCollections
  | 4 => some .featureFlags
  | _ => none

/-- Pure specification of `Setting._values.groupBy(Setting::category)`. -/
def groupSettingsByCategory (settings : List (Nat × SettingsCategoryKind)) :
    List (SettingsCategoryKind × List Nat) :=
  settings.foldl (init := []) fun acc (sid, cat) =>
    if acc.any (fun (k, _) => k == cat) then
      acc.map fun (k, vs) => if k == cat then (k, vs ++ [sid]) else (k, vs)
    else
      acc ++ [(cat, [sid])]

def lookupGroupedSettings (grouped : List (SettingsCategoryKind × List Nat))
    (cat : SettingsCategoryKind) : List Nat :=
  match grouped.find? (fun (k, _) => k == cat) with
  | some (_, vs) => vs
  | none => []

/-- Java `String.hashCode()` over UTF-16 code units. -/
abbrev javaStringHashCodeRaw (s : String) : UInt32 :=
  Jvm.javaStringHashCode s

/-- Fast-path equivalent of `javaStringHashCodeRaw` for the 4 `SettingsCategory` sealed-enum names,
    avoiding repeated kernel `foldl` reduction during symbolic bytecode stepping. -/
def javaStringHashCode (s : String) : UInt32 :=
  if s == "SettingsCategory_FeatureFlags" then (-1452375441 : Int32).toUInt32
  else if s == "SettingsCategory_Algorithm" then (-1400547343 : Int32).toUInt32
  else if s == "SettingsCategory_Visual" then (-909548802 : Int32).toUInt32
  else if s == "SettingsCategory_PatternCollections" then (-661965149 : Int32).toUInt32
  else javaStringHashCodeRaw s

theorem javaStringHashCode_eq_raw (s : String) : javaStringHashCode s = javaStringHashCodeRaw s := by
  unfold javaStringHashCode
  split
  · next h => rw [beq_iff_eq] at h; subst h; decide
  · split
    · next h => rw [beq_iff_eq] at h; subst h; decide
    · split
      · next h => rw [beq_iff_eq] at h; subst h; decide
      · split
        · next h => rw [beq_iff_eq] at h; subst h; decide
        · rfl

/-! ### Domain extension & heap for `SettingsCategory*` -/

inductive SettingsCatExt where
  | composer
  | stringsSingleton
  | paramStr (key : String)
  | iconsFilled
  | iconsOutlined
  | imageVector (name : String)
  | lazyThreadSafetyMode (mode : String)
  | fn0 (target : String)
  | lazy (target : String)
  | settingCompanion
  | setting (id : Nat) (cat : SettingsCategoryKind)
  | settingIterable (items : List (Nat × SettingsCategoryKind))
  | settingIterator (iterId : Nat)
  | linkedHashMap (mapId : Nat)
  | mutList (listId : Nat)
  | emptyList
  | otherObj (tag : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Domain heap tracking Composer replace-group balance, trace state, and mutable `groupBy` collections. -/
structure SettingsCatHeap where
  traceInProgress : Bool := false
  groupStack : List UInt32 := []
  closedGroups : List UInt32 := []
  markerDepth : Nat := 0
  traceDepth : Nat := 0
  allSettings : List (Nat × SettingsCategoryKind) := []
  iters : List (Nat × List (Nat × SettingsCategoryKind)) := []
  maps : List (Nat × List (SettingsCategoryKind × Nat)) := []
  mutLists : List (Nat × List Nat) := []
  nextId : Nat := 0
  deriving DecidableEq, Repr, Inhabited

abbrev SettingsCatVal := Jvm.JvmVal SettingsCatExt

private def settingsCatCls : String := "com/alexvanyo/composelife/ui/settings/SettingsCategory"
private def settingsCatCompCls : String := settingsCatCls ++ "$Companion"
private def settingsCatSealedEnumCls : String := settingsCatCls ++ "SealedEnum"
private def settingsCatKtCls : String := settingsCatCls ++ "Kt"
private def settingsCatValuesLam : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum.values_delegate$lambda$0:()Ljava/util/List;"
private def settingsByCatLam : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/SettingsCategoryKt.settingsByCategory_delegate$lambda$0:()Ljava/util/Map;"

def SettingsCategoryKind.serialName (c : SettingsCategoryKind) : String :=
  "com.alexvanyo.composelife.ui.settings.SettingsCategory." ++ c.toString

def SettingsCategoryKind.serializerLam (c : SettingsCategoryKind) : String :=
  "REF_invokeStatic " ++ c.className ++ "._init_$_anonymous_:()Lkotlinx/serialization/KSerializer;"

private def settingsCatIsSubtypeOf (a b : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf a b ||
  ((a == SettingsCategoryKind.algorithm.className ||
    a == SettingsCategoryKind.visual.className ||
    a == SettingsCategoryKind.patternCollections.className ||
    a == SettingsCategoryKind.featureFlags.className) && b == settingsCatCls) ||
  (a == settingsCatSealedEnumCls &&
    (b == "com/livefront/sealedenum/SealedEnum" || b == "java/util/Comparator")) ||
  (a == "kotlinx/serialization/internal/ObjectSerializer" && b == "kotlinx/serialization/KSerializer")

def SettingsCatHeap.lookupMap? (hp : SettingsCatHeap) (mapId : Nat) : Option (List (SettingsCategoryKind × Nat)) :=
  (hp.maps.find? (fun (id, _) => id == mapId)).map Prod.snd

def SettingsCatHeap.lookupList? (hp : SettingsCatHeap) (listId : Nat) : Option (List Nat) :=
  (hp.mutLists.find? (fun (id, _) => id == listId)).map Prod.snd

def SettingsCatHeap.lookupGrouped (hp : SettingsCatHeap) (mapId : Nat) (cat : SettingsCategoryKind) : List Nat :=
  match hp.lookupMap? mapId >>= fun entries => (entries.find? (fun (k, _) => k == cat)).map Prod.snd with
  | some listId => (hp.lookupList? listId).getD []
  | none => []

private def SettingsCatHeap.setIter (hp : SettingsCatHeap) (iterId : Nat) (rem : List (Nat × SettingsCategoryKind)) :
    SettingsCatHeap :=
  { hp with iters := (iterId, rem) :: hp.iters.filter (fun (id, _) => id != iterId) }

private def SettingsCatHeap.putMapEntry (hp : SettingsCatHeap) (mapId : Nat)
    (cat : SettingsCategoryKind) (listId : Nat) : SettingsCatHeap :=
  let entries := (hp.lookupMap? mapId).getD []
  let entries' :=
    if entries.any (fun (k, _) => k == cat) then
      entries.map fun (k, v) => if k == cat then (k, listId) else (k, v)
    else
      entries ++ [(cat, listId)]
  { hp with maps := (mapId, entries') :: hp.maps.filter (fun (id, _) => id != mapId) }

private def SettingsCatHeap.appendMutList (hp : SettingsCatHeap) (listId : Nat) (sid : Nat) : SettingsCatHeap :=
  let elems := (hp.lookupList? listId).getD []
  { hp with mutLists := (listId, elems ++ [sid]) :: hp.mutLists.filter (fun (id, _) => id != listId) }

/-- Base hooks for leaf `SettingsCategory*` programs (no mutual dispatch). -/
private def settingsCatBaseHooks : Jvm.JvmHooks SettingsCatExt SettingsCatHeap where
  isSubtypeOf := settingsCatIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkCast := Jvm.defaultCheckCast fun cls e =>
    match cls, e with
    | "java/lang/Iterable", .settingIterable items => some (.ext (.settingIterable items))
    | "java/util/Map", .linkedHashMap id => some (.ext (.linkedHashMap id))
    | "java/util/List", .mutList id => some (.ext (.mutList id))
    | "java/util/List", .emptyList => some (.ext .emptyList)
    | "com/alexvanyo/composelife/ui/settings/Setting", .setting id cat => some (.ext (.setting id cat))
    | _, _ => none
  stepNewClass := fun st cls =>
    if cls == "java/util/LinkedHashMap" then
      .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
    else if cls == "java/util/ArrayList" then
      let listId := st.heap.nextId
      let hp' := { st.heap with mutLists := (listId, []) :: st.heap.mutLists, nextId := listId + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutList listId) :: st.stack, heap := hp' })
    else
      let (addr, jh1) := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh1 })
  resolveStatic := fun _ cls field _ =>
    match cls, field with
    | "com/alexvanyo/composelife/ui/settings/resources/Strings", "INSTANCE" =>
      some (.ext .stringsSingleton)
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString", "$stable" =>
      some (.i32 0)
    | "androidx/compose/material/icons/Icons$Filled", "INSTANCE" =>
      some (.ext .iconsFilled)
    | "androidx/compose/material/icons/Icons$Outlined", "INSTANCE" =>
      some (.ext .iconsOutlined)
    | "kotlin/LazyThreadSafetyMode", "PUBLICATION" =>
      some (.ext (.lazyThreadSafetyMode "PUBLICATION"))
    | "com/alexvanyo/composelife/ui/settings/Setting", "Companion" =>
      some (.ext .settingCompanion)
    | _, _ => none
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/util/ArrayList", "<init>", "()V", .ext (.mutList _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/util/LinkedHashMap", "<init>", "()V",
        .allocRef "java/util/LinkedHashMap" :: .allocRef "java/util/LinkedHashMap" :: rest =>
      let mapId := st.heap.nextId
      let hp' := { st.heap with maps := (mapId, []) :: st.heap.maps, nextId := mapId + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.linkedHashMap mapId) :: rest, heap := hp' })
    | "kotlin/NoWhenBranchMatchedException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls fields) =>
        let jh' := st.jvmHeap.set addr (.instance objCls (("message", .str msg) :: fields))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | "kotlinx/serialization/internal/ObjectSerializer", "<init>",
        "(Ljava/lang/String;Ljava/lang/Object;[Ljava/lang/annotation/Annotation;)V",
        .heapRef annAddr :: objVal :: .str serialName :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, st.jvmHeap.get? annAddr with
      | some (.instance "kotlinx/serialization/internal/ObjectSerializer" _),
        some (.objArray "java/lang/annotation/Annotation" annElems) =>
        let jh' := st.jvmHeap.set addr
          (.instance "kotlinx/serialization/internal/ObjectSerializer"
            [("serialName", .str serialName), ("objectInstance", objVal),
             ("annotationCount", .i32 annElems.size.toUInt32)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "java/lang/String", "hashCode", "()I", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (javaStringHashCode s) :: rest })
    | "java/lang/String", "equals", "(Ljava/lang/Object;)Z", .str b :: .str a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a == b then 1 else 0) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/Composer", "startReplaceGroup", "(I)V",
        .i32 key :: .ext .composer :: rest =>
      let hp' := { st.heap with groupStack := key :: st.heap.groupStack }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/Composer", "endReplaceGroup", "()V",
        .ext .composer :: rest =>
      match st.heap.groupStack with
      | key :: gRest =>
        let hp' := { st.heap with groupStack := gRest, closedGroups := st.heap.closedGroups ++ [key] }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | [] => .inr none
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.settingIterable items) :: rest =>
      let iterId := st.heap.nextId
      let hp' := { st.heap with iters := (iterId, items) :: st.heap.iters, nextId := iterId + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.settingIterator iterId) :: rest, heap := hp' })
    | "java/util/Iterator", "hasNext", "()Z", .ext (.settingIterator iterId) :: rest =>
      match (st.heap.iters.find? (fun (id, _) => id == iterId)).map Prod.snd with
      | some [] => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | some (_ :: _) => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | none => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .ext (.settingIterator iterId) :: rest =>
      match (st.heap.iters.find? (fun (id, _) => id == iterId)).map Prod.snd with
      | some ((sid, cat) :: rem) =>
        let hp' := st.heap.setIter iterId rem
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setting sid cat) :: rest, heap := hp' })
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/Setting", "getCategory",
        "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;", .ext (.setting _ cat) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef cat.heapAddr :: rest })
    | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .heapRef catAddr :: .ext (.linkedHashMap mapId) :: rest =>
      match SettingsCategoryKind.ofHeapAddr? catAddr, st.heap.lookupMap? mapId with
      | some cat, some entries =>
        let res : SettingsCatVal :=
          match (entries.find? (fun (k, _) => k == cat)).map Prod.snd with
          | some listId => .ext (.mutList listId)
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | _, _ => .inr none
    | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.mutList listId) :: .heapRef catAddr :: .ext (.linkedHashMap mapId) :: rest =>
      match SettingsCategoryKind.ofHeapAddr? catAddr, st.heap.lookupMap? mapId with
      | some cat, some entries =>
        let prev : SettingsCatVal :=
          match (entries.find? (fun (k, _) => k == cat)).map Prod.snd with
          | some oldId => .ext (.mutList oldId)
          | none => .null
        let hp' := st.heap.putMapEntry mapId cat listId
        .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
      | _, _ => .inr none
    | "java/util/List", "add", "(Ljava/lang/Object;)Z",
        .ext (.setting sid _) :: .ext (.mutList listId) :: rest =>
      let hp' := st.heap.appendMutList listId sid
      .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
    | _, _, _, _ => .inr none
  stepInvokeStatic := fun st cls method desc =>
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/ComposerKt", "sourceInformation",
        "(Landroidx/compose/runtime/Composer;Ljava/lang/String;)V", .str _ :: .ext .composer :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerStart",
        "(Landroidx/compose/runtime/Composer;ILjava/lang/String;)V",
        .str _ :: .i32 _ :: .ext .composer :: rest =>
      let hp' := { st.heap with markerDepth := st.heap.markerDepth + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/ComposerKt", "sourceInformationMarkerEnd",
        "(Landroidx/compose/runtime/Composer;)V", .ext .composer :: rest =>
      match st.heap.markerDepth with
      | d + 1 =>
        let hp' := { st.heap with markerDepth := d }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | 0 => .inr none
    | "androidx/compose/runtime/ComposerKt", "isTraceInProgress", "()Z", rest =>
      let b : UInt32 := if st.heap.traceInProgress then 1 else 0
      .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
    | "androidx/compose/runtime/ComposerKt", "traceEventStart", "(IIILjava/lang/String;)V",
        .str _ :: .i32 _ :: .i32 _ :: .i32 _ :: rest =>
      let hp' := { st.heap with traceDepth := st.heap.traceDepth + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | "androidx/compose/runtime/ComposerKt", "traceEventEnd", "()V", rest =>
      match st.heap.traceDepth with
      | d + 1 =>
        let hp' := { st.heap with traceDepth := d }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | 0 => .inr none
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getAlgorithm", _,
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Algorithm") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getFeatureFlags", _,
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "FeatureFlags") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getPatternCollections", _,
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "PatternCollections") :: rest })
    | "com/alexvanyo/composelife/ui/settings/resources/Strings_nonAndroidKt", "getVisual", _,
        .ext .stringsSingleton :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.paramStr "Visual") :: rest })
    | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt",
        "parameterizedStringResource", _, .i32 _ :: .ext .composer :: .ext (.paramStr k) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
    | "androidx/compose/material/icons/filled/AnalyticsKt", "getAnalytics", _, .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Filled.Analytics") :: rest })
    | "androidx/compose/material/icons/filled/FlagKt", "getFlag", _, .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Filled.Flag") :: rest })
    | "androidx/compose/material/icons/filled/DatasetKt", "getDataset", _, .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Filled.Dataset") :: rest })
    | "androidx/compose/material/icons/filled/PaletteKt", "getPalette", _, .ext .iconsFilled :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Filled.Palette") :: rest })
    | "androidx/compose/material/icons/outlined/AnalyticsKt", "getAnalytics", _, .ext .iconsOutlined :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Outlined.Analytics") :: rest })
    | "androidx/compose/material/icons/outlined/FlagKt", "getFlag", _, .ext .iconsOutlined :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Outlined.Flag") :: rest })
    | "androidx/compose/material/icons/outlined/DatasetKt", "getDataset", _, .ext .iconsOutlined :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Outlined.Dataset") :: rest })
    | "androidx/compose/material/icons/outlined/PaletteKt", "getPalette", _, .ext .iconsOutlined :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.imageVector "Outlined.Palette") :: rest })
    | "kotlin/LazyKt", "lazy", "(Lkotlin/LazyThreadSafetyMode;Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: .ext (.lazyThreadSafetyMode _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazy target) :: rest })
    | "kotlin/LazyKt", "lazy", "(Lkotlin/jvm/functions/Function0;)Lkotlin/Lazy;",
        .ext (.fn0 target) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazy target) :: rest })
    | "kotlin/collections/CollectionsKt", "emptyList", "()Ljava/util/List;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .emptyList :: rest })
    | "com/alexvanyo/composelife/ui/settings/Setting_desktopKt", "get_values",
        "(Lcom/alexvanyo/composelife/ui/settings/Setting$Companion;)Ljava/util/List;",
        .ext .settingCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.settingIterable st.heap.allSettings) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeDynamic := fun st bsmKind bsmArg desc =>
    if bsmKind == "LambdaMetafactory" && desc == "()Lkotlin/jvm/functions/Function0;" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0 bsmArg) :: st.stack })
    else .inr none

/-- Helper: run a lifted `SettingsCategory*` program with `settingsCatBaseHooks` and push its result. -/
private def runCatBaseCall (fuel : Nat) (prog : List Jvm.JvmInstr)
    (slots : List (Nat × SettingsCatVal)) (st : Jvm.JvmState SettingsCatExt SettingsCatHeap)
    (rest : List SettingsCatVal) :
    Option (Jvm.JvmState SettingsCatExt SettingsCatHeap) ⊕ Option SettingsCatVal :=
  match Jvm.runJvmResFast settingsCatBaseHooks fuel prog 0 prog
      (Jvm.initJvmState slots .null st.heap st.jvmHeap) with
  | some (v, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Helper: run a lifted void `<init>` program with `settingsCatBaseHooks`. -/
private def runCatBaseInit (prog : List Jvm.JvmInstr) (addr : Nat)
    (st : Jvm.JvmState SettingsCatExt SettingsCatHeap) (rest : List SettingsCatVal) :
    Option (Jvm.JvmState SettingsCatExt SettingsCatHeap) ⊕ Option SettingsCatVal :=
  match Jvm.runJvmResFast settingsCatBaseHooks 10 prog 0 prog
      (Jvm.initJvmState [(0, .heapRef addr)] .null st.heap st.jvmHeap) with
  | some (.unit, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
  | _ => .inr none

/-- Flat 2-layer hooks for `SettingsCategory*`, dispatching all intra-family calls (`<init>`, `equals`
    via `Intrinsics.areEqual`, `ordinalOf`, `nameOf`, `valueOf`, `getValues`, `compare`,
    `getSettingsByCategory`, `SealedEnumKt.*`, and lazy delegates) to real lifted bytecode. -/
def settingsCatHooks : Jvm.JvmHooks SettingsCatExt SettingsCatHeap :=
  let midHooks : Jvm.JvmHooks SettingsCatExt SettingsCatHeap :=
    { settingsCatBaseHooks with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm", "<init>", "()V", .heapRef addr :: rest =>
          runCatBaseInit SettingsCategory_Algorithm_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual", "<init>", "()V", .heapRef addr :: rest =>
          runCatBaseInit SettingsCategory_Visual_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections", "<init>", "()V", .heapRef addr :: rest =>
          runCatBaseInit SettingsCategory_PatternCollections_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags", "<init>", "()V", .heapRef addr :: rest =>
          runCatBaseInit SettingsCategory_FeatureFlags_init_prog addr st rest
        | "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum", "<init>", "()V", .heapRef addr :: rest =>
          runCatBaseInit SettingsCategorySealedEnum_init_prog addr st rest
        | "com/livefront/sealedenum/SealedEnum", "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I",
            o2 :: o1 :: self :: rest =>
          match Jvm.runJvmResFast settingsCatBaseHooks 40 SettingsCategorySealedEnum_ordinalOf_prog 0
              SettingsCategorySealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o1)] .null st.heap st.jvmHeap),
            Jvm.runJvmResFast settingsCatBaseHooks 40 SettingsCategorySealedEnum_ordinalOf_prog 0
              SettingsCategorySealedEnum_ordinalOf_prog
              (Jvm.initJvmState [(0, self), (1, o2)] .null st.heap st.jvmHeap) with
          | some (.i32 n1, _), some (.i32 n2, _) =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (n1 - n2) :: rest })
          | _, _ => .inr none
        | _, _, _, _ => settingsCatBaseHooks.stepInvokeSpecial st cls method desc
      stepInvokeInterface := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "kotlin/Lazy", "getValue", "()Ljava/lang/Object;", .ext (.lazy target) :: rest =>
          if target == settingsCatValuesLam then
            runCatBaseCall 40 SettingsCategorySealedEnum_values_delegate_lambda_0_prog [] st rest
          else if target == settingsByCatLam then
            runCatBaseCall 1000 SettingsCategoryKt_settingsByCategory_delegate_lambda_0_prog [] st rest
          else if target == SettingsCategoryKind.algorithm.serializerLam then
            runCatBaseCall 15 SettingsCategory_Algorithm__init___anonymous__prog [] st rest
          else if target == SettingsCategoryKind.visual.serializerLam then
            runCatBaseCall 15 SettingsCategory_Visual__init___anonymous__prog [] st rest
          else if target == SettingsCategoryKind.patternCollections.serializerLam then
            runCatBaseCall 15 SettingsCategory_PatternCollections__init___anonymous__prog [] st rest
          else if target == SettingsCategoryKind.featureFlags.serializerLam then
            runCatBaseCall 15 SettingsCategory_FeatureFlags__init___anonymous__prog [] st rest
          else .inr none
        | _, _, _, _ => settingsCatBaseHooks.stepInvokeInterface st cls method desc }
  { midHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        match Jvm.runJvmResFast midHooks 10 SettingsCategory_Algorithm_get_cachedSerializer_prog 0
            SettingsCategory_Algorithm_get_cachedSerializer_prog
            (Jvm.initJvmState [(0, self)] .null st.heap st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        match Jvm.runJvmResFast midHooks 10 SettingsCategory_Visual_get_cachedSerializer_prog 0
            SettingsCategory_Visual_get_cachedSerializer_prog
            (Jvm.initJvmState [(0, self)] .null st.heap st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        match Jvm.runJvmResFast midHooks 10 SettingsCategory_PatternCollections_get_cachedSerializer_prog 0
            SettingsCategory_PatternCollections_get_cachedSerializer_prog
            (Jvm.initJvmState [(0, self)] .null st.heap st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags", "get$cachedSerializer",
          "()Lkotlinx/serialization/KSerializer;", self :: rest =>
        match Jvm.runJvmResFast midHooks 10 SettingsCategory_FeatureFlags_get_cachedSerializer_prog 0
            SettingsCategory_FeatureFlags_get_cachedSerializer_prog
            (Jvm.initJvmState [(0, self)] .null st.heap st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => midHooks.stepInvokeSpecial st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum",
          "ordinalOf", "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)I",
          obj :: self :: rest =>
        runCatBaseCall 40 SettingsCategorySealedEnum_ordinalOf_prog [(0, self), (1, obj)] st rest
      | "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum",
          "nameOf", "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)Ljava/lang/String;",
          obj :: self :: rest =>
        runCatBaseCall 40 SettingsCategorySealedEnum_nameOf_prog [(0, self), (1, obj)] st rest
      | "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum",
          "valueOf", "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;",
          name :: self :: rest =>
        runCatBaseCall 50 SettingsCategorySealedEnum_valueOf_prog [(0, self), (1, name)] st rest
      | "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum",
          "getValues", "()Ljava/util/List;", self :: rest =>
        match Jvm.runJvmResFast midHooks 40 SettingsCategorySealedEnum_getValues_prog 0
            SettingsCategorySealedEnum_getValues_prog
            (Jvm.initJvmState [(0, self)] .null st.heap st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum",
          "compare", "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)I",
          o2 :: o1 :: self :: rest =>
        match Jvm.runJvmResFast midHooks 40 SettingsCategorySealedEnum_compare_prog 0
            SettingsCategorySealedEnum_compare_prog
            (Jvm.initJvmState [(0, self), (1, o1), (2, o2)] .null st.heap st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => settingsCatBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
          b :: .heapRef addrA :: rest =>
        let eqProg? : Option (List Jvm.JvmInstr) :=
          match st.jvmHeap.get? addrA with
          | some (.instance objCls _) =>
            if objCls == SettingsCategoryKind.algorithm.className then
              some SettingsCategory_Algorithm_equals_prog
            else if objCls == SettingsCategoryKind.visual.className then
              some SettingsCategory_Visual_equals_prog
            else if objCls == SettingsCategoryKind.patternCollections.className then
              some SettingsCategory_PatternCollections_equals_prog
            else if objCls == SettingsCategoryKind.featureFlags.className then
              some SettingsCategory_FeatureFlags_equals_prog
            else none
          | _ => none
        match eqProg? with
        | some eqProg => runCatBaseCall 25 eqProg [(0, .heapRef addrA), (1, b)] st rest
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingsCategoryKt",
          "getSettingsByCategory", "()Ljava/util/Map;", rest =>
        match Jvm.runJvmResFast midHooks 30 SettingsCategoryKt_getSettingsByCategory_prog 0
            SettingsCategoryKt_getSettingsByCategory_prog
            (Jvm.initJvmState [] .null st.heap st.jvmHeap) with
        | some (v, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory_SealedEnumKt",
          "getSealedEnum",
          "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$Companion;)Lcom/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum;",
          comp :: rest =>
        runCatBaseCall 20 SettingsCategory_SealedEnumKt_getSealedEnum_prog [(0, comp)] st rest
      | "com/alexvanyo/composelife/ui/settings/SettingsCategory_SealedEnumKt",
          "getValues", "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory$Companion;)Ljava/util/List;",
          comp :: rest =>
        let vHooks : Jvm.JvmHooks SettingsCatExt SettingsCatHeap :=
          { midHooks with
            stepInvokeVirtual := fun st' cls' m' d' =>
              match cls', m', d', st'.stack with
              | "com/alexvanyo/composelife/ui/settings/SettingsCategorySealedEnum",
                  "getValues", "()Ljava/util/List;", self :: r' =>
                match Jvm.runJvmResFast midHooks 40 SettingsCategorySealedEnum_getValues_prog 0
                    SettingsCategorySealedEnum_getValues_prog
                    (Jvm.initJvmState [(0, self)] .null st'.heap st'.jvmHeap) with
                | some (v, endSt) => .inl (some { st' with pc := st'.pc + 1, stack := v :: r', jvmHeap := endSt.jvmHeap })
                | none => .inr none
              | _, _, _, _ => .inr none }
        match Jvm.runJvmResFast vHooks 40 SettingsCategory_SealedEnumKt_getValues_prog 0
            SettingsCategory_SealedEnumKt_getValues_prog
            (Jvm.initJvmState [(0, comp)] .null st.heap st.jvmHeap) with
        | some (v, endSt) => .inl (some { st with pc := st.pc + 1, stack := v :: rest, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _, _, _, _ => settingsCatBaseHooks.stepInvokeStatic st cls method desc }

/-- Canonical post-`<clinit>` heap for all `SettingsCategory*` classes.
    Addresses: 0 = Companion, 1 = Algorithm, 2 = Visual, 3 = PatternCollections,
    4 = FeatureFlags, 5 = SettingsCategorySealedEnum. -/
def settingsCatInitHeap : Jvm.JvmHeap SettingsCatExt :=
  { objects := #[
      .instance settingsCatCompCls [],
      .instance SettingsCategoryKind.algorithm.className [],
      .instance SettingsCategoryKind.visual.className [],
      .instance SettingsCategoryKind.patternCollections.className [],
      .instance SettingsCategoryKind.featureFlags.className [],
      .instance settingsCatSealedEnumCls []
    ]
    statics := [
      (settingsCatCompCls, "$$INSTANCE", .heapRef 0),
      (settingsCatCls, "Companion", .heapRef 0),
      (SettingsCategoryKind.algorithm.className, "INSTANCE", .heapRef 1),
      (SettingsCategoryKind.algorithm.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingsCategoryKind.algorithm.serializerLam)),
      (SettingsCategoryKind.visual.className, "INSTANCE", .heapRef 2),
      (SettingsCategoryKind.visual.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingsCategoryKind.visual.serializerLam)),
      (SettingsCategoryKind.patternCollections.className, "INSTANCE", .heapRef 3),
      (SettingsCategoryKind.patternCollections.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingsCategoryKind.patternCollections.serializerLam)),
      (SettingsCategoryKind.featureFlags.className, "INSTANCE", .heapRef 4),
      (SettingsCategoryKind.featureFlags.className, "$cachedSerializer$delegate",
        .ext (.lazy SettingsCategoryKind.featureFlags.serializerLam)),
      (settingsCatSealedEnumCls, "INSTANCE", .heapRef 5),
      (settingsCatSealedEnumCls, "values$delegate", .ext (.lazy settingsCatValuesLam)),
      (settingsCatKtCls, "settingsByCategory$delegate", .ext (.lazy settingsByCatLam))
    ] }

/-! ### 1. Class initializers (`<clinit>`) and constructors (`<init>`) -/

theorem settingsCategory_clinits_and_inits_equiv :
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_clinit_prog
      (Jvm.initJvmState [] .null {}
        { objects := #[.instance settingsCatCompCls []],
          statics := [(settingsCatCompCls, "$$INSTANCE", .heapRef 0)] }) = some (.unit, st) ∧
      st.jvmHeap.getStatic? settingsCatCls "Companion" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Algorithm_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingsCategoryKind.algorithm.className "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Visual_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingsCategoryKind.visual.className "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_PatternCollections_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingsCategoryKind.patternCollections.className "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_FeatureFlags_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? SettingsCategoryKind.featureFlags.className "INSTANCE" = some (.heapRef 0)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 25 SettingsCategorySealedEnum_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? settingsCatSealedEnumCls "INSTANCE" = some (.heapRef 0) ∧
      st.jvmHeap.getStatic? settingsCatSealedEnumCls "values$delegate" = some (.ext (.lazy settingsCatValuesLam))) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategoryKt_clinit_prog
      (Jvm.initJvmState [] .null {}) = some (.unit, st) ∧
      st.jvmHeap.getStatic? settingsCatKtCls "settingsByCategory$delegate" = some (.ext (.lazy settingsByCatLam))) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Algorithm_init_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingsCatInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Visual_init_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingsCatInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_PatternCollections_init_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingsCatInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_FeatureFlags_init_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingsCatInitHeap) = some (.unit, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategorySealedEnum_init_prog
      (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingsCatInitHeap) = some (.unit, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; exact ⟨rfl, rfl⟩
  · jvm_auto_step; rfl
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 2. `toString`, `hashCode`, `equals` for all 4 `SettingsCategory` data objects -/

theorem settingsCategory_object_methods_equiv :
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Algorithm_toString_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingsCatInitHeap) =
      some (.str SettingsCategoryKind.algorithm.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Visual_toString_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingsCatInitHeap) =
      some (.str SettingsCategoryKind.visual.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_PatternCollections_toString_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingsCatInitHeap) =
      some (.str SettingsCategoryKind.patternCollections.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_FeatureFlags_toString_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingsCatInitHeap) =
      some (.str SettingsCategoryKind.featureFlags.toString, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Algorithm_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingsCatInitHeap) =
      some (.i32 SettingsCategoryKind.algorithm.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Visual_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingsCatInitHeap) =
      some (.i32 SettingsCategoryKind.visual.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_PatternCollections_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingsCatInitHeap) =
      some (.i32 SettingsCategoryKind.patternCollections.hashCode, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_FeatureFlags_hashCode_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingsCatInitHeap) =
      some (.i32 SettingsCategoryKind.featureFlags.hashCode, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_auto_step

theorem settingsCategory_equals_equiv (c : SettingsCategoryKind) (otherTag : Nat) :
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Algorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 (if c == .algorithm then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Algorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .null)] .null {} settingsCatInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Algorithm_equals_prog
      (Jvm.initJvmState [(0, .heapRef 1), (1, .ext (.otherObj otherTag))] .null {} settingsCatInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Visual_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 (if c == .visual then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Visual_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .null)] .null {} settingsCatInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_Visual_equals_prog
      (Jvm.initJvmState [(0, .heapRef 2), (1, .ext (.otherObj otherTag))] .null {} settingsCatInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_PatternCollections_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 (if c == .patternCollections then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_PatternCollections_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .null)] .null {} settingsCatInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_PatternCollections_equals_prog
      (Jvm.initJvmState [(0, .heapRef 3), (1, .ext (.otherObj otherTag))] .null {} settingsCatInitHeap) =
      some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_FeatureFlags_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 (if c == .featureFlags then 1 else 0), st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_FeatureFlags_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .null)] .null {} settingsCatInitHeap) = some (.i32 0, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_FeatureFlags_equals_prog
      (Jvm.initJvmState [(0, .heapRef 4), (1, .ext (.otherObj otherTag))] .null {} settingsCatInitHeap) =
      some (.i32 0, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases c <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases c <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases c <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step
  · cases c <;> jvm_auto_step
  · jvm_auto_step
  · jvm_auto_step

/-! ### 3. `SettingsCategorySealedEnum`, `SettingsCategory_SealedEnumKt`, `SettingsCategory_desktopKt` -/

theorem settingsCategory_sealedEnum_values_equiv :
    (∃ st,
      Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_values_delegate_lambda_0_prog
        (Jvm.initJvmState [] .null {} settingsCatInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st,
      Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 5)] .null {} settingsCatInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st,
      Jvm.runJvmRes settingsCatHooks 40 SettingsCategory_SealedEnumKt_getValues_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingsCatInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st,
      Jvm.runJvmRes settingsCatHooks 40 SettingsCategory_desktopKt_get_values_prog
        (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingsCatInitHeap) = some (.heapRef 7, st) ∧
      Jvm.extractListArray? st.jvmHeap 7 = some #[.heapRef 1, .heapRef 2, .heapRef 3, .heapRef 4]) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 20 SettingsCategory_SealedEnumKt_getSealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingsCatInitHeap) = some (.heapRef 5, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 25 SettingsCategory_desktopKt_get_sealedEnum_prog
      (Jvm.initJvmState [(0, .heapRef 0)] .null {} settingsCatInitHeap) = some (.heapRef 5, st)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step; rfl
  · jvm_auto_step
  · jvm_auto_step

theorem settingsCategory_sealedEnum_ordinal_name_equiv (c : SettingsCategoryKind) :
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_ordinalOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 c.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_ordinalOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 c.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategory_SealedEnumKt_getOrdinal_prog
      (Jvm.initJvmState [(0, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 c.ordinal, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_nameOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.str c.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_nameOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.str c.sealedName, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategory_SealedEnumKt_getName_prog
      (Jvm.initJvmState [(0, .heapRef c.heapAddr)] .null {} settingsCatInitHeap) =
      some (.str c.sealedName, st)) := by
  cases c <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals jvm_prove

theorem settingsCategory_sealedEnum_valueOf_equiv (c : SettingsCategoryKind) :
    (∃ st, Jvm.runJvmRes settingsCatHooks 50 SettingsCategorySealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .str c.sealedName)] .null {} settingsCatInitHeap) =
      some (.heapRef c.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 50 SettingsCategorySealedEnum_valueOf_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .str c.sealedName)] .null {} settingsCatInitHeap) =
      some (.heapRef c.heapAddr, st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 50 SettingsCategory_SealedEnumKt_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 0), (1, .str c.sealedName)] .null {} settingsCatInitHeap) =
      some (.heapRef c.heapAddr, st)) := by
  cases c <;> refine ⟨?_, ?_, ?_⟩ <;>
    jvm_prove

theorem settingsCategory_sealedEnum_compare_equiv (c1 c2 : SettingsCategoryKind) :
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_compare_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef c1.heapAddr), (2, .heapRef c2.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 (c1.ordinal - c2.ordinal), st)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 40 SettingsCategorySealedEnum_compare_1_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .heapRef c1.heapAddr), (2, .heapRef c2.heapAddr)] .null {} settingsCatInitHeap) =
      some (.i32 (c1.ordinal - c2.ordinal), st)) := by
  cases c1 <;> cases c2 <;> refine ⟨?_, ?_⟩
  all_goals jvm_prove

private def valueOfLocs (name : String) : Nat → SettingsCatVal :=
  Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 5)) 1 (.str name)) 2 (.str name)

private theorem lookupswitch_step_with_handlers {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap)
    (fuel : Nat) (prog rest : List Jvm.JvmInstr) (pc : Nat)
    (casesList : List (Int32 × Nat)) (dflt : Nat) (kv : UInt32)
    (s : List (Jvm.JvmVal Ext)) (locs : Nat → Jvm.JvmVal Ext)
    (jh : Jvm.JvmHeap Ext) (hp : Heap) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.lookupswitch casesList dflt :: rest)
      ⟨pc, .i32 kv :: s, locs, jh, hp⟩ =
    let tgt := Jvm.lookupswitchTarget kv casesList dflt
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog tgt
      (prog.drop tgt) ⟨tgt, s, locs, jh, hp⟩ := rfl

private theorem valueOf_step_0_to_7 (name : String) :
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 50
      SettingsCategorySealedEnum_valueOf_prog 0 SettingsCategorySealedEnum_valueOf_prog
      (Jvm.initJvmState [(0, .heapRef 5), (1, .str name)] .null {} settingsCatInitHeap) =
    let tgt := Jvm.lookupswitchTarget (javaStringHashCode name)
      [((-1452375441), 8), ((-1400547343), 13), ((-909548802), 18), ((-661965149), 23)] 40
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 42
      SettingsCategorySealedEnum_valueOf_prog tgt (SettingsCategorySealedEnum_valueOf_prog.drop tgt)
      ⟨tgt, [], valueOfLocs name, settingsCatInitHeap, {}⟩ := by
  jvm_step_n 7
  rw [lookupswitch_step_with_handlers]
  have hsh : Jvm.javaStringHashCode name = javaStringHashCode name := (javaStringHashCode_eq_raw name).symm
  dsimp only [Jvm.stepInvokeVirtualGeneric]
  rw [hsh]
  rfl

private theorem valueOf_arm_8_to_40 (name : String) (h : (name == "SettingsCategory_FeatureFlags") = false) :
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 42
      SettingsCategorySealedEnum_valueOf_prog 8 (SettingsCategorySealedEnum_valueOf_prog.drop 8)
      ⟨8, [], valueOfLocs name, settingsCatInitHeap, {}⟩ =
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 37
      SettingsCategorySealedEnum_valueOf_prog 40 (SettingsCategorySealedEnum_valueOf_prog.drop 40)
      ⟨40, [], valueOfLocs name, settingsCatInitHeap, {}⟩ := by
  jvm_step_n 3
  simp only [valueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem valueOf_arm_13_to_40 (name : String) (h : (name == "SettingsCategory_Algorithm") = false) :
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 42
      SettingsCategorySealedEnum_valueOf_prog 13 (SettingsCategorySealedEnum_valueOf_prog.drop 13)
      ⟨13, [], valueOfLocs name, settingsCatInitHeap, {}⟩ =
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 37
      SettingsCategorySealedEnum_valueOf_prog 40 (SettingsCategorySealedEnum_valueOf_prog.drop 40)
      ⟨40, [], valueOfLocs name, settingsCatInitHeap, {}⟩ := by
  jvm_step_n 3
  simp only [valueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem valueOf_arm_18_to_40 (name : String) (h : (name == "SettingsCategory_Visual") = false) :
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 42
      SettingsCategorySealedEnum_valueOf_prog 18 (SettingsCategorySealedEnum_valueOf_prog.drop 18)
      ⟨18, [], valueOfLocs name, settingsCatInitHeap, {}⟩ =
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 37
      SettingsCategorySealedEnum_valueOf_prog 40 (SettingsCategorySealedEnum_valueOf_prog.drop 40)
      ⟨40, [], valueOfLocs name, settingsCatInitHeap, {}⟩ := by
  jvm_step_n 3
  simp only [valueOfLocs, h]
  jvm_step_n 2
  rfl

private theorem valueOf_arm_23_to_40 (name : String) (h : (name == "SettingsCategory_PatternCollections") = false) :
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 42
      SettingsCategorySealedEnum_valueOf_prog 23 (SettingsCategorySealedEnum_valueOf_prog.drop 23)
      ⟨23, [], valueOfLocs name, settingsCatInitHeap, {}⟩ =
    Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 37
      SettingsCategorySealedEnum_valueOf_prog 40 (SettingsCategorySealedEnum_valueOf_prog.drop 40)
      ⟨40, [], valueOfLocs name, settingsCatInitHeap, {}⟩ := by
  jvm_step_n 3
  simp only [valueOfLocs, h]
  jvm_step_n 2
  rfl

/-- Shared suffix of `SettingsCategorySealedEnum.valueOf` starting at PC 40 (`new IllegalArgumentException`,
    `makeConcatWithConstants`, `<init>`, `athrow`). -/
private theorem valueOf_throw_suffix (name : String) (fuel : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) (fuel + 8)
        SettingsCategorySealedEnum_valueOf_prog 40
        (SettingsCategorySealedEnum_valueOf_prog.drop 40)
        ⟨40, [], valueOfLocs name, settingsCatInitHeap, {}⟩ =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  dsimp only [SettingsCategorySealedEnum_valueOf_prog, List.drop]
  jvm_to_fast
  · jvm_auto_step
  · dsimp only [Jvm.JvmHeap.get?, Jvm.JvmHeap.set, Jvm.JvmHeap.alloc, settingsCatInitHeap]
    simp only [Array.size_push, String.append_empty, ← String.append_assoc]
    rfl

/-- For any string `name` not matching one of the 4 `SettingsCategory` sealed-enum names (including
    hash collisions with any of the 4 `lookupswitch` keys), `SettingsCategorySealedEnum.valueOf`
    throws `IllegalArgumentException("No sealed enum constant " ++ name)`. -/
theorem settingsCategory_sealedEnum_valueOf_invalid_throws (name : String)
    (hAlg : name ≠ "SettingsCategory_Algorithm")
    (hVis : name ≠ "SettingsCategory_Visual")
    (hPat : name ≠ "SettingsCategory_PatternCollections")
    (hFlg : name ≠ "SettingsCategory_FeatureFlags") :
    ∃ endSt,
      Jvm.runJvmResWithHandlers settingsCatHooks [] (fun _ _ => none) 50
        SettingsCategorySealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 5), (1, .str name)] .null {} settingsCatInitHeap) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) := by
  have h1 : (name == "SettingsCategory_FeatureFlags") = false := by simp [hFlg]
  have h2 : (name == "SettingsCategory_Algorithm") = false := by simp [hAlg]
  have h3 : (name == "SettingsCategory_Visual") = false := by simp [hVis]
  have h4 : (name == "SettingsCategory_PatternCollections") = false := by simp [hPat]
  suffices hFast : ∃ endSt,
      Jvm.runJvmResWithHandlersFast settingsCatHooks [] (fun _ _ => none) 50
        SettingsCategorySealedEnum_valueOf_prog 0 SettingsCategorySealedEnum_valueOf_prog
        (Jvm.initJvmState [(0, .heapRef 5), (1, .str name)] .null {} settingsCatInitHeap) =
        some (.thrown (.heapRef 6), endSt) ∧
      endSt.jvmHeap.get? 6 =
        some (.instance "java/lang/IllegalArgumentException"
          [("message", .str ("No sealed enum constant " ++ name))]) by
    obtain ⟨endSt, hExec, hMsg⟩ := hFast
    exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExec, hMsg⟩
  obtain ⟨stA, hRunA, hMsgA⟩ := valueOf_throw_suffix name 29
  obtain ⟨stB, hRunB, hMsgB⟩ := valueOf_throw_suffix name 34
  rw [valueOf_step_0_to_7]
  dsimp only [Jvm.lookupswitchTarget, List.find?]
  by_cases hc1 : ((-1452375441 : Int32).toUInt32 == javaStringHashCode name) = true
  · simp only [hc1]
    exact ⟨stA, (valueOf_arm_8_to_40 name h1).trans hRunA, hMsgA⟩
  · simp only [Bool.not_eq_true] at hc1
    by_cases hc2 : ((-1400547343 : Int32).toUInt32 == javaStringHashCode name) = true
    · simp only [hc1, hc2]
      exact ⟨stA, (valueOf_arm_13_to_40 name h2).trans hRunA, hMsgA⟩
    · simp only [Bool.not_eq_true] at hc2
      by_cases hc3 : ((-909548802 : Int32).toUInt32 == javaStringHashCode name) = true
      · simp only [hc1, hc2, hc3]
        exact ⟨stA, (valueOf_arm_18_to_40 name h3).trans hRunA, hMsgA⟩
      · simp only [Bool.not_eq_true] at hc3
        by_cases hc4 : ((-661965149 : Int32).toUInt32 == javaStringHashCode name) = true
        · simp only [hc1, hc2, hc3, hc4]
          exact ⟨stA, (valueOf_arm_23_to_40 name h4).trans hRunA, hMsgA⟩
        · simp only [Bool.not_eq_true] at hc4
          simp only [hc1, hc2, hc3, hc4]
          exact ⟨stB, hRunB, hMsgB⟩

/-! ### 4. `SettingsCategory_jbKt`: `getTitle`, `getFilledIcon`, `getOutlinedIcon` -/

theorem settingsCategory_jbKt_equiv (c : SettingsCategoryKind) (tracing : Bool) (changed : UInt32) :
    let hp0 : SettingsCatHeap := { traceInProgress := tracing }
    (∃ st,
      Jvm.runJvmRes settingsCatHooks 80 SettingsCategory_jbKt_getTitle_prog
        (Jvm.initJvmState [(0, .heapRef c.heapAddr), (1, .ext .composer), (2, .i32 changed)] .null hp0 settingsCatInitHeap) =
        some (.str c.title, st) ∧
      st.heap.groupStack = [] ∧ st.heap.markerDepth = 0 ∧ st.heap.traceDepth = 0) ∧
    (∃ st,
      Jvm.runJvmRes settingsCatHooks 80 SettingsCategory_jbKt_getFilledIcon_prog
        (Jvm.initJvmState [(0, .heapRef c.heapAddr), (1, .ext .composer), (2, .i32 changed)] .null hp0 settingsCatInitHeap) =
        some (.ext (.imageVector c.filledIcon), st) ∧
      st.heap.markerDepth = 0 ∧ st.heap.traceDepth = 0) ∧
    (∃ st,
      Jvm.runJvmRes settingsCatHooks 80 SettingsCategory_jbKt_getOutlinedIcon_prog
        (Jvm.initJvmState [(0, .heapRef c.heapAddr), (1, .ext .composer), (2, .i32 changed)] .null hp0 settingsCatInitHeap) =
        some (.ext (.imageVector c.outlinedIcon), st) ∧
      st.heap.markerDepth = 0 ∧ st.heap.traceDepth = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · cases c <;> cases tracing <;> (jvm_auto_step; exact ⟨rfl, rfl, rfl⟩)
  · cases c <;> cases tracing <;> (jvm_auto_step; exact ⟨rfl, rfl⟩)
  · cases c <;> cases tracing <;> (jvm_auto_step; exact ⟨rfl, rfl⟩)

/-! ### 5. `SettingsCategoryKt`: `settingsByCategory_delegate$lambda$0`, `getSettingsByCategory`, `getSettings` -/

/-- The 14 concrete `Setting` values in declaration order from `Setting.kt`, tagged with their category. -/
def concreteSettingsValues : List (Nat × SettingsCategoryKind) :=
  [ (0, .algorithm),
    (1, .visual), (2, .visual), (3, .visual),
    (4, .patternCollections), (5, .patternCollections), (6, .patternCollections),
    (7, .featureFlags), (8, .featureFlags), (9, .featureFlags), (10, .featureFlags),
    (11, .featureFlags), (12, .featureFlags), (13, .featureFlags) ]

/-- Helper converting a concrete `runJvmResFast` evaluation of a `SettingsCategoryKt` program to `runJvmRes`. -/
private theorem runCatRes_of_fast_eval {fuel : Nat} {prog : List Jvm.JvmInstr}
    {st0 : Jvm.JvmState SettingsCatExt SettingsCatHeap} {v : SettingsCatVal}
    {hp' : SettingsCatHeap}
    (hpc : st0.pc = 0)
    (h : (match Jvm.runJvmResFast settingsCatHooks fuel prog 0 prog st0 with
      | some (r, endSt) => some (r, endSt.heap)
      | none => none) = some (v, hp')) :
    ∃ endSt, Jvm.runJvmRes settingsCatHooks fuel prog st0 = some (v, endSt) ∧ endSt.heap = hp' := by
  cases hRun : Jvm.runJvmResFast settingsCatHooks fuel prog 0 prog st0 with
  | none => simp [hRun] at h
  | some p =>
    cases p with
    | mk r endSt =>
      simp only [hRun, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc hRun, rfl⟩

private def concreteGroupedHeap : SettingsCatHeap :=
  { allSettings := concreteSettingsValues,
    iters := [(1, [])],
    maps := [(0, [(.algorithm, 2), (.visual, 3), (.patternCollections, 4), (.featureFlags, 5)])],
    mutLists := [(5, [7, 8, 9, 10, 11, 12, 13]), (4, [4, 5, 6]), (3, [1, 2, 3]), (2, [0])],
    nextId := 6 }

/-- `SettingsCategoryKt.settingsByCategory_delegate$lambda$0` groups the real 14 `Setting._values`
    by `Setting::category` in declaration order, exercising both new-bucket creation (`ArrayList.<init>`)
    and existing-bucket appending (`List.add`). -/
theorem settingsCategoryKt_groupBy_concrete_equiv :
    ∃ endSt,
      Jvm.runJvmRes settingsCatHooks 900 SettingsCategoryKt_settingsByCategory_delegate_lambda_0_prog
        (Jvm.initJvmState [] .null { allSettings := concreteSettingsValues } settingsCatInitHeap) =
        some (.ext (.linkedHashMap 0), endSt) ∧
      (∀ c : SettingsCategoryKind,
        endSt.heap.lookupGrouped 0 c = lookupGroupedSettings (groupSettingsByCategory concreteSettingsValues) c) := by
  obtain ⟨endSt, hRun, hHp⟩ :=
    runCatRes_of_fast_eval
      (fuel := 900) (prog := SettingsCategoryKt_settingsByCategory_delegate_lambda_0_prog)
      (st0 := Jvm.initJvmState [] .null { allSettings := concreteSettingsValues } settingsCatInitHeap)
      (v := .ext (.linkedHashMap 0)) (hp' := concreteGroupedHeap) rfl rfl
  refine ⟨endSt, hRun, fun c => by rw [hHp]; cases c <;> rfl⟩

/-- `SettingsCategoryKt.getSettingsByCategory` evaluates the lazy `settingsByCategory$delegate` and
    returns the grouped `Map<SettingsCategory, List<Setting>>`. -/
theorem settingsCategoryKt_getSettingsByCategory_equiv :
    ∃ endSt,
      Jvm.runJvmRes settingsCatHooks 30 SettingsCategoryKt_getSettingsByCategory_prog
        (Jvm.initJvmState [] .null { allSettings := concreteSettingsValues } settingsCatInitHeap) =
        some (.ext (.linkedHashMap 0), endSt) ∧
      (∀ c : SettingsCategoryKind,
        endSt.heap.lookupGrouped 0 c = lookupGroupedSettings (groupSettingsByCategory concreteSettingsValues) c) := by
  obtain ⟨endSt, hRun, hHp⟩ :=
    runCatRes_of_fast_eval
      (fuel := 30) (prog := SettingsCategoryKt_getSettingsByCategory_prog)
      (st0 := Jvm.initJvmState [] .null { allSettings := concreteSettingsValues } settingsCatInitHeap)
      (v := .ext (.linkedHashMap 0)) (hp' := concreteGroupedHeap) rfl rfl
  refine ⟨endSt, hRun, fun c => by rw [hHp]; cases c <;> rfl⟩

/-- `SettingsCategoryKt.getSettings` returns the grouped `List<Setting>` for every category present
    in `settingsByCategory`, and returns `CollectionsKt.emptyList()` when a category has no settings. -/
theorem settingsCategoryKt_getSettings_equiv (c : SettingsCategoryKind) :
    (∃ listId endSt,
      Jvm.runJvmRes settingsCatHooks 40 SettingsCategoryKt_getSettings_prog
        (Jvm.initJvmState [(0, .heapRef c.heapAddr)] .null { allSettings := concreteSettingsValues } settingsCatInitHeap) =
        some (.ext (.mutList listId), endSt) ∧
      endSt.heap.lookupList? listId =
        some (lookupGroupedSettings (groupSettingsByCategory concreteSettingsValues) c)) ∧
    (∃ endSt,
      Jvm.runJvmRes settingsCatHooks 40 SettingsCategoryKt_getSettings_prog
        (Jvm.initJvmState [(0, .heapRef c.heapAddr)] .null { allSettings := [] } settingsCatInitHeap) =
        some (.ext .emptyList, endSt)) := by
  constructor
  · cases c
    · obtain ⟨endSt, hRun, hHp⟩ :=
        runCatRes_of_fast_eval (fuel := 40) (prog := SettingsCategoryKt_getSettings_prog)
          (st0 := Jvm.initJvmState [(0, .heapRef 1)] .null { allSettings := concreteSettingsValues } settingsCatInitHeap)
          (v := .ext (.mutList 2)) (hp' := concreteGroupedHeap) rfl rfl
      exact ⟨2, endSt, hRun, by rw [hHp]; rfl⟩
    · obtain ⟨endSt, hRun, hHp⟩ :=
        runCatRes_of_fast_eval (fuel := 40) (prog := SettingsCategoryKt_getSettings_prog)
          (st0 := Jvm.initJvmState [(0, .heapRef 2)] .null { allSettings := concreteSettingsValues } settingsCatInitHeap)
          (v := .ext (.mutList 3)) (hp' := concreteGroupedHeap) rfl rfl
      exact ⟨3, endSt, hRun, by rw [hHp]; rfl⟩
    · obtain ⟨endSt, hRun, hHp⟩ :=
        runCatRes_of_fast_eval (fuel := 40) (prog := SettingsCategoryKt_getSettings_prog)
          (st0 := Jvm.initJvmState [(0, .heapRef 3)] .null { allSettings := concreteSettingsValues } settingsCatInitHeap)
          (v := .ext (.mutList 4)) (hp' := concreteGroupedHeap) rfl rfl
      exact ⟨4, endSt, hRun, by rw [hHp]; rfl⟩
    · obtain ⟨endSt, hRun, hHp⟩ :=
        runCatRes_of_fast_eval (fuel := 40) (prog := SettingsCategoryKt_getSettings_prog)
          (st0 := Jvm.initJvmState [(0, .heapRef 4)] .null { allSettings := concreteSettingsValues } settingsCatInitHeap)
          (v := .ext (.mutList 5)) (hp' := concreteGroupedHeap) rfl rfl
      exact ⟨5, endSt, hRun, by rw [hHp]; rfl⟩
  · cases c <;> jvm_auto_step

/-! ### `@Serializable` `ObjectSerializer` (`_init_$_anonymous_`, `get$cachedSerializer`, `serializer`) -/

private def expectedCatObjSerializer (c : SettingsCategoryKind) : Jvm.HeapObj SettingsCatExt :=
  .instance "kotlinx/serialization/internal/ObjectSerializer"
    [("serialName", .str c.serialName),
     ("objectInstance", .heapRef c.heapAddr),
     ("annotationCount", .i32 0)]

/-- Verifies all 3 generated `kotlinx.serialization` methods (`_init_$_anonymous_`,
    `get$cachedSerializer`, and `serializer`) for every `SettingsCategory` data object,
    confirming the full `serializer -> get$cachedSerializer -> Lazy.getValue -> ObjectSerializer` chain
    produces an `ObjectSerializer` with the exact serial name, singleton `INSTANCE`, and empty annotations. -/
theorem settingsCategory_serializers_equiv :
    (∃ st, Jvm.runJvmRes settingsCatHooks 15 SettingsCategory_Algorithm__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .algorithm)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Algorithm_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .algorithm)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Algorithm_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 1)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .algorithm)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 15 SettingsCategory_Visual__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .visual)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Visual_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .visual)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_Visual_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 2)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .visual)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 15 SettingsCategory_PatternCollections__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .patternCollections)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_PatternCollections_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .patternCollections)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_PatternCollections_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 3)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .patternCollections)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 15 SettingsCategory_FeatureFlags__init___anonymous__prog
      (Jvm.initJvmState [] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .featureFlags)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_FeatureFlags_get_cachedSerializer_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .featureFlags)) ∧
    (∃ st, Jvm.runJvmRes settingsCatHooks 10 SettingsCategory_FeatureFlags_serializer_prog
      (Jvm.initJvmState [(0, .heapRef 4)] .null {} settingsCatInitHeap) = some (.heapRef 6, st) ∧
      st.jvmHeap.get? 6 = some (expectedCatObjSerializer .featureFlags)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (jvm_auto_step; rfl)

end UiSettings.KotlinJvmVerification
