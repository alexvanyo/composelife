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
import ComposeLife.UiSettings.Model

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Domain extension & heap for `ComposeLifeNavigation*` and `ComposeLifeNavigationSurrogate` -/

/-- Lambda / lazy delegate identities captured via `LambdaMetafactory`. -/
inductive NavLam where
  | cellUnivSer
  | deserChild0
  | detailChild0
  | detailChild1
  | listChild0
  | transientDetailId
  | transientDetail
  | other (target : String)
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension modeling external types flowing through `ComposeLifeNavigation` and its
    kotlinx.serialization surrogates (`DeserializationResult`, `SettingsCategory`, `Setting`,
    `Uuid`, `BackstackEntry`, `Lazy`, `KSerializer`, Compose `MutableState`/`State`, and
    kotlinx.serialization `Encoder`/`Decoder` handles). -/
inductive NavExt where
  | deserResult (id : Nat) (label : String) (hash : UInt32)
  | settingsCategory (id : Nat) (label : String) (hash : UInt32)
  | settingVal (id : Nat) (label : String) (hash : UInt32)
  | uuidVal (id : Nat)
  | backstackEntry (id : Nat)
  | otherObj (tag : Nat)
  | deserResultCompanion
  | settingsCategoryCompanion
  | settingCompanion
  | uuidCompanion
  | navSurrogateCompanion
  | lazyMode (mode : String)
  | fn0 (lam : NavLam) (capturedAddr : Option Nat)
  | lazyBox (mode : String) (lam : NavLam)
  | kSerializer (serName : String)
  | mutStateCell (cellId : Nat)
  | derivedStateCell (lam : NavLam) (recvAddr : Nat)
  | encoderHandle
  | compositeEncoderHandle
  | decoderHandle
  | compositeDecoderHandle
  deriving DecidableEq, Repr, Inhabited

abbrev NavVal := Jvm.JvmVal NavExt

/-- Encoded serialization element recorded by `CompositeEncoder`. -/
structure NavEncodedElem where
  elemIndex : UInt32
  isNullable : Bool
  strategyName : String
  elemVal : NavVal
  deriving Inhabited

/-- Domain heap tracking Compose `MutableState` cells, `Uuid.random()` counters,
    `PluginGeneratedSerialDescriptor` / `ObjectSerializer` initialization logs, and
    kotlinx.serialization encoder/decoder state. -/
structure NavHeap where
  mutStates : List (Nat × NavVal) := []
  nextCellId : Nat := 0
  nextUuidId : Nat := 0
  descInits : List (Nat × String × UInt32) := []
  descElems : List (Nat × String × Bool) := []
  objSerInits : List (Nat × String) := []
  encBegan : Bool := false
  encEnded : Bool := false
  encElems : List NavEncodedElem := []
  decBegan : Bool := false
  decEnded : Bool := false
  decSequential : Bool := false
  decIndices : List UInt32 := []
  decFields : List (UInt32 × NavVal) := []
  deriving Inhabited

abbrev NavState := Jvm.JvmState NavExt NavHeap

/-! ### Internal JVM class names & lambda targets -/

private def navCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
private def navSurrIface : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate"

private def cellUnivCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse"
private def cellUnivSurrCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse$Surrogate"

private def deserInfoCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo"
private def deserInfoSurrCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate"
private def deserInfoSerCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$$serializer"
private def deserInfoCompCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$Companion"

private def detailCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail"
private def detailSurrCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate"
private def detailSerCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$$serializer"
private def detailCompCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$Companion"

private def listCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
private def listSurrCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate"
private def listSerCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$$serializer"
private def listCompCls : String := "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$Companion"

private def kSerIface : String := "kotlinx/serialization/KSerializer"
private def pluginDescCls : String := "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor"
private def objSerCls : String := "kotlinx/serialization/internal/ObjectSerializer"

private def navLazyValueOfLam : NavLam → NavExt
  | .cellUnivSer =>
    .kSerializer "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.CellUniverse.Surrogate"
  | .deserChild0 => .kSerializer "DeserializationResult"
  | .detailChild0 => .kSerializer "SettingsCategory"
  | .detailChild1 => .kSerializer "Setting"
  | .listChild0 => .kSerializer "SettingsCategory"
  | .transientDetailId => .kSerializer "transientDetailId"
  | .transientDetail => .kSerializer "transientDetail"
  | .other target => .kSerializer target

private def navLookupCell? (hp : NavHeap) (cid : Nat) : Option NavVal :=
  (hp.mutStates.find? (fun (id, _) => id == cid)).map Prod.snd

private def navAllocCell (hp : NavHeap) (initVal : NavVal) : Nat × NavHeap :=
  let cid := hp.nextCellId
  (cid, { hp with mutStates := (cid, initVal) :: hp.mutStates, nextCellId := cid + 1 })

private def navUpdateCell (hp : NavHeap) (cid : Nat) (v : NavVal) : NavHeap :=
  { hp with mutStates := (cid, v) :: hp.mutStates.filter (fun (id, _) => id != cid) }

private def navLookupDecField? (hp : NavHeap) (idx : UInt32) : Option NavVal :=
  (hp.decFields.find? (fun (i, _) => i == idx)).map Prod.snd

private def navGetField? (jh : Jvm.JvmHeap NavExt) (addr : Nat) (field : String) : Option NavVal :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun (f, _) => f == field)).map Prod.snd
  | _ => none

private def navSetFields (jh : Jvm.JvmHeap NavExt) (addr : Nat) (cls : String)
    (fields : List (String × NavVal)) : Jvm.JvmHeap NavExt :=
  jh.set addr (.instance cls fields)

private def navExtInstanceOf (cls : String) (e : NavExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .deserResult _ _ _ => cls == "com/alexvanyo/composelife/model/DeserializationResult"
  | .settingsCategory _ _ _ => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | .settingVal _ _ _ => cls == "com/alexvanyo/composelife/ui/settings/Setting"
  | .uuidVal _ => cls == "kotlin/uuid/Uuid"
  | .backstackEntry _ => cls == "com/alexvanyo/composelife/navigation/BackstackEntry"
  | .lazyBox _ _ => cls == "kotlin/Lazy"
  | .kSerializer _ =>
      cls == "kotlinx/serialization/DeserializationStrategy" ||
      cls == "kotlinx/serialization/SerializationStrategy" ||
      cls == "kotlinx/serialization/KSerializer"
  | .mutStateCell _ =>
      cls == "androidx/compose/runtime/MutableState" ||
      cls == "androidx/compose/runtime/State"
  | .derivedStateCell _ _ => cls == "androidx/compose/runtime/State"
  | .encoderHandle => cls == "kotlinx/serialization/encoding/Encoder"
  | .compositeEncoderHandle => cls == "kotlinx/serialization/encoding/CompositeEncoder"
  | .decoderHandle => cls == "kotlinx/serialization/encoding/Decoder"
  | .compositeDecoderHandle => cls == "kotlinx/serialization/encoding/CompositeDecoder"
  | _ => false

private def navExtCheckCast (cls : String) (e : NavExt) : Option NavVal :=
  if navExtInstanceOf cls e then some (.ext e) else none

private def navFormatConcatArg (_jh : Jvm.JvmHeap NavExt) (_hp : NavHeap) : NavVal → Option String
  | .ext (.deserResult _ label _) => some label
  | .ext (.settingsCategory _ label _) => some label
  | .ext (.settingVal _ label _) => some label
  | _ => none

private def navResolveStatic (_st : NavState) (cls field _desc : String) : Option NavVal :=
  match cls, field with
  | "kotlin/LazyThreadSafetyMode", "PUBLICATION" => some (.ext (.lazyMode "PUBLICATION"))
  | "kotlin/uuid/Uuid", "Companion" => some (.ext .uuidCompanion)
  | "com/alexvanyo/composelife/model/DeserializationResult", "Companion" => some (.ext .deserResultCompanion)
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory", "Companion" => some (.ext .settingsCategoryCompanion)
  | "com/alexvanyo/composelife/ui/settings/Setting", "Companion" => some (.ext .settingCompanion)
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate$Companion", "$$INSTANCE" =>
    some (.ext .navSurrogateCompanion)
  | _, _ => none

private def navStepNewClass : NavState → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls =>
    let (addr, jh') := jh.alloc (.instance cls [])
    .inl (some ⟨pc + 1, .heapRef addr :: stack, locals, jh', hp⟩)

private def navStepSerInterface : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "kotlin/Lazy" =>
      match method, stack with
      | "getValue", .ext (.lazyBox _ lam) :: rest =>
        .inl (some ⟨pc + 1, .ext (navLazyValueOfLam lam) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeDecoder" =>
      match method, stack with
      | "decodeSerializableElement",
          _prev :: .ext (.kSerializer _strat) :: idxVal :: _desc :: .ext .compositeDecoderHandle :: rest =>
        match idxVal.asI32? >>= navLookupDecField? hp with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "decodeNullableSerializableElement",
          _prev :: .ext (.kSerializer _strat) :: idxVal :: _desc :: .ext .compositeDecoderHandle :: rest =>
        match idxVal.asI32? >>= navLookupDecField? hp with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "decodeElementIndex", _desc :: .ext .compositeDecoderHandle :: rest =>
        match hp.decIndices with
        | idx :: tail =>
          .inl (some ⟨pc + 1, .i32 idx :: rest, locals, jh, { hp with decIndices := tail }⟩)
        | [] =>
          .inl (some ⟨pc + 1, .i32 (-1 : Int32).toUInt32 :: rest, locals, jh, hp⟩)
      | "decodeSequentially", .ext .compositeDecoderHandle :: rest =>
        .inl (some ⟨pc + 1, .i32 (if hp.decSequential then 1 else 0) :: rest, locals, jh, hp⟩)
      | "endStructure", _desc :: .ext .compositeDecoderHandle :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, { hp with decEnded := true }⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/CompositeEncoder" =>
      match method, stack with
      | "encodeSerializableElement",
          val :: .ext (.kSerializer strat) :: idxVal :: _desc :: .ext .compositeEncoderHandle :: rest =>
        match idxVal.asI32? with
        | some idx =>
          let elem : NavEncodedElem := { elemIndex := idx, isNullable := false, strategyName := strat, elemVal := val }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encElems := hp.encElems ++ [elem] }⟩)
        | none => .inr none
      | "encodeNullableSerializableElement",
          val :: .ext (.kSerializer strat) :: idxVal :: _desc :: .ext .compositeEncoderHandle :: rest =>
        match idxVal.asI32? with
        | some idx =>
          let elem : NavEncodedElem := { elemIndex := idx, isNullable := true, strategyName := strat, elemVal := val }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encElems := hp.encElems ++ [elem] }⟩)
        | none => .inr none
      | "endStructure", _desc :: .ext .compositeEncoderHandle :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, { hp with encEnded := true }⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/Decoder" =>
      match method, stack with
      | "beginStructure", _desc :: .ext .decoderHandle :: rest =>
        .inl (some ⟨pc + 1, .ext .compositeDecoderHandle :: rest, locals, jh, { hp with decBegan := true }⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/encoding/Encoder" =>
      match method, stack with
      | "beginStructure", _desc :: .ext .encoderHandle :: rest =>
        .inl (some ⟨pc + 1, .ext .compositeEncoderHandle :: rest, locals, jh, { hp with encBegan := true }⟩)
      | _, _ => .inr none
    | _ => .inr none

private def initNavSt (slots : List (Nat × NavVal)) (jh : Jvm.JvmHeap NavExt := {})
    (hp : NavHeap := {}) : NavState :=
  Jvm.initJvmState slots .null hp jh

private def navValOfOptSetting : Option (Nat × String × UInt32) → NavVal
  | none => .null
  | some (id, label, h) => .ext (.settingVal id label h)

private theorem navExt_equalsModeled {hooks : Jvm.JvmHooks NavExt NavHeap}
    (hbeq : hooks.beqExt = fun a b => decide (a = b))
    (jh : Jvm.JvmHeap NavExt) (e : NavExt) :
    (Jvm.JvmVal.ext e).equalsModeled jh (fun x => hooks.beqExt x x) = true := by
  rw [Jvm.JvmVal.equalsModeled, hbeq]
  exact decide_eq_true rfl

private theorem navExt_beqVal_eq {hooks : Jvm.JvmHooks NavExt NavHeap}
    (hbeq : hooks.beqExt = fun a b => decide (a = b)) (e1 e2 : NavExt) :
    Jvm.JvmVal.beqVal hooks.beqExt (.ext e1) (.ext e2) = decide (e1 = e2) := by
  rw [hbeq]
  rfl

/-! ### Part 1 & 2: `ComposeLifeNavigationSurrogate`, `CellUniverse`, & `CellUniverse$Surrogate` -/

private def cellUnivIsSubtypeOf (sub sup : String) : Bool :=
  sup == "java/lang/Object" || sub == sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse$Surrogate",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate" => true
  | "kotlinx/serialization/internal/ObjectSerializer",
      "kotlinx/serialization/KSerializer" => true
  | _, _ => false

private def cellUnivStepInvokeDynamic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, "LambdaMetafactory", _bsmArg, _desc =>
    .inl (some ⟨pc + 1, .ext (.fn0 .cellUnivSer none) :: stack, locals, jh, hp⟩)
  | _, _, _, _ => .inr none

private def cellUnivStepInvokeStatic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "kotlin/LazyKt" =>
      match method, stack with
      | "lazy", .ext (.fn0 lam none) :: .ext (.lazyMode mode) :: rest =>
        .inl (some ⟨pc + 1, .ext (.lazyBox mode lam) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | _ => .inr none

private def cellUnivStepInvokeSpecial : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "java/lang/Object" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/ObjectSerializer" =>
      match method, stack with
      | "<init>", .heapRef _annArr :: _objInst :: .str serialName :: .heapRef addr :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, { hp with objSerInits := hp.objSerInits ++ [(addr, serialName)] }⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse$Surrogate" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | "get$cachedSerializer", .heapRef _ :: rest =>
        match jh.getStatic? cellUnivSurrCls "$cachedSerializer$delegate" with
        | some (.ext (.lazyBox _ lam)) =>
          .inl (some ⟨pc + 1, .ext (navLazyValueOfLam lam) :: rest, locals, jh, hp⟩)
        | _ => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def cellUnivStepInvokeVirtual : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse" =>
      match method, stack with
      | "getSurrogate", .heapRef _ :: rest =>
        match jh.getStatic? cellUnivCls "surrogate" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse$Surrogate" =>
      match method, stack with
      | "createFromSurrogate", _prev :: .heapRef _ :: rest =>
        match jh.getStatic? cellUnivCls "INSTANCE" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def cellUnivStepInvokeInterface : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "kotlin/Lazy" =>
      match method, stack with
      | "getValue", .ext (.lazyBox _ lam) :: rest =>
        .inl (some ⟨pc + 1, .ext (navLazyValueOfLam lam) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | _ => .inr none

/-- Hooks for `ComposeLifeNavigationSurrogate`, `CellUniverse`, and `CellUniverse$Surrogate`. -/
def cellUnivHooks : Jvm.JvmHooks NavExt NavHeap where
  isSubtypeOf := cellUnivIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf navExtInstanceOf
  checkCast := Jvm.defaultCheckCast navExtCheckCast
  resolveStatic := navResolveStatic
  stepNewClass := navStepNewClass
  stepInvokeDynamic := cellUnivStepInvokeDynamic
  stepInvokeStatic := cellUnivStepInvokeStatic
  stepInvokeSpecial := cellUnivStepInvokeSpecial
  stepInvokeVirtual := cellUnivStepInvokeVirtual
  stepInvokeInterface := cellUnivStepInvokeInterface

local instance : Jvm.HasDefaultIsZero cellUnivHooks := ⟨rfl⟩

theorem composeLifeNavigationSurrogate_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigationSurrogate_clinit_prog (initNavSt []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? navSurrIface "Companion" = some (.ext .navSurrogateCompanion) := by
  jvm_prove

theorem cellUniverse_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigation_CellUniverse_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance cellUnivCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem cellUniverse_surrogate_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigation_CellUniverse_Surrogate_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance cellUnivSurrCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem cellUniverse_surrogate_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 25 ComposeLifeNavigation_CellUniverse_Surrogate_clinit_prog (initNavSt []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cellUnivSurrCls "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? cellUnivSurrCls "$cachedSerializer$delegate" =
        some (.ext (.lazyBox "PUBLICATION" .cellUnivSer)) := by
  jvm_prove

theorem cellUniverse_clinit_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls []],
        statics := [(cellUnivSurrCls, "INSTANCE", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 25 ComposeLifeNavigation_CellUniverse_clinit_prog (initNavSt [] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? cellUnivCls "INSTANCE" = some (.heapRef 1) ∧
      endSt.jvmHeap.getStatic? cellUnivCls "surrogate" = some (.heapRef 0) := by
  dsimp only
  jvm_prove

theorem cellUniverse_getSurrogate_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls [], .instance cellUnivCls []],
        statics := [(cellUnivCls, "surrogate", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigation_CellUniverse_getSurrogate_prog
        (initNavSt [(0, .heapRef 1)] jh0) = some (.heapRef 0, endSt) := by
  dsimp only
  jvm_prove

theorem cellUniverse_getSurrogate_bridge_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls [], .instance cellUnivCls []],
        statics := [(cellUnivCls, "surrogate", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 15 ComposeLifeNavigation_CellUniverse_getSurrogate_1_prog
        (initNavSt [(0, .heapRef 1)] jh0) = some (.heapRef 0, endSt) := by
  dsimp only
  jvm_prove

theorem cellUniverse_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigation_CellUniverse_toString_prog
        (initNavSt [(0, .heapRef 0)]) = some (.str "CellUniverse", endSt) := by
  jvm_prove

theorem cellUniverse_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigation_CellUniverse_hashCode_prog
        (initNavSt [(0, .heapRef 0)]) = some (.i32 3894955322, endSt) := by
  jvm_prove

theorem cellUniverse_equals_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivCls [], .instance cellUnivCls [], .instance cellUnivSurrCls []] }
    (∃ endSt, Jvm.runJvmRes cellUnivHooks 20 ComposeLifeNavigation_CellUniverse_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes cellUnivHooks 20 ComposeLifeNavigation_CellUniverse_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) := by
  refine ⟨?_, ?_⟩ <;> jvm_prove

theorem cellUniverse_surrogate_createFromSurrogate_equiv (entryId : Nat) :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls [], .instance cellUnivCls []],
        statics := [(cellUnivCls, "INSTANCE", .heapRef 1)] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 15 ComposeLifeNavigation_CellUniverse_Surrogate_createFromSurrogate_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))] jh0) =
        some (.heapRef 1, endSt) := by
  dsimp only
  jvm_prove

theorem cellUniverse_surrogate_createFromSurrogate_bridge_equiv (entryId : Nat) :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls [], .instance cellUnivCls []],
        statics := [(cellUnivCls, "INSTANCE", .heapRef 1)] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 20 ComposeLifeNavigation_CellUniverse_Surrogate_createFromSurrogate_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))] jh0) =
        some (.heapRef 1, endSt) := by
  dsimp only
  jvm_prove

theorem cellUniverse_surrogate_get_cachedSerializer_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls []],
        statics := [(cellUnivSurrCls, "$cachedSerializer$delegate",
          .ext (.lazyBox "PUBLICATION" .cellUnivSer))] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 15 ComposeLifeNavigation_CellUniverse_Surrogate_get_cachedSerializer_prog
        (initNavSt [(0, .heapRef 0)] jh0) =
        some (.ext (.kSerializer "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.CellUniverse.Surrogate"),
          endSt) := by
  dsimp only
  jvm_prove

theorem cellUniverse_surrogate_serializer_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls []],
        statics := [(cellUnivSurrCls, "$cachedSerializer$delegate",
          .ext (.lazyBox "PUBLICATION" .cellUnivSer))] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 20 ComposeLifeNavigation_CellUniverse_Surrogate_serializer_prog
        (initNavSt [(0, .heapRef 0)] jh0) =
        some (.ext (.kSerializer "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.CellUniverse.Surrogate"),
          endSt) := by
  dsimp only
  jvm_prove

theorem cellUniverse_surrogate_init_anonymous_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls []],
        statics := [(cellUnivSurrCls, "INSTANCE", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 20 ComposeLifeNavigation_CellUniverse_Surrogate__init___anonymous__prog
        (initNavSt [] jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance objSerCls []) ∧
      endSt.heap.objSerInits =
        [(1, "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.CellUniverse.Surrogate")] := by
  dsimp only
  jvm_prove

theorem cellUniverse_surrogate_toString_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigation_CellUniverse_Surrogate_toString_prog
        (initNavSt [(0, .heapRef 0)]) = some (.str "Surrogate", endSt) := by
  jvm_prove

theorem cellUniverse_surrogate_hashCode_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellUnivHooks 10 ComposeLifeNavigation_CellUniverse_Surrogate_hashCode_prog
        (initNavSt [(0, .heapRef 0)]) = some (.i32 610514692, endSt) := by
  jvm_prove

theorem cellUniverse_surrogate_equals_equiv :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance cellUnivSurrCls [], .instance cellUnivSurrCls [], .instance cellUnivCls []] }
    (∃ endSt, Jvm.runJvmRes cellUnivHooks 20 ComposeLifeNavigation_CellUniverse_Surrogate_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .heapRef 1)] jh0) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes cellUnivHooks 20 ComposeLifeNavigation_CellUniverse_Surrogate_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .null)] jh0) = some (.i32 0, endSt)) := by
  refine ⟨?_, ?_⟩ <;> jvm_prove

/-! ### Part 3: `ComposeLifeNavigation$DeserializationInfo` + `$Surrogate` + `$$serializer` + `$Companion` -/

private def deserInfoIsSubtypeOf (sub sup : String) : Bool :=
  sup == "java/lang/Object" || sub == sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | _, _ => false

private def deserInfoStepInvokeDynamic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, "LambdaMetafactory", _bsmArg, _desc =>
    .inl (some ⟨pc + 1, .ext (.fn0 .deserChild0 none) :: stack, locals, jh, hp⟩)
  | _, _, _, _ => .inr none

private def deserInfoStepInvokeStatic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "kotlin/LazyKt" =>
      match method, stack with
      | "lazy", .ext (.fn0 lam none) :: .ext (.lazyMode mode) :: rest =>
        .inl (some ⟨pc + 1, .ext (.lazyBox mode lam) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginExceptionsKt" =>
      match method, stack with
      | "throwMissingFieldException", _desc :: _mask :: _seen :: _rest =>
        .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate" =>
      match method, stack with
      | "access$get$childSerializers$cp", rest =>
        match jh.getStatic? deserInfoSurrCls "$childSerializers" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "write$Self$ComposeLife_ui_app",
          _desc :: .ext .compositeEncoderHandle :: .heapRef addr :: rest =>
        match navGetField? jh addr "deserializationResult" with
        | some dr =>
          let elem : NavEncodedElem :=
            { elemIndex := 0, isNullable := false, strategyName := "DeserializationResult", elemVal := dr }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encElems := hp.encElems ++ [elem] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def deserInfoStepInvokeSpecial : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "java/lang/Object" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
      match method, stack with
      | "<init>", cntVal :: _genSer :: .str serialName :: .heapRef addr :: rest =>
        match cntVal.asI32? with
        | some cnt =>
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with descInits := hp.descInits ++ [(addr, serialName, cnt)] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "kotlinx/serialization/UnknownFieldException" =>
      match method, stack with
      | "<init>", idxVal :: .heapRef _addr :: rest =>
        if idxVal.asI32?.isSome then .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
        else .inr none
      | _, _ => .inr none
    | "kotlinx/serialization/internal/GeneratedSerializer" =>
      match method, stack with
      | "typeParametersSerializers", .heapRef _ :: rest =>
        let (arrAddr, jh') := jh.alloc (.objArray kSerIface #[])
        .inl (some ⟨pc + 1, .heapRef arrAddr :: rest, locals, jh', hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate" =>
      match method, stack with
      | "<init>", dr :: .heapRef addr :: rest =>
        if dr.isNull then .inr none
        else
          let jh' := navSetFields jh addr deserInfoSurrCls [("deserializationResult", dr)]
          .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
      | "<init>", _marker :: dr :: seenVal :: .heapRef addr :: rest =>
        match seenVal.asI32? with
        | some seen =>
          if (seen &&& 1) == 1 then
            let jh' := navSetFields jh addr deserInfoSurrCls [("deserializationResult", dr)]
            .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
          else .inr none
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo" =>
      match method, stack with
      | "<init>", dr :: .heapRef addr :: rest =>
        if dr.isNull then .inr none
        else
          let (surrAddr, jh1) := jh.alloc (.instance deserInfoSurrCls [("deserializationResult", dr)])
          let jh2 := navSetFields jh1 addr deserInfoCls
            [("surrogate", .heapRef surrAddr), ("deserializationResult", dr)]
          .inl (some ⟨pc + 1, rest, locals, jh2, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$$serializer" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$Companion" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | "<init>", _marker :: .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | _ => .inr none

private def deserInfoStepInvokeVirtual : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "java/lang/Object" =>
      match method, stack with
      | "hashCode", .ext (.deserResult _ _ h) :: rest =>
        .inl (some ⟨pc + 1, .i32 h :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
      match method, stack with
      | "addElement", optVal :: .str elemName :: .heapRef addr :: rest =>
        match optVal.asI32? with
        | some ov =>
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with descElems := hp.descElems ++ [(addr, elemName, ov != 0)] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/DeserializationResult$Companion" =>
      match method, stack with
      | "serializer", .ext .deserResultCompanion :: rest =>
        .inl (some ⟨pc + 1, .ext (.kSerializer "DeserializationResult") :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate$$serializer" =>
      match method, stack with
      | "getDescriptor", .heapRef _ :: rest =>
        match jh.getStatic? deserInfoSerCls "descriptor" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "serialize", .heapRef addr :: .ext .encoderHandle :: .heapRef _ :: rest =>
        match navGetField? jh addr "deserializationResult" with
        | some dr =>
          let elem : NavEncodedElem :=
            { elemIndex := 0, isNullable := false, strategyName := "DeserializationResult", elemVal := dr }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encBegan := true, encEnded := true, encElems := hp.encElems ++ [elem] }⟩)
        | none => .inr none
      | "deserialize", .ext .decoderHandle :: .heapRef _ :: rest =>
        match navLookupDecField? hp 0 with
        | some dr =>
          let (addr, jh') := jh.alloc (.instance deserInfoSurrCls [("deserializationResult", dr)])
          .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', { hp with decBegan := true, decEnded := true }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo$Surrogate" =>
      match method, stack with
      | "copy", dr :: .heapRef _ :: rest =>
        if dr.isNull then .inr none
        else
          let (addr, jh') := jh.alloc (.instance deserInfoSurrCls [("deserializationResult", dr)])
          .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', hp⟩)
      | "createFromSurrogate", _prev :: .heapRef addr :: rest =>
        match navGetField? jh addr "deserializationResult" with
        | some dr =>
          if dr.isNull then .inr none
          else
            let (infoAddr, jh1) := jh.alloc (.instance deserInfoCls [])
            let (surrAddr, jh2) := jh1.alloc (.instance deserInfoSurrCls [("deserializationResult", dr)])
            let jh3 := navSetFields jh2 infoAddr deserInfoCls
              [("surrogate", .heapRef surrAddr), ("deserializationResult", dr)]
            .inl (some ⟨pc + 1, .heapRef infoAddr :: rest, locals, jh3, hp⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo" =>
      match method, stack with
      | "getSurrogate", .heapRef addr :: rest =>
        match navGetField? jh addr "surrogate" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none

/-- Hooks for `DeserializationInfo`, `$Surrogate`, `$$serializer`, and `$Companion`. -/
def deserInfoHooks : Jvm.JvmHooks NavExt NavHeap where
  isSubtypeOf := deserInfoIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf navExtInstanceOf
  checkCast := Jvm.defaultCheckCast navExtCheckCast
  formatConcatArgExt := navFormatConcatArg
  resolveStatic := navResolveStatic
  stepNewClass := navStepNewClass
  stepInvokeDynamic := deserInfoStepInvokeDynamic
  stepInvokeStatic := deserInfoStepInvokeStatic
  stepInvokeSpecial := deserInfoStepInvokeSpecial
  stepInvokeVirtual := deserInfoStepInvokeVirtual
  stepInvokeInterface := navStepSerInterface

local instance : Jvm.HasDefaultIsZero deserInfoHooks := ⟨rfl⟩

theorem deserializationInfo_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_clinit_prog (initNavSt []) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationInfo_init_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 30 ComposeLifeNavigation_DeserializationInfo_init_prog
        (initNavSt [(0, .heapRef 0), (1, dr)] { objects := #[.instance deserInfoCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance deserInfoCls [("surrogate", .heapRef 1), ("deserializationResult", dr)]) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance deserInfoSurrCls [("deserializationResult", dr)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_getDeserializationResult_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_getDeserializationResult_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance deserInfoCls [("deserializationResult", dr)]] }) =
        some (dr, endSt) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_getSurrogate_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance deserInfoCls [("surrogate", .heapRef 1), ("deserializationResult", dr)],
                     .instance deserInfoSurrCls [("deserializationResult", dr)]] }
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_getSurrogate_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_getSurrogate_bridge_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance deserInfoCls [("surrogate", .heapRef 1), ("deserializationResult", dr)],
                     .instance deserInfoSurrCls [("deserializationResult", dr)]] }
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 15 ComposeLifeNavigation_DeserializationInfo_getSurrogate_1_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (.heapRef 1, endSt) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_init_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 15 ComposeLifeNavigation_DeserializationInfo_Surrogate_init_prog
        (initNavSt [(0, .heapRef 0), (1, dr)] { objects := #[.instance deserInfoSurrCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance deserInfoSurrCls [("deserializationResult", dr)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_getDeserializationResult_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate_getDeserializationResult_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr)]] }) =
        some (dr, endSt) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_component1_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate_component1_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr)]] }) =
        some (dr, endSt) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_createFromSurrogate_equiv
    (id entryId : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 20 ComposeLifeNavigation_DeserializationInfo_Surrogate_createFromSurrogate_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance deserInfoCls [("surrogate", .heapRef 2), ("deserializationResult", dr)]) ∧
      endSt.jvmHeap.get? 2 =
        some (.instance deserInfoSurrCls [("deserializationResult", dr)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_createFromSurrogate_bridge_equiv
    (id entryId : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 25 ComposeLifeNavigation_DeserializationInfo_Surrogate_createFromSurrogate_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance deserInfoCls [("surrogate", .heapRef 2), ("deserializationResult", dr)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_copy_equiv (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let dr1 : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id1 l1 h1)
    let dr2 : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id2 l2 h2)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 20 ComposeLifeNavigation_DeserializationInfo_Surrogate_copy_prog
        (initNavSt [(0, .heapRef 0), (1, dr2)]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance deserInfoSurrCls [("deserializationResult", dr2)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_copy_default_equiv
    (useDefault : Bool) (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let dr1 : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id1 l1 h1)
    let dr2 : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id2 l2 h2)
    let mask : UInt32 := if useDefault then 1 else 0
    let expected := if useDefault then dr1 else dr2
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 25 ComposeLifeNavigation_DeserializationInfo_Surrogate_copy_default_prog
        (initNavSt [(0, .heapRef 0), (1, dr2), (2, .i32 mask), (3, .null)]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance deserInfoSurrCls [("deserializationResult", expected)]) := by
  dsimp only
  cases useDefault <;> ((jvm_to_fast; · (dsimp only [initNavSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)); rfl)

theorem deserializationInfo_surrogate_toString_equiv (id : Nat) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id "dr" h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 15 ComposeLifeNavigation_DeserializationInfo_Surrogate_toString_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr)]] }) =
        some (.str "Surrogate(deserializationResult=dr)", endSt) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_hashCode_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 15 ComposeLifeNavigation_DeserializationInfo_Surrogate_hashCode_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", dr)]] }) =
        some (.i32 h, endSt) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_equals_instances
    (id1 id2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let e1 := NavExt.deserResult id1 l1 h1
    let e2 := NavExt.deserResult id2 l2 h2
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 30 ComposeLifeNavigation_DeserializationInfo_Surrogate_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[.instance deserInfoSurrCls [("deserializationResult", .ext e1)],
                         .instance deserInfoSurrCls [("deserializationResult", .ext e2)]] }) =
        some (.i32 (if e1 == e2 then 1 else 0), endSt) := by
  dsimp only
  have hm1 := navExt_equalsModeled (hooks := deserInfoHooks) rfl
    { objects := #[.instance deserInfoSurrCls [("deserializationResult", .ext (.deserResult id1 l1 h1))],
                   .instance deserInfoSurrCls [("deserializationResult", .ext (.deserResult id2 l2 h2))]] }
    (.deserResult id1 l1 h1)
  have hm2 := navExt_equalsModeled (hooks := deserInfoHooks) rfl
    { objects := #[.instance deserInfoSurrCls [("deserializationResult", .ext (.deserResult id1 l1 h1))],
                   .instance deserInfoSurrCls [("deserializationResult", .ext (.deserResult id2 l2 h2))]] }
    (.deserResult id2 l2 h2)
  have hbeqVal : Jvm.JvmVal.beqVal deserInfoHooks.beqExt
      (.ext (NavExt.deserResult id1 l1 h1)) (.ext (NavExt.deserResult id2 l2 h2)) =
      decide (NavExt.deserResult id1 l1 h1 = NavExt.deserResult id2 l2 h2) := rfl
  by_cases heq : NavExt.deserResult id1 l1 h1 = NavExt.deserResult id2 l2 h2
  · simp only [heq, beq_self_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initNavSt, Jvm.initJvmState, List.foldl]
    jvm_step_n 13
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr deserInfoHooks rfl (by simp)
      (Jvm.stepInstr_areEqual deserInfoHooks
        (navExt_equalsModeled (hooks := deserInfoHooks) rfl _ _)
        (navExt_equalsModeled (hooks := deserInfoHooks) rfl _ _)) rfl]
    rw [navExt_beqVal_eq (hooks := deserInfoHooks) rfl, decide_eq_true rfl]
    jvm_auto_step
  · have hbeq : (NavExt.deserResult id1 l1 h1 == NavExt.deserResult id2 l2 h2) = false :=
      beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initNavSt, Jvm.initJvmState, List.foldl]
    jvm_step_n 13
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr deserInfoHooks rfl (by simp)
      (Jvm.stepInstr_areEqual deserInfoHooks hm1 hm2) rfl]
    rw [hbeqVal, decide_eq_false heq]
    jvm_auto_step

private def deserSerInitHeap : Jvm.JvmHeap NavExt :=
  { objects := #[
      .instance deserInfoSerCls [],
      .instance pluginDescCls [],
      .objArray "kotlin/Lazy" #[.ext (.lazyBox "PUBLICATION" .deserChild0)]
    ],
    statics := [
      (deserInfoSerCls, "descriptor", .heapRef 1),
      (deserInfoSurrCls, "$childSerializers", .heapRef 2),
      (deserInfoSerCls, "INSTANCE", .heapRef 0)
    ] }

theorem deserializationInfo_surrogate_writeSelf_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance deserInfoSerCls [], .instance pluginDescCls [],
          .objArray "kotlin/Lazy" #[.ext (.lazyBox "PUBLICATION" .deserChild0)],
          .instance deserInfoSurrCls [("deserializationResult", dr)]],
        statics := [(deserInfoSurrCls, "$childSerializers", .heapRef 2)] }
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 25 ComposeLifeNavigation_DeserializationInfo_Surrogate_write_Self_ComposeLife_ui_app_prog
        (initNavSt [(0, .heapRef 3), (1, .ext .compositeEncoderHandle), (2, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encElems =
        [{ elemIndex := 0, isNullable := false, strategyName := "DeserializationResult", elemVal := dr }] := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_init_1_valid_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 25 ComposeLifeNavigation_DeserializationInfo_Surrogate_init_1_prog
        (initNavSt [(0, .heapRef 0), (1, .i32 1), (2, dr), (3, .null)]
          { objects := #[.instance deserInfoSurrCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance deserInfoSurrCls [("deserializationResult", dr)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_surrogate_childSerializers_anonymous_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate__childSerializers__anonymous__prog
        (initNavSt []) = some (.ext (.kSerializer "DeserializationResult"), endSt) := by
  jvm_prove

theorem deserializationInfo_surrogate_access_childSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate_access_get_childSerializers_cp_prog
        (initNavSt [] { deserSerInitHeap with statics := [(deserInfoSurrCls, "$childSerializers", .heapRef 2)] }) =
        some (.heapRef 2, endSt) := by
  jvm_prove

theorem deserializationInfo_surrogate_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 30 ComposeLifeNavigation_DeserializationInfo_Surrogate_clinit_prog (initNavSt []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.statics = [
        (deserInfoSurrCls, "$stable", .i32 8),
        (deserInfoSurrCls, "$childSerializers", .heapRef 1),
        (deserInfoSurrCls, "Companion", .heapRef 0)
      ] ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlin/Lazy" #[.ext (.lazyBox "PUBLICATION" .deserChild0)]) := by
  jvm_prove

theorem deserializationInfo_serializer_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance deserInfoSerCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationInfo_serializer_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 30 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_clinit_prog
        (initNavSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.statics = [
        (deserInfoSerCls, "descriptor", .heapRef 1),
        (deserInfoSerCls, "INSTANCE", .heapRef 0)
      ] ∧
      endSt.heap.descInits =
        [(1, "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.DeserializationInfo.Surrogate", 1)] ∧
      endSt.heap.descElems = [(1, "deserializationResult", false)] := by
  jvm_prove

theorem deserializationInfo_serializer_getDescriptor_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_getDescriptor_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance deserInfoSerCls [], .instance pluginDescCls []], statics := [(deserInfoSerCls, "descriptor", .heapRef 1)] }) =
        some (.heapRef 1, endSt) := by
  jvm_prove

theorem deserializationInfo_serializer_childSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 25 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_childSerializers_prog
        (initNavSt [(0, .heapRef 0)]
          { deserSerInitHeap with statics := [(deserInfoSurrCls, "$childSerializers", .heapRef 2)] }) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray kSerIface #[.ext (.kSerializer "DeserializationResult")]) := by
  jvm_prove

theorem deserializationInfo_serializer_typeParametersSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10
        ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_typeParametersSerializers_prog
        (initNavSt [(0, .heapRef 0)] deserSerInitHeap) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray kSerIface #[]) := by
  jvm_prove

theorem deserializationInfo_serializer_serialize_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    let jh0 : Jvm.JvmHeap NavExt :=
      { deserSerInitHeap with
        objects := deserSerInitHeap.objects.push (.instance deserInfoSurrCls [("deserializationResult", dr)]) }
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 35 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_serialize_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .encoderHandle), (2, .heapRef 3)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encBegan = true ∧
      endSt.heap.encEnded = true ∧
      endSt.heap.encElems =
        [{ elemIndex := 0, isNullable := false, strategyName := "DeserializationResult", elemVal := dr }] := by
  dsimp only
  jvm_prove

theorem deserializationInfo_serializer_serialize_bridge_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    let jh0 : Jvm.JvmHeap NavExt :=
      { deserSerInitHeap with
        objects := deserSerInitHeap.objects.push (.instance deserInfoSurrCls [("deserializationResult", dr)]) }
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 20 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_serialize_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .encoderHandle), (2, .heapRef 3)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encBegan = true ∧
      endSt.heap.encEnded = true ∧
      endSt.heap.encElems =
        [{ elemIndex := 0, isNullable := false, strategyName := "DeserializationResult", elemVal := dr }] := by
  dsimp only
  jvm_prove

theorem deserializationInfo_serializer_deserialize_sequential_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    let hp0 : NavHeap := { decSequential := true, decFields := [(0, dr)] }
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 60 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_deserialize_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .decoderHandle)] deserSerInitHeap hp0) =
        some (.heapRef 3, endSt) ∧
      endSt.heap.decBegan = true ∧
      endSt.heap.decEnded = true ∧
      endSt.jvmHeap.get? 3 = some (.instance deserInfoSurrCls [("deserializationResult", dr)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_serializer_deserialize_bridge_equiv (id : Nat) (label : String) (h : UInt32) :
    let dr : NavVal := Jvm.JvmVal.ext (NavExt.deserResult id label h)
    let hp0 : NavHeap := { decSequential := true, decFields := [(0, dr)] }
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 20 ComposeLifeNavigation_DeserializationInfo_Surrogate__serializer_deserialize_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .decoderHandle)] deserSerInitHeap hp0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.instance deserInfoSurrCls [("deserializationResult", dr)]) := by
  dsimp only
  jvm_prove

theorem deserializationInfo_companion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate_Companion_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance deserInfoCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationInfo_companion_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 15 ComposeLifeNavigation_DeserializationInfo_Surrogate_Companion_init_1_prog
        (initNavSt [(0, .heapRef 0), (1, .null)] { objects := #[.instance deserInfoCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem deserializationInfo_companion_serializer_equiv :
    ∃ endSt,
      Jvm.runJvmRes deserInfoHooks 10 ComposeLifeNavigation_DeserializationInfo_Surrogate_Companion_serializer_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance deserInfoSerCls []], statics := [(deserInfoSerCls, "INSTANCE", .heapRef 0)] }) =
        some (.heapRef 0, endSt) := by
  jvm_prove

/-! ### Part 4: `ComposeLifeNavigation$FullscreenSettingsDetail` + `$Surrogate` + `$$serializer` + `$Companion` -/

private def detailIsSubtypeOf (sub sup : String) : Bool :=
  sup == "java/lang/Object" || sub == sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | _, _ => false

private def detailStepInvokeDynamic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, "LambdaMetafactory", _bsmArg, _desc =>
    let lam :=
      match stack with
      | _ :: .i32 0 :: _ => .detailChild0
      | _ => .detailChild1
    .inl (some ⟨pc + 1, .ext (.fn0 lam none) :: stack, locals, jh, hp⟩)
  | _, _, _, _ => .inr none

private def detailStepInvokeStatic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "androidx/compose/runtime/SnapshotStateKt" =>
      match method, stack with
      | "mutableStateOf$default", _defObj :: _mask :: _policy :: initVal :: rest =>
        let (cid, hp') := navAllocCell hp initVal
        .inl (some ⟨pc + 1, .ext (.mutStateCell cid) :: rest, locals, jh, hp'⟩)
      | _, _ => .inr none
    | "kotlin/LazyKt" =>
      match method, stack with
      | "lazy", .ext (.fn0 lam none) :: .ext (.lazyMode mode) :: rest =>
        .inl (some ⟨pc + 1, .ext (.lazyBox mode lam) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/builtins/BuiltinSerializersKt" =>
      match method, stack with
      | "getNullable", .ext (.kSerializer serName) :: rest =>
        .inl (some ⟨pc + 1, .ext (.kSerializer ("Nullable(" ++ serName ++ ")")) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginExceptionsKt" =>
      match method, stack with
      | "throwMissingFieldException", _desc :: _mask :: _seen :: _rest =>
        .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate" =>
      match method, stack with
      | "access$get$childSerializers$cp", rest =>
        match jh.getStatic? detailSurrCls "$childSerializers" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "write$Self$ComposeLife_ui_app",
          _desc :: .ext .compositeEncoderHandle :: .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory", navGetField? jh addr "settingToScrollTo" with
        | some cat, some setVal =>
          let e0 : NavEncodedElem :=
            { elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat }
          let e1 : NavEncodedElem :=
            { elemIndex := 1, isNullable := true, strategyName := "Setting", elemVal := setVal }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encElems := hp.encElems ++ [e0, e1] }⟩)
        | _, _ => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def detailStepInvokeSpecial : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "java/lang/Object" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
      match method, stack with
      | "<init>", cntVal :: _genSer :: .str serialName :: .heapRef addr :: rest =>
        match cntVal.asI32? with
        | some cnt =>
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with descInits := hp.descInits ++ [(addr, serialName, cnt)] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "kotlinx/serialization/UnknownFieldException" =>
      match method, stack with
      | "<init>", idxVal :: .heapRef _addr :: rest =>
        if idxVal.asI32?.isSome then .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
        else .inr none
      | _, _ => .inr none
    | "kotlinx/serialization/internal/GeneratedSerializer" =>
      match method, stack with
      | "typeParametersSerializers", .heapRef _ :: rest =>
        let (arrAddr, jh') := jh.alloc (.objArray kSerIface #[])
        .inl (some ⟨pc + 1, .heapRef arrAddr :: rest, locals, jh', hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate" =>
      match method, stack with
      | "<init>", setVal :: cat :: .heapRef addr :: rest =>
        if cat.isNull then .inr none
        else
          let jh' := navSetFields jh addr detailSurrCls
            [("settingToScrollTo", setVal), ("settingsCategory", cat)]
          .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
      | "<init>", _marker :: setVal :: cat :: seenVal :: .heapRef addr :: rest =>
        match seenVal.asI32? with
        | some seen =>
          if (seen &&& 3) == 3 then
            let jh' := navSetFields jh addr detailSurrCls
              [("settingToScrollTo", setVal), ("settingsCategory", cat)]
            .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
          else .inr none
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail" =>
      match method, stack with
      | "<init>", setVal :: cat :: .heapRef addr :: rest =>
        if cat.isNull then .inr none
        else
          let (cid, hp') := navAllocCell hp setVal
          let jh' := navSetFields jh addr detailCls
            [("settingToScrollTo$delegate", .ext (.mutStateCell cid)), ("settingsCategory", cat)]
          .inl (some ⟨pc + 1, rest, locals, jh', hp'⟩)
      | "setSettingToScrollTo", newVal :: .heapRef addr :: rest =>
        match navGetField? jh addr "settingToScrollTo$delegate" with
        | some (.ext (.mutStateCell cid)) =>
          .inl (some ⟨pc + 1, rest, locals, jh, navUpdateCell hp cid newVal⟩)
        | _ => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$$serializer" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$Companion" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | "<init>", _marker :: .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | _ => .inr none

private def detailStepInvokeVirtual : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "java/lang/Object" =>
      match method, stack with
      | "hashCode", .ext (.settingsCategory _ _ h) :: rest =>
        .inl (some ⟨pc + 1, .i32 h :: rest, locals, jh, hp⟩)
      | "hashCode", .ext (.settingVal _ _ h) :: rest =>
        .inl (some ⟨pc + 1, .i32 h :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
      match method, stack with
      | "addElement", optVal :: .str elemName :: .heapRef addr :: rest =>
        match optVal.asI32? with
        | some ov =>
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with descElems := hp.descElems ++ [(addr, elemName, ov != 0)] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Companion" =>
      match method, stack with
      | "serializer", .ext .settingsCategoryCompanion :: rest =>
        .inl (some ⟨pc + 1, .ext (.kSerializer "SettingsCategory") :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/Setting$Companion" =>
      match method, stack with
      | "serializer", .ext .settingCompanion :: rest =>
        .inl (some ⟨pc + 1, .ext (.kSerializer "Setting") :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate$$serializer" =>
      match method, stack with
      | "getDescriptor", .heapRef _ :: rest =>
        match jh.getStatic? detailSerCls "descriptor" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "serialize", .heapRef addr :: .ext .encoderHandle :: .heapRef _ :: rest =>
        match navGetField? jh addr "settingsCategory", navGetField? jh addr "settingToScrollTo" with
        | some cat, some setVal =>
          let e0 : NavEncodedElem :=
            { elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat }
          let e1 : NavEncodedElem :=
            { elemIndex := 1, isNullable := true, strategyName := "Setting", elemVal := setVal }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encBegan := true, encEnded := true, encElems := hp.encElems ++ [e0, e1] }⟩)
        | _, _ => .inr none
      | "deserialize", .ext .decoderHandle :: .heapRef _ :: rest =>
        match navLookupDecField? hp 0, navLookupDecField? hp 1 with
        | some cat, some setVal =>
          let (addr, jh') := jh.alloc
            (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)])
          .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', { hp with decBegan := true, decEnded := true }⟩)
        | _, _ => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail$Surrogate" =>
      match method, stack with
      | "copy", setVal :: cat :: .heapRef _ :: rest =>
        if cat.isNull then .inr none
        else
          let (addr, jh') := jh.alloc
            (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)])
          .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', hp⟩)
      | "createFromSurrogate", _prev :: .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory", navGetField? jh addr "settingToScrollTo" with
        | some cat, some setVal =>
          if cat.isNull then .inr none
          else
            let (cid, hp') := navAllocCell hp setVal
            let (detAddr, jh') := jh.alloc
              (.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell cid)),
                                    ("settingsCategory", cat)])
            .inl (some ⟨pc + 1, .heapRef detAddr :: rest, locals, jh', hp'⟩)
        | _, _ => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail" =>
      match method, stack with
      | "getSettingToScrollTo", .heapRef addr :: rest =>
        match navGetField? jh addr "settingToScrollTo$delegate" with
        | some (.ext (.mutStateCell cid)) =>
          match navLookupCell? hp cid with
          | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
          | none => .inr none
        | _ => .inr none
      | "getSurrogate", .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory",
              navGetField? jh addr "settingToScrollTo$delegate" with
        | some cat, some (.ext (.mutStateCell cid)) =>
          match navLookupCell? hp cid with
          | some setVal =>
            let (surrAddr, jh') := jh.alloc
              (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)])
            .inl (some ⟨pc + 1, .heapRef surrAddr :: rest, locals, jh', hp⟩)
          | none => .inr none
        | _, _ => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def detailStepInvokeInterface : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | st@⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match cls with
    | "androidx/compose/runtime/State" =>
      match method, stack with
      | "getValue", .ext (.mutStateCell cid) :: rest =>
        match navLookupCell? hp cid with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, stack with
      | "setValue", newVal :: .ext (.mutStateCell cid) :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, navUpdateCell hp cid newVal⟩)
      | _, _ => .inr none
    | _ => navStepSerInterface st cls method desc

/-- Hooks for `FullscreenSettingsDetail`, `$Surrogate`, `$$serializer`, and `$Companion`. -/
def detailHooks : Jvm.JvmHooks NavExt NavHeap where
  isSubtypeOf := detailIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf navExtInstanceOf
  checkCast := Jvm.defaultCheckCast navExtCheckCast
  formatConcatArgExt := navFormatConcatArg
  resolveStatic := navResolveStatic
  stepNewClass := navStepNewClass
  stepInvokeDynamic := detailStepInvokeDynamic
  stepInvokeStatic := detailStepInvokeStatic
  stepInvokeSpecial := detailStepInvokeSpecial
  stepInvokeVirtual := detailStepInvokeVirtual
  stepInvokeInterface := detailStepInvokeInterface

local instance : Jvm.HasDefaultIsZero detailHooks := ⟨rfl⟩

theorem fullscreenSettingsDetail_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10 ComposeLifeNavigation_FullscreenSettingsDetail_clinit_prog (initNavSt []) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsDetail_init_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    ∃ endSt,
      Jvm.runJvmRes detailHooks 30 ComposeLifeNavigation_FullscreenSettingsDetail_init_prog
        (initNavSt [(0, .heapRef 0), (1, cat), (2, setVal)]
          { objects := #[.instance detailCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 0)),
                                   ("settingsCategory", cat)]) ∧
      navLookupCell? endSt.heap 0 = some setVal := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_getSettingsCategory_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10 ComposeLifeNavigation_FullscreenSettingsDetail_getSettingsCategory_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance detailCls [("settingsCategory", cat)]] }) =
        some (cat, endSt) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_getSettingToScrollTo_equiv
    (optSet : Option (Nat × String × UInt32)) :
    let setVal := navValOfOptSetting optSet
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 0))]] }
    let hp0 : NavHeap := { mutStates := [(0, setVal)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 25 ComposeLifeNavigation_FullscreenSettingsDetail_getSettingToScrollTo_prog
        (initNavSt [(0, .heapRef 0)] jh0 hp0) = some (setVal, endSt) := by
  dsimp only
  cases optSet with
  | none => jvm_prove
  | some s => rcases s with ⟨sid, sl, sh⟩; jvm_prove

theorem fullscreenSettingsDetail_setSettingToScrollTo_equiv
    (oldSet newSet : Option (Nat × String × UInt32)) :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 0))]] }
    let hp0 : NavHeap := { mutStates := [(0, navValOfOptSetting oldSet)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 25 ComposeLifeNavigation_FullscreenSettingsDetail_setSettingToScrollTo_prog
        (initNavSt [(0, .heapRef 0), (1, navValOfOptSetting newSet)] jh0 hp0) =
        some (.unit, endSt) ∧
      navLookupCell? endSt.heap 0 = some (navValOfOptSetting newSet) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_onFinishedScrollingToSetting_equiv
    (sid : Nat) (sl : String) (sh : UInt32) :
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 0))]] }
    let hp0 : NavHeap := { mutStates := [(0, .ext (.settingVal sid sl sh))], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 15 ComposeLifeNavigation_FullscreenSettingsDetail_onFinishedScrollingToSetting_prog
        (initNavSt [(0, .heapRef 0)] jh0 hp0) = some (.unit, endSt) ∧
      navLookupCell? endSt.heap 0 = some .null := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_getSurrogate_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 0)),
                                          ("settingsCategory", cat)]] }
    let hp0 : NavHeap := { mutStates := [(0, setVal)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 25 ComposeLifeNavigation_FullscreenSettingsDetail_getSurrogate_prog
        (initNavSt [(0, .heapRef 0)] jh0 hp0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_getSurrogate_bridge_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 0)),
                                          ("settingsCategory", cat)]] }
    let hp0 : NavHeap := { mutStates := [(0, setVal)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 20 ComposeLifeNavigation_FullscreenSettingsDetail_getSurrogate_1_prog
        (initNavSt [(0, .heapRef 0)] jh0 hp0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_init_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    ∃ endSt,
      Jvm.runJvmRes detailHooks 20 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_init_prog
        (initNavSt [(0, .heapRef 0), (1, cat), (2, setVal)]
          { objects := #[.instance detailSurrCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_getters_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]] }
    (∃ endSt, Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_getSettingsCategory_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (cat, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_getSettingToScrollTo_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (setVal, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_component1_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (cat, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_component2_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (setVal, endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem fullscreenSettingsDetail_surrogate_createFromSurrogate_equiv
    (catId entryId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    ∃ endSt,
      Jvm.runJvmRes detailHooks 20
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_createFromSurrogate_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 0)),
                                   ("settingsCategory", cat)]) ∧
      navLookupCell? endSt.heap 0 = some setVal := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_createFromSurrogate_bridge_equiv
    (catId entryId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    ∃ endSt,
      Jvm.runJvmRes detailHooks 20
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_createFromSurrogate_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]] }) =
        some (.heapRef 1, endSt) ∧
      navLookupCell? endSt.heap 0 = some setVal := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_copy_equiv
    (c1 c2 : Nat) (l1 l2 : String) (h1 h2 : UInt32)
    (s1 s2 : Option (Nat × String × UInt32)) :
    let cat1 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c1 l1 h1)
    let cat2 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c2 l2 h2)
    let sv1 := navValOfOptSetting s1
    let sv2 := navValOfOptSetting s2
    ∃ endSt,
      Jvm.runJvmRes detailHooks 20 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_copy_prog
        (initNavSt [(0, .heapRef 0), (1, cat2), (2, sv2)]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", sv1), ("settingsCategory", cat1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance detailSurrCls [("settingToScrollTo", sv2), ("settingsCategory", cat2)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_copy_default_equiv
    (useDefaults : Bool)
    (c1 c2 : Nat) (l1 l2 : String) (h1 h2 : UInt32)
    (s1 s2 : Option (Nat × String × UInt32)) :
    let cat1 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c1 l1 h1)
    let cat2 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c2 l2 h2)
    let sv1 := navValOfOptSetting s1
    let sv2 := navValOfOptSetting s2
    let mask : UInt32 := if useDefaults then 3 else 0
    let expCat := if useDefaults then cat1 else cat2
    let expSet := if useDefaults then sv1 else sv2
    ∃ endSt,
      Jvm.runJvmRes detailHooks 30 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_copy_default_prog
        (initNavSt [(0, .heapRef 0), (1, cat2), (2, sv2), (3, .i32 mask), (4, .null)]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", sv1), ("settingsCategory", cat1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance detailSurrCls [("settingToScrollTo", expSet), ("settingsCategory", expCat)]) := by
  dsimp only
  cases useDefaults <;> ((jvm_to_fast; · (dsimp only [initNavSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)); rfl)

theorem fullscreenSettingsDetail_surrogate_toString_equiv
    (catId sid : Nat) (catH setH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId "cat" catH)
    let sv : NavVal := Jvm.JvmVal.ext (NavExt.settingVal sid "set" setH)
    ∃ endSt,
      Jvm.runJvmRes detailHooks 15 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_toString_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", sv), ("settingsCategory", cat)]] }) =
        some (.str "Surrogate(settingsCategory=cat, settingToScrollTo=set)", endSt) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_hashCode_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let expHash : UInt32 := catH * 31 + match optSet with | none => 0 | some (_, _, sh) => sh
    ∃ endSt,
      Jvm.runJvmRes detailHooks 30 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_hashCode_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]] }) =
        some (.i32 expHash, endSt) := by
  dsimp only
  cases optSet with
  | none => jvm_prove
  | some s => rcases s with ⟨sid, sl, sh⟩; jvm_prove

theorem fullscreenSettingsDetail_surrogate_equals_equal
    (c : Nat) (l : String) (h : UInt32) (sid : Nat) (sl : String) (sh : UInt32) :
    let cat := NavExt.settingsCategory c l h
    let sv := NavExt.settingVal sid sl sh
    ∃ endSt,
      Jvm.runJvmRes detailHooks 40 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", .ext sv), ("settingsCategory", .ext cat)],
                         .instance detailSurrCls [("settingToScrollTo", .ext sv), ("settingsCategory", .ext cat)]] }) =
        some (.i32 1, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNavSt, Jvm.initJvmState, List.foldl]
  jvm_step_n 13
  dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr detailHooks rfl (by simp)
    (Jvm.stepInstr_areEqual detailHooks
      (navExt_equalsModeled (hooks := detailHooks) rfl _ _)
      (navExt_equalsModeled (hooks := detailHooks) rfl _ _)) rfl]
  rw [navExt_beqVal_eq (hooks := detailHooks) rfl, decide_eq_true rfl]
  jvm_step_n 5
  dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr detailHooks rfl (by simp)
    (Jvm.stepInstr_areEqual detailHooks
      (navExt_equalsModeled (hooks := detailHooks) rfl _ _)
      (navExt_equalsModeled (hooks := detailHooks) rfl _ _)) rfl]
  rw [navExt_beqVal_eq (hooks := detailHooks) rfl, decide_eq_true rfl]
  jvm_auto_step

theorem fullscreenSettingsDetail_surrogate_equals_diffCat
    (c1 c2 : Nat) (l1 l2 : String) (h1 h2 : UInt32)
    (hne : NavExt.settingsCategory c1 l1 h1 ≠ NavExt.settingsCategory c2 l2 h2) :
    let cat1 := NavExt.settingsCategory c1 l1 h1
    let cat2 := NavExt.settingsCategory c2 l2 h2
    ∃ endSt,
      Jvm.runJvmRes detailHooks 40 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[.instance detailSurrCls [("settingToScrollTo", .null), ("settingsCategory", .ext cat1)],
                         .instance detailSurrCls [("settingToScrollTo", .null), ("settingsCategory", .ext cat2)]] }) =
        some (.i32 0, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initNavSt, Jvm.initJvmState, List.foldl]
  jvm_step_n 13
  dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr detailHooks rfl (by simp)
    (Jvm.stepInstr_areEqual detailHooks
      (navExt_equalsModeled (hooks := detailHooks) rfl _ _)
      (navExt_equalsModeled (hooks := detailHooks) rfl _ _)) rfl]
  rw [navExt_beqVal_eq (hooks := detailHooks) rfl, decide_eq_false hne]
  jvm_auto_step

private def detailSerInitHeap : Jvm.JvmHeap NavExt :=
  { objects := #[
      .instance detailSerCls [],
      .instance pluginDescCls [],
      .objArray "kotlin/Lazy" #[
        .ext (.lazyBox "PUBLICATION" .detailChild0),
        .ext (.lazyBox "PUBLICATION" .detailChild1)
      ]
    ],
    statics := [
      (detailSerCls, "descriptor", .heapRef 1),
      (detailSurrCls, "$childSerializers", .heapRef 2),
      (detailSerCls, "INSTANCE", .heapRef 0)
    ] }

theorem fullscreenSettingsDetail_surrogate_writeSelf_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance detailSerCls [], .instance pluginDescCls [],
          .objArray "kotlin/Lazy" #[.ext (.lazyBox "PUBLICATION" .detailChild0),
            .ext (.lazyBox "PUBLICATION" .detailChild1)],
          .instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]],
        statics := [(detailSurrCls, "$childSerializers", .heapRef 2)] }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 40
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_write_Self_ComposeLife_ui_app_prog
        (initNavSt [(0, .heapRef 3), (1, .ext .compositeEncoderHandle), (2, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encElems = [
        { elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat },
        { elemIndex := 1, isNullable := true, strategyName := "Setting", elemVal := setVal }
      ] := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_init_1_valid_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    ∃ endSt,
      Jvm.runJvmRes detailHooks 25 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_init_1_prog
        (initNavSt [(0, .heapRef 0), (1, .i32 3), (2, cat), (3, setVal), (4, .null)]
          { objects := #[.instance detailSurrCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_childSerializers_anonymous_equiv :
    (∃ endSt,
      Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__childSerializers__anonymous__prog
        (initNavSt []) = some (.ext (.kSerializer "SettingsCategory"), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__childSerializers__anonymous__0_prog
        (initNavSt []) = some (.ext (.kSerializer "Setting"), endSt)) := by
  constructor <;> jvm_prove

theorem fullscreenSettingsDetail_surrogate_access_childSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_access_get_childSerializers_cp_prog
        (initNavSt [] { detailSerInitHeap with statics := [(detailSurrCls, "$childSerializers", .heapRef 2)] }) =
        some (.heapRef 2, endSt) := by
  jvm_prove

theorem fullscreenSettingsDetail_surrogate_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 40 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_clinit_prog (initNavSt []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.statics = [
        (detailSurrCls, "$stable", .i32 8),
        (detailSurrCls, "$childSerializers", .heapRef 1),
        (detailSurrCls, "Companion", .heapRef 0)
      ] ∧
      endSt.jvmHeap.get? 1 = some (.objArray "kotlin/Lazy" #[
        .ext (.lazyBox "PUBLICATION" .detailChild0),
        .ext (.lazyBox "PUBLICATION" .detailChild1)
      ]) := by
  jvm_prove

theorem fullscreenSettingsDetail_serializer_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance detailSerCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsDetail_serializer_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 35 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_clinit_prog
        (initNavSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.statics = [
        (detailSerCls, "descriptor", .heapRef 1),
        (detailSerCls, "INSTANCE", .heapRef 0)
      ] ∧
      endSt.heap.descInits =
        [(1, "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.FullscreenSettingsDetail.Surrogate", 2)] ∧
      endSt.heap.descElems = [(1, "settingsCategory", false), (1, "settingToScrollTo", false)] := by
  jvm_prove

theorem fullscreenSettingsDetail_serializer_getDescriptor_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_getDescriptor_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance detailSerCls [], .instance pluginDescCls []], statics := [(detailSerCls, "descriptor", .heapRef 1)] }) =
        some (.heapRef 1, endSt) := by
  jvm_prove

theorem fullscreenSettingsDetail_serializer_childSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 35 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_childSerializers_prog
        (initNavSt [(0, .heapRef 0)]
          { detailSerInitHeap with statics := [(detailSurrCls, "$childSerializers", .heapRef 2)] }) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray kSerIface #[
        .ext (.kSerializer "SettingsCategory"),
        .ext (.kSerializer "Nullable(Setting)")
      ]) := by
  jvm_prove

theorem fullscreenSettingsDetail_serializer_typeParametersSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10
        ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_typeParametersSerializers_prog
        (initNavSt [(0, .heapRef 0)] detailSerInitHeap) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray kSerIface #[]) := by
  jvm_prove

theorem fullscreenSettingsDetail_serializer_serialize_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let jh0 : Jvm.JvmHeap NavExt :=
      { detailSerInitHeap with
        objects := detailSerInitHeap.objects.push
          (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]) }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 35 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_serialize_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .encoderHandle), (2, .heapRef 3)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encBegan = true ∧
      endSt.heap.encEnded = true ∧
      endSt.heap.encElems = [
        { elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat },
        { elemIndex := 1, isNullable := true, strategyName := "Setting", elemVal := setVal }
      ] := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_serializer_serialize_bridge_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let jh0 : Jvm.JvmHeap NavExt :=
      { detailSerInitHeap with
        objects := detailSerInitHeap.objects.push
          (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]) }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 20 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_serialize_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .encoderHandle), (2, .heapRef 3)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encBegan = true ∧
      endSt.heap.encEnded = true ∧
      endSt.heap.encElems = [
        { elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat },
        { elemIndex := 1, isNullable := true, strategyName := "Setting", elemVal := setVal }
      ] := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_serializer_deserialize_sequential_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { decSequential := true, decFields := [(0, cat), (1, .null)] }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 80 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_deserialize_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .decoderHandle)] detailSerInitHeap hp0) =
        some (.heapRef 3, endSt) ∧
      endSt.heap.decBegan = true ∧
      endSt.heap.decEnded = true ∧
      endSt.jvmHeap.get? 3 =
        some (.instance detailSurrCls [("settingToScrollTo", .null), ("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_serializer_deserialize_bridge_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32)
    (optSet : Option (Nat × String × UInt32)) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let setVal := navValOfOptSetting optSet
    let hp0 : NavHeap := { decSequential := true, decFields := [(0, cat), (1, setVal)] }
    ∃ endSt,
      Jvm.runJvmRes detailHooks 20 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate__serializer_deserialize_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .decoderHandle)] detailSerInitHeap hp0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 =
        some (.instance detailSurrCls [("settingToScrollTo", setVal), ("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsDetail_companion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_Companion_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance detailCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsDetail_companion_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 15 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_Companion_init_1_prog
        (initNavSt [(0, .heapRef 0), (1, .null)] { objects := #[.instance detailCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsDetail_companion_serializer_equiv :
    ∃ endSt,
      Jvm.runJvmRes detailHooks 10 ComposeLifeNavigation_FullscreenSettingsDetail_Surrogate_Companion_serializer_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance detailSerCls []], statics := [(detailSerCls, "INSTANCE", .heapRef 0)] }) =
        some (.heapRef 0, endSt) := by
  jvm_prove

/-! ### Part 5: `ComposeLifeNavigation$FullscreenSettingsList` + `$Surrogate` + `$$serializer` + `$Companion` -/

private def listIsSubtypeOf (sub sup : String) : Bool :=
  sup == "java/lang/Object" || sub == sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationSurrogate" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$$serializer",
      "kotlinx/serialization/internal/GeneratedSerializer" => true
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$$serializer",
      "kotlinx/serialization/KSerializer" => true
  | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor",
      "kotlinx/serialization/descriptors/SerialDescriptor" => true
  | _, _ => false

private def listStepInvokeDynamic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, "LambdaMetafactory", _bsmArg, _desc =>
    match stack with
    | .heapRef addr :: rest =>
      let lam :=
        match navGetField? jh addr "transientDetailId$delegate" with
        | none => .transientDetailId
        | some _ => .transientDetail
      .inl (some ⟨pc + 1, .ext (.fn0 lam (some addr)) :: rest, locals, jh, hp⟩)
    | rest =>
      .inl (some ⟨pc + 1, .ext (.fn0 .listChild0 none) :: rest, locals, jh, hp⟩)
  | _, _, _, _ => .inr none

private def listStepInvokeStatic : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "androidx/compose/runtime/SnapshotStateKt" =>
      match method, stack with
      | "mutableStateOf$default", _defObj :: _mask :: _policy :: initVal :: rest =>
        let (cid, hp') := navAllocCell hp initVal
        .inl (some ⟨pc + 1, .ext (.mutStateCell cid) :: rest, locals, jh, hp'⟩)
      | "derivedStateOf", .ext (.fn0 lam (some recvAddr)) :: rest =>
        .inl (some ⟨pc + 1, .ext (.derivedStateCell lam recvAddr) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlin/LazyKt" =>
      match method, stack with
      | "lazy", .ext (.fn0 lam none) :: .ext (.lazyMode mode) :: rest =>
        .inl (some ⟨pc + 1, .ext (.lazyBox mode lam) :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginExceptionsKt" =>
      match method, stack with
      | "throwMissingFieldException", _desc :: _mask :: _seen :: _rest =>
        .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate" =>
      match method, stack with
      | "access$get$childSerializers$cp", rest =>
        match jh.getStatic? listSurrCls "$childSerializers" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "write$Self$ComposeLife_ui_app",
          _desc :: .ext .compositeEncoderHandle :: .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory" with
        | some cat =>
          let elem : NavEncodedElem :=
            { elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encElems := hp.encElems ++ [elem] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def listStepInvokeSpecial : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "java/lang/Object" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
      match method, stack with
      | "<init>", cntVal :: _genSer :: .str serialName :: .heapRef addr :: rest =>
        match cntVal.asI32? with
        | some cnt =>
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with descInits := hp.descInits ++ [(addr, serialName, cnt)] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "kotlinx/serialization/UnknownFieldException" =>
      match method, stack with
      | "<init>", idxVal :: .heapRef _addr :: rest =>
        if idxVal.asI32?.isSome then .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
        else .inr none
      | _, _ => .inr none
    | "kotlinx/serialization/internal/GeneratedSerializer" =>
      match method, stack with
      | "typeParametersSerializers", .heapRef _ :: rest =>
        let (arrAddr, jh') := jh.alloc (.objArray kSerIface #[])
        .inl (some ⟨pc + 1, .heapRef arrAddr :: rest, locals, jh', hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail" =>
      match method, stack with
      | "<init>", setVal :: cat :: .heapRef addr :: rest =>
        if cat.isNull then .inr none
        else
          let (cid, hp') := navAllocCell hp setVal
          let jh' := navSetFields jh addr detailCls
            [("settingToScrollTo$delegate", .ext (.mutStateCell cid)), ("settingsCategory", cat)]
          .inl (some ⟨pc + 1, rest, locals, jh', hp'⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate" =>
      match method, stack with
      | "<init>", cat :: .heapRef addr :: rest =>
        if cat.isNull then .inr none
        else
          let jh' := navSetFields jh addr listSurrCls [("settingsCategory", cat)]
          .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
      | "<init>", _marker :: cat :: seenVal :: .heapRef addr :: rest =>
        match seenVal.asI32? with
        | some seen =>
          if (seen &&& 1) == 1 then
            let jh' := navSetFields jh addr listSurrCls [("settingsCategory", cat)]
            .inl (some ⟨pc + 1, rest, locals, jh', hp⟩)
          else .inr none
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList" =>
      match method, stack with
      | "<init>", cat :: .heapRef addr :: rest =>
        if cat.isNull then .inr none
        else
          let (cid, hp') := navAllocCell hp cat
          let jh' := navSetFields jh addr listCls [
            ("transientFullscreenSettingsDetail$delegate", .ext (.derivedStateCell .transientDetail addr)),
            ("transientDetailId$delegate", .ext (.derivedStateCell .transientDetailId addr)),
            ("settingsCategory$delegate", .ext (.mutStateCell cid))
          ]
          .inl (some ⟨pc + 1, rest, locals, jh', hp'⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$$serializer" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$Companion" =>
      match method, stack with
      | "<init>", .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | "<init>", _marker :: .heapRef _ :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | _ => .inr none

private def listStepInvokeVirtual : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | ⟨pc, stack, locals, jh, hp⟩, cls, method, _desc =>
    match cls with
    | "java/lang/Object" =>
      match method, stack with
      | "hashCode", .ext (.settingsCategory _ _ h) :: rest =>
        .inl (some ⟨pc + 1, .i32 h :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "kotlin/uuid/Uuid$Companion" =>
      match method, stack with
      | "random", .ext .uuidCompanion :: rest =>
        let uid := hp.nextUuidId
        .inl (some ⟨pc + 1, .ext (.uuidVal uid) :: rest, locals, jh, { hp with nextUuidId := uid + 1 }⟩)
      | _, _ => .inr none
    | "kotlinx/serialization/internal/PluginGeneratedSerialDescriptor" =>
      match method, stack with
      | "addElement", optVal :: .str elemName :: .heapRef addr :: rest =>
        match optVal.asI32? with
        | some ov =>
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with descElems := hp.descElems ++ [(addr, elemName, ov != 0)] }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Companion" =>
      match method, stack with
      | "serializer", .ext .settingsCategoryCompanion :: rest =>
        .inl (some ⟨pc + 1, .ext (.kSerializer "SettingsCategory") :: rest, locals, jh, hp⟩)
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate$$serializer" =>
      match method, stack with
      | "getDescriptor", .heapRef _ :: rest =>
        match jh.getStatic? listSerCls "descriptor" with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "serialize", .heapRef addr :: .ext .encoderHandle :: .heapRef _ :: rest =>
        match navGetField? jh addr "settingsCategory" with
        | some cat =>
          let elem : NavEncodedElem :=
            { elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat }
          .inl (some ⟨pc + 1, rest, locals, jh, { hp with encBegan := true, encEnded := true, encElems := hp.encElems ++ [elem] }⟩)
        | none => .inr none
      | "deserialize", .ext .decoderHandle :: .heapRef _ :: rest =>
        match navLookupDecField? hp 0 with
        | some cat =>
          let (addr, jh') := jh.alloc (.instance listSurrCls [("settingsCategory", cat)])
          .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', { hp with decBegan := true, decEnded := true }⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList$Surrogate" =>
      match method, stack with
      | "copy", cat :: .heapRef _ :: rest =>
        if cat.isNull then .inr none
        else
          let (addr, jh') := jh.alloc (.instance listSurrCls [("settingsCategory", cat)])
          .inl (some ⟨pc + 1, .heapRef addr :: rest, locals, jh', hp⟩)
      | "createFromSurrogate", _prev :: .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory" with
        | some cat =>
          if cat.isNull then .inr none
          else
            let (cid, hp') := navAllocCell hp cat
            let (listAddr, jh1) := jh.alloc (.instance listCls [])
            let jh2 := navSetFields jh1 listAddr listCls [
              ("transientFullscreenSettingsDetail$delegate", .ext (.derivedStateCell .transientDetail listAddr)),
              ("transientDetailId$delegate", .ext (.derivedStateCell .transientDetailId listAddr)),
              ("settingsCategory$delegate", .ext (.mutStateCell cid))
            ]
            .inl (some ⟨pc + 1, .heapRef listAddr :: rest, locals, jh2, hp'⟩)
        | none => .inr none
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList" =>
      match method, stack with
      | "getSettingsCategory", .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory$delegate" with
        | some (.ext (.mutStateCell cid)) =>
          match navLookupCell? hp cid with
          | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
          | none => .inr none
        | _ => .inr none
      | "getTransientDetailId", .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory$delegate" with
        | some (.ext (.mutStateCell cid)) =>
          match navLookupCell? hp cid with
          | some _ =>
            let uid := hp.nextUuidId
            .inl (some ⟨pc + 1, .ext (.uuidVal uid) :: rest, locals, jh, { hp with nextUuidId := uid + 1 }⟩)
          | none => .inr none
        | _ => .inr none
      | "getSurrogate", .heapRef addr :: rest =>
        match navGetField? jh addr "settingsCategory$delegate" with
        | some (.ext (.mutStateCell cid)) =>
          match navLookupCell? hp cid with
          | some cat =>
            let (surrAddr, jh') := jh.alloc (.instance listSurrCls [("settingsCategory", cat)])
            .inl (some ⟨pc + 1, .heapRef surrAddr :: rest, locals, jh', hp⟩)
          | none => .inr none
        | _ => .inr none
      | _, _ => .inr none
    | _ => .inr none

private def listStepInvokeInterface : NavState → String → String → String → Option NavState ⊕ Option NavVal
  | st@⟨pc, stack, locals, jh, hp⟩, cls, method, desc =>
    match cls with
    | "androidx/compose/runtime/State" =>
      match method, stack with
      | "getValue", .ext (.mutStateCell cid) :: rest =>
        match navLookupCell? hp cid with
        | some v => .inl (some ⟨pc + 1, v :: rest, locals, jh, hp⟩)
        | none => .inr none
      | "getValue", .ext (.derivedStateCell lam recvAddr) :: rest =>
        match lam with
        | .transientDetailId =>
          match navGetField? jh recvAddr "settingsCategory$delegate" with
          | some (.ext (.mutStateCell cid)) =>
            match navLookupCell? hp cid with
            | some _ =>
              let uid := hp.nextUuidId
              .inl (some ⟨pc + 1, .ext (.uuidVal uid) :: rest, locals, jh, { hp with nextUuidId := uid + 1 }⟩)
            | none => .inr none
          | _ => .inr none
        | .transientDetail =>
          match navGetField? jh recvAddr "settingsCategory$delegate" with
          | some (.ext (.mutStateCell cid)) =>
            match navLookupCell? hp cid with
            | some cat =>
              let uid := hp.nextUuidId
              let hp1 := { hp with nextUuidId := uid + 1 }
              let (setCid, hp2) := navAllocCell hp1 .null
              let (detAddr, jh') := jh.alloc
                (.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell setCid)),
                                      ("settingsCategory", cat)])
              .inl (some ⟨pc + 1, .heapRef detAddr :: rest, locals, jh', hp2⟩)
            | none => .inr none
          | _ => .inr none
        | _ => .inr none
      | _, _ => .inr none
    | "androidx/compose/runtime/MutableState" =>
      match method, stack with
      | "setValue", newVal :: .ext (.mutStateCell cid) :: rest =>
        .inl (some ⟨pc + 1, rest, locals, jh, navUpdateCell hp cid newVal⟩)
      | _, _ => .inr none
    | _ => navStepSerInterface st cls method desc

/-- Hooks for `FullscreenSettingsList`, `$Surrogate`, `$$serializer`, and `$Companion`. -/
def listHooks : Jvm.JvmHooks NavExt NavHeap where
  isSubtypeOf := listIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf navExtInstanceOf
  checkCast := Jvm.defaultCheckCast navExtCheckCast
  formatConcatArgExt := navFormatConcatArg
  resolveStatic := navResolveStatic
  stepNewClass := navStepNewClass
  stepInvokeDynamic := listStepInvokeDynamic
  stepInvokeStatic := listStepInvokeStatic
  stepInvokeSpecial := listStepInvokeSpecial
  stepInvokeVirtual := listStepInvokeVirtual
  stepInvokeInterface := listStepInvokeInterface

local instance : Jvm.HasDefaultIsZero listHooks := ⟨rfl⟩

theorem fullscreenSettingsList_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10 ComposeLifeNavigation_FullscreenSettingsList_clinit_prog (initNavSt []) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsList_init_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    ∃ endSt,
      Jvm.runJvmRes listHooks 35 ComposeLifeNavigation_FullscreenSettingsList_init_prog
        (initNavSt [(0, .heapRef 0), (1, cat)] { objects := #[.instance listCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance listCls [
        ("transientFullscreenSettingsDetail$delegate", .ext (.derivedStateCell .transientDetail 0)),
        ("transientDetailId$delegate", .ext (.derivedStateCell .transientDetailId 0)),
        ("settingsCategory$delegate", .ext (.mutStateCell 0))
      ]) ∧
      navLookupCell? endSt.heap 0 = some cat := by
  dsimp only
  jvm_prove

private def mkFullscreenSettingsListHeap : Jvm.JvmHeap NavExt :=
  { objects := #[.instance listCls [
      ("transientFullscreenSettingsDetail$delegate", .ext (.derivedStateCell .transientDetail 0)),
      ("transientDetailId$delegate", .ext (.derivedStateCell .transientDetailId 0)),
      ("settingsCategory$delegate", .ext (.mutStateCell 0))
    ]] }

theorem fullscreenSettingsList_getSettingsCategory_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { mutStates := [(0, cat)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 25 ComposeLifeNavigation_FullscreenSettingsList_getSettingsCategory_prog
        (initNavSt [(0, .heapRef 0)] mkFullscreenSettingsListHeap hp0) = some (cat, endSt) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_setSettingsCategory_equiv
    (c1 c2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let cat1 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c1 l1 h1)
    let cat2 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c2 l2 h2)
    let hp0 : NavHeap := { mutStates := [(0, cat1)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 30 ComposeLifeNavigation_FullscreenSettingsList_setSettingsCategory_prog
        (initNavSt [(0, .heapRef 0), (1, cat2)] mkFullscreenSettingsListHeap hp0) =
        some (.unit, endSt) ∧
      navLookupCell? endSt.heap 0 = some cat2 := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_transientDetailId_lambda_equiv
    (catId uid0 : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { mutStates := [(0, cat)], nextCellId := 1, nextUuidId := uid0 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_transientDetailId_delegate_lambda_0_prog
        (initNavSt [(0, .heapRef 0)] mkFullscreenSettingsListHeap hp0) =
        some (.ext (.uuidVal uid0), endSt) ∧
      endSt.heap.nextUuidId = uid0 + 1 := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_getTransientDetailId_equiv
    (catId uid0 : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { mutStates := [(0, cat)], nextCellId := 1, nextUuidId := uid0 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 25 ComposeLifeNavigation_FullscreenSettingsList_getTransientDetailId_prog
        (initNavSt [(0, .heapRef 0)] mkFullscreenSettingsListHeap hp0) =
        some (.ext (.uuidVal uid0), endSt) ∧
      endSt.heap.nextUuidId = uid0 + 1 := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_transientFullscreenSettingsDetail_lambda_equiv
    (catId uid0 : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { mutStates := [(0, cat)], nextCellId := 1, nextUuidId := uid0 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 25
        ComposeLifeNavigation_FullscreenSettingsList_transientFullscreenSettingsDetail_delegate_lambda_0_prog
        (initNavSt [(0, .heapRef 0)] mkFullscreenSettingsListHeap hp0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 1)),
                                   ("settingsCategory", cat)]) ∧
      navLookupCell? endSt.heap 1 = some .null ∧
      endSt.heap.nextUuidId = uid0 + 1 := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_getTransientFullscreenSettingsDetail_equiv
    (catId uid0 : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { mutStates := [(0, cat)], nextCellId := 1, nextUuidId := uid0 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 25
        ComposeLifeNavigation_FullscreenSettingsList_getTransientFullscreenSettingsDetail_prog
        (initNavSt [(0, .heapRef 0)] mkFullscreenSettingsListHeap hp0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance detailCls [("settingToScrollTo$delegate", .ext (.mutStateCell 1)),
                                   ("settingsCategory", cat)]) ∧
      navLookupCell? endSt.heap 1 = some .null := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_getSurrogate_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { mutStates := [(0, cat)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_getSurrogate_prog
        (initNavSt [(0, .heapRef 0)] mkFullscreenSettingsListHeap hp0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance listSurrCls [("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_getSurrogate_bridge_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { mutStates := [(0, cat)], nextCellId := 1 }
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_getSurrogate_1_prog
        (initNavSt [(0, .heapRef 0)] mkFullscreenSettingsListHeap hp0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance listSurrCls [("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_init_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    ∃ endSt,
      Jvm.runJvmRes listHooks 15 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_init_prog
        (initNavSt [(0, .heapRef 0), (1, cat)] { objects := #[.instance listSurrCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance listSurrCls [("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_getters_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let jh0 : Jvm.JvmHeap NavExt := { objects := #[.instance listSurrCls [("settingsCategory", cat)]] }
    (∃ endSt, Jvm.runJvmRes listHooks 10
        ComposeLifeNavigation_FullscreenSettingsList_Surrogate_getSettingsCategory_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (cat, endSt)) ∧
    (∃ endSt, Jvm.runJvmRes listHooks 10
        ComposeLifeNavigation_FullscreenSettingsList_Surrogate_component1_prog
        (initNavSt [(0, .heapRef 0)] jh0) = some (cat, endSt)) := by
  constructor <;> jvm_prove

theorem fullscreenSettingsList_surrogate_createFromSurrogate_equiv
    (catId entryId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_createFromSurrogate_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))]
          { objects := #[.instance listSurrCls [("settingsCategory", cat)]] }) =
        some (.heapRef 1, endSt) ∧
      navLookupCell? endSt.heap 0 = some cat := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_createFromSurrogate_bridge_equiv
    (catId entryId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_createFromSurrogate_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext (.backstackEntry entryId))]
          { objects := #[.instance listSurrCls [("settingsCategory", cat)]] }) =
        some (.heapRef 1, endSt) ∧
      navLookupCell? endSt.heap 0 = some cat := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_copy_equiv (c1 c2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let cat1 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c1 l1 h1)
    let cat2 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c2 l2 h2)
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_copy_prog
        (initNavSt [(0, .heapRef 0), (1, cat2)]
          { objects := #[.instance listSurrCls [("settingsCategory", cat1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance listSurrCls [("settingsCategory", cat2)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_copy_default_equiv
    (useDefault : Bool) (c1 c2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let cat1 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c1 l1 h1)
    let cat2 : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory c2 l2 h2)
    let mask : UInt32 := if useDefault then 1 else 0
    let expected := if useDefault then cat1 else cat2
    ∃ endSt,
      Jvm.runJvmRes listHooks 25 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_copy_default_prog
        (initNavSt [(0, .heapRef 0), (1, cat2), (2, .i32 mask), (3, .null)]
          { objects := #[.instance listSurrCls [("settingsCategory", cat1)]] }) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance listSurrCls [("settingsCategory", expected)]) := by
  dsimp only
  cases useDefault <;> ((jvm_to_fast; · (dsimp only [initNavSt, Jvm.initJvmState, List.foldl]; jvm_auto_step)); rfl)

theorem fullscreenSettingsList_surrogate_toString_equiv (catId : Nat) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId "cat" catH)
    ∃ endSt,
      Jvm.runJvmRes listHooks 15 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_toString_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance listSurrCls [("settingsCategory", cat)]] }) =
        some (.str "Surrogate(settingsCategory=cat)", endSt) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_hashCode_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    ∃ endSt,
      Jvm.runJvmRes listHooks 15 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_hashCode_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance listSurrCls [("settingsCategory", cat)]] }) =
        some (.i32 catH, endSt) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_equals_instances
    (c1 c2 : Nat) (l1 l2 : String) (h1 h2 : UInt32) :
    let e1 := NavExt.settingsCategory c1 l1 h1
    let e2 := NavExt.settingsCategory c2 l2 h2
    ∃ endSt,
      Jvm.runJvmRes listHooks 30 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_equals_prog
        (initNavSt [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[.instance listSurrCls [("settingsCategory", .ext e1)],
                         .instance listSurrCls [("settingsCategory", .ext e2)]] }) =
        some (.i32 (if e1 == e2 then 1 else 0), endSt) := by
  dsimp only
  by_cases heq : NavExt.settingsCategory c1 l1 h1 = NavExt.settingsCategory c2 l2 h2
  · simp only [heq, beq_self_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initNavSt, Jvm.initJvmState, List.foldl]
    jvm_step_n 13
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr listHooks rfl (by simp)
      (Jvm.stepInstr_areEqual listHooks
        (navExt_equalsModeled (hooks := listHooks) rfl _ _)
        (navExt_equalsModeled (hooks := listHooks) rfl _ _)) rfl]
    rw [navExt_beqVal_eq (hooks := listHooks) rfl, decide_eq_true rfl]
    jvm_auto_step
  · have hbeq : (NavExt.settingsCategory c1 l1 h1 == NavExt.settingsCategory c2 l2 h2) = false :=
      beq_false_of_ne heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initNavSt, Jvm.initJvmState, List.foldl]
    jvm_step_n 13
    dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr listHooks rfl (by simp)
      (Jvm.stepInstr_areEqual listHooks
        (navExt_equalsModeled (hooks := listHooks) rfl _ _)
        (navExt_equalsModeled (hooks := listHooks) rfl _ _)) rfl]
    rw [navExt_beqVal_eq (hooks := listHooks) rfl, decide_eq_false heq]
    jvm_auto_step

private def listSerInitHeap : Jvm.JvmHeap NavExt :=
  { objects := #[
      .instance listSerCls [],
      .instance pluginDescCls [],
      .objArray "kotlin/Lazy" #[.ext (.lazyBox "PUBLICATION" .listChild0)]
    ],
    statics := [
      (listSerCls, "descriptor", .heapRef 1),
      (listSurrCls, "$childSerializers", .heapRef 2),
      (listSerCls, "INSTANCE", .heapRef 0)
    ] }

theorem fullscreenSettingsList_surrogate_writeSelf_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let jh0 : Jvm.JvmHeap NavExt :=
      { objects := #[.instance listSerCls [], .instance pluginDescCls [],
          .objArray "kotlin/Lazy" #[.ext (.lazyBox "PUBLICATION" .listChild0)],
          .instance listSurrCls [("settingsCategory", cat)]],
        statics := [(listSurrCls, "$childSerializers", .heapRef 2)] }
    ∃ endSt,
      Jvm.runJvmRes listHooks 25 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_write_Self_ComposeLife_ui_app_prog
        (initNavSt [(0, .heapRef 3), (1, .ext .compositeEncoderHandle), (2, .heapRef 1)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encElems =
        [{ elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat }] := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_init_1_valid_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    ∃ endSt,
      Jvm.runJvmRes listHooks 25 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_init_1_prog
        (initNavSt [(0, .heapRef 0), (1, .i32 1), (2, cat), (3, .null)]
          { objects := #[.instance listSurrCls []] }) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance listSurrCls [("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_surrogate_childSerializers_anonymous_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10
        ComposeLifeNavigation_FullscreenSettingsList_Surrogate__childSerializers__anonymous__prog
        (initNavSt []) = some (.ext (.kSerializer "SettingsCategory"), endSt) := by
  jvm_prove

theorem fullscreenSettingsList_surrogate_access_childSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10
        ComposeLifeNavigation_FullscreenSettingsList_Surrogate_access_get_childSerializers_cp_prog
        (initNavSt [] { listSerInitHeap with statics := [(listSurrCls, "$childSerializers", .heapRef 2)] }) =
        some (.heapRef 2, endSt) := by
  jvm_prove

theorem fullscreenSettingsList_surrogate_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 30 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_clinit_prog (initNavSt []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.statics = [
        (listSurrCls, "$childSerializers", .heapRef 1),
        (listSurrCls, "Companion", .heapRef 0)
      ] ∧
      endSt.jvmHeap.get? 1 =
        some (.objArray "kotlin/Lazy" #[.ext (.lazyBox "PUBLICATION" .listChild0)]) := by
  jvm_prove

theorem fullscreenSettingsList_serializer_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance listSerCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsList_serializer_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 30 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_clinit_prog
        (initNavSt []) = some (.unit, endSt) ∧
      endSt.jvmHeap.statics = [
        (listSerCls, "descriptor", .heapRef 1),
        (listSerCls, "INSTANCE", .heapRef 0)
      ] ∧
      endSt.heap.descInits =
        [(1, "com.alexvanyo.composelife.ui.app.ComposeLifeNavigation.FullscreenSettingsList.Surrogate", 1)] ∧
      endSt.heap.descElems = [(1, "settingsCategory", false)] := by
  jvm_prove

theorem fullscreenSettingsList_serializer_getDescriptor_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_getDescriptor_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance listSerCls [], .instance pluginDescCls []], statics := [(listSerCls, "descriptor", .heapRef 1)] }) =
        some (.heapRef 1, endSt) := by
  jvm_prove

theorem fullscreenSettingsList_serializer_childSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 25 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_childSerializers_prog
        (initNavSt [(0, .heapRef 0)]
          { listSerInitHeap with statics := [(listSurrCls, "$childSerializers", .heapRef 2)] }) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray kSerIface #[.ext (.kSerializer "SettingsCategory")]) := by
  jvm_prove

theorem fullscreenSettingsList_serializer_typeParametersSerializers_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10
        ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_typeParametersSerializers_prog
        (initNavSt [(0, .heapRef 0)] listSerInitHeap) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.objArray kSerIface #[]) := by
  jvm_prove

theorem fullscreenSettingsList_serializer_serialize_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let jh0 : Jvm.JvmHeap NavExt :=
      { listSerInitHeap with
        objects := listSerInitHeap.objects.push (.instance listSurrCls [("settingsCategory", cat)]) }
    ∃ endSt,
      Jvm.runJvmRes listHooks 35 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_serialize_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .encoderHandle), (2, .heapRef 3)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encBegan = true ∧
      endSt.heap.encEnded = true ∧
      endSt.heap.encElems =
        [{ elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat }] := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_serializer_serialize_bridge_equiv (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let jh0 : Jvm.JvmHeap NavExt :=
      { listSerInitHeap with
        objects := listSerInitHeap.objects.push (.instance listSurrCls [("settingsCategory", cat)]) }
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_serialize_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .encoderHandle), (2, .heapRef 3)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.encBegan = true ∧
      endSt.heap.encEnded = true ∧
      endSt.heap.encElems =
        [{ elemIndex := 0, isNullable := false, strategyName := "SettingsCategory", elemVal := cat }] := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_serializer_deserialize_sequential_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { decSequential := true, decFields := [(0, cat)] }
    ∃ endSt,
      Jvm.runJvmRes listHooks 60 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_deserialize_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .decoderHandle)] listSerInitHeap hp0) =
        some (.heapRef 3, endSt) ∧
      endSt.heap.decBegan = true ∧
      endSt.heap.decEnded = true ∧
      endSt.jvmHeap.get? 3 = some (.instance listSurrCls [("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_serializer_deserialize_bridge_equiv
    (catId : Nat) (catLabel : String) (catH : UInt32) :
    let cat : NavVal := Jvm.JvmVal.ext (NavExt.settingsCategory catId catLabel catH)
    let hp0 : NavHeap := { decSequential := true, decFields := [(0, cat)] }
    ∃ endSt,
      Jvm.runJvmRes listHooks 20 ComposeLifeNavigation_FullscreenSettingsList_Surrogate__serializer_deserialize_1_prog
        (initNavSt [(0, .heapRef 0), (1, .ext .decoderHandle)] listSerInitHeap hp0) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.instance listSurrCls [("settingsCategory", cat)]) := by
  dsimp only
  jvm_prove

theorem fullscreenSettingsList_companion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_Companion_init_prog
        (initNavSt [(0, .heapRef 0)] { objects := #[.instance listCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsList_companion_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 15 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_Companion_init_1_prog
        (initNavSt [(0, .heapRef 0), (1, .null)] { objects := #[.instance listCompCls []] }) =
        some (.unit, endSt) := by
  jvm_prove

theorem fullscreenSettingsList_companion_serializer_equiv :
    ∃ endSt,
      Jvm.runJvmRes listHooks 10 ComposeLifeNavigation_FullscreenSettingsList_Surrogate_Companion_serializer_prog
        (initNavSt [(0, .heapRef 0)]
          { objects := #[.instance listSerCls []], statics := [(listSerCls, "INSTANCE", .heapRef 0)] }) =
        some (.heapRef 0, endSt) := by
  jvm_prove

/-! ### `ComposeLifeNavigationKt` browser-fragment serialization & parsing (4 methods, PR #3011) -/

open ComposeLife.UiSettings.Model

private inductive NavFragExt where
  | cellUniverse
  | settingsCategory (cat : SettingsCategoryModel)
  | setting (id : Nat)
  | deserResult (id : Nat)
  | entryList (addrs : List Nat)
  deriving DecidableEq, Repr, Inhabited

private abbrev NavFragVal := Jvm.JvmVal NavFragExt
private abbrev NavFragState := Jvm.JvmState NavFragExt Unit

private def navFragClsBackstackEntry : String :=
  "com/alexvanyo/composelife/navigation/BackstackEntry"
private def navFragClsNav : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
private def navFragClsCellUniv : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse"
private def navFragClsList : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList"
private def navFragClsDetail : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail"
private def navFragClsDeser : String :=
  "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo"
private def navFragClsSettingsCat : String :=
  "com/alexvanyo/composelife/ui/settings/SettingsCategory"

def navFragExpectedSlug : SettingsCategoryModel → String
  | .algorithm => "algorithm"
  | .visual => "visual"
  | .patternCollections => "pattern-collections"
  | .featureFlags => "feature-flags"

private def navFragStartsWith (s p : String) : Bool :=
  p.toList.isPrefixOf s.toList

private def navFragRemovePrefix (s p : String) : String :=
  if p.toList.isPrefixOf s.toList then
    String.ofList (s.toList.drop p.toList.length)
  else s

private def navFragTrimChars (s : String) (chars : Array UInt16) : String :=
  let dropPred (c : Char) : Bool := chars.any (fun u => u.toNat == c.val.toNat)
  let l1 := s.toList.dropWhile dropPred
  let l2 := l1.reverse.dropWhile dropPred
  String.ofList l2.reverse

private def navFragIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "java/lang/String", "java/lang/CharSequence"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$DeserializationInfo",
      "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory"
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags",
      "com/alexvanyo/composelife/ui/settings/SettingsCategory" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def navFragExtInstanceOf (cls : String) (e : NavFragExt) : Bool :=
  cls == "java/lang/Object" ||
  match e with
  | .cellUniverse => cls == navFragClsCellUniv || cls == navFragClsNav
  | .settingsCategory c =>
    cls == navFragClsSettingsCat ||
    match c with
    | .algorithm => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm"
    | .visual => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual"
    | .patternCollections => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections"
    | .featureFlags => cls == "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags"
  | .setting _ => cls == "com/alexvanyo/composelife/ui/settings/Setting"
  | .deserResult _ => cls == "com/alexvanyo/composelife/model/DeserializationResult"
  | .entryList _ => cls == "java/util/List"

private def navFragExtCheckCast (cls : String) (e : NavFragExt) : Option NavFragVal :=
  if navFragExtInstanceOf cls e then some (.ext e) else none

private def navFragResolveStatic (st : NavFragState) (cls field _desc : String) : Option NavFragVal :=
  match cls, field with
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$CellUniverse", "INSTANCE" =>
    some (.ext .cellUniverse)
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Algorithm", "INSTANCE" =>
    some (.ext (.settingsCategory .algorithm))
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$Visual", "INSTANCE" =>
    some (.ext (.settingsCategory .visual))
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$PatternCollections", "INSTANCE" =>
    some (.ext (.settingsCategory .patternCollections))
  | "com/alexvanyo/composelife/ui/settings/SettingsCategory$FeatureFlags", "INSTANCE" =>
    some (.ext (.settingsCategory .featureFlags))
  | _, _ => st.jvmHeap.getStatic? cls field

private def navFragStepNewClass (st : NavFragState) (cls : String) :
    Option NavFragState ⊕ Option NavFragVal :=
  let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })

private def navFragStepInvokeSpecial (st : NavFragState) (cls method desc : String) :
    Option NavFragState ⊕ Option NavFragVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/navigation/BackstackEntry", "<init>",
      "(Ljava/lang/Object;Lcom/alexvanyo/composelife/navigation/BackstackEntry;Lkotlin/uuid/Uuid;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
      _marker :: _mask :: _id :: prev :: val :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.set addr (.instance navFragClsBackstackEntry [("value", val), ("previous", prev)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsList", "<init>",
      "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)V",
      cat :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.set addr (.instance navFragClsList [("settingsCategory", cat)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail", "<init>",
      "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;Lcom/alexvanyo/composelife/ui/settings/Setting;)V",
      setting :: cat :: .heapRef addr :: rest =>
    let jh' := st.jvmHeap.set addr
      (.instance navFragClsDetail [("settingsCategory", cat), ("settingToScrollTo", setting)])
    .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
  | _, _, _, _ => .inr none

private def navFragStepInvokeVirtual (st : NavFragState) (cls method desc : String) :
    Option NavFragState ⊕ Option NavFragVal :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/navigation/BackstackEntry", "getValue", "()Ljava/lang/Object;",
      .heapRef addr :: rest =>
    match st.jvmHeap.readField? (.heapRef addr) "value" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigation$FullscreenSettingsDetail",
      "getSettingsCategory", "()Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;",
      .heapRef addr :: rest =>
    match st.jvmHeap.readField? (.heapRef addr) "settingsCategory" with
    | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | none => .inr none
  | _, _, _, _ => .inr none

private def navFragStepInvokeInterface (st : NavFragState) (cls method desc : String) :
    Option NavFragState ⊕ Option NavFragVal :=
  match cls, method, desc, st.stack with
  | "java/lang/CharSequence", "length", "()I", .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat s.toList.length) :: rest })
  | _, _, _, _ => .inr none

private def navFragBaseHooks : Jvm.JvmHooks NavFragExt Unit where
  isSubtypeOf := navFragIsSubtypeOf
  beqExt := fun a b => decide (a = b)
  beqRefExt := fun a b => some (decide (a = b))
  extDisjointFromHeap := fun _ => true
  checkInstanceOf := Jvm.defaultCheckInstanceOf navFragExtInstanceOf
  checkCast := Jvm.defaultCheckCast navFragExtCheckCast
  resolveStatic := navFragResolveStatic
  stepNewClass := navFragStepNewClass
  stepInvokeSpecial := navFragStepInvokeSpecial
  stepInvokeVirtual := navFragStepInvokeVirtual
  stepInvokeInterface := navFragStepInvokeInterface

private def navFragStepInvokeStatic (st : NavFragState) (cls method desc : String) :
    Option NavFragState ⊕ Option NavFragVal :=
  match cls, method, desc, st.stack with
  | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
      .ext .cellUniverse :: .heapRef _ :: rest
  | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
      .heapRef _ :: .ext .cellUniverse :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .bool false :: rest })
  | "kotlin/text/StringsKt", "removePrefix", "(Ljava/lang/String;Ljava/lang/CharSequence;)Ljava/lang/String;",
      .str pfx :: .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (navFragRemovePrefix s pfx) :: rest })
  | "kotlin/text/StringsKt", "trim", "(Ljava/lang/String;[C)Ljava/lang/String;",
      .heapRef arrAddr :: .str s :: rest =>
    match st.jvmHeap.get? arrAddr with
    | some (.charArray chars) =>
      .inl (some { st with pc := st.pc + 1, stack := .str (navFragTrimChars s chars) :: rest })
    | _ => .inr none
  | "kotlin/text/StringsKt", "startsWith$default", "(Ljava/lang/String;Ljava/lang/String;ZILjava/lang/Object;)Z",
      _ :: _ :: _ :: .str pfx :: .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i32 (if navFragStartsWith s pfx then 1 else 0) :: rest })
  | "kotlin/collections/CollectionsKt", "listOf", "(Ljava/lang/Object;)Ljava/util/List;",
      .heapRef addr :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList [addr]) :: rest })
  | "kotlin/collections/CollectionsKt", "listOf", "([Ljava/lang/Object;)Ljava/util/List;",
      .heapRef arrAddr :: rest =>
    match st.jvmHeap.get? arrAddr with
    | some (.objArray _ elems) =>
      let addrs? := elems.toList.mapM (fun | .heapRef a => some a | _ => none)
      match addrs? with
      | some addrs => .inl (some { st with pc := st.pc + 1, stack := .ext (.entryList addrs) :: rest })
      | none => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt", "toUrlSlug",
      "(Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;)Ljava/lang/String;",
      catVal :: rest =>
    match Jvm.runJvmRes navFragBaseHooks 40 ComposeLifeNavigationKt_toUrlSlug_prog
        (Jvm.initJvmState [(0, catVal)] .null () st.jvmHeap) with
    | some (res, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
    | none => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeNavigationKt", "settingsCategoryFromUrlSlug",
      "(Ljava/lang/String;)Lcom/alexvanyo/composelife/ui/settings/SettingsCategory;",
      slugVal :: rest =>
    match Jvm.runJvmRes navFragBaseHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
        (Jvm.initJvmState [(0, slugVal)] .null () st.jvmHeap) with
    | some (res, endSt) =>
      .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
    | none => .inr none
  | _, _, _, _ => .inr none

private def navFragHooks : Jvm.JvmHooks NavFragExt Unit :=
  { navFragBaseHooks with stepInvokeStatic := navFragStepInvokeStatic }

private def initNavFragSt (slots : List (Nat × NavFragVal))
    (jh : Jvm.JvmHeap NavFragExt := {}) : NavFragState :=
  Jvm.initJvmState slots .null () jh

/-- `ComposeLifeNavigationKt.toUrlSlug` maps every `SettingsCategory` singleton to its canonical URL slug. -/
theorem composeLifeNavigationKt_toUrlSlug_equiv (cat : SettingsCategoryModel) :
    ∃ endSt,
      Jvm.runJvmRes navFragHooks 40 ComposeLifeNavigationKt_toUrlSlug_prog
        (initNavFragSt [(0, .ext (.settingsCategory cat))]) =
        some (.str (navFragExpectedSlug cat), endSt) := by
  cases cat <;> jvm_prove

/-- `ComposeLifeNavigationKt.settingsCategoryFromUrlSlug` parses every canonical URL slug back to its
    `SettingsCategory` singleton via JVM `String.hashCode()` + `lookupswitch` + `String.equals`. -/
theorem composeLifeNavigationKt_settingsCategoryFromUrlSlug_valid_equiv (cat : SettingsCategoryModel) :
    ∃ endSt,
      Jvm.runJvmRes navFragHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
        (initNavFragSt [(0, .str (navFragExpectedSlug cat))]) =
        some (.ext (.settingsCategory cat), endSt) := by
  cases cat <;> jvm_prove

/-- `ComposeLifeNavigationKt.settingsCategoryFromUrlSlug` returns `null` for unrecognized slugs. -/
theorem composeLifeNavigationKt_settingsCategoryFromUrlSlug_unknown_equiv :
    (∃ endSt,
      Jvm.runJvmRes navFragHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
        (initNavFragSt [(0, .str "")]) = some (.null, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes navFragHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
        (initNavFragSt [(0, .str "unknown")]) = some (.null, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes navFragHooks 40 ComposeLifeNavigationKt_settingsCategoryFromUrlSlug_prog
        (initNavFragSt [(0, .str "Algorithm")]) = some (.null, endSt)) := by
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-- `ComposeLifeNavigationKt.toBrowserFragment` maps every `BackstackEntry<ComposeLifeNavigation>` variant
    to its browser fragment string, executing lifted `toUrlSlug` for `FullscreenSettingsDetail`. -/
theorem composeLifeNavigationKt_toBrowserFragment_equiv
    (cat : SettingsCategoryModel) (settingId deserId : Nat) :
    (let jh0 : Jvm.JvmHeap NavFragExt :=
      { objects := #[.instance navFragClsBackstackEntry [("value", .ext .cellUniverse), ("previous", .null)]] }
     ∃ endSt,
      Jvm.runJvmRes navFragHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (initNavFragSt [(0, .heapRef 0)] jh0) = some (.str "", endSt)) ∧
    (let jh0 : Jvm.JvmHeap NavFragExt :=
      { objects := #[
          .instance navFragClsBackstackEntry [("value", .heapRef 1), ("previous", .null)],
          .instance navFragClsList [("settingsCategory", .ext (.settingsCategory cat))]] }
     ∃ endSt,
      Jvm.runJvmRes navFragHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (initNavFragSt [(0, .heapRef 0)] jh0) = some (.str "settings", endSt)) ∧
    (let jh0 : Jvm.JvmHeap NavFragExt :=
      { objects := #[
          .instance navFragClsBackstackEntry [("value", .heapRef 1), ("previous", .null)],
          .instance navFragClsDetail
            [("settingsCategory", .ext (.settingsCategory cat)), ("settingToScrollTo", .ext (.setting settingId))]] }
     ∃ endSt,
      Jvm.runJvmRes navFragHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (initNavFragSt [(0, .heapRef 0)] jh0) =
        some (.str ("settings/" ++ navFragExpectedSlug cat), endSt)) ∧
    (let jh0 : Jvm.JvmHeap NavFragExt :=
      { objects := #[
          .instance navFragClsBackstackEntry [("value", .heapRef 1), ("previous", .null)],
          .instance navFragClsDeser [("deserializationResult", .ext (.deserResult deserId))]] }
     ∃ endSt,
      Jvm.runJvmRes navFragHooks 50 ComposeLifeNavigationKt_toBrowserFragment_prog
        (initNavFragSt [(0, .heapRef 0)] jh0) = some (.str "deserialization-info", endSt)) := by
  cases cat <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-- `ComposeLifeNavigationKt.parseComposeLifeBrowserFragment` normalizes empty/root fragments
    (`""`, `"#"`, `"/"`, `"#/"`) to a single-entry `[CellUniverse]` backstack. -/
theorem composeLifeNavigationKt_parseComposeLifeBrowserFragment_root_equiv :
    ∀ frag ∈ ["", "#", "/", "#/"],
      ∃ endSt,
        Jvm.runJvmRes navFragHooks 100 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
          (initNavFragSt [(0, .str frag)]) =
          some (.ext (.entryList [1]), endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext .cellUniverse) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "previous" = some .null := by
  intro frag hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> jvm_prove

/-- `ComposeLifeNavigationKt.parseComposeLifeBrowserFragment` parses `"settings"` (with optional `#`/`/` wrappers)
    to `[CellUniverse, FullscreenSettingsList(Algorithm)]` linked via `previous`. -/
theorem composeLifeNavigationKt_parseComposeLifeBrowserFragment_settings_equiv :
    ∀ frag ∈ ["settings", "#settings", "#/settings", "#/settings/"],
      ∃ endSt,
        Jvm.runJvmRes navFragHooks 100 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
          (initNavFragSt [(0, .str frag)]) =
          some (.heapRef 5, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 5) "arr" = some (.heapRef 4) ∧
        endSt.jvmHeap.get? 4 =
          some (.objArray navFragClsBackstackEntry #[.heapRef 1, .heapRef 2]) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext .cellUniverse) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "previous" = some .null ∧
        endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.heapRef 3) ∧
        endSt.jvmHeap.readField? (.heapRef 2) "previous" = some (.heapRef 1) ∧
        endSt.jvmHeap.readField? (.heapRef 3) "settingsCategory" = some (.ext (.settingsCategory .algorithm)) := by
  intro frag hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> jvm_prove

/-- `ComposeLifeNavigationKt.parseComposeLifeBrowserFragment` parses `"settings/<slug>"` and
    `"#/settings/<slug>/"` for every `SettingsCategoryModel` (executing lifted `settingsCategoryFromUrlSlug`)
    into `[CellUniverse, FullscreenSettingsList(cat), FullscreenSettingsDetail(cat, null)]`. -/
theorem composeLifeNavigationKt_parseComposeLifeBrowserFragment_detail_equiv (cat : SettingsCategoryModel) :
    ∀ frag ∈ ["settings/" ++ navFragExpectedSlug cat, "#/settings/" ++ navFragExpectedSlug cat ++ "/"],
      ∃ endSt,
        Jvm.runJvmRes navFragHooks 140 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
          (initNavFragSt [(0, .str frag)]) =
          some (.heapRef 7, endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 7) "arr" = some (.heapRef 6) ∧
        endSt.jvmHeap.get? 6 =
          some (.objArray navFragClsBackstackEntry #[.heapRef 1, .heapRef 2, .heapRef 4]) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "value" = some (.ext .cellUniverse) ∧
        endSt.jvmHeap.readField? (.heapRef 1) "previous" = some .null ∧
        endSt.jvmHeap.readField? (.heapRef 2) "value" = some (.heapRef 3) ∧
        endSt.jvmHeap.readField? (.heapRef 2) "previous" = some (.heapRef 1) ∧
        endSt.jvmHeap.readField? (.heapRef 3) "settingsCategory" = some (.ext (.settingsCategory cat)) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "value" = some (.heapRef 5) ∧
        endSt.jvmHeap.readField? (.heapRef 4) "previous" = some (.heapRef 2) ∧
        endSt.jvmHeap.readField? (.heapRef 5) "settingsCategory" = some (.ext (.settingsCategory cat)) ∧
        endSt.jvmHeap.readField? (.heapRef 5) "settingToScrollTo" = some .null := by
  cases cat <;>
  · intro frag hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;> jvm_prove

/-- `ComposeLifeNavigationKt.parseComposeLifeBrowserFragment` returns `null` for invalid or
    unrecognized fragments (including unknown `settings/<slug>` categories and `deserialization-info`). -/
theorem composeLifeNavigationKt_parseComposeLifeBrowserFragment_invalid_equiv :
    ∀ frag ∈ ["settings/unknown", "#settings/invalid", "deserialization-info", "unknown"],
      ∃ endSt,
        Jvm.runJvmRes navFragHooks 100 ComposeLifeNavigationKt_parseComposeLifeBrowserFragment_prog
          (initNavFragSt [(0, .str frag)]) = some (.null, endSt) := by
  intro frag hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl <;> jvm_prove

end UiApp.KotlinJvmVerification
