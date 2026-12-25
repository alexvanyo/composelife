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

namespace Serialization.Model

/-- Pure model of a `SealedEnum<T>` providing `values` and `ordinalOf`. -/
structure SealedEnumModel (T : Type) where
  values : List T
  ordinalOf : T → Nat

/-- Pure model of `sealedEnumSaver`'s save lambda: maps a value to its ordinal. -/
def saveSealedEnum {T : Type} (se : SealedEnumModel T) (x : T) : Nat :=
  se.ordinalOf x

/-- Pure model of `sealedEnumSaver`'s restore lambda: looks up an ordinal in `values`. -/
def restoreSealedEnum {T : Type} (se : SealedEnumModel T) (ord : Nat) : Option T :=
  se.values[ord]?

/-- Pure model of `KSerializer.saver`'s save lambda. -/
def saveWithSerializer {T C S : Type} (encode : T → C → S) (cfg : C) (x : T) : S :=
  encode x cfg

/-- Pure model of `KSerializer.saver`'s restore lambda. -/
def restoreWithSerializer {T C S : Type} (decode : S → C → T) (cfg : C) (saved : S) : T :=
  decode saved cfg

/-- Pure model of `KSerializer.saver`'s default-argument bitmask (`mask &&& 1 != 0 → DEFAULT`). -/
def resolveSavedStateConfig {C : Type} (defaultCfg cfg : C) (mask : UInt32) : C :=
  if (mask &&& 1) != 0 then defaultCfg else cfg

/-- Pure model of `uuidSaver`'s save/restore pair. -/
def saveUuid {U : Type} (fmt : U → String) (u : U) : String :=
  fmt u

def restoreUuid {U : Type} (parse : String → U) (s : String) : U :=
  parse s

end Serialization.Model
