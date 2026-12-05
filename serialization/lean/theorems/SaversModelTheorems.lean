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

import models.SaversModel
import proofs.SaversModelProofs

namespace Serialization.Theorems

open Serialization.Model

theorem sealedEnumSaver_roundtrip {T : Type} (se : SealedEnumModel T) (x : T)
    (h : se.values[se.ordinalOf x]? = some x) :
    restoreSealedEnum se (saveSealedEnum se x) = some x :=
  sealedEnumSaver_roundtrip_Impl se x h

theorem kSerializerSaver_roundtrip {T C S : Type}
    (encode : T → C → S) (decode : S → C → T) (cfg : C) (x : T)
    (h : decode (encode x cfg) cfg = x) :
    restoreWithSerializer decode cfg (saveWithSerializer encode cfg x) = x :=
  kSerializerSaver_roundtrip_Impl encode decode cfg x h

theorem resolveSavedStateConfig_default {C : Type} (defaultCfg cfg : C) (mask : UInt32)
    (h : (mask &&& 1) ≠ 0) :
    resolveSavedStateConfig defaultCfg cfg mask = defaultCfg :=
  resolveSavedStateConfig_default_Impl defaultCfg cfg mask h

theorem resolveSavedStateConfig_explicit {C : Type} (defaultCfg cfg : C) (mask : UInt32)
    (h : (mask &&& 1) = 0) :
    resolveSavedStateConfig defaultCfg cfg mask = cfg :=
  resolveSavedStateConfig_explicit_Impl defaultCfg cfg mask h

theorem uuidSaver_roundtrip {U : Type} (fmt : U → String) (parse : String → U) (u : U)
    (h : parse (fmt u) = u) :
    restoreUuid parse (saveUuid fmt u) = u :=
  uuidSaver_roundtrip_Impl fmt parse u h

end Serialization.Theorems
