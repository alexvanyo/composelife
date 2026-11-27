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

import models.SerializerBridgeModel
import proofs.SerializerBridgeModelProofs

namespace Algorithm.KotlinModel

theorem codePointToCharModel_bmp (cp : UInt32) (h : cp ≤ 65535) :
    codePointToCharModel cp = cp :=
  codePointToCharModel_bmp_Impl cp h

theorem codePointToCharModel_nonBmp (cp : UInt32) (h : 65535 < cp) :
    codePointToCharModel cp = 65533 :=
  codePointToCharModel_nonBmp_Impl cp h

theorem offsetFromLeanCellKey_roundtrip (off : UInt64) :
    offsetFromLeanCellKey (leanCellKeyFromOffset off) = off :=
  offsetFromLeanCellKey_roundtrip_Impl off

theorem leanCellKeyFromOffset_roundtrip (key : UInt64) :
    leanCellKeyFromOffset (offsetFromLeanCellKey key) = key :=
  leanCellKeyFromOffset_roundtrip_Impl key

end Algorithm.KotlinModel
