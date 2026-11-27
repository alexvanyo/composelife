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

import models.HashLifeBridgeModel
import proofs.HashLifeBridgeModelProofs

namespace Algorithm.KotlinModel

theorem unpackIntOffsetX_pack (x y : UInt32) :
    unpackIntOffsetX (packIntOffset x y) = x :=
  unpackIntOffsetX_pack_Impl x y

theorem unpackIntOffsetY_pack (x y : UInt32) :
    unpackIntOffsetY (packIntOffset x y) = y :=
  unpackIntOffsetY_pack_Impl x y

theorem hashLifeOffsetBy_zero (x y : UInt32) :
    hashLifeOffsetBy (packIntOffset x y) (packIntOffset 0 0) = packIntOffset x y :=
  hashLifeOffsetBy_zero_Impl x y

theorem hashLifeOffsetBy_assoc (a b c : UInt64) :
    hashLifeOffsetBy (hashLifeOffsetBy a b) c = hashLifeOffsetBy a (hashLifeOffsetBy b c) :=
  hashLifeOffsetBy_assoc_Impl a b c

theorem leafContainsAll_nil (leaf : UInt64) (maskAt : UInt32 → UInt32 → UInt64) :
    leafContainsAll leaf maskAt [] = true :=
  leafContainsAll_nil_Impl leaf maskAt

end Algorithm.KotlinModel
