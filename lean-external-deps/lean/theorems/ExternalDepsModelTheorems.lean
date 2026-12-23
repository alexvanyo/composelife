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

import proofs.ExternalDepsModelProofs

namespace ExternalDeps.Model

open ComposeLife.ExternalDeps.Model

theorem packIntPair_unpack_roundtrip (hi lo : UInt32) :
    unpackHighI32 (packIntPair hi lo) = hi ∧
    unpackLowI32 (packIntPair hi lo) = lo :=
  packIntPair_unpack_roundtrip_Impl hi lo

theorem packIntPair_repack (p : UInt64) :
    packIntPair (unpackHighI32 p) (unpackLowI32 p) = p :=
  packIntPair_repack_Impl p

theorem intOffsetPlus_comm (a b : UInt64) :
    intOffsetPlus a b = intOffsetPlus b a :=
  intOffsetPlus_comm_Impl a b

theorem intOffsetPlus_minus_cancel (a b : UInt64) :
    intOffsetMinus (intOffsetPlus a b) b = a :=
  intOffsetPlus_minus_cancel_Impl a b

theorem intOffsetUnaryMinus_involutive (a : UInt64) :
    intOffsetUnaryMinus (intOffsetUnaryMinus a) = a :=
  intOffsetUnaryMinus_involutive_Impl a

theorem layoutDirection_ordinal_roundtrip (d : LayoutDirectionModel) :
    LayoutDirectionModel.ofOrdinal? d.ordinal = some d :=
  layoutDirection_ordinal_roundtrip_Impl d

end ExternalDeps.Model
