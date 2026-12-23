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
import ComposeLife.ExternalDeps.Model

namespace ExternalDeps.JvmVerification

export Jvm (JvmInstr)
export ComposeLife.ExternalDeps.Model (
  packIntPair
  unpackHighI32
  unpackLowI32
  packFloatPair
  unpackHighF32
  unpackLowF32
)

def packIntOffset (x y : Int32) : UInt64 :=
  (x.toUInt32.toUInt64 <<< 32) ||| y.toUInt32.toUInt64

def unpackIntOffsetX (packed : UInt64) : Int32 :=
  (packed >>> 32).toUInt32.toInt32

def unpackIntOffsetY (packed : UInt64) : Int32 :=
  packed.toUInt32.toInt32

end ExternalDeps.JvmVerification
