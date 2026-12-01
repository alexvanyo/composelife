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

import SessionValue.Basic
import SessionValue.StateMachine

namespace SessionValue.HolderModel

/-- Pure model of `MutableList.removeStaleUpdates(info)`: drops the leading prefix of
`(expected, newValue)` pairs whose `newValue` does not belong to `info`'s current local session. -/
def removeStaleUpdates {α : Type} (info : LocalSessionInfo) :
    List (SessionValue α × SessionValue α) → List (SessionValue α × SessionValue α)
  | [] => []
  | p :: ps =>
    if info.isCurrentSessionUpdate p.2 then p :: ps
    else removeStaleUpdates info ps

/-- Pure model of `MappedSessionValueHolder` wrapping a holder with `(to, from)`. -/
def mappedSessionValue {α β : Type} (sv : SessionValue α) (toFn : α → β) : SessionValue β :=
  sv.map toFn

/-- Pure model of `MappedSessionValueHolder.setValue(value, valueId)`. -/
def mappedSetValueInput {α β : Type} (fromFn : β → α) (v : β) (valueId : Uuid) : α × Uuid :=
  (fromFn v, valueId)

/-- Pure model of `SessionValueHolderImpl.Companion.serializer`'s `convertFromSurrogate` lambda:
reconstructs `State` from the serialized surrogate fields in exact order
`(upstreamSessionIdBeforeLocalSession, upstreamSessionValue, localSessionId, localSessionValue)`. -/
def convertFromSurrogate {α : Type} (upBefore : Uuid) (upVal : SessionValue α)
    (locId : Uuid) (locVal : Option (SessionValue α)) : State α :=
  ⟨upBefore, upVal, locId, locVal⟩

end SessionValue.HolderModel
