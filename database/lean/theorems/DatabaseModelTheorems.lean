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

import models.DatabaseModel
import proofs.DatabaseModelProofs

namespace Database
open Database.Model

theorem cellStateIdAdapter_roundTrip (id : CellStateIdModel) :
    decodeCellStateId (encodeCellStateId id) = id :=
  cellStateIdAdapter_roundTrip_Impl id

theorem cellStateIdAdapter_decode_encode (raw : UInt64) :
    encodeCellStateId (decodeCellStateId raw) = raw :=
  cellStateIdAdapter_decode_encode_Impl raw

theorem patternCollectionIdAdapter_roundTrip (id : PatternCollectionIdModel) :
    decodePatternCollectionId (encodePatternCollectionId id) = id :=
  patternCollectionIdAdapter_roundTrip_Impl id

theorem patternCollectionIdAdapter_decode_encode (raw : UInt64) :
    encodePatternCollectionId (decodePatternCollectionId raw) = raw :=
  patternCollectionIdAdapter_decode_encode_Impl raw

theorem instantAdapter_roundTrip {Inst : Type} (parse : String → Inst) (format : Inst → String)
    (hinv : ∀ t, parse (format t) = t) (t : Inst) :
    decodeInstant parse (encodeInstant format t) = t :=
  instantAdapter_roundTrip_Impl parse format hinv t

theorem upsertCellState_none_inserts_fresh_id (db : DatabaseState)
    (name desc ext ser serFile : Option String) (gen : UInt64) (auto : Bool)
    (pcId : Option PatternCollectionIdModel) :
    let res := upsertCellState db none name desc ext ser serFile gen auto pcId
    res.1 = ⟨db.nextCellStateId⟩ ∧
    res.2.cellStates.length = db.cellStates.length + 1 ∧
    res.2.nextCellStateId = db.nextCellStateId + 1 :=
  upsertCellState_none_inserts_fresh_id_Impl db name desc ext ser serFile gen auto pcId

theorem upsertCellState_some_preserves_id_and_length (db : DatabaseState)
    (existingId : CellStateIdModel)
    (name desc ext ser serFile : Option String) (gen : UInt64) (auto : Bool)
    (pcId : Option PatternCollectionIdModel) :
    let res := upsertCellState db (some existingId) name desc ext ser serFile gen auto pcId
    res.1 = existingId ∧
    res.2.cellStates.length = db.cellStates.length ∧
    res.2.nextCellStateId = db.nextCellStateId :=
  upsertCellState_some_preserves_id_and_length_Impl db existingId name desc ext ser serFile gen auto pcId

theorem deleteCellState_removes_id (db : DatabaseState) (id : CellStateIdModel) :
    ∀ r ∈ (deleteCellState db id).cellStates, r.id ≠ id :=
  deleteCellState_removes_id_Impl db id

theorem insertPatternCollection_returns_fresh_id (db : DatabaseState)
    (url : String) (okTs errTs msg : Option String) :
    let res := insertPatternCollection db url okTs errTs msg
    res.1 = ⟨db.nextPatternCollectionId⟩ ∧
    res.2.patternCollections.length = db.patternCollections.length + 1 ∧
    res.2.nextPatternCollectionId = db.nextPatternCollectionId + 1 :=
  insertPatternCollection_returns_fresh_id_Impl db url okTs errTs msg

theorem updatePatternCollection_preserves_length (db : DatabaseState)
    (id : PatternCollectionIdModel) (url : String) (okTs errTs msg : Option String) :
    (updatePatternCollection db id url okTs errTs msg).patternCollections.length =
      db.patternCollections.length :=
  updatePatternCollection_preserves_length_Impl db id url okTs errTs msg

theorem deletePatternCollection_removes_id (db : DatabaseState) (id : PatternCollectionIdModel) :
    ∀ r ∈ (deletePatternCollection db id).patternCollections, r.id ≠ id :=
  deletePatternCollection_removes_id_Impl db id

end Database
