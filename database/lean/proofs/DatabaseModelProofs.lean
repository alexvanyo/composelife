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

namespace Database
open Database.Model

theorem cellStateIdAdapter_roundTrip_Impl (id : CellStateIdModel) :
    decodeCellStateId (encodeCellStateId id) = id := by
  cases id; rfl

theorem cellStateIdAdapter_decode_encode_Impl (raw : UInt64) :
    encodeCellStateId (decodeCellStateId raw) = raw := rfl

theorem patternCollectionIdAdapter_roundTrip_Impl (id : PatternCollectionIdModel) :
    decodePatternCollectionId (encodePatternCollectionId id) = id := by
  cases id; rfl

theorem patternCollectionIdAdapter_decode_encode_Impl (raw : UInt64) :
    encodePatternCollectionId (decodePatternCollectionId raw) = raw := rfl

theorem instantAdapter_roundTrip_Impl {Inst : Type} (parse : String → Inst) (format : Inst → String)
    (hinv : ∀ t, parse (format t) = t) (t : Inst) :
    decodeInstant parse (encodeInstant format t) = t :=
  hinv t

theorem upsertCellState_none_inserts_fresh_id_Impl (db : DatabaseState)
    (name desc ext ser serFile : Option String) (gen : UInt64) (auto : Bool)
    (pcId : Option PatternCollectionIdModel) :
    let res := upsertCellState db none name desc ext ser serFile gen auto pcId
    res.1 = ⟨db.nextCellStateId⟩ ∧
    res.2.cellStates.length = db.cellStates.length + 1 ∧
    res.2.nextCellStateId = db.nextCellStateId + 1 := by
  simp [upsertCellState]

theorem upsertCellState_some_preserves_id_and_length_Impl (db : DatabaseState)
    (existingId : CellStateIdModel)
    (name desc ext ser serFile : Option String) (gen : UInt64) (auto : Bool)
    (pcId : Option PatternCollectionIdModel) :
    let res := upsertCellState db (some existingId) name desc ext ser serFile gen auto pcId
    res.1 = existingId ∧
    res.2.cellStates.length = db.cellStates.length ∧
    res.2.nextCellStateId = db.nextCellStateId := by
  simp [upsertCellState]

theorem deleteCellState_removes_id_Impl (db : DatabaseState) (id : CellStateIdModel) :
    ∀ r ∈ (deleteCellState db id).cellStates, r.id ≠ id := by
  intro r hr
  simp only [deleteCellState, List.mem_filter, bne_iff_ne, ne_eq] at hr
  exact hr.2

theorem insertPatternCollection_returns_fresh_id_Impl (db : DatabaseState)
    (url : String) (okTs errTs msg : Option String) :
    let res := insertPatternCollection db url okTs errTs msg
    res.1 = ⟨db.nextPatternCollectionId⟩ ∧
    res.2.patternCollections.length = db.patternCollections.length + 1 ∧
    res.2.nextPatternCollectionId = db.nextPatternCollectionId + 1 := by
  simp [insertPatternCollection]

theorem updatePatternCollection_preserves_length_Impl (db : DatabaseState)
    (id : PatternCollectionIdModel) (url : String) (okTs errTs msg : Option String) :
    (updatePatternCollection db id url okTs errTs msg).patternCollections.length =
      db.patternCollections.length := by
  simp [updatePatternCollection]

theorem deletePatternCollection_removes_id_Impl (db : DatabaseState) (id : PatternCollectionIdModel) :
    ∀ r ∈ (deletePatternCollection db id).patternCollections, r.id ≠ id := by
  intro r hr
  simp only [deletePatternCollection, List.mem_filter, bne_iff_ne, ne_eq] at hr
  exact hr.2

end Database
