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

import models.DataModel

namespace Data
open Data.Model
open ComposeLife.Algorithm.Model
open Database.Model
open Updatable.Model

private theorem lookupFileContent_writeFile_self (files : List FileEntry)
    (relPath content : String) (nowMs : Nat) :
    lookupFileContent (writeFile files relPath content nowMs) relPath = some content := by
  simp [lookupFileContent, writeFile]

private theorem lookupFileContent_writeFile_ne (files : List FileEntry)
    (p q content : String) (nowMs : Nat) (hne : p ≠ q) :
    lookupFileContent (writeFile files p content nowMs) q = lookupFileContent files q := by
  unfold lookupFileContent writeFile
  have hbeq : (p == q) = false := beq_false_of_ne hne
  simp only [List.find?_cons, hbeq, Option.map]
  induction files with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.filter_cons]
    by_cases hfp : f.relPath = p
    · simp only [hfp, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hbeq]
      exact ih
    · have hne_fp : (f.relPath != p) = true := by
        simp [bne_iff_ne, hfp]
      simp only [hne_fp, ↓reduceIte, List.find?_cons]
      cases hq : (f.relPath == q)
      · exact ih
      · rfl

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      simpa using ih

private theorem lookupFileContent_isSome_writeFile (files : List FileEntry)
    (p q content : String) (nowMs : Nat)
    (h : (lookupFileContent files q).isSome = true) :
    (lookupFileContent (writeFile files p content nowMs) q).isSome = true := by
  by_cases hpq : p = q
  · subst hpq
    simp [lookupFileContent_writeFile_self]
  · rw [lookupFileContent_writeFile_ne files p q content nowMs hpq]
    exact h

theorem autosave_then_getAutosaved_roundtrip_Impl
    (serialize : CellGrid → String) (deserialize : String → Option CellGrid)
    (hRt : ∀ cells, deserialize (serialize cells) = some cells)
    (nowMs : Nat) (s : DataStoreState) (scs : SaveableCellStateModel)
    (hNew : scs.cellStateMetadata.id = none) :
    let (savedId, s1) := autosaveCellState serialize nowMs s scs
    getAutosavedCellState deserialize s1 = some {
      cellState := scs.cellState
      cellStateMetadata := {
        id := some savedId
        name := scs.cellStateMetadata.name
        description := scs.cellStateMetadata.description
        generation := scs.cellStateMetadata.generation
        wasAutosaved := true
        patternCollectionId := none
      }
    } := by
  simp only [autosaveCellState, getAutosavedCellState, hNew]
  have hAuto := Database.Model.upsert_then_getAutosaved s.db
    scs.cellStateMetadata.name scs.cellStateMetadata.description (some "rle") none
    (some (autosavedFileRelPath s.nextUuid)) scs.cellStateMetadata.generation none
  dsimp only at hAuto ⊢
  rw [hAuto, getLast?_append_singleton]
  simp [convertRowToSaveable, lookupFileContent_writeFile_self, hRt]

theorem prune_preserves_referenced_autosaved_files_Impl
    (nowMs maxAgeMs : Nat) (s : DataStoreState)
    (row : CellStateRow) (relPath : String)
    (hRow : row ∈ Database.Model.getAutosavedCellStates s.db)
    (hFile : row.serializedCellStateFile = some relPath)
    (hExists : (lookupFileContent s.files relPath).isSome = true) :
    (lookupFileContent (pruneUnusedAutosavedCellStates nowMs maxAgeMs s).files relPath).isSome = true := by
  unfold lookupFileContent at hExists ⊢
  unfold pruneUnusedAutosavedCellStates
  cases hFind : s.files.find? (fun f => f.relPath == relPath) with
  | none =>
    rw [hFind] at hExists
    simp at hExists
  | some f =>
    have hMem : f ∈ s.files := List.mem_of_find?_eq_some hFind
    have hEqBool := List.find?_some hFind
    have hEq : f.relPath = relPath := beq_iff_eq.mp hEqBool
    have hKeep : f ∈ s.files.filter (fun g =>
        ((Database.Model.getAutosavedCellStates s.db).filterMap (·.serializedCellStateFile)).contains g.relPath ||
        !(nowMs - g.lastModifiedMs > maxAgeMs)) := by
      rw [List.mem_filter]
      refine ⟨hMem, ?_⟩
      simp only [hEq, Bool.or_eq_true, List.contains_iff_mem, List.mem_filterMap]
      exact Or.inl ⟨row, hRow, hFile⟩
    cases hFind2 : (s.files.filter (fun g =>
        ((Database.Model.getAutosavedCellStates s.db).filterMap (·.serializedCellStateFile)).contains g.relPath ||
        !(nowMs - g.lastModifiedMs > maxAgeMs))).find? (fun g => g.relPath == relPath) with
    | some _ => rfl
    | none =>
      rw [List.find?_eq_none] at hFind2
      have hFalse := hFind2 f hKeep
      simp [hEq] at hFalse

theorem observe_increments_powerable_pushes_Impl (s : DataStoreState) :
    let (_, s') := observePatternCollections s
    activePushCount s'.powerable = activePushCount s.powerable + 1 ∧
    s'.powerable.tickPending = true := by
  simp only [observePatternCollections, pressBegin, activePushCount, pruneCompleted,
    List.filter_append]
  have hidem : ∀ ps : List PushEntry,
      (ps.filter (fun p => !p.isCompleted)).filter (fun p => !p.isCompleted) =
        ps.filter (fun p => !p.isCompleted) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.filter] at ih ⊢
      cases h : p.isCompleted <;> simp [h, ih]
  simp [hidem]

theorem syncBegin_then_syncFinish_clears_synchronizing_Impl (s : DataStoreState) :
    let s1 := syncBegin s
    let s2 := syncFinish s1
    s2.synchronizingIds = [] ∧
    ∀ rows, s.collectionsState = .success rows →
      collections s2 = .success (rows.map fun r => {
        id := r.id
        sourceUrl := r.sourceUrl
        lastSuccessfulSync := r.lastSuccessfulSync
        lastUnsuccessfulSync := r.lastUnsuccessfulSync
        syncFailureMessage := r.syncFailureMessage
        isSynchronizing := false
      }) := by
  refine ⟨rfl, ?_⟩
  intro rows hSucc
  simp [syncBegin, syncFinish, collections, hSucc]

theorem dataStoreInvariant_init_Impl :
    DataStoreInvariant {} := by
  refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
  intro row hMem
  simp [Database.Model.getAutosavedCellStates] at hMem

theorem dataStoreInvariant_autosave_Impl
    (serialize : CellGrid → String) (nowMs : Nat) (s : DataStoreState)
    (scs : SaveableCellStateModel) (hNew : scs.cellStateMetadata.id = none)
    (hInv : DataStoreInvariant s) :
    DataStoreInvariant (autosaveCellState serialize nowMs s scs).2 := by
  rcases hInv with ⟨hPow, hFiles⟩
  refine ⟨hPow, ?_⟩
  simp only [autosaveCellState, hNew]
  have hAuto := Database.Model.upsert_then_getAutosaved s.db
    scs.cellStateMetadata.name scs.cellStateMetadata.description (some "rle") none
    (some (autosavedFileRelPath s.nextUuid)) scs.cellStateMetadata.generation none
  dsimp only at hAuto ⊢
  rw [hAuto]
  intro row hMem relPath hFile
  rcases List.mem_append.mp hMem with hOld | hSingle
  · exact lookupFileContent_isSome_writeFile s.files (autosavedFileRelPath s.nextUuid) relPath
      (serialize scs.cellState) nowMs (hFiles row hOld relPath hFile)
  · simp only [List.mem_singleton] at hSingle
    subst hSingle
    simp only at hFile
    injection hFile with hEq
    subst hEq
    simp [lookupFileContent_writeFile_self]

theorem dataStoreInvariant_prune_Impl (nowMs maxAgeMs : Nat) (s : DataStoreState)
    (hInv : DataStoreInvariant s) :
    DataStoreInvariant (pruneUnusedAutosavedCellStates nowMs maxAgeMs s) := by
  rcases hInv with ⟨hPow, hFiles⟩
  refine ⟨hPow, ?_⟩
  intro row hMem relPath hFile
  exact prune_preserves_referenced_autosaved_files_Impl nowMs maxAgeMs s row relPath hMem hFile
    (hFiles row hMem relPath hFile)

end Data
