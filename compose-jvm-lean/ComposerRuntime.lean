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

namespace ComposeJvm.Compose

/-- Hierarchical slot-table group identifier: list of `(childOrdinal, groupKey)` from innermost to outermost.
Keying groups by full path prevents sibling calls to the same `@Composable` (same `Int32` key) from colliding. -/
abbrev GroupPath := List (Nat × Int32)

/-- Kind of active Compose group frame on the runtime group stack. -/
inductive GroupKind where
  | restart
  | replace
  | movable
  deriving DecidableEq, Repr, Inhabited

/-- Model of a Compose group stored in the slot table, parameterized by slot value type `Val`. -/
structure GroupEntry (Val : Type) where
  path : GroupPath
  key : Int32
  dataKey? : Option Val := none
  slots : List Val := []
  defaultsSlots : List Val := []
  dirty : Bool := false
  defaultsDirty : Bool := false
  reads : List Nat := []
  defaultsReads : List Nat := []
  restartClosure? : Option Val := none
  deriving Repr, Inhabited

/-- Active group frame maintained while executing a `@Composable` function body. -/
structure ActiveGroupFrame where
  path : GroupPath
  key : Int32
  kind : GroupKind := .restart
  cursor : Nat := 0
  nextChildOrdinal : Nat := 0
  savedCursor : Nat := 0
  savedNextChildOrdinal : Nat := 0
  lastReadIdx? : Option Nat := none
  inDefaults : Bool := false
  skipped : Bool := false
  prevInserting : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Compose slot table + active group cursor + snapshot `MutableState` cell store. -/
structure ComposerModel (Val : Type) where
  inserting : Bool := true
  groups : List (GroupEntry Val) := []
  groupStack : List ActiveGroupFrame := []
  topChildOrdinal : Nat := 0
  stateCells : List (Nat × Val) := []
  nextStateId : Nat := 0
  traceEnabled : Bool := false
  deriving Repr, Inhabited

def ComposerModel.initial {Val : Type} (inserting : Bool := true) : ComposerModel Val :=
  { inserting := inserting }

private def beqInt32 (a b : Int32) : Bool :=
  Nat.beq a.toBitVec.toNat b.toBitVec.toNat

private def beqGroupPath : GroupPath → GroupPath → Bool
  | [], [] => true
  | (o1, k1) :: r1, (o2, k2) :: r2 =>
    Nat.beq o1 o2 && beqInt32 k1 k2 && beqGroupPath r1 r2
  | _, _ => false

private def appendGroup {Val : Type} (entry : GroupEntry Val) :
    List (GroupEntry Val) → List (GroupEntry Val)
  | [] => [entry]
  | g :: gs => g :: appendGroup entry gs

private def isGroupPathSuffix (suffix : GroupPath) : GroupPath → Bool
  | [] => beqGroupPath suffix []
  | p@(_ :: rest) =>
    if beqGroupPath suffix p then true else isGroupPathSuffix suffix rest

private def filterOutSubtree {Val : Type} (oldPath : GroupPath) :
    List (GroupEntry Val) → List (GroupEntry Val)
  | [] => []
  | entry :: rest =>
    if isGroupPathSuffix oldPath entry.path then filterOutSubtree oldPath rest
    else entry :: filterOutSubtree oldPath rest

private def findSlotGroup? {Val : Type} (ord : Nat) (parentPath : GroupPath) :
    List (GroupEntry Val) → Option (GroupEntry Val)
  | [] => none
  | g :: gs =>
    match g.path with
    | (o, _) :: rest =>
      if Nat.beq o ord && beqGroupPath rest parentPath then some g
      else findSlotGroup? ord parentPath gs
    | [] => findSlotGroup? ord parentPath gs

private def isUnderTrailingChild (parentPath : GroupPath) (minOrd : Nat) : GroupPath → Bool
  | [] => false
  | (o, k) :: rest =>
    if beqGroupPath rest parentPath then
      !(o == 0 && beqInt32 k (-127 : Int32)) && Nat.ble minOrd o
    else isUnderTrailingChild parentPath minOrd rest

private def pruneTrailingChildren {Val : Type} (parentPath : GroupPath) (minOrd : Nat) :
    List (GroupEntry Val) → List (GroupEntry Val)
  | [] => []
  | g :: gs =>
    if isUnderTrailingChild parentPath minOrd g.path then pruneTrailingChildren parentPath minOrd gs
    else g :: pruneTrailingChildren parentPath minOrd gs

private def enterSlotGroup {Val : Type} (ord : Nat) (parentPath : GroupPath) (k : Int32)
    (beqVal : Val → Val → Bool) (dataKey? : Option Val) (groups : List (GroupEntry Val)) :
    Bool × List (GroupEntry Val) :=
  match findSlotGroup? ord parentPath groups with
  | some g =>
    let sameKey := beqInt32 g.key k
    let sameData :=
      match g.dataKey?, dataKey? with
      | none, none => true
      | some a, some b => beqVal a b
      | _, _ => false
    if sameKey && sameData then (true, groups)
    else
      (false, appendGroup { path := (ord, k) :: parentPath, key := k, dataKey? := dataKey? }
        (filterOutSubtree g.path groups))
  | none =>
    (false, appendGroup { path := (ord, k) :: parentPath, key := k, dataKey? := dataKey? } groups)

private def enterSlotGroupWith? {Val : Type} (ord : Nat) (parentPath : GroupPath) (k : Int32)
    (beqVal? : Val → Val → Option Bool) (dataKey? : Option Val) (groups : List (GroupEntry Val)) :
    Option (Bool × List (GroupEntry Val)) :=
  match findSlotGroup? ord parentPath groups with
  | some g =>
    let sameKey := beqInt32 g.key k
    let sameData? : Option Bool :=
      match g.dataKey?, dataKey? with
      | none, none => some true
      | some a, some b => beqVal? a b
      | _, _ => some false
    sameData?.map fun sameData =>
      if sameKey && sameData then (true, groups)
      else
        (false, appendGroup { path := (ord, k) :: parentPath, key := k, dataKey? := dataKey? }
          (filterOutSubtree g.path groups))
  | none =>
    some (false, appendGroup { path := (ord, k) :: parentPath, key := k, dataKey? := dataKey? } groups)

private def updateGroup {Val : Type} (p : GroupPath) (f : GroupEntry Val → GroupEntry Val) :
    List (GroupEntry Val) → List (GroupEntry Val)
  | [] => []
  | g :: gs => if beqGroupPath g.path p then f g :: gs else g :: updateGroup p f gs

private def findGroup? {Val : Type} (p : GroupPath) : List (GroupEntry Val) → Option (GroupEntry Val)
  | [] => none
  | g :: gs => if beqGroupPath g.path p then some g else findGroup? p gs

private def allocChildPath {Val : Type} (m : ComposerModel Val) (key : Int32) :
    Nat × GroupPath × GroupPath × ComposerModel Val :=
  match m.groupStack with
  | parent :: rest =>
    let ord := parent.nextChildOrdinal
    let parent' := { parent with nextChildOrdinal := ord + 1 }
    let basePath := if parent.inDefaults then (0, (-127 : Int32)) :: parent.path else parent.path
    let childPath := (ord, key) :: basePath
    (ord, basePath, childPath, { m with groupStack := parent' :: rest })
  | [] =>
    let ord := m.topChildOrdinal
    let childPath := [(ord, key)]
    (ord, [], childPath, { m with topChildOrdinal := ord + 1 })

/-- Enter a restart group (`Composer.startRestartGroup`).
If no prior matching group exists at `(ord, parentPath)`, prunes any conflicting key at that slot ordinal
and enters inserting mode until the matching `endRestartGroup`. -/
def startRestartGroup {Val : Type} (m : ComposerModel Val) (key : Int32) : ComposerModel Val :=
  let (ord, parentPath, childPath, m1) := allocChildPath m key
  let (reused, groups') := enterSlotGroup ord parentPath key (fun _ _ => false) none m1.groups
  let frame : ActiveGroupFrame :=
    { path := childPath, key := key, kind := .restart, cursor := 0, prevInserting := m1.inserting }
  { m1 with inserting := m1.inserting || !reused, groups := groups', groupStack := frame :: m1.groupStack }

/-- Enter a replace group (`Composer.startReplaceGroup`).
If a different branch key occupied this slot ordinal on a prior pass, it and all its descendant groups are pruned
and inserting mode is entered for the new branch until the matching `endReplaceGroup`. -/
def startReplaceGroup {Val : Type} (beqVal : Val → Val → Bool) (m : ComposerModel Val) (key : Int32) :
    ComposerModel Val :=
  let (ord, parentPath, childPath, m1) := allocChildPath m key
  let (reused, groups') := enterSlotGroup ord parentPath key beqVal none m1.groups
  let frame : ActiveGroupFrame :=
    { path := childPath, key := key, kind := .replace, cursor := 0, prevInserting := m1.inserting }
  { m1 with inserting := m1.inserting || !reused, groups := groups', groupStack := frame :: m1.groupStack }

/-- Exit a replace group (`Composer.endReplaceGroup`). Fails closed (`none`) if unbalanced. -/
def endReplaceGroup {Val : Type} (m : ComposerModel Val) : Option (ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    if f.kind == .replace then
      let groups' := if f.skipped then m.groups else pruneTrailingChildren f.path f.nextChildOrdinal m.groups
      some { m with inserting := f.prevInserting, groups := groups', groupStack := rest }
    else none
  | [] => none

/-- Fail-closed `Composer.startMovableGroup`: returns `none` if comparing `dataKey` against the
prior slot entry's `dataKey` yields `none` (unmodeled equality or ambiguous lambda identity).
Enters inserting mode whenever creating or replacing a group. -/
def startMovableGroupWith? {Val : Type} (beqVal? : Val → Val → Option Bool) (m : ComposerModel Val)
    (key : Int32) (dataKey : Val) : Option (ComposerModel Val) :=
  let (ord, parentPath, childPath, m1) := allocChildPath m key
  (enterSlotGroupWith? ord parentPath key beqVal? (some dataKey) m1.groups).map fun (reused, groups') =>
    let frame : ActiveGroupFrame :=
      { path := childPath, key := key, kind := .movable, cursor := 0, prevInserting := m1.inserting }
    { m1 with inserting := m1.inserting || !reused, groups := groups', groupStack := frame :: m1.groupStack }

/-- Enter a movable group (`Composer.startMovableGroup`).
If either the key or `dataKey` changed since the prior pass, it and all its descendant groups are pruned
and inserting mode is entered for the new branch until the matching `endMovableGroup`. -/
def startMovableGroup {Val : Type} (beqVal : Val → Val → Bool) (m : ComposerModel Val)
    (key : Int32) (dataKey : Val) : ComposerModel Val :=
  let (ord, parentPath, childPath, m1) := allocChildPath m key
  let (reused, groups') := enterSlotGroup ord parentPath key beqVal (some dataKey) m1.groups
  let frame : ActiveGroupFrame :=
    { path := childPath, key := key, kind := .movable, cursor := 0, prevInserting := m1.inserting }
  { m1 with inserting := m1.inserting || !reused, groups := groups', groupStack := frame :: m1.groupStack }

/-- Exit a movable group (`Composer.endMovableGroup`). Fails closed (`none`) if unbalanced. -/
def endMovableGroup {Val : Type} (m : ComposerModel Val) : Option (ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    if f.kind == .movable then
      let groups' := if f.skipped then m.groups else pruneTrailingChildren f.path f.nextChildOrdinal m.groups
      some { m with inserting := f.prevInserting, groups := groups', groupStack := rest }
    else none
  | [] => none

/-- Current group entry on top of the active stack, if any. -/
def currentGroup? {Val : Type} (m : ComposerModel Val) : Option (GroupEntry Val) :=
  match m.groupStack with
  | f :: _ => findGroup? f.path m.groups
  | [] => none

/-- Whether the currently active group frame is in the defaults sub-phase. -/
def inDefaultsPhase {Val : Type} (m : ComposerModel Val) : Bool :=
  match m.groupStack with
  | f :: _ => f.inDefaults
  | [] => false

/-- Compute `Composer.shouldExecute(parametersChanged, flags)` matching AndroidX `GapComposer`/`LinkComposer`:
fails closed (`none`) outside an active group; when not inserting, returns `parametersChanged || g.dirty`
(independent of `flags & 1`, which in AndroidX only governs pausable-composition callback checks while inserting/reusing). -/
def shouldExecute? {Val : Type} (m : ComposerModel Val) (parametersChanged : Bool) (_flags : Int32) :
    Option Bool :=
  match currentGroup? m with
  | some g => some (m.inserting || parametersChanged || g.dirty)
  | none => none

/-- Fail-closed `Composer.startDefaults`: isolates the defaults sub-phase's slots (`defaultsSlots`) and
    child-group namespace (`(0, -127) :: f.path`) from the body's `cursor` and `nextChildOrdinal`,
    returning `none` if no active group frame is open or already inside defaults. -/
def startDefaults? {Val : Type} (m : ComposerModel Val) : Option (ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    if f.inDefaults then none
    else
      some {
        m with
        groupStack := {
          f with
          savedCursor := f.cursor
          savedNextChildOrdinal := f.nextChildOrdinal
          cursor := 0
          nextChildOrdinal := 0
          lastReadIdx? := none
          inDefaults := true
        } :: rest
      }
  | [] => none

/-- Enter defaults sub-phase (`Composer.startDefaults`). -/
def startDefaults {Val : Type} (m : ComposerModel Val) : ComposerModel Val :=
  (startDefaults? m).getD m

/-- Query `Composer.getDefaultsInvalid`. True on initial insert or when a state read during defaults changed. -/
def getDefaultsInvalid {Val : Type} (m : ComposerModel Val) : Bool :=
  m.inserting || ((currentGroup? m).map (·.defaultsDirty)).getD false

/-- Fail-closed `Composer.endDefaults`: restores the parent body's `cursor` and `nextChildOrdinal` so
    skipping defaults during recomposition never misaligns body slots or child ordinals.
    Returns `none` if no active group frame is open or not in defaults. -/
def endDefaults? {Val : Type} (m : ComposerModel Val) : Option (ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    if f.inDefaults then
      let defaultsParent : GroupPath := (0, (-127 : Int32)) :: f.path
      let groups0 := if f.skipped then m.groups else pruneTrailingChildren defaultsParent f.nextChildOrdinal m.groups
      let groups' := updateGroup f.path (fun g => { g with defaultsDirty := false }) groups0
      some {
        m with
        groups := groups'
        groupStack := {
          f with
          cursor := f.savedCursor
          nextChildOrdinal := f.savedNextChildOrdinal
          savedCursor := 0
          savedNextChildOrdinal := 0
          lastReadIdx? := none
          inDefaults := false
          skipped := false
        } :: rest
      }
    else none
  | [] => none

/-- Leave defaults sub-phase (`Composer.endDefaults`), clearing `defaultsDirty` on the active group. -/
def endDefaults {Val : Type} (m : ComposerModel Val) : ComposerModel Val :=
  (endDefaults? m).getD m

/-- Fail-closed `Composer.skipToGroupEnd`: returns `none` if no active group frame is open. -/
def skipToGroupEnd? {Val : Type} (m : ComposerModel Val) : Option (ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    some { m with groupStack := { f with skipped := true } :: rest }
  | [] => none

/-- Skip remaining composition in defaults or body (`Composer.skipToGroupEnd`). -/
def skipToGroupEnd {Val : Type} (m : ComposerModel Val) : ComposerModel Val :=
  (skipToGroupEnd? m).getD m

/-- Fail-closed `Composer.endRestartGroup`: returns `none` if the active stack is empty or not a restart group. -/
def endRestartGroup? {Val : Type} (m : ComposerModel Val) : Option (GroupPath × ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    if f.kind == .restart then
      let groups0 := if f.skipped then m.groups else pruneTrailingChildren f.path f.nextChildOrdinal m.groups
      let groups' := updateGroup f.path (fun g => { g with dirty := false }) groups0
      some (f.path, { m with inserting := f.prevInserting, groups := groups', groupStack := rest })
    else none
  | [] => none

/-- Exit current restart group (`Composer.endRestartGroup`) and return `(groupPath?, updatedComposer)`. -/
def endRestartGroup {Val : Type} (m : ComposerModel Val) : Option GroupPath × ComposerModel Val :=
  match endRestartGroup? m with
  | some (p, m') => (some p, m')
  | none => (none, m)

/-- Attach restart closure to a group (`ScopeUpdateScope.updateScope`). -/
def setGroupRestartClosure {Val : Type} (m : ComposerModel Val) (path : GroupPath) (closure : Val) :
    ComposerModel Val :=
  { m with groups := updateGroup path (fun g => { g with restartClosure? := some closure }) m.groups }

private def updateSlotChanged? {Val : Type} (beqVal? : Val → Val → Option Bool)
    (newVal : Val) : List Val → Nat → Option (Bool × List Val)
  | [], 0 => some (true, [newVal])
  | [], _ + 1 => none
  | oldVal :: rest, 0 =>
    (beqVal? oldVal newVal).map fun eq => (!eq, newVal :: rest)
  | x :: rest, n + 1 =>
    (updateSlotChanged? beqVal? newVal rest n).map fun (ch, rest') => (ch, x :: rest')

private def setOrAppendSlot? {Val : Type} (val : Val) : List Val → Nat → Option (List Val)
  | [], 0 => some [val]
  | [], _ + 1 => none
  | _ :: rest, 0 => some (val :: rest)
  | x :: rest, n + 1 => (setOrAppendSlot? val rest n).map (x :: ·)

private def updateGroup? {Val : Type} (p : GroupPath) (f : GroupEntry Val → Option (GroupEntry Val)) :
    List (GroupEntry Val) → Option (List (GroupEntry Val))
  | [] => none
  | g :: gs =>
    if beqGroupPath g.path p then (f g).map (· :: gs)
    else (updateGroup? p f gs).map (g :: ·)

private def checkChangedSlotInGroups? {Val : Type} (beqVal? : Val → Val → Option Bool)
    (p : GroupPath) (inDefaults : Bool) (cursor : Nat) (newVal : Val) :
    List (GroupEntry Val) → Option (Bool × List (GroupEntry Val))
  | [] => none
  | g :: gs =>
    if beqGroupPath g.path p then
      let curSlots := if inDefaults then g.defaultsSlots else g.slots
      (updateSlotChanged? beqVal? newVal curSlots cursor).map fun (changed, slots') =>
        let g' := if inDefaults then { g with defaultsSlots := slots' } else { g with slots := slots' }
        (changed, g' :: gs)
    else
      (checkChangedSlotInGroups? beqVal? p inDefaults cursor newVal gs).map fun (ch, gs') => (ch, g :: gs')

/-- Fail-closed `checkChangedSlotWith?`: returns `none` if no active group frame is open, the group is missing,
    `slots.length < cursor`, or `beqVal?` cannot soundly decide equality (`none`).
    When `m.inserting = true`, always writes the new value and reports `changed = true` (matching AndroidX). -/
def checkChangedSlotWith? {Val : Type} (beqVal? : Val → Val → Option Bool)
    (m : ComposerModel Val) (newVal : Val) : Option (Bool × ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    if m.inserting then
      (updateGroup? f.path
        (fun g =>
          let curSlots := if f.inDefaults then g.defaultsSlots else g.slots
          (setOrAppendSlot? newVal curSlots f.cursor).map fun slots' =>
            if f.inDefaults then { g with defaultsSlots := slots' } else { g with slots := slots' })
        m.groups).map fun groups' =>
          let f' := { f with cursor := f.cursor + 1, lastReadIdx? := none }
          (true, { m with groups := groups', groupStack := f' :: rest })
    else
      (checkChangedSlotInGroups? beqVal? f.path f.inDefaults f.cursor newVal m.groups).map fun (changed, groups') =>
        let f' := { f with cursor := f.cursor + 1, lastReadIdx? := none }
        (changed, { m with groups := groups', groupStack := f' :: rest })
  | [] => none

/-- Fail-closed `checkChangedSlot?`: returns `none` if no active group frame is open, the group is missing,
    or `slots.length < cursor`. -/
def checkChangedSlot? {Val : Type} [Inhabited Val] (beqVal : Val → Val → Bool)
    (m : ComposerModel Val) (newVal : Val) : Option (Bool × ComposerModel Val) :=
  checkChangedSlotWith? (fun a b => some (beqVal a b)) m newVal

/-- Check and update a `changed`/`changedInstance` slot; returns `(hasChanged, updatedComposer)`. -/
def checkChangedSlot {Val : Type} [Inhabited Val] (beqVal : Val → Val → Bool)
    (m : ComposerModel Val) (newVal : Val) : Bool × ComposerModel Val :=
  (checkChangedSlot? beqVal m newVal).getD (true, m)

/-- Fail-closed `readRememberSlot`: returns `none` if no active group frame or entry exists.
    Returns `some none` (`Composer.Empty`) whenever `m.inserting = true`. -/
def readRememberSlot? {Val : Type} (m : ComposerModel Val) : Option (Option Val × ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    match findGroup? f.path m.groups with
    | some g =>
      let idx := f.cursor
      let curSlots := if f.inDefaults then g.defaultsSlots else g.slots
      let val? := if m.inserting then none else curSlots[idx]?
      let f' := { f with cursor := idx + 1, lastReadIdx? := some idx }
      some (val?, { m with groupStack := f' :: rest })
    | none => none
  | [] => none

/-- Read current remember slot (`Composer.rememberedValue`), returning `none` when uninitialized (`Composer.Empty`). -/
def readRememberSlot {Val : Type} (m : ComposerModel Val) : Option Val × ComposerModel Val :=
  (readRememberSlot? m).getD (none, m)

/-- Fail-closed `writeRememberSlot`: returns `none` if no active group frame or pending `readRememberSlot`. -/
def writeRememberSlot? {Val : Type} (m : ComposerModel Val) (val : Val) : Option (ComposerModel Val) :=
  match m.groupStack with
  | f :: rest =>
    match f.lastReadIdx? with
    | some idx =>
      (updateGroup? f.path
        (fun g =>
          let curSlots := if f.inDefaults then g.defaultsSlots else g.slots
          (setOrAppendSlot? val curSlots idx).map fun slots' =>
            if f.inDefaults then { g with defaultsSlots := slots' } else { g with slots := slots' })
        m.groups).map fun groups' =>
          { m with groups := groups', groupStack := { f with lastReadIdx? := none } :: rest }
    | none => none
  | [] => none

/-- Update the slot most recently read by `readRememberSlot` (`Composer.updateRememberedValue`). -/
def writeRememberSlot {Val : Type} (m : ComposerModel Val) (val : Val) : ComposerModel Val :=
  (writeRememberSlot? m val).getD m

/-- Allocate a new snapshot `MutableState` cell (`SnapshotStateKt.mutableStateOf$default`). -/
def allocMutableState {Val : Type} (m : ComposerModel Val) (initial : Val) : Nat × ComposerModel Val :=
  let stateId := m.nextStateId
  let cells' := (stateId, initial) :: m.stateCells
  (stateId, { m with stateCells := cells', nextStateId := stateId + 1 })

private def recordReadInActiveGroups {Val : Type} (stateId : Nat) :
    List ActiveGroupFrame → List (GroupEntry Val) → List (GroupEntry Val)
  | [], gs => gs
  | f :: fs, gs =>
    let gs' := updateGroup f.path
      (fun g =>
        let reads' := if stateId ∈ g.reads then g.reads else stateId :: g.reads
        let defReads' :=
          if f.inDefaults && !(stateId ∈ g.defaultsReads) then stateId :: g.defaultsReads
          else g.defaultsReads
        { g with reads := reads', defaultsReads := defReads' }) gs
    recordReadInActiveGroups stateId fs gs'

/-- Read `MutableState.getValue`, recording a snapshot read dependency in active groups. -/
def readMutableState {Val : Type} (m : ComposerModel Val) (stateId : Nat) :
    Option (Val × ComposerModel Val) :=
  match m.stateCells.find? (fun (id, _) => id == stateId) with
  | some (_, v) =>
    let groups' := recordReadInActiveGroups stateId m.groupStack m.groups
    some (v, { m with groups := groups' })
  | none => none

/-- Write `MutableState.setValue`, marking reader groups dirty (and defaultsDirty if read in defaults)
when structurally changed. -/
def writeMutableState {Val : Type} (beqVal : Val → Val → Bool)
    (m : ComposerModel Val) (stateId : Nat) (newVal : Val) : Option (ComposerModel Val) :=
  match m.stateCells.find? (fun (id, _) => id == stateId) with
  | some (_, oldVal) =>
    if beqVal oldVal newVal then some m
    else
      let cells' := m.stateCells.map fun (id, v) => if id == stateId then (id, newVal) else (id, v)
      let groups' := m.groups.map fun g =>
        let dirty' := g.dirty || (stateId ∈ g.reads)
        let defDirty' := g.defaultsDirty || (stateId ∈ g.defaultsReads)
        { g with dirty := dirty', defaultsDirty := defDirty' }
      some { m with stateCells := cells', groups := groups' }
  | none => none

/-- Prepare the composer for a recomposition pass (`inserting := false`, reset stack & root child ordinal). -/
def beginRecompose {Val : Type} (m : ComposerModel Val) : ComposerModel Val :=
  { m with inserting := false, groupStack := [], topChildOrdinal := 0 }

/-- Replay the root restart closure after invalidation, if registered. -/
def rootRestartClosure? {Val : Type} (m : ComposerModel Val) : Option Val :=
  m.groups.findSome? (·.restartClosure?)

/-- Mirror AndroidX Compose `RecomposeScopeImplKt.updateChangedFlags`:
maps each 2-bit `(high, low)` parameter slot as `00 -> 00`, `01 -> 01`, `10 -> 01`, `11 -> 11`
while preserving all other bits (including the force-recompose bit 0 and static bits). -/
def updateChangedFlags (flags : UInt32) : UInt32 :=
  let lowMask : UInt32 := 0x12492492
  let highMask : UInt32 := 0x24924924
  let lowBits := flags &&& lowMask
  let highBits := flags &&& highMask
  (flags &&& (~~~(lowMask ||| highMask))) ||| lowBits ||| (highBits >>> 1) ||| ((lowBits <<< 1) &&& highBits)

end ComposeJvm.Compose
