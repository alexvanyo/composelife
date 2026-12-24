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

import Jvm.Proofs
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.BridgeHookUtil

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode

/-- Auxiliary heap state for `FlatHashLifeArena` field, constructor, and query delegate proofs. -/
structure FhafHeap where
  containsCellLoopFn : Nat → UInt32 → UInt64 → UInt64 → UInt32 → Bool := fun _ _ _ _ _ => false
  cellCursorStartFn : UInt32 → UInt32 → UInt32 → Jvm.JvmVal Empty := fun _ _ _ => .null
  deriving Inhabited

abbrev FhafVal := Jvm.JvmVal Empty
abbrev FhafState := Jvm.JvmState Empty FhafHeap
abbrev fhafArenaCls : String := "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"

/-- Initial JVM state at `pc = 0` for `FlatHashLifeArena` field/init/query proofs. -/
def fhafInitState (slots : List (Nat × FhafVal)) (hp : FhafHeap := {})
    (jh : Jvm.JvmHeap Empty := {}) : FhafState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Sign-extending JVM `B` field narrowing (JVMS §6.5 `putfield`). -/
def fhafNarrowByte (x : UInt32) : UInt32 :=
  UInt32.ofBitVec ((x.toBitVec.setWidth 8).signExtend 32)

/-- Field lookup predicate for a `FlatHashLifeArena` instance's field list. -/
def fhafHasField (fields : List (String × FhafVal)) (field : String) (v : FhafVal) : Prop :=
  (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v

/-- Updated JVM heap after storing `v` into `field` on the `FlatHashLifeArena` at `addr`. -/
def fhafSetField (jh : Jvm.JvmHeap Empty) (addr : Nat) (fields : List (String × FhafVal))
    (field : String) (v : FhafVal) : Jvm.JvmHeap Empty :=
  jh.set addr (.instance fhafArenaCls ((field, v) :: fields.filter (fun (f, _) => f != field)))

/-- Constructor arguments for `FlatHashLifeArena.<init>`. -/
structure FhafInitArgs where
  l4Nw : Nat
  l4Ne : Nat
  l4Sw : Nat
  l4Se : Nat
  l4StepRes : Nat
  l4HasRes : Nat
  l4Buckets : Nat
  l4Next : Nat
  l4Count : UInt32
  l4Mask : UInt32
  cellNw : Nat
  cellNe : Nat
  cellSw : Nat
  cellSe : Nat
  cellLevel : Nat
  cellPop : Nat
  cellStepRes : Nat
  cellBuckets : Nat
  cellNext : Nat
  cellCount : UInt32
  cellMask : UInt32
  remapL4 : Nat
  remapCell : Nat
  overflow : UInt32

/-- Parameter slot list for `FlatHashLifeArena.<init>`. -/
def fhafInitSlots (addr : Nat) (a : FhafInitArgs) : List (Nat × FhafVal) :=
  [ (0, .heapRef addr), (1, .heapRef a.l4Nw), (2, .heapRef a.l4Ne), (3, .heapRef a.l4Sw)
  , (4, .heapRef a.l4Se), (5, .heapRef a.l4StepRes), (6, .heapRef a.l4HasRes)
  , (7, .heapRef a.l4Buckets), (8, .heapRef a.l4Next), (9, .i32 a.l4Count), (10, .i32 a.l4Mask)
  , (11, .heapRef a.cellNw), (12, .heapRef a.cellNe), (13, .heapRef a.cellSw)
  , (14, .heapRef a.cellSe), (15, .heapRef a.cellLevel), (16, .heapRef a.cellPop)
  , (17, .heapRef a.cellStepRes), (18, .heapRef a.cellBuckets), (19, .heapRef a.cellNext)
  , (20, .i32 a.cellCount), (21, .i32 a.cellMask), (22, .heapRef a.remapL4)
  , (23, .heapRef a.remapCell), (24, .i32 a.overflow) ]

/-- Instance field list stored by `FlatHashLifeArena.<init>` on a freshly allocated instance. -/
def fhafArenaInitFields (a : FhafInitArgs) : List (String × FhafVal) :=
  [ ("overflow", .i32 (fhafNarrowByte a.overflow)), ("remapCell", .heapRef a.remapCell)
  , ("remapL4", .heapRef a.remapL4), ("cellMask", .i32 a.cellMask), ("cellCount", .i32 a.cellCount)
  , ("cellNext", .heapRef a.cellNext), ("cellBuckets", .heapRef a.cellBuckets)
  , ("cellStepRes", .heapRef a.cellStepRes), ("cellPop", .heapRef a.cellPop)
  , ("cellLevel", .heapRef a.cellLevel), ("cellSe", .heapRef a.cellSe)
  , ("cellSw", .heapRef a.cellSw), ("cellNe", .heapRef a.cellNe), ("cellNw", .heapRef a.cellNw)
  , ("l4Mask", .i32 a.l4Mask), ("l4Count", .i32 a.l4Count), ("l4Next", .heapRef a.l4Next)
  , ("l4Buckets", .heapRef a.l4Buckets), ("l4HasRes", .heapRef a.l4HasRes)
  , ("l4StepRes", .heapRef a.l4StepRes), ("l4Se", .heapRef a.l4Se), ("l4Sw", .heapRef a.l4Sw)
  , ("l4Ne", .heapRef a.l4Ne), ("l4Nw", .heapRef a.l4Nw) ]

private def fhafStepInvokeStatic (st : FhafState) (cls method desc : String)
    (args : List FhafVal) : Option (Option FhafVal × Jvm.JvmHeap Empty × FhafHeap) :=
  match cls, method, desc, args with
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
    "f_Algorithm_FlatHashLifeArena_containsCellLoop-emIk1Uc",
    "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;IJJI)Z",
    [.heapRef addr, .i32 nodeId, .i64 rx, .i64 ry, .i32 fuel] =>
    some (some (.i32 (if st.heap.containsCellLoopFn addr nodeId rx ry fuel then 1 else 0)),
      st.jvmHeap, st.heap)
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt",
    "f_Algorithm_FlatHashLifeArena_cellCursorStart___redArg-OzbTU-A",
    "(III)Ljava/lang/Object;", [.i32 rootId, .i32 ox, .i32 oy] =>
    some (some (st.heap.cellCursorStartFn rootId ox oy), st.jvmHeap, st.heap)
  | _, _, _, _ => none

private def fhafBaseHooks : Jvm.JvmHooks Empty FhafHeap :=
  mkSimpleHooks (invokeStatic := fhafStepInvokeStatic)

private def fhafStepInvokeSpecial (st : FhafState) (cls method desc : String)
    (args : List FhafVal) : Option (Option FhafVal × Jvm.JvmHeap Empty × FhafHeap) :=
  match cls, method, desc, args with
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", "<init>",
    "([J[J[J[J[J[B[I[III[I[I[I[I[B[J[I[I[III[I[IB)V",
    [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14,
     v15, v16, v17, v18, v19, v20, v21, v22, v23, v24] =>
    let initSt := fhafInitState
      [ (0, v0), (1, v1), (2, v2), (3, v3), (4, v4), (5, v5), (6, v6), (7, v7), (8, v8)
      , (9, v9), (10, v10), (11, v11), (12, v12), (13, v13), (14, v14), (15, v15)
      , (16, v16), (17, v17), (18, v18), (19, v19), (20, v20), (21, v21), (22, v22)
      , (23, v23), (24, v24) ] st.heap st.jvmHeap
    match Jvm.runJvmRes fhafBaseHooks 132 FlatHashLifeArena_init_prog initSt with
    | some (.unit, endSt) => some (none, endSt.jvmHeap, endSt.heap)
    | _ => none
  | _, _, _, _ => none

/-- JVM hooks for `FlatHashLifeArena` field/init/query proofs. -/
def fhafHooks : Jvm.JvmHooks Empty FhafHeap :=
  mkSimpleHooks (invokeSpecial := fhafStepInvokeSpecial) (invokeStatic := fhafStepInvokeStatic)

/-! ### Generic Stepping and Heap Helpers -/

private theorem fhaf_heap_set_set {h : Jvm.JvmHeap Empty} {addr : Nat}
    {o1 o2 : Jvm.HeapObj Empty} : (h.set addr o1).set addr o2 = h.set addr o2 := by
  rcases h with ⟨objs, statics⟩; simp only [Jvm.JvmHeap.set]
  by_cases hlt : addr < objs.size
  · simp only [hlt, ↓reduceDIte, Array.size_set]; congr 1; apply Array.ext
    · simp
    · intro i h1 h2; by_cases hi : addr = i; · subst hi; simp
      · simp
  · simp [hlt]

private theorem fhaf_heap_set_self_eq {h : Jvm.JvmHeap Empty} {addr : Nat}
    {o : Jvm.HeapObj Empty} (hget : h.get? addr = some o) : h.set addr o = h := by
  rcases h with ⟨objs, statics⟩
  have hlt : addr < objs.size := Jvm.jvmHeap_get?_some_lt hget
  have hel : objs[addr] = o := by
    simp only [Jvm.JvmHeap.get?, Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget; exact hget
  simp only [Jvm.JvmHeap.set, hlt, ↓reduceDIte]; congr 1; apply Array.ext
  · simp
  · intro i h1 h2; by_cases hi : addr = i; · subst hi; simp [hel]
    · rw [Array.getElem_set_ne (h := hi)]

private theorem fhaf_stepInstr_putfield (hooks : Jvm.JvmHooks Empty FhafHeap)
    {pc addr : Nat} {cls field desc objCls : String} {v : FhafVal}
    {rest : List FhafVal} {locs : Nat → FhafVal} {jh : Jvm.JvmHeap Empty} {hp : FhafHeap}
    {fields : List (String × FhafVal)}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (objCls == cls || hooks.isSubtypeOf objCls cls) = true) :
    Jvm.stepInstr hooks (.putfield cls field desc) ⟨pc, v :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs,
        jh.set addr (.instance objCls
          ((field, Jvm.narrowForFieldDesc desc v) :: fields.filter (fun (f, _) => f != field))),
        hp⟩) := by
  rcases jh with ⟨⟨objs⟩, statics⟩
  have hlt : addr < objs.length := Jvm.jvmHeap_get?_some_lt hget
  have hget' : objs[addr]? = some (.instance objCls fields) := by simpa [Jvm.JvmHeap.get?] using hget
  have hupd := Jvm.updateInstanceFieldInList_of_getElem?_eq_some hooks.isSubtypeOf cls field
    (Jvm.narrowForFieldDesc desc v) hget' hsub
  unfold Jvm.stepInstr; dsimp only; rw [hupd]; simp [Jvm.JvmHeap.set, hlt, Array.set]

private theorem fhaf_step_aload (hooks : Jvm.JvmHooks Empty FhafHeap)
    {f pc slot : Nat} {prog rest : List Jvm.JvmInstr} {stk : List FhafVal}
    {locs : Nat → FhafVal} {jh : Jvm.JvmHeap Empty} {hp : FhafHeap} {v : FhafVal}
    (hloc : locs slot = v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.aload slot :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) (by unfold Jvm.stepInstr; dsimp only; rw [hloc]) rfl

private theorem fhaf_step_iload (hooks : Jvm.JvmHooks Empty FhafHeap)
    {f pc slot : Nat} {prog rest : List Jvm.JvmInstr} {stk : List FhafVal}
    {locs : Nat → FhafVal} {jh : Jvm.JvmHeap Empty} {hp : FhafHeap} {v : FhafVal}
    (hloc : locs slot = v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.iload slot :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) (by unfold Jvm.stepInstr; dsimp only; rw [hloc]) rfl

private theorem fhaf_step_lload (hooks : Jvm.JvmHooks Empty FhafHeap)
    {f pc slot : Nat} {prog rest : List Jvm.JvmInstr} {stk : List FhafVal}
    {locs : Nat → FhafVal} {jh : Jvm.JvmHeap Empty} {hp : FhafHeap} {v : FhafVal}
    (hloc : locs slot = v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.lload slot :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) (by unfold Jvm.stepInstr; dsimp only; rw [hloc]) rfl

private theorem fhaf_step_checkNotNull (hooks : Jvm.JvmHooks Empty FhafHeap)
    {f pc slot : Nat} {name : String} {prog rest : List Jvm.JvmInstr}
    {locs : Nat → FhafVal} {jh : Jvm.JvmHeap Empty} {hp : FhafHeap} {v : FhafVal}
    (hloc : locs slot = v) (hnn : v.isNull = false) :
    Jvm.runJvmResFast hooks (f + 3) prog pc
      (.aload slot :: .ldcStr name :: .invokestatic "kotlin/jvm/internal/Intrinsics"
        "checkNotNullParameter" "(Ljava/lang/Object;Ljava/lang/String;)V" :: rest)
      ⟨pc, [], locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 3) rest ⟨pc + 3, [], locs, jh, hp⟩ := by
  rw [show f + 3 = (f + 2) + 1 by omega, fhaf_step_aload hooks hloc,
    show f + 2 = (f + 1) + 1 by omega, Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) rfl rfl]
  exact Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) (by
    change (if v.isNull then Sum.inr none else Sum.inl (some (⟨pc + 1 + 1 + 1, [], locs, jh, hp⟩ : FhafState))) = _
    rw [hnn]; rfl) rfl

private theorem fhaf_step_putfield_set_ref (hooks : Jvm.JvmHooks Empty FhafHeap)
    {f pc slot addr : Nat} {field desc : String} {prog rest : List Jvm.JvmInstr}
    {locs : Nat → FhafVal} {jh0 : Jvm.JvmHeap Empty} {hp : FhafHeap}
    {initFields fields : List (String × FhafVal)} {v : FhafVal}
    (h0 : locs 0 = .heapRef addr) (hloc : locs slot = v)
    (hget0 : jh0.get? addr = some (.instance fhafArenaCls initFields))
    (hvn : Jvm.narrowForFieldDesc desc v = v := by rfl)
    (hfilt : fields.filter (fun (fn, _) => fn != field) = fields := by rfl) :
    Jvm.runJvmResFast hooks (f + 3) prog pc
      (.aload 0 :: .aload slot :: .putfield fhafArenaCls field desc :: rest)
      ⟨pc, [], locs, jh0.set addr (.instance fhafArenaCls fields), hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 3) rest
        ⟨pc + 3, [], locs, jh0.set addr (.instance fhafArenaCls ((field, v) :: fields)), hp⟩ := by
  rw [show f + 3 = (f + 2) + 1 by omega, fhaf_step_aload hooks h0,
    show f + 2 = (f + 1) + 1 by omega, fhaf_step_aload hooks hloc]
  have hget : (jh0.set addr (.instance fhafArenaCls fields)).get? addr =
      some (.instance fhafArenaCls fields) := Jvm.jvmHeap_get?_set_self hget0
  have hpf := fhaf_stepInstr_putfield hooks (cls := fhafArenaCls) (field := field) (desc := desc)
    (v := v) (rest := []) (locs := locs) (hp := hp) (pc := pc + 1 + 1) hget (by simp)
  rw [hvn, hfilt, fhaf_heap_set_set] at hpf
  exact Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hpf rfl

private theorem fhaf_step_putfield_set_i32 (hooks : Jvm.JvmHooks Empty FhafHeap)
    {f pc slot addr : Nat} {field desc : String} {prog rest : List Jvm.JvmInstr}
    {locs : Nat → FhafVal} {jh0 : Jvm.JvmHeap Empty} {hp : FhafHeap}
    {initFields fields : List (String × FhafVal)} {v : UInt32} (nv : FhafVal)
    (h0 : locs 0 = .heapRef addr) (hloc : locs slot = .i32 v)
    (hget0 : jh0.get? addr = some (.instance fhafArenaCls initFields))
    (hvn : Jvm.narrowForFieldDesc desc (.i32 v : FhafVal) = nv := by rfl)
    (hfilt : fields.filter (fun (fn, _) => fn != field) = fields := by rfl) :
    Jvm.runJvmResFast hooks (f + 3) prog pc
      (.aload 0 :: .iload slot :: .putfield fhafArenaCls field desc :: rest)
      ⟨pc, [], locs, jh0.set addr (.instance fhafArenaCls fields), hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 3) rest
        ⟨pc + 3, [], locs, jh0.set addr (.instance fhafArenaCls ((field, nv) :: fields)), hp⟩ := by
  rw [show f + 3 = (f + 2) + 1 by omega, fhaf_step_aload hooks h0,
    show f + 2 = (f + 1) + 1 by omega, fhaf_step_iload hooks hloc]
  have hget : (jh0.set addr (.instance fhafArenaCls fields)).get? addr =
      some (.instance fhafArenaCls fields) := Jvm.jvmHeap_get?_set_self hget0
  have hpf := fhaf_stepInstr_putfield hooks (cls := fhafArenaCls) (field := field) (desc := desc)
    (v := .i32 v) (rest := []) (locs := locs) (hp := hp) (pc := pc + 1 + 1) hget (by simp)
  rw [hvn, hfilt, fhaf_heap_set_set] at hpf
  exact Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) hpf rfl

/-! ### Generic Getter and Setter Specifications -/

private theorem fhaf_getter_spec (prog : List Jvm.JvmInstr) (field desc : String)
    (retInstr : Jvm.JvmInstr) (addr : Nat) (fields : List (String × FhafVal)) (v : FhafVal)
    (hp : FhafHeap) (jh : Jvm.JvmHeap Empty)
    (hget : jh.get? addr = some (.instance fhafArenaCls fields)) (hfield : fhafHasField fields field v)
    (hret : retInstr = .areturn ∨ retInstr = .ireturn)
    (hprog : prog = [.aload 0, .getfield fhafArenaCls field desc, retInstr] := by rfl) :
    Jvm.runJvmRes fhafHooks 4 prog (fhafInitState [(0, .heapRef addr)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef addr)] hp jh with pc := 2, stack := [v] }) := by
  subst hprog; apply Jvm.runJvmRes_of_runJvmResFast0 fhafHooks 4 _ _ _ rfl
  let st0 := fhafInitState [(0, .heapRef addr)] hp jh
  have h0 : st0.locals 0 = .heapRef addr := by
    dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  dsimp only [fhafHasField] at hfield
  show Jvm.runJvmResFast fhafHooks 4 _ 0 _ ⟨0, [], st0.locals, jh, hp⟩ = _
  rw [show (4 : Nat) = 3 + 1 by rfl, fhaf_step_aload fhafHooks h0, show (3 : Nat) = 2 + 1 by rfl,
    Jvm.runJvmResFast_step_of_stepInstr fhafHooks rfl (by simp) (by
      unfold Jvm.stepInstr; dsimp only; rw [hget]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfield]; rfl) rfl]
  rcases hret with rfl | rfl <;> rfl

private theorem fhaf_array_setter_spec (prog : List Jvm.JvmInstr) (field desc : String)
    (addr arrAddr : Nat) (fields : List (String × FhafVal)) (hp : FhafHeap) (jh : Jvm.JvmHeap Empty)
    (hget : jh.get? addr = some (.instance fhafArenaCls fields))
    (hprog : prog = [ .aload 1, .ldcStr "<set-?>",
      .invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
        "(Ljava/lang/Object;Ljava/lang/String;)V",
      .aload 0, .aload 1, .putfield fhafArenaCls field desc, .vreturn ] := by rfl)
    (hvn : Jvm.narrowForFieldDesc desc (.heapRef arrAddr : FhafVal) = .heapRef arrAddr := by rfl) :
    Jvm.runJvmRes fhafHooks 8 prog (fhafInitState [(0, .heapRef addr), (1, .heapRef arrAddr)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef addr), (1, .heapRef arrAddr)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh addr fields field (.heapRef arrAddr) }) := by
  subst hprog; apply Jvm.runJvmRes_of_runJvmResFast0 fhafHooks 8 _ _ _ rfl
  let st0 := fhafInitState [(0, .heapRef addr), (1, .heapRef arrAddr)] hp jh
  have h0 : st0.locals 0 = .heapRef addr := by
    dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h1 : st0.locals 1 = .heapRef arrAddr := by
    dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  show Jvm.runJvmResFast fhafHooks 8 _ 0 _ ⟨0, [], st0.locals, jh, hp⟩ = _
  rw [show (8 : Nat) = 5 + 3 by rfl, fhaf_step_checkNotNull fhafHooks h1 rfl,
    show (5 : Nat) = 4 + 1 by rfl, fhaf_step_aload fhafHooks h0,
    show (4 : Nat) = 3 + 1 by rfl, fhaf_step_aload fhafHooks h1]
  have hpf := fhaf_stepInstr_putfield fhafHooks (cls := fhafArenaCls) (field := field) (desc := desc)
    (v := .heapRef arrAddr) (rest := []) (locs := st0.locals) (hp := hp) (pc := 5) hget (by simp)
  rw [hvn] at hpf
  rw [show (3 : Nat) = 2 + 1 by rfl, Jvm.runJvmResFast_step_of_stepInstr fhafHooks rfl (by simp) hpf rfl]
  rfl

private theorem fhaf_prim_setter_spec (prog : List Jvm.JvmInstr) (field desc : String)
    (addr : Nat) (val : UInt32) (nv : FhafVal) (fields : List (String × FhafVal))
    (hp : FhafHeap) (jh : Jvm.JvmHeap Empty)
    (hget : jh.get? addr = some (.instance fhafArenaCls fields))
    (hvn : Jvm.narrowForFieldDesc desc (.i32 val : FhafVal) = nv := by rfl)
    (hprog : prog = [.aload 0, .iload 1, .putfield fhafArenaCls field desc, .vreturn] := by rfl) :
    Jvm.runJvmRes fhafHooks 5 prog (fhafInitState [(0, .heapRef addr), (1, .i32 val)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef addr), (1, .i32 val)] hp jh with
        pc := 3, jvmHeap := fhafSetField jh addr fields field nv }) := by
  subst hprog; apply Jvm.runJvmRes_of_runJvmResFast0 fhafHooks 5 _ _ _ rfl
  let st0 := fhafInitState [(0, .heapRef addr), (1, .i32 val)] hp jh
  have h0 : st0.locals 0 = .heapRef addr := by
    dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h1 : st0.locals 1 = .i32 val := by
    dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  show Jvm.runJvmResFast fhafHooks 5 _ 0 _ ⟨0, [], st0.locals, jh, hp⟩ = _
  rw [show (5 : Nat) = 4 + 1 by rfl, fhaf_step_aload fhafHooks h0,
    show (4 : Nat) = 3 + 1 by rfl, fhaf_step_iload fhafHooks h1]
  have hpf := fhaf_stepInstr_putfield fhafHooks (cls := fhafArenaCls) (field := field) (desc := desc)
    (v := .i32 val) (rest := []) (locs := st0.locals) (hp := hp) (pc := 2) hget (by simp)
  rw [hvn] at hpf
  rw [show (3 : Nat) = 2 + 1 by rfl, Jvm.runJvmResFast_step_of_stepInstr fhafHooks rfl (by simp) hpf rfl]
  rfl

/-! ### Constructors and Static Initializer (3 programs) -/

private theorem fhaf_init_prog_generic (hooks : Jvm.JvmHooks Empty FhafHeap)
    (addr : Nat) (a : FhafInitArgs) (hp : FhafHeap) (jh : Jvm.JvmHeap Empty)
    (hget : jh.get? addr = some (.instance fhafArenaCls []))
    (hobj : ∀ locs : Nat → FhafVal,
      hooks.stepInvokeSpecial ⟨58, [.heapRef addr], locs, jh, hp⟩ "java/lang/Object" "<init>" "()V" =
        .inl (some ⟨59, [], locs, jh, hp⟩)) :
    Jvm.runJvmRes hooks 132 FlatHashLifeArena_init_prog (fhafInitState (fhafInitSlots addr a) hp jh) =
      some (.unit, { fhafInitState (fhafInitSlots addr a) hp jh with
        pc := 131, jvmHeap := jh.set addr (.instance fhafArenaCls (fhafArenaInitFields a)) }) := by
  apply Jvm.runJvmRes_of_runJvmResFast0 hooks 132 _ _ _ rfl
  let st0 := fhafInitState (fhafInitSlots addr a) hp jh
  have hl : ∀ s : Nat, st0.locals s = (fhafInitState (fhafInitSlots addr a) hp jh).locals s := fun _ => rfl
  have h0 : st0.locals 0 = .heapRef addr := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h1 : st0.locals 1 = .heapRef a.l4Nw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h2 : st0.locals 2 = .heapRef a.l4Ne := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h3 : st0.locals 3 = .heapRef a.l4Sw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h4 : st0.locals 4 = .heapRef a.l4Se := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h5 : st0.locals 5 = .heapRef a.l4StepRes := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h6 : st0.locals 6 = .heapRef a.l4HasRes := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h7 : st0.locals 7 = .heapRef a.l4Buckets := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h8 : st0.locals 8 = .heapRef a.l4Next := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h9 : st0.locals 9 = .i32 a.l4Count := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h10 : st0.locals 10 = .i32 a.l4Mask := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h11 : st0.locals 11 = .heapRef a.cellNw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h12 : st0.locals 12 = .heapRef a.cellNe := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h13 : st0.locals 13 = .heapRef a.cellSw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h14 : st0.locals 14 = .heapRef a.cellSe := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h15 : st0.locals 15 = .heapRef a.cellLevel := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h16 : st0.locals 16 = .heapRef a.cellPop := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h17 : st0.locals 17 = .heapRef a.cellStepRes := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h18 : st0.locals 18 = .heapRef a.cellBuckets := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h19 : st0.locals 19 = .heapRef a.cellNext := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h20 : st0.locals 20 = .i32 a.cellCount := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h21 : st0.locals 21 = .i32 a.cellMask := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h22 : st0.locals 22 = .heapRef a.remapL4 := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h23 : st0.locals 23 = .heapRef a.remapCell := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h24 : st0.locals 24 = .i32 a.overflow := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  clear hl
  show Jvm.runJvmResFast hooks 132 FlatHashLifeArena_init_prog 0 FlatHashLifeArena_init_prog
    ⟨0, [], st0.locals, jh, hp⟩ = _
  unfold FlatHashLifeArena_init_prog
  rw [show (132 : Nat) = 129 + 3 by rfl, fhaf_step_checkNotNull hooks h1 rfl,
    show (129 : Nat) = 126 + 3 by rfl, fhaf_step_checkNotNull hooks h2 rfl,
    show (126 : Nat) = 123 + 3 by rfl, fhaf_step_checkNotNull hooks h3 rfl,
    show (123 : Nat) = 120 + 3 by rfl, fhaf_step_checkNotNull hooks h4 rfl,
    show (120 : Nat) = 117 + 3 by rfl, fhaf_step_checkNotNull hooks h5 rfl,
    show (117 : Nat) = 114 + 3 by rfl, fhaf_step_checkNotNull hooks h6 rfl,
    show (114 : Nat) = 111 + 3 by rfl, fhaf_step_checkNotNull hooks h7 rfl,
    show (111 : Nat) = 108 + 3 by rfl, fhaf_step_checkNotNull hooks h8 rfl,
    show (108 : Nat) = 105 + 3 by rfl, fhaf_step_checkNotNull hooks h11 rfl,
    show (105 : Nat) = 102 + 3 by rfl, fhaf_step_checkNotNull hooks h12 rfl,
    show (102 : Nat) = 99 + 3 by rfl, fhaf_step_checkNotNull hooks h13 rfl,
    show (99 : Nat) = 96 + 3 by rfl, fhaf_step_checkNotNull hooks h14 rfl,
    show (96 : Nat) = 93 + 3 by rfl, fhaf_step_checkNotNull hooks h15 rfl,
    show (93 : Nat) = 90 + 3 by rfl, fhaf_step_checkNotNull hooks h16 rfl,
    show (90 : Nat) = 87 + 3 by rfl, fhaf_step_checkNotNull hooks h17 rfl,
    show (87 : Nat) = 84 + 3 by rfl, fhaf_step_checkNotNull hooks h18 rfl,
    show (84 : Nat) = 81 + 3 by rfl, fhaf_step_checkNotNull hooks h19 rfl,
    show (81 : Nat) = 78 + 3 by rfl, fhaf_step_checkNotNull hooks h22 rfl,
    show (78 : Nat) = 75 + 3 by rfl, fhaf_step_checkNotNull hooks h23 rfl,
    show (75 : Nat) = 74 + 1 by rfl, fhaf_step_aload hooks h0,
    show (74 : Nat) = 73 + 1 by rfl, Jvm.runJvmResFast_invokespecial_step hooks (by
      simpa [Jvm.stepInvokeSpecialGeneric] using hobj st0.locals)]
  rw [← fhaf_heap_set_self_eq hget]
  rw [show (73 : Nat) = 70 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h1 hget,
    show (70 : Nat) = 67 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h2 hget,
    show (67 : Nat) = 64 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h3 hget,
    show (64 : Nat) = 61 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h4 hget,
    show (61 : Nat) = 58 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h5 hget,
    show (58 : Nat) = 55 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h6 hget,
    show (55 : Nat) = 52 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h7 hget,
    show (52 : Nat) = 49 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h8 hget,
    show (49 : Nat) = 46 + 3 by rfl, fhaf_step_putfield_set_i32 hooks (.i32 a.l4Count) h0 h9 hget,
    show (46 : Nat) = 43 + 3 by rfl, fhaf_step_putfield_set_i32 hooks (.i32 a.l4Mask) h0 h10 hget,
    show (43 : Nat) = 40 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h11 hget,
    show (40 : Nat) = 37 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h12 hget,
    show (37 : Nat) = 34 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h13 hget,
    show (34 : Nat) = 31 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h14 hget,
    show (31 : Nat) = 28 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h15 hget,
    show (28 : Nat) = 25 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h16 hget,
    show (25 : Nat) = 22 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h17 hget,
    show (22 : Nat) = 19 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h18 hget,
    show (19 : Nat) = 16 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h19 hget,
    show (16 : Nat) = 13 + 3 by rfl, fhaf_step_putfield_set_i32 hooks (.i32 a.cellCount) h0 h20 hget,
    show (13 : Nat) = 10 + 3 by rfl, fhaf_step_putfield_set_i32 hooks (.i32 a.cellMask) h0 h21 hget,
    show (10 : Nat) = 7 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h22 hget,
    show (7 : Nat) = 4 + 3 by rfl, fhaf_step_putfield_set_ref hooks h0 h23 hget,
    show (4 : Nat) = 1 + 3 by rfl, fhaf_step_putfield_set_i32 hooks (.i32 (fhafNarrowByte a.overflow)) h0 h24 hget]
  rw [fhaf_heap_set_set]; rfl

theorem FlatHashLifeArena_init_jvm_equiv
    (addr : Nat) (a : FhafInitArgs) (hp : FhafHeap) (jh : Jvm.JvmHeap Empty)
    (hget : jh.get? addr = some (.instance fhafArenaCls [])) :
    Jvm.runJvmRes fhafHooks 132 FlatHashLifeArena_init_prog (fhafInitState (fhafInitSlots addr a) hp jh) =
      some (.unit, { fhafInitState (fhafInitSlots addr a) hp jh with
        pc := 131, jvmHeap := jh.set addr (.instance fhafArenaCls (fhafArenaInitFields a)) }) :=
  fhaf_init_prog_generic fhafHooks addr a hp jh hget (fun locs => by
    dsimp only [fhafHooks, mkSimpleHooks]; rw [show countDescArgs "()V" = 0 by decide]
    simp [popArgs, fhafStepInvokeSpecial, hget])

theorem FlatHashLifeArena_init_1_jvm_equiv
    (addr : Nat) (a : FhafInitArgs) (hp : FhafHeap) (jh : Jvm.JvmHeap Empty)
    (hget : jh.get? addr = some (.instance fhafArenaCls [])) :
    Jvm.runJvmRes fhafHooks 27 FlatHashLifeArena_init_1_prog
      (fhafInitState (fhafInitSlots addr a ++ [(25, .null)]) hp jh) =
      some (.unit, { fhafInitState (fhafInitSlots addr a ++ [(25, .null)]) hp jh with
        pc := 26, jvmHeap := jh.set addr (.instance fhafArenaCls (fhafArenaInitFields a)) }) := by
  apply Jvm.runJvmRes_of_runJvmResFast0 fhafHooks 27 _ _ _ rfl
  let st0 := fhafInitState (fhafInitSlots addr a ++ [(25, .null)]) hp jh
  have hl : ∀ s : Nat, st0.locals s = (fhafInitState (fhafInitSlots addr a ++ [(25, .null)]) hp jh).locals s := fun _ => rfl
  have h0 : st0.locals 0 = .heapRef addr := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h1 : st0.locals 1 = .heapRef a.l4Nw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h2 : st0.locals 2 = .heapRef a.l4Ne := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h3 : st0.locals 3 = .heapRef a.l4Sw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h4 : st0.locals 4 = .heapRef a.l4Se := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h5 : st0.locals 5 = .heapRef a.l4StepRes := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h6 : st0.locals 6 = .heapRef a.l4HasRes := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h7 : st0.locals 7 = .heapRef a.l4Buckets := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h8 : st0.locals 8 = .heapRef a.l4Next := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h9 : st0.locals 9 = .i32 a.l4Count := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h10 : st0.locals 10 = .i32 a.l4Mask := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h11 : st0.locals 11 = .heapRef a.cellNw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h12 : st0.locals 12 = .heapRef a.cellNe := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h13 : st0.locals 13 = .heapRef a.cellSw := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h14 : st0.locals 14 = .heapRef a.cellSe := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h15 : st0.locals 15 = .heapRef a.cellLevel := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h16 : st0.locals 16 = .heapRef a.cellPop := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h17 : st0.locals 17 = .heapRef a.cellStepRes := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h18 : st0.locals 18 = .heapRef a.cellBuckets := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h19 : st0.locals 19 = .heapRef a.cellNext := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h20 : st0.locals 20 = .i32 a.cellCount := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h21 : st0.locals 21 = .i32 a.cellMask := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h22 : st0.locals 22 = .heapRef a.remapL4 := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h23 : st0.locals 23 = .heapRef a.remapCell := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  have h24 : st0.locals 24 = .i32 a.overflow := by rw [hl]; dsimp only [fhafInitState, fhafInitSlots, Jvm.initJvmState, List.append, List.foldl, Jvm.setLocal]; rfl
  clear hl
  show Jvm.runJvmResFast fhafHooks 27 FlatHashLifeArena_init_1_prog 0 FlatHashLifeArena_init_1_prog
    ⟨0, [], st0.locals, jh, hp⟩ = _
  unfold FlatHashLifeArena_init_1_prog
  rw [show (27 : Nat) = 26 + 1 by rfl, fhaf_step_aload fhafHooks h0,
    show (26 : Nat) = 25 + 1 by rfl, fhaf_step_aload fhafHooks h1,
    show (25 : Nat) = 24 + 1 by rfl, fhaf_step_aload fhafHooks h2,
    show (24 : Nat) = 23 + 1 by rfl, fhaf_step_aload fhafHooks h3,
    show (23 : Nat) = 22 + 1 by rfl, fhaf_step_aload fhafHooks h4,
    show (22 : Nat) = 21 + 1 by rfl, fhaf_step_aload fhafHooks h5,
    show (21 : Nat) = 20 + 1 by rfl, fhaf_step_aload fhafHooks h6,
    show (20 : Nat) = 19 + 1 by rfl, fhaf_step_aload fhafHooks h7,
    show (19 : Nat) = 18 + 1 by rfl, fhaf_step_aload fhafHooks h8,
    show (18 : Nat) = 17 + 1 by rfl, fhaf_step_iload fhafHooks h9,
    show (17 : Nat) = 16 + 1 by rfl, fhaf_step_iload fhafHooks h10,
    show (16 : Nat) = 15 + 1 by rfl, fhaf_step_aload fhafHooks h11,
    show (15 : Nat) = 14 + 1 by rfl, fhaf_step_aload fhafHooks h12,
    show (14 : Nat) = 13 + 1 by rfl, fhaf_step_aload fhafHooks h13,
    show (13 : Nat) = 12 + 1 by rfl, fhaf_step_aload fhafHooks h14,
    show (12 : Nat) = 11 + 1 by rfl, fhaf_step_aload fhafHooks h15,
    show (11 : Nat) = 10 + 1 by rfl, fhaf_step_aload fhafHooks h16,
    show (10 : Nat) = 9 + 1 by rfl, fhaf_step_aload fhafHooks h17,
    show (9 : Nat) = 8 + 1 by rfl, fhaf_step_aload fhafHooks h18,
    show (8 : Nat) = 7 + 1 by rfl, fhaf_step_aload fhafHooks h19,
    show (7 : Nat) = 6 + 1 by rfl, fhaf_step_iload fhafHooks h20,
    show (6 : Nat) = 5 + 1 by rfl, fhaf_step_iload fhafHooks h21,
    show (5 : Nat) = 4 + 1 by rfl, fhaf_step_aload fhafHooks h22,
    show (4 : Nat) = 3 + 1 by rfl, fhaf_step_aload fhafHooks h23,
    show (3 : Nat) = 2 + 1 by rfl, fhaf_step_iload fhafHooks h24]
  have hbase := fhaf_init_prog_generic fhafBaseHooks addr a hp jh hget (fun locs => by
    dsimp only [fhafBaseHooks, mkSimpleHooks]; rw [show countDescArgs "()V" = 0 by decide]; simp [popArgs, hget])
  have hcnt : countDescArgs "([J[J[J[J[J[B[I[III[I[I[I[I[B[J[I[I[III[I[IB)V" = 24 := by decide
  rw [show (2 : Nat) = 1 + 1 by rfl, Jvm.runJvmResFast_invokespecial_step fhafHooks (by
    change fhafHooks.stepInvokeSpecial _ _ _ _ = _
    dsimp only [fhafHooks, mkSimpleHooks]; rw [hcnt]
    have hpop : popArgs (24 + 1)
        [ .i32 a.overflow, .heapRef a.remapCell, .heapRef a.remapL4, .i32 a.cellMask, .i32 a.cellCount,
          .heapRef a.cellNext, .heapRef a.cellBuckets, .heapRef a.cellStepRes, .heapRef a.cellPop,
          .heapRef a.cellLevel, .heapRef a.cellSe, .heapRef a.cellSw, .heapRef a.cellNe, .heapRef a.cellNw,
          .i32 a.l4Mask, .i32 a.l4Count, .heapRef a.l4Next, .heapRef a.l4Buckets, .heapRef a.l4HasRes,
          .heapRef a.l4StepRes, .heapRef a.l4Se, .heapRef a.l4Sw, .heapRef a.l4Ne, .heapRef a.l4Nw, .heapRef addr ] =
        some ([ .heapRef addr, .heapRef a.l4Nw, .heapRef a.l4Ne, .heapRef a.l4Sw, .heapRef a.l4Se,
          .heapRef a.l4StepRes, .heapRef a.l4HasRes, .heapRef a.l4Buckets, .heapRef a.l4Next,
          .i32 a.l4Count, .i32 a.l4Mask, .heapRef a.cellNw, .heapRef a.cellNe, .heapRef a.cellSw,
          .heapRef a.cellSe, .heapRef a.cellLevel, .heapRef a.cellPop, .heapRef a.cellStepRes,
          .heapRef a.cellBuckets, .heapRef a.cellNext, .i32 a.cellCount, .i32 a.cellMask,
          .heapRef a.remapL4, .heapRef a.remapCell, .i32 a.overflow ], ([] : List FhafVal)) := rfl
    rw [hpop]; dsimp only
    have hcall : fhafStepInvokeSpecial
        ⟨0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1,
          [ .i32 a.overflow, .heapRef a.remapCell, .heapRef a.remapL4, .i32 a.cellMask, .i32 a.cellCount,
            .heapRef a.cellNext, .heapRef a.cellBuckets, .heapRef a.cellStepRes, .heapRef a.cellPop,
            .heapRef a.cellLevel, .heapRef a.cellSe, .heapRef a.cellSw, .heapRef a.cellNe, .heapRef a.cellNw,
            .i32 a.l4Mask, .i32 a.l4Count, .heapRef a.l4Next, .heapRef a.l4Buckets, .heapRef a.l4HasRes,
            .heapRef a.l4StepRes, .heapRef a.l4Se, .heapRef a.l4Sw, .heapRef a.l4Ne, .heapRef a.l4Nw, .heapRef addr ],
          st0.locals, jh, hp⟩
        "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "<init>"
        "([J[J[J[J[J[B[I[III[I[I[I[I[B[J[I[I[III[I[IB)V"
        [ .heapRef addr, .heapRef a.l4Nw, .heapRef a.l4Ne, .heapRef a.l4Sw, .heapRef a.l4Se,
          .heapRef a.l4StepRes, .heapRef a.l4HasRes, .heapRef a.l4Buckets, .heapRef a.l4Next,
          .i32 a.l4Count, .i32 a.l4Mask, .heapRef a.cellNw, .heapRef a.cellNe, .heapRef a.cellSw,
          .heapRef a.cellSe, .heapRef a.cellLevel, .heapRef a.cellPop, .heapRef a.cellStepRes,
          .heapRef a.cellBuckets, .heapRef a.cellNext, .i32 a.cellCount, .i32 a.cellMask,
          .heapRef a.remapL4, .heapRef a.remapCell, .i32 a.overflow ] =
        some (none, jh.set addr (.instance fhafArenaCls (fhafArenaInitFields a)), hp) := by
      change (match Jvm.runJvmRes fhafBaseHooks 132 FlatHashLifeArena_init_prog
        (fhafInitState (fhafInitSlots addr a) hp jh) with
        | some (.unit, endSt) => some (none, endSt.jvmHeap, endSt.heap) | _ => none) = _
      rw [hbase]; rfl
    rw [hcall])]
  rfl

theorem FlatHashLifeArena_clinit_jvm_equiv (hp : FhafHeap) (jh : Jvm.JvmHeap Empty) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_clinit_prog (fhafInitState [] hp jh) =
      some (.unit, { fhafInitState [] hp jh with
        pc := 2, jvmHeap := jh.setStatic fhafArenaCls "$stable" (.i32 8) }) :=
  Jvm.runJvmRes_of_runJvmResFast0 fhafHooks 4 _ _ _ rfl rfl

/-! ### Field Getters and Setters (48 programs) -/

theorem FlatHashLifeArena_getL4Nw_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Nw" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Nw_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Nw_prog "l4Nw" "[J" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4Nw_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4Nw_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4Nw" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4Nw_prog "l4Nw" "[J" a r fs hp jh hg
theorem FlatHashLifeArena_getL4Ne_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Ne" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Ne_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Ne_prog "l4Ne" "[J" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4Ne_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4Ne_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4Ne" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4Ne_prog "l4Ne" "[J" a r fs hp jh hg
theorem FlatHashLifeArena_getL4Sw_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Sw" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Sw_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Sw_prog "l4Sw" "[J" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4Sw_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4Sw_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4Sw" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4Sw_prog "l4Sw" "[J" a r fs hp jh hg
theorem FlatHashLifeArena_getL4Se_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Se" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Se_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Se_prog "l4Se" "[J" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4Se_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4Se_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4Se" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4Se_prog "l4Se" "[J" a r fs hp jh hg
theorem FlatHashLifeArena_getL4StepRes_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4StepRes" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4StepRes_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4StepRes_prog "l4StepRes" "[J" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4StepRes_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4StepRes_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4StepRes" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4StepRes_prog "l4StepRes" "[J" a r fs hp jh hg
theorem FlatHashLifeArena_getL4HasRes_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4HasRes" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4HasRes_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4HasRes_prog "l4HasRes" "[B" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4HasRes_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4HasRes_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4HasRes" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4HasRes_prog "l4HasRes" "[B" a r fs hp jh hg
theorem FlatHashLifeArena_getL4Buckets_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Buckets" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Buckets_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Buckets_prog "l4Buckets" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4Buckets_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4Buckets_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4Buckets" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4Buckets_prog "l4Buckets" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getL4Next_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Next" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Next_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Next_prog "l4Next" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setL4Next_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setL4Next_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "l4Next" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setL4Next_prog "l4Next" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getL4Count_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Count" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Count_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Count_prog "l4Count" "I" .ireturn a fs v hp jh hg hf (.inr rfl)
theorem FlatHashLifeArena_setL4Count_jvm_equiv (a : Nat) (v : UInt32) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 5 FlatHashLifeArena_setL4Count_prog (fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh with
        pc := 3, jvmHeap := fhafSetField jh a fs "l4Count" (.i32 v) }) :=
  fhaf_prim_setter_spec FlatHashLifeArena_setL4Count_prog "l4Count" "I" a v (.i32 v) fs hp jh hg
theorem FlatHashLifeArena_getL4Mask_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "l4Mask" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getL4Mask_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getL4Mask_prog "l4Mask" "I" .ireturn a fs v hp jh hg hf (.inr rfl)
theorem FlatHashLifeArena_setL4Mask_jvm_equiv (a : Nat) (v : UInt32) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 5 FlatHashLifeArena_setL4Mask_prog (fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh with
        pc := 3, jvmHeap := fhafSetField jh a fs "l4Mask" (.i32 v) }) :=
  fhaf_prim_setter_spec FlatHashLifeArena_setL4Mask_prog "l4Mask" "I" a v (.i32 v) fs hp jh hg
theorem FlatHashLifeArena_getCellNw_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellNw" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellNw_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellNw_prog "cellNw" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellNw_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellNw_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellNw" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellNw_prog "cellNw" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getCellNe_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellNe" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellNe_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellNe_prog "cellNe" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellNe_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellNe_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellNe" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellNe_prog "cellNe" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getCellSw_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellSw" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellSw_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellSw_prog "cellSw" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellSw_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellSw_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellSw" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellSw_prog "cellSw" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getCellSe_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellSe" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellSe_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellSe_prog "cellSe" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellSe_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellSe_prog (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellSe" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellSe_prog "cellSe" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getCellLevel_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellLevel" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellLevel_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellLevel_prog "cellLevel" "[B" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellLevel_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellLevel_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellLevel" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellLevel_prog "cellLevel" "[B" a r fs hp jh hg
theorem FlatHashLifeArena_getCellPop_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellPop" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellPop_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellPop_prog "cellPop" "[J" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellPop_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellPop_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellPop" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellPop_prog "cellPop" "[J" a r fs hp jh hg
theorem FlatHashLifeArena_getCellStepRes_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal)
    (hp : FhafHeap) (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs))
    (hf : fhafHasField fs "cellStepRes" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellStepRes_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellStepRes_prog "cellStepRes" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellStepRes_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellStepRes_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellStepRes" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellStepRes_prog "cellStepRes" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getCellBuckets_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal)
    (hp : FhafHeap) (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs))
    (hf : fhafHasField fs "cellBuckets" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellBuckets_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellBuckets_prog "cellBuckets" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellBuckets_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellBuckets_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellBuckets" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellBuckets_prog "cellBuckets" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getCellNext_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellNext" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellNext_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellNext_prog "cellNext" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setCellNext_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setCellNext_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "cellNext" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setCellNext_prog "cellNext" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getCellCount_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellCount" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellCount_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellCount_prog "cellCount" "I" .ireturn a fs v hp jh hg hf (.inr rfl)
theorem FlatHashLifeArena_setCellCount_jvm_equiv (a : Nat) (v : UInt32) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 5 FlatHashLifeArena_setCellCount_prog (fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh with
        pc := 3, jvmHeap := fhafSetField jh a fs "cellCount" (.i32 v) }) :=
  fhaf_prim_setter_spec FlatHashLifeArena_setCellCount_prog "cellCount" "I" a v (.i32 v) fs hp jh hg
theorem FlatHashLifeArena_getCellMask_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "cellMask" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getCellMask_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getCellMask_prog "cellMask" "I" .ireturn a fs v hp jh hg hf (.inr rfl)
theorem FlatHashLifeArena_setCellMask_jvm_equiv (a : Nat) (v : UInt32) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 5 FlatHashLifeArena_setCellMask_prog (fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh with
        pc := 3, jvmHeap := fhafSetField jh a fs "cellMask" (.i32 v) }) :=
  fhaf_prim_setter_spec FlatHashLifeArena_setCellMask_prog "cellMask" "I" a v (.i32 v) fs hp jh hg
theorem FlatHashLifeArena_getRemapL4_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "remapL4" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getRemapL4_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getRemapL4_prog "remapL4" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setRemapL4_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setRemapL4_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "remapL4" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setRemapL4_prog "remapL4" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getRemapCell_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "remapCell" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getRemapCell_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getRemapCell_prog "remapCell" "[I" .areturn a fs v hp jh hg hf (.inl rfl)
theorem FlatHashLifeArena_setRemapCell_jvm_equiv (a r : Nat) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_setRemapCell_prog
      (fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .heapRef r)] hp jh with
        pc := 6, jvmHeap := fhafSetField jh a fs "remapCell" (.heapRef r) }) :=
  fhaf_array_setter_spec FlatHashLifeArena_setRemapCell_prog "remapCell" "[I" a r fs hp jh hg
theorem FlatHashLifeArena_getOverflow_jvm_equiv (a : Nat) (fs : List (String × FhafVal)) (v : FhafVal) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) (hf : fhafHasField fs "overflow" v) :
    Jvm.runJvmRes fhafHooks 4 FlatHashLifeArena_getOverflow_prog (fhafInitState [(0, .heapRef a)] hp jh) =
      some (v, { fhafInitState [(0, .heapRef a)] hp jh with pc := 2, stack := [v] }) :=
  fhaf_getter_spec FlatHashLifeArena_getOverflow_prog "overflow" "B" .ireturn a fs v hp jh hg hf (.inr rfl)
theorem FlatHashLifeArena_setOverflow_jvm_equiv (a : Nat) (v : UInt32) (fs : List (String × FhafVal)) (hp : FhafHeap)
    (jh : Jvm.JvmHeap Empty) (hg : jh.get? a = some (.instance fhafArenaCls fs)) :
    Jvm.runJvmRes fhafHooks 5 FlatHashLifeArena_setOverflow_prog (fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh) =
      some (.unit, { fhafInitState [(0, .heapRef a), (1, .i32 v)] hp jh with
        pc := 3, jvmHeap := fhafSetField jh a fs "overflow" (.i32 (fhafNarrowByte v)) }) :=
  fhaf_prim_setter_spec FlatHashLifeArena_setOverflow_prog "overflow" "B" a v (.i32 (fhafNarrowByte v)) fs hp jh hg

/-! ### Query Delegates (2 programs) -/

theorem FlatHashLifeArena_containsCell_jvm_equiv (addr : Nat) (nodeId : UInt32) (rx ry : UInt64)
    (hp : FhafHeap) (jh : Jvm.JvmHeap Empty) :
    Jvm.runJvmRes fhafHooks 8 FlatHashLifeArena_containsCell_prog
      (fhafInitState [(0, .heapRef addr), (1, .i32 nodeId), (2, .i64 rx), (4, .i64 ry)] hp jh) =
      some (.i32 (if hp.containsCellLoopFn addr nodeId rx ry 256 then 1 else 0),
        { fhafInitState [(0, .heapRef addr), (1, .i32 nodeId), (2, .i64 rx), (4, .i64 ry)] hp jh with
          pc := 6, stack := [.i32 (if hp.containsCellLoopFn addr nodeId rx ry 256 then 1 else 0)] }) := by
  apply Jvm.runJvmRes_of_runJvmResFast0 fhafHooks 8 _ _ _ rfl
  let st0 := fhafInitState [(0, .heapRef addr), (1, .i32 nodeId), (2, .i64 rx), (4, .i64 ry)] hp jh
  have h0 : st0.locals 0 = .heapRef addr := by dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h1 : st0.locals 1 = .i32 nodeId := by dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h2 : st0.locals 2 = .i64 rx := by dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h4 : st0.locals 4 = .i64 ry := by dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  show Jvm.runJvmResFast fhafHooks 8 FlatHashLifeArena_containsCell_prog 0 FlatHashLifeArena_containsCell_prog
    ⟨0, [], st0.locals, jh, hp⟩ = _
  unfold FlatHashLifeArena_containsCell_prog
  rw [show (8 : Nat) = 7 + 1 by rfl, fhaf_step_aload fhafHooks h0,
    show (7 : Nat) = 6 + 1 by rfl, fhaf_step_iload fhafHooks h1,
    show (6 : Nat) = 5 + 1 by rfl, fhaf_step_lload fhafHooks h2,
    show (5 : Nat) = 4 + 1 by rfl, fhaf_step_lload fhafHooks h4,
    show (4 : Nat) = 3 + 1 by rfl, Jvm.runJvmResFast_step_of_stepInstr fhafHooks rfl (by simp) rfl rfl]
  have hcnt : countDescArgs "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;IJJI)Z" = 5 := by decide
  rw [show (3 : Nat) = 2 + 1 by rfl, Jvm.runJvmResFast_invokestatic_step fhafHooks (by
    dsimp only [Jvm.stepInvokeStaticGeneric, fhafHooks, mkSimpleHooks]; rw [hcnt]; rfl)]
  rfl

theorem FlatHashLifeArena_cellCursorStart_jvm_equiv (addr : Nat) (rootId ox oy : UInt32)
    (hp : FhafHeap) (jh : Jvm.JvmHeap Empty) :
    Jvm.runJvmRes fhafHooks 6 FlatHashLifeArena_cellCursorStart_prog
      (fhafInitState [(0, .heapRef addr), (1, .i32 rootId), (2, .i32 ox), (3, .i32 oy)] hp jh) =
      some (hp.cellCursorStartFn rootId ox oy,
        { fhafInitState [(0, .heapRef addr), (1, .i32 rootId), (2, .i32 ox), (3, .i32 oy)] hp jh with
          pc := 4, stack := [hp.cellCursorStartFn rootId ox oy] }) := by
  apply Jvm.runJvmRes_of_runJvmResFast0 fhafHooks 6 _ _ _ rfl
  let st0 := fhafInitState [(0, .heapRef addr), (1, .i32 rootId), (2, .i32 ox), (3, .i32 oy)] hp jh
  have h1 : st0.locals 1 = .i32 rootId := by dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h2 : st0.locals 2 = .i32 ox := by dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  have h3 : st0.locals 3 = .i32 oy := by dsimp only [st0, fhafInitState, Jvm.initJvmState, List.foldl, Jvm.setLocal]; rfl
  show Jvm.runJvmResFast fhafHooks 6 FlatHashLifeArena_cellCursorStart_prog 0 FlatHashLifeArena_cellCursorStart_prog
    ⟨0, [], st0.locals, jh, hp⟩ = _
  unfold FlatHashLifeArena_cellCursorStart_prog
  rw [show (6 : Nat) = 5 + 1 by rfl, fhaf_step_iload fhafHooks h1,
    show (5 : Nat) = 4 + 1 by rfl, fhaf_step_iload fhafHooks h2,
    show (4 : Nat) = 3 + 1 by rfl, fhaf_step_iload fhafHooks h3]
  have hcnt : countDescArgs "(III)Ljava/lang/Object;" = 3 := by decide
  rw [show (3 : Nat) = 2 + 1 by rfl, Jvm.runJvmResFast_invokestatic_step fhafHooks (by
    dsimp only [Jvm.stepInvokeStaticGeneric, fhafHooks, mkSimpleHooks]; rw [hcnt]; rfl)]
  rfl

end Algorithm.KotlinJvmVerification
