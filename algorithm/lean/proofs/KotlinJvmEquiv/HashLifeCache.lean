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
import models.HashLifeCacheModel
import theorems.HashLifeCacheModelTheorems

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 2000

private abbrev CacheVal := Jvm.JvmVal Empty
private abbrev CacheState := Jvm.JvmState Empty Unit

private def initCacheState (slots : List (Nat × CacheVal)) (jh : Jvm.JvmHeap Empty := {}) : CacheState :=
  Jvm.initJvmState slots (.i32 0) () jh

private def cacheCls : String := "com/alexvanyo/composelife/algorithm/Cache"
private def eqCls : String := "com/alexvanyo/composelife/algorithm/Equivalence"
private def wrapCls : String := "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper"
private def fixedWrapCls : String := "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper"
private def reuseWrapCls : String := "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper"

private def cIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == fixedWrapCls && sup == wrapCls) ||
  (sub == reuseWrapCls && sup == wrapCls) ||
  (sub == "java/util/LinkedHashMap" && sup == "java/util/Map") ||
  sup == "java/lang/Object"

private def cHasInstanceType (h : Jvm.JvmHeap Empty) (addr : Nat) (cls : String) : Bool :=
  match h.get? addr with
  | some (.instance objCls _) => objCls == cls || cIsSubtype objCls cls
  | _ => false

private def cGetField? (h : Jvm.JvmHeap Empty) (addr : Nat) (cls field : String) : Option CacheVal :=
  match h.get? addr with
  | some obj => obj.getField? cIsSubtype cls field
  | none => none

private def cSetField (h : Jvm.JvmHeap Empty) (addr : Nat) (cls field : String) (v : CacheVal) : Jvm.JvmHeap Empty :=
  match h.get? addr with
  | some obj =>
    match obj.setField cIsSubtype cls field v with
    | some obj' => h.set addr obj'
    | none => h
  | none => h

/-- Extract string key from a `CacheVal` (maps use `.str k` keys in our cache proofs). -/
private def asKeyStr? : CacheVal → Option String
  | .str s => some s
  | _ => none

/-- Read `(k, v)` pairs stored in a `LinkedHashMap` instance (each entry is a `.pair (.str k) v`). -/
def getMapEntries? (h : Jvm.JvmHeap Empty) (mapAddr : Nat) : Option (Array CacheVal) :=
  match cGetField? h mapAddr "java/util/LinkedHashMap" "entries" with
  | some (.heapRef arrAddr) =>
    match h.get? arrAddr with
    | some (.objArray _ elems) => some elems
    | _ => none
  | _ => none

private def setHeapAt (h : Jvm.JvmHeap Empty) (addr : Nat) (obj : Jvm.HeapObj Empty) : Jvm.JvmHeap Empty :=
  { h with objects := Array.mk (h.objects.toList.set addr obj) }

private def setMapEntries (h : Jvm.JvmHeap Empty) (mapAddr : Nat) (elems : Array CacheVal) : Jvm.JvmHeap Empty :=
  match cGetField? h mapAddr "java/util/LinkedHashMap" "entries" with
  | some (.heapRef arrAddr) => setHeapAt h arrAddr (.objArray "java/lang/Object" elems)
  | _ => h

private def mapLookup (elems : Array CacheVal) (k : String) : Option CacheVal :=
  (elems.toList.find? fun e => match e with | .pair (.str ek) _ => ek == k | _ => false).bind fun e =>
    match e with | .pair _ v => some v | _ => none

private def mapPutEntry (elems : Array CacheVal) (k : String) (v : CacheVal) : Array CacheVal :=
  if elems.toList.any (fun e => match e with | .pair (.str ek) _ => ek == k | _ => false) then
    Array.mk (elems.toList.map fun e => match e with | .pair (.str ek) _ => if ek == k then .pair (.str k) v else e | _ => e)
  else
    Array.mk (elems.toList ++ [.pair (.str k) v])

private def mapRemoveKey (elems : Array CacheVal) (k : String) : Array CacheVal :=
  Array.mk (elems.toList.filter fun e => match e with | .pair (.str ek) _ => ek != k | _ => true)

/-- Allocate a `LinkedHashMap` instance on the JVM heap. -/
def allocMap (h : Jvm.JvmHeap Empty) (entries : Array CacheVal := #[]) : Nat × Jvm.JvmHeap Empty :=
  let (arrAddr, h1) := h.alloc (.objArray "java/lang/Object" entries)
  h1.alloc (.instance "java/util/LinkedHashMap" [("entries", .heapRef arrAddr)])

private def cCheckCastNonHeap (cls : String) (v : CacheVal) : Option CacheVal :=
  match v with
  | .null => some .null
  | .boxedLong _ =>
    if cls == "java/lang/Long" || cls == "java/lang/Number" ||
       cls == "java/lang/Object" || cls == "java/io/Serializable" ||
       cls == "java/lang/Comparable" then some v else none
  | .boxedInt _ =>
    if cls == "java/lang/Integer" || cls == "java/lang/Number" ||
       cls == "java/lang/Object" || cls == "java/io/Serializable" ||
       cls == "java/lang/Comparable" then some v else none
  | .boxedBool _ =>
    if cls == "java/lang/Boolean" || cls == "java/lang/Object" ||
       cls == "java/io/Serializable" || cls == "java/lang/Comparable" then some v else none
  | .pair _ _ =>
    if cls == "java/util/Map$Entry" || cls == "kotlin/Pair" ||
       cls == "java/lang/Object" || cls == "java/io/Serializable" then some v else none
  | .str _ =>
    if cls == "java/lang/String" || cls == "java/lang/CharSequence" ||
       cls == "java/lang/Object" || cls == "java/io/Serializable" ||
       cls == "java/lang/Comparable" then some v else none
  | _ => if cls == "java/lang/Object" && v.isRef then some v else none

/-- Hooks for `Cache` and `Equivalence.{Wrapper, FixedWrapper, ReusableWrapper}`. -/
def mkCacheHooks
    (loadFn : String → CacheVal := fun k => .str ("loaded:" ++ k))
    (genIndex : UInt64 := 42)
    (permKey : String := "perm")
    (isEqFn : String → String → Bool := fun a b => a == b)
    (hashFn : String → UInt32 := fun s => UInt32.ofNat s.length) :
    Jvm.JvmHooks Empty Unit where
  isSubtypeOf := cIsSubtype
  checkInstanceOf cls v :=
    match v with
    | .boxedLong _ => cls == "java/lang/Long" || cls == "java/lang/Number" || cls == "java/lang/Object"
    | .boxedInt _ => cls == "java/lang/Integer" || cls == "java/lang/Number" || cls == "java/lang/Object"
    | .boxedBool _ => cls == "java/lang/Boolean" || cls == "java/lang/Object"
    | .pair _ _ => cls == "java/util/Map$Entry" || cls == "kotlin/Pair" || cls == "java/lang/Object"
    | .str _ => cls == "java/lang/String" || cls == "java/lang/CharSequence" || cls == "java/lang/Object"
    | _ => false
  checkCast := cCheckCastNonHeap
  stepNewClass st cls :=
    match cls with
    | "java/util/LinkedHashMap" =>
      let (addr, h') := allocMap st.jvmHeap #[]
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ =>
      let (addr, h') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      if cHasInstanceType st.jvmHeap addr "java/lang/Object" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/util/LinkedHashMap", "<init>", "()V", .heapRef addr :: rest =>
      if cHasInstanceType st.jvmHeap addr "java/util/LinkedHashMap" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str _ :: .heapRef addr :: rest =>
      if cHasInstanceType st.jvmHeap addr "java/lang/IllegalStateException" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper", "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/Equivalence;)V", eqRef :: .heapRef addr :: rest =>
      if cHasInstanceType st.jvmHeap addr wrapCls && !eqRef.isNull then
        let h' := cSetField st.jvmHeap addr wrapCls "equivalence" eqRef
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper", "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/Equivalence;Ljava/lang/Object;)V",
        val :: eqRef :: .heapRef addr :: rest =>
      if cHasInstanceType st.jvmHeap addr fixedWrapCls && !eqRef.isNull then
        let h1 := cSetField st.jvmHeap addr fixedWrapCls "equivalence" eqRef
        let h2 := cSetField h1 addr fixedWrapCls "value" val
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "java/lang/Number", "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper", "getValue", "()Ljava/lang/Object;",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper", "getValue", "()Ljava/lang/Object;",
        .heapRef addr :: rest =>
      match cGetField? st.jvmHeap addr wrapCls "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none =>
        match cGetField? st.jvmHeap addr reuseWrapCls "_value" with
        | some v => if v.isNull then .inr none else .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
    | "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper",
        "getEquivalence$ComposeLife_algorithm", "()Lcom/alexvanyo/composelife/algorithm/Equivalence;",
        .heapRef addr :: rest =>
      match cGetField? st.jvmHeap addr reuseWrapCls "equivalence" with
      | some eqRef => .inl (some { st with pc := st.pc + 1, stack := eqRef :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;", k :: .heapRef mapAddr :: rest =>
      match asKeyStr? k, getMapEntries? st.jvmHeap mapAddr with
      | some ks, some elems =>
        let res := (mapLookup elems ks).getD .null
        .inl (some { st with pc := st.pc + 1, stack := res :: rest })
      | _, _ => .inr none
    | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        v :: k :: .heapRef mapAddr :: rest =>
      match asKeyStr? k, getMapEntries? st.jvmHeap mapAddr with
      | some ks, some elems =>
        let prev := (mapLookup elems ks).getD .null
        let h' := setMapEntries st.jvmHeap mapAddr (mapPutEntry elems ks v)
        .inl (some { st with pc := st.pc + 1, stack := prev :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "java/util/Map", "remove", "(Ljava/lang/Object;)Ljava/lang/Object;", k :: .heapRef mapAddr :: rest =>
      match asKeyStr? k, getMapEntries? st.jvmHeap mapAddr with
      | some ks, some elems =>
        let prev := (mapLookup elems ks).getD .null
        let h' := setMapEntries st.jvmHeap mapAddr (mapRemoveKey elems ks)
        .inl (some { st with pc := st.pc + 1, stack := prev :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "java/util/Map", "entrySet", "()Ljava/util/Set;", .heapRef mapAddr :: rest =>
      if cHasInstanceType st.jvmHeap mapAddr "java/util/Map" then
        .inl (some { st with pc := st.pc + 1, stack := .heapRef mapAddr :: rest })
      else .inr none
    | "java/util/Set", "iterator", "()Ljava/util/Iterator;", .heapRef mapAddr :: rest =>
      if (getMapEntries? st.jvmHeap mapAddr).isSome then
        let (itAddr, h') := st.jvmHeap.alloc (.instance "MapIter" [("map", .heapRef mapAddr), ("idx", .i32 0), ("lastKey", .null)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := h' })
      else .inr none
    | "java/util/Iterator", "hasNext", "()Z", .heapRef itAddr :: rest =>
      match cGetField? st.jvmHeap itAddr "MapIter" "map", cGetField? st.jvmHeap itAddr "MapIter" "idx" with
      | some (.heapRef mapAddr), some (.i32 idx) =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some elems =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if idx.toNat < elems.size then 1 else 0) :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef itAddr :: rest =>
      match cGetField? st.jvmHeap itAddr "MapIter" "map", cGetField? st.jvmHeap itAddr "MapIter" "idx" with
      | some (.heapRef mapAddr), some (.i32 idx) =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some elems =>
          match elems[idx.toNat]? with
          | some (.pair k v) =>
            let h' := setHeapAt st.jvmHeap itAddr (.instance "MapIter" [("map", .heapRef mapAddr), ("idx", .i32 (idx + 1)), ("lastKey", k)])
            .inl (some { st with pc := st.pc + 1, stack := .pair k v :: rest, jvmHeap := h' })
          | _ => .inr none
        | none => .inr none
      | _, _ => .inr none
    | "java/util/Iterator", "remove", "()V", .heapRef itAddr :: rest =>
      match cGetField? st.jvmHeap itAddr "MapIter" "map",
            cGetField? st.jvmHeap itAddr "MapIter" "idx",
            cGetField? st.jvmHeap itAddr "MapIter" "lastKey" with
      | some (.heapRef mapAddr), some (.i32 idx), some (.str ks) =>
        match getMapEntries? st.jvmHeap mapAddr with
        | some elems =>
          let h1 := setMapEntries st.jvmHeap mapAddr (mapRemoveKey elems ks)
          let h2 := setHeapAt h1 itAddr (.instance "MapIter" [("map", .heapRef mapAddr), ("idx", .i32 (idx - 1)), ("lastKey", .null)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
        | none => .inr none
      | _, _, _ => .inr none
    | "java/util/Map$Entry", "getKey", "()Ljava/lang/Object;", .pair k _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := k :: rest })
    | "java/util/Map$Entry", "getValue", "()Ljava/lang/Object;", .pair _ v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .str k :: .allocRef "load" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := loadFn k :: rest })
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .allocRef "getGen" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedLong genIndex :: rest })
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .allocRef "createPerm" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str permKey :: rest })
    | "com/alexvanyo/composelife/algorithm/Equivalence", "isEquivalent",
        "(Ljava/lang/Object;Ljava/lang/Object;)Z", .str b :: .str a :: .heapRef eqAddr :: rest =>
      if cHasInstanceType st.jvmHeap eqAddr eqCls then
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if isEqFn a b then 1 else 0) :: rest })
      else .inr none
    | "com/alexvanyo/composelife/algorithm/Equivalence", "hash",
        "(Ljava/lang/Object;)I", .str a :: .heapRef eqAddr :: rest =>
      if cHasInstanceType st.jvmHeap eqAddr eqCls then
        .inl (some { st with pc := st.pc + 1, stack := .i32 (hashFn a) :: rest })
      else .inr none
    | _, _, _, _ => .inr none

abbrev cacheHooks : Jvm.JvmHooks Empty Unit := mkCacheHooks

private instance : Jvm.HasDefaultIsZero cacheHooks where
  isZero?_eq := rfl

private instance (loadFn : String → CacheVal) (genIndex : UInt64) (permKey : String)
    (isEqFn : String → String → Bool) (hashFn : String → UInt32) :
    Jvm.HasDefaultIsZero (mkCacheHooks loadFn genIndex permKey isEqFn hashFn) where
  isZero?_eq := rfl

/-! ### Helper lemmas for `lcmp` and `Cache.prune` -/

private theorem int64_slt_iff (a b : Int64) :
    a.toBitVec.slt b.toBitVec = true ↔ a < b :=
  Int64.lt_iff_toBitVec_slt.symm

private theorem int64_lcmp_of_lt {a b : Int64} (h : a < b) :
    (if a.toUInt64 == b.toUInt64 then (0 : UInt32)
     else if a.toUInt64.toBitVec.slt b.toUInt64.toBitVec then (4294967295 : UInt32)
     else 1) = (4294967295 : UInt32) := by
  have hslt : a.toBitVec.slt b.toBitVec = true := (int64_slt_iff a b).mpr h
  have hne : (a.toUInt64 == b.toUInt64) = false := by
    cases heq : (a.toUInt64 == b.toUInt64)
    · rfl
    · have hab : a.toBitVec = b.toBitVec := congrArg UInt64.toBitVec (eq_of_beq heq)
      rw [hab] at hslt
      have hself : b.toBitVec.slt b.toBitVec = false := by simp [BitVec.slt]
      rw [hself] at hslt
      cases hslt
  simp [hne, hslt]

private theorem int64_lcmp_ge_sle_true {a b : Int64} (h : ¬(a < b)) :
    (0#32).sle (if a.toUInt64 == b.toUInt64 then (0 : UInt32)
     else if a.toUInt64.toBitVec.slt b.toUInt64.toBitVec then (4294967295 : UInt32)
     else 1).toBitVec = true := by
  have hslt : a.toBitVec.slt b.toBitVec = false := by
    cases h' : a.toBitVec.slt b.toBitVec
    · rfl
    · exact absurd ((int64_slt_iff a b).mp h') h
  cases heq : (a.toUInt64 == b.toUInt64)
  · simp [hslt]
  · simp

private def pruneHeap (mElems gElems : Array CacheVal) (idx : UInt32) (lastKey : CacheVal) :
    Jvm.JvmHeap Empty :=
  ⟨#[.objArray "java/lang/Object" mElems,
     .instance "java/util/LinkedHashMap" [("entries", .heapRef 0)],
     .objArray "java/lang/Object" gElems,
     .instance "java/util/LinkedHashMap" [("entries", .heapRef 2)],
     .instance cacheCls [("mutableMap", .heapRef 1), ("lastAccessedGenerationMap", .heapRef 3)],
     .instance "MapIter" [("map", .heapRef 3), ("idx", .i32 idx), ("lastKey", lastKey)]], []⟩

private theorem step_aload {f pc idx : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty} {v : CacheVal}
    (hv : locs idx = v) :
    Jvm.runJvmResFast cacheHooks (f + 1) prog pc (.aload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cacheHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cacheHooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hv]) rfl

private theorem step_lload {f pc idx : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty} {v : CacheVal}
    (hv : locs idx = v) :
    Jvm.runJvmResFast cacheHooks (f + 1) prog pc (.lload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cacheHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cacheHooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hv]) rfl

private theorem step_lcmp_i64 {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {va vb : UInt64} {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty} :
    Jvm.runJvmResFast cacheHooks (f + 1) prog pc (.lcmp :: rest)
        ⟨pc, .i64 vb :: .i64 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cacheHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if va == vb then 0 else if va.toBitVec.slt vb.toBitVec then 4294967295 else 1) :: stk,
          locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cacheHooks rfl (by simp) rfl rfl

private theorem step_ifge_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {x : UInt32} {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty}
    (h : (0#32).sle x.toBitVec = false) :
    Jvm.runJvmResFast cacheHooks (f + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cacheHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cacheHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_ifge_branch {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {x : UInt32} {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty}
    (h : (0#32).sle x.toBitVec = true) :
    Jvm.runJvmResFast cacheHooks (f + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cacheHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cacheHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_pop {f pc : Nat} {prog rest : List Jvm.JvmInstr}
    {v : CacheVal} {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty}
    (hv : v.isCat2 = false) :
    Jvm.runJvmResFast cacheHooks (f + 1) prog pc (.pop :: rest) ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cacheHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cacheHooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hv]; rfl) rfl

private theorem step_ifnull_fallthrough (hooks : Jvm.JvmHooks Empty Unit)
    {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {v : CacheVal} {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty}
    (hnn : v.isNull = false) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.ifnull target :: rest) ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, hnn]

private theorem step_if_acmpne_fallthrough (hooks : Jvm.JvmHooks Empty Unit)
    {f pc target a : Nat} {prog rest : List Jvm.JvmInstr}
    {stk : List CacheVal} {locs : Nat → CacheVal} {jh : Jvm.JvmHeap Empty} :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.if_acmpne target :: rest)
        ⟨pc, .heapRef a :: .heapRef a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons hooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.refEq?]

private theorem mkCacheHooks_iteZ (loadFn : String → CacheVal) (genIndex : UInt64) (permKey : String)
    (isEqFn : String → String → Bool) (hashFn : String → UInt32)
    (v : CacheVal) (t e : Option CacheVal) :
    (mkCacheHooks loadFn genIndex permKey isEqFn hashFn).iteZero? v t e =
      match (mkCacheHooks loadFn genIndex permKey isEqFn hashFn).isZero? v with
      | some true => t | some false => e | none => none := by
  dsimp only [mkCacheHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem mkCacheHooks_iteNZ (loadFn : String → CacheVal) (genIndex : UInt64) (permKey : String)
    (isEqFn : String → String → Bool) (hashFn : String → UInt32)
    (v : CacheVal) (t e : Option CacheVal) :
    (mkCacheHooks loadFn genIndex permKey isEqFn hashFn).iteNonZero? v t e =
      match (mkCacheHooks loadFn genIndex permKey isEqFn hashFn).isZero? v with
      | some true => e | some false => t | none => none := by
  dsimp only [mkCacheHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem cache_prune_enter {f : Nat} (mElems gElems : Array CacheVal) (minGen : Int64) :
    let (mAddr, h0) := allocMap {} mElems
    let (gAddr, h1) := allocMap h0 gElems
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    Jvm.runJvmResFast cacheHooks (f + 6) Cache_prune_prog 0 Cache_prune_prog
      (initCacheState [(0, .heapRef selfAddr), (1, .i64 minGen.toUInt64)] h2) =
    Jvm.runJvmResFast cacheHooks (f + 1) Cache_prune_prog 5 (Cache_prune_prog.drop 5)
      ⟨5, [], Jvm.setLocal (initCacheState [(0, .heapRef 4), (1, .i64 minGen.toUInt64)] h2).locals 3 (.heapRef 5),
        pruneHeap mElems gElems 0 .null, ()⟩ := by
  dsimp only
  rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 5 (f + 6)]
  rfl

private theorem cache_prune_loop_done {f : Nat}
    {mElems gElems : Array CacheVal} {idx : UInt32} {lastKey : CacheVal}
    {locs : Nat → CacheVal}
    (hge : ¬(idx.toNat < gElems.size))
    (h3 : locs 3 = .heapRef 5) :
    Jvm.runJvmResFast cacheHooks (f + 4) Cache_prune_prog 5 (Cache_prune_prog.drop 5)
      ⟨5, [], locs, pruneHeap mElems gElems idx lastKey, ()⟩ =
    some (.unit, ⟨28, [], locs, pruneHeap mElems gElems idx lastKey, ()⟩) := by
  conv => lhs; arg 5; whnf
  rw [show f + 4 = (f + 3) + 1 from rfl, step_aload h3]
  rw [show f + 3 = (f + 2) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step cacheHooks (stk' := [.i32 0]) (jh' := pruneHeap mElems gElems idx lastKey) (hp' := ())
    (by
      change Sum.inl (some (Jvm.JvmState.mk 7 (.i32 (if idx.toNat < gElems.size then 1 else 0) :: []) locs (pruneHeap mElems gElems idx lastKey) ())) = _
      simp [hge])]
  rw [show f + 2 = (f + 1) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cacheHooks rfl]
  rfl

private theorem cache_prune_step_evict {f : Nat}
    {mElems gElems : Array CacheVal} {idx : UInt32} {lastKey : CacheVal}
    {k : String} {lastGen minGen : Int64} {locs : Nat → CacheVal}
    (hlt : idx.toNat < gElems.size)
    (hget : gElems[idx.toNat]? = some (.pair (.str k) (.boxedLong lastGen.toUInt64)))
    (hgen : lastGen < minGen)
    (hpop : ((mapLookup mElems k).getD .null).isCat2 = false)
    (h0 : locs 0 = .heapRef 4)
    (h1 : locs 1 = .i64 minGen.toUInt64)
    (h3 : locs 3 = .heapRef 5) :
    Jvm.runJvmResFast cacheHooks (f + 24) Cache_prune_prog 5 (Cache_prune_prog.drop 5)
      ⟨5, [], locs, pruneHeap mElems gElems idx lastKey, ()⟩ =
    Jvm.runJvmResFast cacheHooks (f + 1) Cache_prune_prog 5 (Cache_prune_prog.drop 5)
      ⟨5, [], Jvm.setLocal locs 4 (.pair (.str k) (.boxedLong lastGen.toUInt64)),
        pruneHeap (mapRemoveKey mElems k) (mapRemoveKey gElems k) (idx + 1 - 1) .null, ()⟩ := by
  have hlcmp := int64_lcmp_of_lt hgen
  conv => lhs; arg 5; whnf
  -- PC 5: aload 3
  rw [show f + 24 = (f + 23) + 1 from rfl, step_aload h3]
  -- PC 6: Iterator.hasNext -> 1
  rw [show f + 23 = (f + 22) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step cacheHooks (stk' := [.i32 1]) (jh' := pruneHeap mElems gElems idx lastKey) (hp' := ())
    (by
      change Sum.inl (some (Jvm.JvmState.mk 7 (.i32 (if idx.toNat < gElems.size then 1 else 0) :: []) locs (pruneHeap mElems gElems idx lastKey) ())) = _
      simp [hlt])]
  -- PC 7: ifeq 28 -> fallthrough
  rw [show f + 22 = (f + 21) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough cacheHooks (by decide)]
  -- PC 8: aload 3
  rw [show f + 21 = (f + 20) + 1 from rfl, step_aload h3]
  -- PC 9: Iterator.next
  rw [show f + 20 = (f + 19) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step cacheHooks
    (stk' := [.pair (.str k) (.boxedLong lastGen.toUInt64)])
    (jh' := pruneHeap mElems gElems (idx + 1) (.str k)) (hp' := ())
    (by
      change (match gElems[idx.toNat]? with
        | some (.pair k' v') =>
          Sum.inl (some (Jvm.JvmState.mk 10 [.pair k' v'] locs (pruneHeap mElems gElems (idx + 1) k') ()))
        | _ => Sum.inr none) = _
      rw [hget])]
  -- PC 10..15: checkcast Map$Entry, astore 4, aload 4, getValue, checkcast Number, longValue
  rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 6 (f + 19)]
  change Jvm.runJvmResFast cacheHooks (f + 13) Cache_prune_prog 16 (Cache_prune_prog.drop 16)
    ⟨16, [.i64 lastGen.toUInt64],
      Jvm.setLocal locs 4 (.pair (.str k) (.boxedLong lastGen.toUInt64)),
      pruneHeap mElems gElems (idx + 1) (.str k), ()⟩ = _
  conv => lhs; arg 5; whnf
  -- PC 16: lload 1
  rw [show f + 13 = (f + 12) + 1 from rfl, step_lload (v := .i64 minGen.toUInt64) (by simp [Jvm.setLocal, h1])]
  -- PC 17: lcmp
  rw [show f + 12 = (f + 11) + 1 from rfl, step_lcmp_i64, hlcmp]
  -- PC 18: ifge 5 -> fallthrough since 4294967295 is negative
  rw [show f + 11 = (f + 10) + 1 from rfl, step_ifge_fallthrough (by decide)]
  -- PC 19: aload 0
  rw [show f + 10 = (f + 9) + 1 from rfl, step_aload (v := .heapRef 4) (by simp [Jvm.setLocal, h0])]
  -- PC 20..23: getfield mutableMap, aload 4, getKey, Map.remove
  rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 4 (f + 9)]
  change Jvm.runJvmResFast cacheHooks (f + 5) Cache_prune_prog 24 (Cache_prune_prog.drop 24)
    ⟨24, [(mapLookup mElems k).getD .null], Jvm.setLocal locs 4 (.pair (.str k) (.boxedLong lastGen.toUInt64)),
      pruneHeap (mapRemoveKey mElems k) gElems (idx + 1) (.str k), ()⟩ = _
  conv => lhs; arg 5; whnf
  -- PC 24: pop
  rw [show f + 5 = (f + 4) + 1 from rfl, step_pop hpop]
  -- PC 25: aload 3
  rw [show f + 4 = (f + 3) + 1 from rfl, step_aload (v := .heapRef 5) (by simp [Jvm.setLocal, h3])]
  -- PC 26: Iterator.remove
  rw [show f + 3 = (f + 2) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step cacheHooks (stk' := [])
    (jh' := pruneHeap (mapRemoveKey mElems k) (mapRemoveKey gElems k) (idx + 1 - 1) .null) (hp' := ()) rfl]
  -- PC 27: goto 5
  rw [show f + 2 = (f + 1) + 1 from rfl, Jvm.runJvmResFast_goto cacheHooks]

private theorem cache_prune_step_retain {f : Nat}
    {mElems gElems : Array CacheVal} {idx : UInt32} {lastKey : CacheVal}
    {k : String} {lastGen minGen : Int64} {locs : Nat → CacheVal}
    (hlt : idx.toNat < gElems.size)
    (hget : gElems[idx.toNat]? = some (.pair (.str k) (.boxedLong lastGen.toUInt64)))
    (hgen : ¬(lastGen < minGen))
    (h1 : locs 1 = .i64 minGen.toUInt64)
    (h3 : locs 3 = .heapRef 5) :
    Jvm.runJvmResFast cacheHooks (f + 15) Cache_prune_prog 5 (Cache_prune_prog.drop 5)
      ⟨5, [], locs, pruneHeap mElems gElems idx lastKey, ()⟩ =
    Jvm.runJvmResFast cacheHooks (f + 1) Cache_prune_prog 5 (Cache_prune_prog.drop 5)
      ⟨5, [], Jvm.setLocal locs 4 (.pair (.str k) (.boxedLong lastGen.toUInt64)),
        pruneHeap mElems gElems (idx + 1) (.str k), ()⟩ := by
  have hge := int64_lcmp_ge_sle_true hgen
  conv => lhs; arg 5; whnf
  -- PC 5: aload 3
  rw [show f + 15 = (f + 14) + 1 from rfl, step_aload h3]
  -- PC 6: Iterator.hasNext -> 1
  rw [show f + 14 = (f + 13) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step cacheHooks (stk' := [.i32 1]) (jh' := pruneHeap mElems gElems idx lastKey) (hp' := ())
    (by
      change Sum.inl (some (Jvm.JvmState.mk 7 (.i32 (if idx.toNat < gElems.size then 1 else 0) :: []) locs (pruneHeap mElems gElems idx lastKey) ())) = _
      simp [hlt])]
  -- PC 7: ifeq 28 -> fallthrough
  rw [show f + 13 = (f + 12) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough cacheHooks (by decide)]
  -- PC 8: aload 3
  rw [show f + 12 = (f + 11) + 1 from rfl, step_aload h3]
  -- PC 9: Iterator.next
  rw [show f + 11 = (f + 10) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step cacheHooks
    (stk' := [.pair (.str k) (.boxedLong lastGen.toUInt64)])
    (jh' := pruneHeap mElems gElems (idx + 1) (.str k)) (hp' := ())
    (by
      change (match gElems[idx.toNat]? with
        | some (.pair k' v') =>
          Sum.inl (some (Jvm.JvmState.mk 10 [.pair k' v'] locs (pruneHeap mElems gElems (idx + 1) k') ()))
        | _ => Sum.inr none) = _
      rw [hget])]
  -- PC 10..15: checkcast Map$Entry, astore 4, aload 4, getValue, checkcast Number, longValue
  rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 6 (f + 10)]
  change Jvm.runJvmResFast cacheHooks (f + 4) Cache_prune_prog 16 (Cache_prune_prog.drop 16)
    ⟨16, [.i64 lastGen.toUInt64],
      Jvm.setLocal locs 4 (.pair (.str k) (.boxedLong lastGen.toUInt64)),
      pruneHeap mElems gElems (idx + 1) (.str k), ()⟩ = _
  conv => lhs; arg 5; whnf
  -- PC 16: lload 1
  rw [show f + 4 = (f + 3) + 1 from rfl, step_lload (v := .i64 minGen.toUInt64) (by simp [Jvm.setLocal, h1])]
  -- PC 17: lcmp
  rw [show f + 3 = (f + 2) + 1 from rfl, step_lcmp_i64]
  -- PC 18: ifge 5 -> branch back to PC 5
  rw [show f + 2 = (f + 1) + 1 from rfl, step_ifge_branch hge]

/-! ### Cache -/

theorem cache_clinit_equiv :
    Jvm.runJvm cacheHooks 10 Cache_clinit_prog (initCacheState []) = some .unit := rfl

theorem cache_init_equiv :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance cacheCls [])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 40 Cache_init_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .allocRef "load"), (2, .allocRef "getGen")] h) =
        some (.unit, endSt) ∧
      cGetField? endSt.jvmHeap selfAddr cacheCls "mutableMap" = some (.heapRef 2) ∧
      cGetField? endSt.jvmHeap selfAddr cacheCls "lastAccessedGenerationMap" = some (.heapRef 4) :=
  ⟨_, rfl, rfl, rfl⟩

theorem cache_getMap_equiv (m : CacheVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance cacheCls [("mutableMap", m)])
    Jvm.runJvm cacheHooks 10 Cache_getMap_prog (initCacheState [(0, .heapRef selfAddr)] h) = some m := rfl

theorem cache_get_hit_equiv (loadFn : String → CacheVal) (gen oldGen : UInt64) (k v : String) :
    let (mAddr, h0) := allocMap {} #[.pair (.str k) (.str v)]
    let (gAddr, h1) := allocMap h0 #[.pair (.str k) (.boxedLong oldGen)]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
       ("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    ∃ endSt,
      Jvm.runJvmRes (mkCacheHooks loadFn gen) 60 Cache_get_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .str k)] h2) = some (.str v, endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some #[.pair (.str k) (.str v)] ∧
      getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str k) (.boxedLong gen)] := by
  have hkk : (k == k) = true := beq_self_eq_true k
  dsimp only
  let hooks := mkCacheHooks loadFn gen
  let hInit : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" #[.pair (.str k) (.str v)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 0)],
       .objArray "java/lang/Object" #[.pair (.str k) (.boxedLong oldGen)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 2)],
       .instance cacheCls [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
         ("mutableMap", .heapRef 1), ("lastAccessedGenerationMap", .heapRef 3)]], []⟩
  let hEnd : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" #[.pair (.str k) (.str v)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 0)],
       .objArray "java/lang/Object" #[.pair (.str k) (.boxedLong gen)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 2)],
       .instance cacheCls [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
         ("mutableMap", .heapRef 1), ("lastAccessedGenerationMap", .heapRef 3)]], []⟩
  let locs0 := (initCacheState [(0, .heapRef 4), (1, .str k)] hInit).locals
  let locs1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs0 2 (.heapRef 1)) 3 (.str k)) 4 (.i32 0)
  let locs2 := Jvm.setLocal locs1 5 (.str v)
  let locs3 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs2 2 (.str v)) 3 (.str v)) 4 (.i32 0)
  have hrun :
      Jvm.runJvmResFast hooks 60 Cache_get_prog 0 Cache_get_prog
        (initCacheState [(0, .heapRef 4), (1, .str k)] hInit) =
      some (.str v, ⟨44, [.str v], locs3, hEnd, ()⟩) := by
    -- PC 0..8: aload 0, getfield mutableMap, astore 2, aload 1, astore 3, iconst 0, istore 4, aload 2, aload 3
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 9 60]
    change Jvm.runJvmResFast hooks 51 Cache_get_prog 9 (Cache_get_prog.drop 9)
      ⟨9, [.str k, .heapRef 1], locs1, hInit, ()⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 9: Map.get -> .str v
    rw [show (51 : Nat) = 50 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.str v]) (jh' := hInit) (hp' := ())
      (by
        change Sum.inl (some (Jvm.JvmState.mk 10 [(mapLookup #[.pair (.str k) (.str v)] k).getD .null] locs1 hInit ())) = _
        simp [mapLookup])]
    -- PC 10..11: astore 5, aload 5
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 2 50]
    change Jvm.runJvmResFast hooks 48 Cache_get_prog 12 (Cache_get_prog.drop 12)
      ⟨12, [.str v], locs2, hInit, ()⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 12: ifnonnull 27 -> branch to PC 27
    rw [show (48 : Nat) = 47 + 1 from rfl, Jvm.runJvmResFast_ifnonnull_branch hooks rfl]
    -- PC 27..39: aload 5, nop, astore 2, aload 2, astore 3, iconst 0, istore 4,
    --            aload 0, getfield lastAccessedGenerationMap, aload 1, aload 0, getfield getGenerationIndex, invoke
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 13 47]
    change Jvm.runJvmResFast hooks 34 Cache_get_prog 40 (Cache_get_prog.drop 40)
      ⟨40, [.boxedLong gen, .str k, .heapRef 3], locs3, hInit, ()⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 40: Map.put on lastAccessedGenerationMap
    rw [show (34 : Nat) = 33 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.boxedLong oldGen]) (jh' := hEnd) (hp' := ())
      (by
        change Sum.inl (some (Jvm.JvmState.mk 41 [(mapLookup #[.pair (.str k) (.boxedLong oldGen)] k).getD .null] locs3
          (setMapEntries hInit 3 (mapPutEntry #[.pair (.str k) (.boxedLong oldGen)] k (.boxedLong gen))) ())) = _
        rw [show mapLookup #[.pair (.str k) (.boxedLong oldGen)] k = some (.boxedLong oldGen) by simp [mapLookup],
            show mapPutEntry #[.pair (.str k) (.boxedLong oldGen)] k (.boxedLong gen) = #[.pair (.str k) (.boxedLong gen)] by simp [mapPutEntry]]
        rfl)]
    -- PC 41..44: pop, nop, aload 2, areturn
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 hooks 60 _ _ _ rfl hrun, rfl, rfl⟩

theorem cache_get_miss_equiv (loadFn : String → String) (gen : UInt64) (k : String) :
    let (mAddr, h0) := allocMap {} #[]
    let (gAddr, h1) := allocMap h0 #[]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
       ("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    ∃ endSt,
      Jvm.runJvmRes (mkCacheHooks (fun s => .str (loadFn s)) gen) 60 Cache_get_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .str k)] h2) = some (.str (loadFn k), endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some #[.pair (.str k) (.str (loadFn k))] ∧
      getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str k) (.boxedLong gen)] :=
  ⟨_, rfl, rfl, rfl⟩

theorem cache_getWithQuery_hit_equiv (gen oldGen : UInt64) (k v : String) :
    let (mAddr, h0) := allocMap {} #[.pair (.str k) (.str v)]
    let (gAddr, h1) := allocMap h0 #[.pair (.str k) (.boxedLong oldGen)]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
       ("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    ∃ endSt,
      Jvm.runJvmRes (mkCacheHooks (genIndex := gen)) 60 Cache_getWithQuery_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .str k), (2, .allocRef "createPerm")] h2) =
        some (.str v, endSt) ∧
      getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str k) (.boxedLong gen)] := by
  have hkk : (k == k) = true := beq_self_eq_true k
  dsimp only
  let hooks := mkCacheHooks (genIndex := gen)
  let hInit : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" #[.pair (.str k) (.str v)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 0)],
       .objArray "java/lang/Object" #[.pair (.str k) (.boxedLong oldGen)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 2)],
       .instance cacheCls [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
         ("mutableMap", .heapRef 1), ("lastAccessedGenerationMap", .heapRef 3)]], []⟩
  let hEnd : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" #[.pair (.str k) (.str v)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 0)],
       .objArray "java/lang/Object" #[.pair (.str k) (.boxedLong gen)],
       .instance "java/util/LinkedHashMap" [("entries", .heapRef 2)],
       .instance cacheCls [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
         ("mutableMap", .heapRef 1), ("lastAccessedGenerationMap", .heapRef 3)]], []⟩
  let locs0 := (initCacheState [(0, .heapRef 4), (1, .str k), (2, .allocRef "createPerm")] hInit).locals
  let locs1 := Jvm.setLocal locs0 3 (.str v)
  have hrun :
      Jvm.runJvmResFast hooks 60 Cache_getWithQuery_prog 0 Cache_getWithQuery_prog
        (initCacheState [(0, .heapRef 4), (1, .str k), (2, .allocRef "createPerm")] hInit) =
      some (.str v, ⟨43, [.str v], locs1, hEnd, ()⟩) := by
    -- PC 0..5: checkNotNullParameter, aload 0, getfield mutableMap, aload 1
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 6 60]
    change Jvm.runJvmResFast hooks 54 Cache_getWithQuery_prog 6 (Cache_getWithQuery_prog.drop 6)
      ⟨6, [.str k, .heapRef 1], locs0, hInit, ()⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 6: Map.get -> .str v
    rw [show (54 : Nat) = 53 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.str v]) (jh' := hInit) (hp' := ())
      (by
        change Sum.inl (some (Jvm.JvmState.mk 7 [(mapLookup #[.pair (.str k) (.str v)] k).getD .null] locs0 hInit ())) = _
        simp [mapLookup])]
    -- PC 7..8: astore 3, aload 3
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 2 53]
    change Jvm.runJvmResFast hooks 51 Cache_getWithQuery_prog 9 (Cache_getWithQuery_prog.drop 9)
      ⟨9, [.str v], locs1, hInit, ()⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 9: ifnull 20 -> fallthrough
    rw [show (51 : Nat) = 50 + 1 from rfl, step_ifnull_fallthrough hooks rfl]
    -- PC 10..15: getfield lastAccessedGenerationMap, aload 1, getfield getGenerationIndex, invoke
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 6 50]
    change Jvm.runJvmResFast hooks 44 Cache_getWithQuery_prog 16 (Cache_getWithQuery_prog.drop 16)
      ⟨16, [.boxedLong gen, .str k, .heapRef 3], locs1, hInit, ()⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 16: Map.put on lastAccessedGenerationMap
    rw [show (44 : Nat) = 43 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.boxedLong oldGen]) (jh' := hEnd) (hp' := ())
      (by
        change Sum.inl (some (Jvm.JvmState.mk 17 [(mapLookup #[.pair (.str k) (.boxedLong oldGen)] k).getD .null] locs1
          (setMapEntries hInit 3 (mapPutEntry #[.pair (.str k) (.boxedLong oldGen)] k (.boxedLong gen))) ())) = _
        rw [show mapLookup #[.pair (.str k) (.boxedLong oldGen)] k = some (.boxedLong oldGen) by simp [mapLookup],
            show mapPutEntry #[.pair (.str k) (.boxedLong oldGen)] k (.boxedLong gen) = #[.pair (.str k) (.boxedLong gen)] by simp [mapPutEntry]]
        rfl)]
    -- PC 17..19: pop, aload 3, goto 43, areturn
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 hooks 60 _ _ _ rfl hrun, rfl⟩

theorem cache_getWithQuery_miss_equiv (loadFn : String → CacheVal) (gen : UInt64) (qKey pKey : String) :
    let (mAddr, h0) := allocMap {} #[]
    let (gAddr, h1) := allocMap h0 #[]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("load", .allocRef "load"), ("getGenerationIndex", .allocRef "getGen"),
       ("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    ∃ endSt,
      Jvm.runJvmRes (mkCacheHooks loadFn gen pKey) 80 Cache_getWithQuery_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .str qKey), (2, .allocRef "createPerm")] h2) =
        some (loadFn pKey, endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some #[.pair (.str pKey) (loadFn pKey)] ∧
      getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str pKey) (.boxedLong gen)] :=
  ⟨_, rfl, rfl, rfl⟩

theorem cache_prune_evicts_old_equiv (k : String) (v : CacheVal) (hv : v.isCat2 = false)
    (lastGen minGen : Int64) (hlt : lastGen < minGen) :
    let (mAddr, h0) := allocMap {} #[.pair (.str k) v]
    let (gAddr, h1) := allocMap h0 #[.pair (.str k) (.boxedLong lastGen.toUInt64)]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 40 Cache_prune_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .i64 minGen.toUInt64)] h2) = some (.unit, endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some #[] ∧
      getMapEntries? endSt.jvmHeap gAddr = some #[] := by
  dsimp only
  let st0 := initCacheState
    [(0, .heapRef ((allocMap (allocMap {} #[.pair (.str k) v]).2 #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).2.alloc
      (.instance cacheCls [("mutableMap", .heapRef (allocMap {} #[.pair (.str k) v]).1),
        ("lastAccessedGenerationMap", .heapRef (allocMap (allocMap {} #[.pair (.str k) v]).2
          #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).1)])).1),
     (1, .i64 minGen.toUInt64)]
    ((allocMap (allocMap {} #[.pair (.str k) v]).2 #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).2.alloc
      (.instance cacheCls [("mutableMap", .heapRef (allocMap {} #[.pair (.str k) v]).1),
        ("lastAccessedGenerationMap", .heapRef (allocMap (allocMap {} #[.pair (.str k) v]).2
          #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).1)])).2
  have hfast :
      Jvm.runJvmResFast cacheHooks 40 Cache_prune_prog 0 Cache_prune_prog st0 =
      some (.unit, ⟨28, [],
        Jvm.setLocal (Jvm.setLocal (initCacheState [(0, .heapRef 4), (1, .i64 minGen.toUInt64)] st0.jvmHeap).locals
          3 (.heapRef 5)) 4 (.pair (.str k) (.boxedLong lastGen.toUInt64)),
        pruneHeap #[] #[] (0 + 1 - 1) .null, ()⟩) := by
    rw [show (40 : Nat) = 34 + 6 from rfl]
    have he := cache_prune_enter (f := 34) #[.pair (.str k) v] #[.pair (.str k) (.boxedLong lastGen.toUInt64)] minGen
    dsimp only at he; rw [he]
    rw [show (34 + 1 : Nat) = 11 + 24 from rfl,
      cache_prune_step_evict (k := k) (lastGen := lastGen) (minGen := minGen)
        (by simp) rfl hlt (by simp [mapLookup, hv]) rfl rfl rfl]
    have hrm1 : mapRemoveKey #[.pair (.str k) v] k = #[] := by simp [mapRemoveKey]
    have hrm2 : mapRemoveKey #[.pair (.str k) (.boxedLong lastGen.toUInt64)] k = #[] := by simp [mapRemoveKey]
    rw [hrm1, hrm2]
    rw [show (11 + 1 : Nat) = 8 + 4 from rfl, cache_prune_loop_done (by simp) rfl]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 40 _ _ _ rfl hfast, rfl, rfl⟩

theorem cache_prune_retains_recent_equiv (k : String) (v : CacheVal) (lastGen minGen : Int64)
    (hge : ¬(lastGen < minGen)) :
    let (mAddr, h0) := allocMap {} #[.pair (.str k) v]
    let (gAddr, h1) := allocMap h0 #[.pair (.str k) (.boxedLong lastGen.toUInt64)]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 40 Cache_prune_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .i64 minGen.toUInt64)] h2) = some (.unit, endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some #[.pair (.str k) v] ∧
      getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str k) (.boxedLong lastGen.toUInt64)] := by
  dsimp only
  let st0 := initCacheState
    [(0, .heapRef ((allocMap (allocMap {} #[.pair (.str k) v]).2 #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).2.alloc
      (.instance cacheCls [("mutableMap", .heapRef (allocMap {} #[.pair (.str k) v]).1),
        ("lastAccessedGenerationMap", .heapRef (allocMap (allocMap {} #[.pair (.str k) v]).2
          #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).1)])).1),
     (1, .i64 minGen.toUInt64)]
    ((allocMap (allocMap {} #[.pair (.str k) v]).2 #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).2.alloc
      (.instance cacheCls [("mutableMap", .heapRef (allocMap {} #[.pair (.str k) v]).1),
        ("lastAccessedGenerationMap", .heapRef (allocMap (allocMap {} #[.pair (.str k) v]).2
          #[.pair (.str k) (.boxedLong lastGen.toUInt64)]).1)])).2
  have hfast :
      Jvm.runJvmResFast cacheHooks 40 Cache_prune_prog 0 Cache_prune_prog st0 =
      some (.unit, ⟨28, [],
        Jvm.setLocal (Jvm.setLocal (initCacheState [(0, .heapRef 4), (1, .i64 minGen.toUInt64)] st0.jvmHeap).locals
          3 (.heapRef 5)) 4 (.pair (.str k) (.boxedLong lastGen.toUInt64)),
        pruneHeap #[.pair (.str k) v] #[.pair (.str k) (.boxedLong lastGen.toUInt64)] (0 + 1) (.str k), ()⟩) := by
    rw [show (40 : Nat) = 34 + 6 from rfl]
    have he := cache_prune_enter (f := 34) #[.pair (.str k) v] #[.pair (.str k) (.boxedLong lastGen.toUInt64)] minGen
    dsimp only at he; rw [he]
    rw [show (34 + 1 : Nat) = 20 + 15 from rfl,
      cache_prune_step_retain (k := k) (lastGen := lastGen) (minGen := minGen)
        (by simp) rfl hge rfl rfl]
    rw [show (20 + 1 : Nat) = 17 + 4 from rfl, cache_prune_loop_done (by simp) rfl]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 40 _ _ _ rfl hfast, rfl, rfl⟩

theorem cache_prune_boundary_retains_equiv (k : String) (v : CacheVal) (gen : Int64) :
    let (mAddr, h0) := allocMap {} #[.pair (.str k) v]
    let (gAddr, h1) := allocMap h0 #[.pair (.str k) (.boxedLong gen.toUInt64)]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 40 Cache_prune_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .i64 gen.toUInt64)] h2) = some (.unit, endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some #[.pair (.str k) v] ∧
      getMapEntries? endSt.jvmHeap gAddr = some #[.pair (.str k) (.boxedLong gen.toUInt64)] :=
  cache_prune_retains_recent_equiv k v gen gen (fun h => by
    have hs := (int64_slt_iff gen gen).mpr h
    simp [BitVec.slt] at hs)

theorem cache_prune_multi_equiv (k1 k2 : String) (hne : k1 ≠ k2)
    (v1 v2 : CacheVal) (hv1 : v1.isCat2 = false) (hv2 : v2.isCat2 = false)
    (g1 g2 minGen : Int64) :
    let (mAddr, h0) := allocMap {} #[.pair (.str k1) v1, .pair (.str k2) v2]
    let (gAddr, h1) := allocMap h0 #[.pair (.str k1) (.boxedLong g1.toUInt64),
                                     .pair (.str k2) (.boxedLong g2.toUInt64)]
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    let expectedM : Array CacheVal :=
      Array.mk ((if g1 < minGen then [] else [.pair (.str k1) v1]) ++
                (if g2 < minGen then [] else [.pair (.str k2) v2]))
    let expectedG : Array CacheVal :=
      Array.mk ((if g1 < minGen then [] else [.pair (.str k1) (.boxedLong g1.toUInt64)]) ++
                (if g2 < minGen then [] else [.pair (.str k2) (.boxedLong g2.toUInt64)]))
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 80 Cache_prune_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .i64 minGen.toUInt64)] h2) = some (.unit, endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some expectedM ∧
      getMapEntries? endSt.jvmHeap gAddr = some expectedG := by
  have hk12e : (k1 == k2) = false := Jvm.beq_false_of_ne' hne
  have hk12 : (k1 != k2) = true := Jvm.bne_true_of_ne' hne
  have hk21 : (k2 != k1) = true := Jvm.bne_true_of_ne' (Ne.symm hne)
  dsimp only
  let m0 : Array CacheVal := #[.pair (.str k1) v1, .pair (.str k2) v2]
  let g0 : Array CacheVal := #[.pair (.str k1) (.boxedLong g1.toUInt64), .pair (.str k2) (.boxedLong g2.toUInt64)]
  let st0 := initCacheState
    [(0, .heapRef ((allocMap (allocMap {} m0).2 g0).2.alloc
      (.instance cacheCls [("mutableMap", .heapRef (allocMap {} m0).1),
        ("lastAccessedGenerationMap", .heapRef (allocMap (allocMap {} m0).2 g0).1)])).1),
     (1, .i64 minGen.toUInt64)]
    ((allocMap (allocMap {} m0).2 g0).2.alloc
      (.instance cacheCls [("mutableMap", .heapRef (allocMap {} m0).1),
        ("lastAccessedGenerationMap", .heapRef (allocMap (allocMap {} m0).2 g0).1)])).2
  let locsEnd := Jvm.setLocal
    (Jvm.setLocal
      (Jvm.setLocal (initCacheState [(0, .heapRef 4), (1, .i64 minGen.toUInt64)] st0.jvmHeap).locals 3 (.heapRef 5))
      4 (.pair (.str k1) (.boxedLong g1.toUInt64)))
    4 (.pair (.str k2) (.boxedLong g2.toUInt64))
  by_cases h1 : g1 < minGen <;> by_cases h2 : g2 < minGen
  · -- Both g1 and g2 evicted
    have hfast :
        Jvm.runJvmResFast cacheHooks 80 Cache_prune_prog 0 Cache_prune_prog st0 =
        some (.unit, ⟨28, [], locsEnd, pruneHeap #[] #[] (0 + 1 - 1 + 1 - 1) .null, ()⟩) := by
      rw [show (80 : Nat) = 74 + 6 from rfl]
      have he := cache_prune_enter (f := 74) m0 g0 minGen
      dsimp only at he; rw [he]
      rw [show (74 + 1 : Nat) = 51 + 24 from rfl,
        cache_prune_step_evict (k := k1) (lastGen := g1) (minGen := minGen)
          (by simp [g0]) rfl h1 (by simp [m0, mapLookup, hv1]) rfl rfl rfl]
      have hrm1m : mapRemoveKey m0 k1 = #[.pair (.str k2) v2] := by simp [m0, mapRemoveKey, hk21]
      have hrm1g : mapRemoveKey g0 k1 = #[.pair (.str k2) (.boxedLong g2.toUInt64)] := by simp [g0, mapRemoveKey, hk21]
      rw [hrm1m, hrm1g]
      rw [show (51 + 1 : Nat) = 28 + 24 from rfl,
        cache_prune_step_evict (k := k2) (lastGen := g2) (minGen := minGen)
          (by simp) rfl h2 (by simp [mapLookup, hv2]) rfl rfl rfl]
      have hrm2m : mapRemoveKey #[.pair (.str k2) v2] k2 = #[] := by simp [mapRemoveKey]
      have hrm2g : mapRemoveKey #[.pair (.str k2) (.boxedLong g2.toUInt64)] k2 = #[] := by simp [mapRemoveKey]
      rw [hrm2m, hrm2g]
      rw [show (28 + 1 : Nat) = 25 + 4 from rfl, cache_prune_loop_done (by simp) rfl]
      rfl
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 80 _ _ _ rfl hfast,
      by simp [h1, h2]; rfl, by simp [h1, h2]; rfl⟩
  · -- g1 evicted, g2 retained (verifies iterator idx decrement visits g2!)
    have hfast :
        Jvm.runJvmResFast cacheHooks 80 Cache_prune_prog 0 Cache_prune_prog st0 =
        some (.unit, ⟨28, [], locsEnd,
          pruneHeap #[.pair (.str k2) v2] #[.pair (.str k2) (.boxedLong g2.toUInt64)]
            (0 + 1 - 1 + 1) (.str k2), ()⟩) := by
      rw [show (80 : Nat) = 74 + 6 from rfl]
      have he := cache_prune_enter (f := 74) m0 g0 minGen
      dsimp only at he; rw [he]
      rw [show (74 + 1 : Nat) = 51 + 24 from rfl,
        cache_prune_step_evict (k := k1) (lastGen := g1) (minGen := minGen)
          (by simp [g0]) rfl h1 (by simp [m0, mapLookup, hv1]) rfl rfl rfl]
      have hrm1m : mapRemoveKey m0 k1 = #[.pair (.str k2) v2] := by simp [m0, mapRemoveKey, hk21]
      have hrm1g : mapRemoveKey g0 k1 = #[.pair (.str k2) (.boxedLong g2.toUInt64)] := by simp [g0, mapRemoveKey, hk21]
      rw [hrm1m, hrm1g]
      rw [show (51 + 1 : Nat) = 37 + 15 from rfl,
        cache_prune_step_retain (k := k2) (lastGen := g2) (minGen := minGen)
          (by simp) rfl h2 rfl rfl]
      rw [show (37 + 1 : Nat) = 34 + 4 from rfl, cache_prune_loop_done (by simp) rfl]
      rfl
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 80 _ _ _ rfl hfast,
      by simp [h1, h2]; rfl, by simp [h1, h2]; rfl⟩
  · -- g1 retained, g2 evicted
    have hfast :
        Jvm.runJvmResFast cacheHooks 80 Cache_prune_prog 0 Cache_prune_prog st0 =
        some (.unit, ⟨28, [], locsEnd,
          pruneHeap #[.pair (.str k1) v1] #[.pair (.str k1) (.boxedLong g1.toUInt64)]
            (0 + 1 + 1 - 1) .null, ()⟩) := by
      rw [show (80 : Nat) = 74 + 6 from rfl]
      have he := cache_prune_enter (f := 74) m0 g0 minGen
      dsimp only at he; rw [he]
      rw [show (74 + 1 : Nat) = 60 + 15 from rfl,
        cache_prune_step_retain (k := k1) (lastGen := g1) (minGen := minGen)
          (by simp [g0]) rfl h1 rfl rfl]
      rw [show (60 + 1 : Nat) = 37 + 24 from rfl,
        cache_prune_step_evict (k := k2) (lastGen := g2) (minGen := minGen)
          (by simp [g0]) rfl h2 (by simp [m0, mapLookup, hk12e, hv2]) rfl rfl rfl]
      have hrm2m : mapRemoveKey m0 k2 = #[.pair (.str k1) v1] := by simp [m0, mapRemoveKey, hk12]
      have hrm2g : mapRemoveKey g0 k2 = #[.pair (.str k1) (.boxedLong g1.toUInt64)] := by simp [g0, mapRemoveKey, hk12]
      rw [hrm2m, hrm2g]
      rw [show (37 + 1 : Nat) = 34 + 4 from rfl, cache_prune_loop_done (by simp) rfl]
      rfl
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 80 _ _ _ rfl hfast,
      by simp [h1, h2]; rfl, by simp [h1, h2]; rfl⟩
  · -- Both g1 and g2 retained
    have hfast :
        Jvm.runJvmResFast cacheHooks 80 Cache_prune_prog 0 Cache_prune_prog st0 =
        some (.unit, ⟨28, [], locsEnd,
          pruneHeap m0 g0 (0 + 1 + 1) (.str k2), ()⟩) := by
      rw [show (80 : Nat) = 74 + 6 from rfl]
      have he := cache_prune_enter (f := 74) m0 g0 minGen
      dsimp only at he; rw [he]
      rw [show (74 + 1 : Nat) = 60 + 15 from rfl,
        cache_prune_step_retain (k := k1) (lastGen := g1) (minGen := minGen)
          (by simp [g0]) rfl h1 rfl rfl]
      rw [show (60 + 1 : Nat) = 46 + 15 from rfl,
        cache_prune_step_retain (k := k2) (lastGen := g2) (minGen := minGen)
          (by simp [g0]) rfl h2 rfl rfl]
      rw [show (46 + 1 : Nat) = 43 + 4 from rfl, cache_prune_loop_done (by simp [g0]) rfl]
      rfl
    exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 80 _ _ _ rfl hfast,
      by simp [h1, h2]; rfl, by simp [h1, h2]; rfl⟩

private def mkCacheMArray (entries : List (String × CacheVal × Int64)) : Array CacheVal :=
  Array.mk (entries.map fun e => .pair (.str e.1) e.2.1)

private def mkCacheGArray (entries : List (String × CacheVal × Int64)) : Array CacheVal :=
  Array.mk (entries.map fun e => .pair (.str e.1) (.boxedLong e.2.2.toUInt64))

private theorem filter_not_mem_keys {α : Type} (xs : List (String × α)) (k : String)
    (hnot : k ∉ xs.map Prod.fst) (f : String × α → CacheVal)
    (hf : ∀ x ∈ xs, ∃ v, f x = .pair (.str x.1) v) :
    (xs.map f).filter (fun e => match e with | .pair (.str ek) _ => ek != k | _ => true) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    obtain ⟨v, hfv⟩ := hf hd (List.mem_cons_self ..)
    have hne : (hd.1 != k) = true := Jvm.bne_true_of_ne' (Ne.symm hnot.1)
    simp only [List.map_cons, List.filter_cons, hfv, hne, ↓reduceIte]
    congr 1
    exact ih hnot.2 (fun x hx => hf x (List.mem_cons_of_mem _ hx))

private theorem mapRemoveKey_mkCacheMArray (kept tl : List (String × CacheVal × Int64))
    (k : String) (v : CacheVal) (g : Int64)
    (hk1 : k ∉ kept.map Prod.fst) (hk2 : k ∉ tl.map Prod.fst) :
    mapRemoveKey (mkCacheMArray (kept ++ (k, v, g) :: tl)) k = mkCacheMArray (kept ++ tl) := by
  unfold mapRemoveKey mkCacheMArray
  simp only [List.map_append, List.map_cons, List.filter_append, List.filter_cons,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  rw [filter_not_mem_keys kept k hk1 _ (fun x _ => ⟨x.2.1, rfl⟩),
      filter_not_mem_keys tl k hk2 _ (fun x _ => ⟨x.2.1, rfl⟩)]

private theorem mapRemoveKey_mkCacheGArray (kept tl : List (String × CacheVal × Int64))
    (k : String) (v : CacheVal) (g : Int64)
    (hk1 : k ∉ kept.map Prod.fst) (hk2 : k ∉ tl.map Prod.fst) :
    mapRemoveKey (mkCacheGArray (kept ++ (k, v, g) :: tl)) k = mkCacheGArray (kept ++ tl) := by
  unfold mapRemoveKey mkCacheGArray
  simp only [List.map_append, List.map_cons, List.filter_append, List.filter_cons,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  congr 1
  rw [filter_not_mem_keys kept k hk1 _ (fun x _ => ⟨.boxedLong x.2.2.toUInt64, rfl⟩),
      filter_not_mem_keys tl k hk2 _ (fun x _ => ⟨.boxedLong x.2.2.toUInt64, rfl⟩)]

private theorem mapLookup_mkCacheMArray_isCat2 (entries : List (String × CacheVal × Int64)) (k : String)
    (hcat : ∀ e ∈ entries, e.2.1.isCat2 = false) :
    ((mapLookup (mkCacheMArray entries) k).getD .null).isCat2 = false := by
  unfold mapLookup mkCacheMArray
  induction entries with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.find?_cons]
    cases hb : (hd.1 == k)
    · exact ih (fun e he => hcat e (List.mem_cons_of_mem _ he))
    · simp only [Option.bind_some, Option.getD_some]
      exact hcat hd (List.mem_cons_self ..)

private theorem u32_add_one_sub_one (x : UInt32) : x + 1 - 1 = x := by
  apply UInt32.eq_of_toBitVec_eq
  bv_normalize

private theorem cache_prune_loop_inductive (rem : List (String × CacheVal × Int64)) :
    ∀ (kept : List (String × CacheVal × Int64)) (minGen : Int64) (lastKey : CacheVal)
      (locs : Nat → CacheVal) (extra : Nat),
      (kept ++ rem).length < 2 ^ 32 →
      ((kept ++ rem).map Prod.fst).Nodup →
      (∀ e ∈ kept ++ rem, e.2.1.isCat2 = false) →
      locs 0 = .heapRef 4 →
      locs 1 = .i64 minGen.toUInt64 →
      locs 3 = .heapRef 5 →
      ∃ endSt,
        Jvm.runJvmResFast cacheHooks (24 * rem.length + 4 + extra) Cache_prune_prog 5 (Cache_prune_prog.drop 5)
          ⟨5, [], locs,
            pruneHeap (mkCacheMArray (kept ++ rem)) (mkCacheGArray (kept ++ rem))
              (UInt32.ofNat kept.length) lastKey, ()⟩ =
          some (.unit, endSt) ∧
        getMapEntries? endSt.jvmHeap 1 =
          some (mkCacheMArray (kept ++ rem.filter fun e => decide (¬(e.2.2 < minGen)))) ∧
        getMapEntries? endSt.jvmHeap 3 =
          some (mkCacheGArray (kept ++ rem.filter fun e => decide (¬(e.2.2 < minGen)))) := by
  induction rem with
  | nil =>
    intro kept minGen lastKey locs extra hlen _ _ _ _ h3
    have hidx : (UInt32.ofNat kept.length).toNat = kept.length :=
      Nat.mod_eq_of_lt (by simpa using hlen)
    have hge : ¬((UInt32.ofNat kept.length).toNat < (mkCacheGArray (kept ++ [])).size) := by
      simp [mkCacheGArray, hidx]
    exact ⟨_, by rw [show 24 * ([] : List _).length + 4 + extra = extra + 4 by simp; omega]; exact cache_prune_loop_done hge h3, rfl, rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, v, g⟩
    intro kept minGen lastKey locs extra hlen hnodup hcat h0 h1 h3
    have hidx : (UInt32.ofNat kept.length).toNat = kept.length :=
      Nat.mod_eq_of_lt (by simp at hlen; omega)
    have hlt : (UInt32.ofNat kept.length).toNat < (mkCacheGArray (kept ++ (k, v, g) :: tl)).size := by
      simp [mkCacheGArray, hidx]
    have hget : (mkCacheGArray (kept ++ (k, v, g) :: tl))[(UInt32.ofNat kept.length).toNat]? =
        some (.pair (.str k) (.boxedLong g.toUInt64)) := by
      simp [mkCacheGArray, hidx]
    have hnodup' : (kept.map Prod.fst ++ k :: tl.map Prod.fst).Nodup := by
      simpa [List.map_append] using hnodup
    have hk_not_kept : k ∉ kept.map Prod.fst := by
      intro hmem
      have hd := List.nodup_append.mp hnodup'
      exact hd.2.2 k hmem k (List.mem_cons_self ..) rfl
    have hk_not_tl : k ∉ tl.map Prod.fst := by
      have hd := List.nodup_append.mp hnodup'
      exact (List.nodup_cons.mp hd.2.1).1
    by_cases hg : g < minGen
    · -- Evict `(k, v, g)`
      have hnodup_next : ((kept ++ tl).map Prod.fst).Nodup := by
        have hd := List.nodup_append.mp hnodup'
        rw [List.map_append, List.nodup_append]
        refine ⟨hd.1, (List.nodup_cons.mp hd.2.1).2, fun a ha b hb =>
          hd.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
      have hcat_next : ∀ e ∈ kept ++ tl, e.2.1.isCat2 = false := fun e he => by
        apply hcat e
        rcases List.mem_append.mp he with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      obtain ⟨endSt, hrun, hm, hgArr⟩ := ih kept minGen .null
        (Jvm.setLocal locs 4 (.pair (.str k) (.boxedLong g.toUInt64))) (extra + 1)
        (by simp at hlen ⊢; omega) hnodup_next hcat_next
        (by simp [Jvm.setLocal, h0]) (by simp [Jvm.setLocal, h1]) (by simp [Jvm.setLocal, h3])
      refine ⟨endSt, ?_, ?_, ?_⟩
      · rw [show 24 * ((k, v, g) :: tl).length + 4 + extra = (24 * tl.length + 4 + extra) + 24 by simp; omega]
        rw [cache_prune_step_evict hlt hget hg (mapLookup_mkCacheMArray_isCat2 _ k hcat) h0 h1 h3]
        rw [mapRemoveKey_mkCacheMArray kept tl k v g hk_not_kept hk_not_tl,
            mapRemoveKey_mkCacheGArray kept tl k v g hk_not_kept hk_not_tl,
            u32_add_one_sub_one]
        simpa [Nat.add_assoc] using hrun
      · simpa [List.filter_cons, hg] using hm
      · simpa [List.filter_cons, hg] using hgArr
    · -- Retain `(k, v, g)`
      have happ : kept ++ (k, v, g) :: tl = (kept ++ [(k, v, g)]) ++ tl := by simp
      have hidx1 : UInt32.ofNat kept.length + 1 = UInt32.ofNat (kept ++ [(k, v, g)]).length := by
        simp only [List.length_append, List.length_singleton]
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change (kept.length % 4294967296 + 1) % 4294967296 = (kept.length + 1) % 4294967296
        simp at hlen; omega
      obtain ⟨endSt, hrun, hm, hgArr⟩ := ih (kept ++ [(k, v, g)]) minGen (.str k)
        (Jvm.setLocal locs 4 (.pair (.str k) (.boxedLong g.toUInt64))) (extra + 10)
        (by rw [← happ]; exact hlen) (by rw [← happ]; exact hnodup) (by rw [← happ]; exact hcat)
        (by simp [Jvm.setLocal, h0]) (by simp [Jvm.setLocal, h1]) (by simp [Jvm.setLocal, h3])
      refine ⟨endSt, ?_, ?_, ?_⟩
      · rw [show 24 * ((k, v, g) :: tl).length + 4 + extra = (24 * tl.length + 4 + extra + 9) + 15 by simp; omega]
        rw [cache_prune_step_retain hlt hget hg h1 h3]
        rw [hidx1]
        have hfuel : 24 * tl.length + 4 + extra + 9 + 1 = 24 * tl.length + 4 + (extra + 10) := by omega
        rw [hfuel, happ]
        exact hrun
      · rw [List.filter_cons, decide_eq_true hg]; simpa [List.append_assoc] using hm
      · rw [List.filter_cons, decide_eq_true hg]; simpa [List.append_assoc] using hgArr

/-- Arbitrary-length inductive verification of `Cache.prune(minGen)`: for any `entries` list
with distinct keys and non-category-2 values (length `< 2^32`), `Cache.prune` evicts every
entry with `lastGen < minGen` and retains every entry with `¬(lastGen < minGen)` in order. -/
theorem cache_prune_arbitrary_equiv (entries : List (String × CacheVal × Int64)) (minGen : Int64)
    (hlen : entries.length < 2 ^ 32)
    (hnodup : (entries.map Prod.fst).Nodup)
    (hcat : ∀ e ∈ entries, e.2.1.isCat2 = false) :
    let m0 := mkCacheMArray entries
    let g0 := mkCacheGArray entries
    let (mAddr, h0) := allocMap {} m0
    let (gAddr, h1) := allocMap h0 g0
    let (selfAddr, h2) := h1.alloc (.instance cacheCls
      [("mutableMap", .heapRef mAddr), ("lastAccessedGenerationMap", .heapRef gAddr)])
    let kept := entries.filter fun e => decide (¬(e.2.2 < minGen))
    ∃ endSt,
      Jvm.runJvmRes cacheHooks (24 * entries.length + 10) Cache_prune_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .i64 minGen.toUInt64)] h2) = some (.unit, endSt) ∧
      getMapEntries? endSt.jvmHeap mAddr = some (mkCacheMArray kept) ∧
      getMapEntries? endSt.jvmHeap gAddr = some (mkCacheGArray kept) := by
  dsimp only
  let m0 := mkCacheMArray entries
  let g0 := mkCacheGArray entries
  obtain ⟨endSt, hloop, hm, hg⟩ := cache_prune_loop_inductive entries [] minGen .null
    (Jvm.setLocal (initCacheState [(0, .heapRef 4), (1, .i64 minGen.toUInt64)]
      ((allocMap (allocMap {} m0).2 g0).2.alloc
        (.instance cacheCls [("mutableMap", .heapRef (allocMap {} m0).1),
          ("lastAccessedGenerationMap", .heapRef (allocMap (allocMap {} m0).2 g0).1)])).2).locals 3 (.heapRef 5))
    1 (by simpa using hlen) (by simpa using hnodup) (by simpa using hcat) rfl rfl rfl
  refine ⟨endSt, ?_, hm, hg⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 cacheHooks (24 * entries.length + 10) _ _ _ rfl
  rw [show 24 * entries.length + 10 = (24 * entries.length + 4) + 6 by omega]
  have he := cache_prune_enter (f := 24 * entries.length + 4) m0 g0 minGen
  dsimp only at he
  rw [he]
  simpa [Nat.add_assoc] using hloop

/-! ### Equivalence.Wrapper, FixedWrapper, ReusableWrapper -/

theorem equivalence_wrapper_clinit_equiv :
    Jvm.runJvm cacheHooks 10 Equivalence_Wrapper_clinit_prog (initCacheState []) = some .unit := rfl

theorem equivalence_wrapper_init_equiv (eqRef : CacheVal) (hnn : eqRef.isNull = false) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance wrapCls [])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 20 Equivalence_Wrapper_init_prog
        (initCacheState [(0, .heapRef selfAddr), (1, eqRef)] h) = some (.unit, endSt) ∧
      cGetField? endSt.jvmHeap selfAddr wrapCls "equivalence" = some eqRef := by
  dsimp only
  let h0 : Jvm.JvmHeap Empty := ⟨#[.instance wrapCls []], []⟩
  let h1 : Jvm.JvmHeap Empty := ⟨#[.instance wrapCls [("equivalence", eqRef)]], []⟩
  let locs := (initCacheState [(0, .heapRef 0), (1, eqRef)] h0).locals
  have hfast :
      Jvm.runJvmResFast cacheHooks 20 Equivalence_Wrapper_init_prog 0 Equivalence_Wrapper_init_prog
        (initCacheState [(0, .heapRef 0), (1, eqRef)] h0) =
      some (.unit, ⟨8, [], locs, h1, ()⟩) := by
    rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 2 20]
    change Jvm.runJvmResFast cacheHooks 18 Equivalence_Wrapper_init_prog 2
      (Equivalence_Wrapper_init_prog.drop 2) ⟨2, [.str "equivalence", eqRef], locs, h0, ()⟩ = _
    conv => lhs; arg 5; whnf
    rw [show (18 : Nat) = 17 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokestatic_step cacheHooks (stk' := []) (jh' := h0) (hp' := ())
      (by simp [Jvm.stepInvokeStaticGeneric, hnn])]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 20 _ _ _ rfl hfast, rfl⟩

theorem equivalence_wrapper_getEquivalence_equiv (eqRef : CacheVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance wrapCls [("equivalence", eqRef)])
    Jvm.runJvm cacheHooks 10 Equivalence_Wrapper_getEquivalence_ComposeLife_algorithm_prog
      (initCacheState [(0, .heapRef selfAddr)] h) = some eqRef := rfl

theorem equivalence_wrapper_equals_sameEq_equiv
    (isEqFn : String → String → Bool) (a b : String) :
    let (eq1, h0) := ({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])
    let (w1, h1) := h0.alloc (.instance fixedWrapCls [("equivalence", .heapRef eq1), ("value", .str a)])
    let (w2, h2) := h1.alloc (.instance fixedWrapCls [("equivalence", .heapRef eq1), ("value", .str b)])
    Jvm.runJvm (mkCacheHooks (isEqFn := isEqFn)) 40 Equivalence_Wrapper_equals_prog
      (initCacheState [(0, .heapRef w1), (1, .heapRef w2)] h2) =
      some (.i32 (if isEqFn a b then 1 else 0)) := by
  dsimp only
  let hooks := mkCacheHooks (isEqFn := isEqFn)
  let hHeap : Jvm.JvmHeap Empty :=
    ⟨#[.instance eqCls [],
       .instance fixedWrapCls [("equivalence", .heapRef 0), ("value", .str a)],
       .instance fixedWrapCls [("equivalence", .heapRef 0), ("value", .str b)]], []⟩
  let locs := (initCacheState [(0, .heapRef 1), (1, .heapRef 2)] hHeap).locals
  have hres : ∃ endSt,
      Jvm.runJvmResFast hooks 40 Equivalence_Wrapper_equals_prog 0 Equivalence_Wrapper_equals_prog
        ⟨0, [], locs, hHeap, ()⟩ = some (.i32 (if isEqFn a b then 1 else 0), endSt) := by
    have hstep :
        Jvm.runJvmResFast hooks 40 Equivalence_Wrapper_equals_prog 0 Equivalence_Wrapper_equals_prog
          ⟨0, [], locs, hHeap, ()⟩ =
        Jvm.runJvmResFast hooks 23 Equivalence_Wrapper_equals_prog 17
          (Equivalence_Wrapper_equals_prog.drop 17)
          ⟨17, [.i32 (if isEqFn a b then 1 else 0)], locs, hHeap, ()⟩ := by
      rw [Jvm.runJvmResFast_stepBlockChunk hooks 2 40]
      change Jvm.runJvmResFast hooks 38 Equivalence_Wrapper_equals_prog 2
        (Equivalence_Wrapper_equals_prog.drop 2) ⟨2, [.i32 1], locs, hHeap, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show (38 : Nat) = 37 + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough hooks (by decide)]
      rw [Jvm.runJvmResFast_stepBlockChunk hooks 5 37]
      change Jvm.runJvmResFast hooks 32 Equivalence_Wrapper_equals_prog 8
        (Equivalence_Wrapper_equals_prog.drop 8) ⟨8, [.heapRef 0, .heapRef 0], locs, hHeap, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show (32 : Nat) = 31 + 1 from rfl, step_if_acmpne_fallthrough hooks]
      rw [Jvm.runJvmResFast_stepBlockChunk hooks 8 31]
      rfl
    cases h : isEqFn a b
    · refine ⟨⟨21, [.i32 0], locs, hHeap, ()⟩, ?_⟩
      rw [hstep, h]
      simp only [Bool.false_eq_true, ↓reduceIte]
      conv => lhs; arg 5; whnf
      rw [show (23 : Nat) = 22 + 1 from rfl, Jvm.runJvmResFast_ifeq_branch hooks rfl]
      rfl
    · refine ⟨⟨21, [.i32 1], locs, hHeap, ()⟩, ?_⟩
      rw [hstep, h]
      simp only [↓reduceIte]
      conv => lhs; arg 5; whnf
      rw [show (23 : Nat) = 22 + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough hooks (by decide)]
      rw [Jvm.runJvmResFast_stepBlockChunk hooks 1 22]
      change Jvm.runJvmResFast hooks 21 Equivalence_Wrapper_equals_prog 19
        (Equivalence_Wrapper_equals_prog.drop 19) ⟨19, [.i32 1], locs, hHeap, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show (21 : Nat) = 20 + 1 from rfl, Jvm.runJvmResFast_goto hooks]
      rfl
  rcases hres with ⟨endSt, hr⟩
  have hst :
      initCacheState
        [(0, .heapRef (({} : Jvm.JvmHeap Empty).alloc (.instance eqCls []) |>.2.alloc
            (.instance fixedWrapCls [("equivalence", .heapRef (({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])).1), ("value", .str a)])).1),
         (1, .heapRef (((({} : Jvm.JvmHeap Empty).alloc (.instance eqCls []) |>.2.alloc
            (.instance fixedWrapCls [("equivalence", .heapRef (({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])).1), ("value", .str a)])).2).alloc
            (.instance fixedWrapCls [("equivalence", .heapRef (({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])).1), ("value", .str b)])).1)]
        (((({} : Jvm.JvmHeap Empty).alloc (.instance eqCls []) |>.2.alloc
            (.instance fixedWrapCls [("equivalence", .heapRef (({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])).1), ("value", .str a)])).2).alloc
            (.instance fixedWrapCls [("equivalence", .heapRef (({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])).1), ("value", .str b)])).2 =
      ⟨0, [], locs, hHeap, ()⟩ := rfl
  rw [hst, Jvm.runJvm_eq_runJvmRes hooks (mkCacheHooks_iteZ _ _ _ _ _) (mkCacheHooks_iteNZ _ _ _ _ _) 40,
    Jvm.runJvmRes_of_runJvmResFast0 hooks 40 _ _ _ rfl hr]
  rfl

theorem equivalence_wrapper_equals_diffEq_false (a b : String) :
    let (eq1, h0) := ({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])
    let (eq2, h1) := h0.alloc (.instance eqCls [])
    let (w1, h2) := h1.alloc (.instance fixedWrapCls [("equivalence", .heapRef eq1), ("value", .str a)])
    let (w2, h3) := h2.alloc (.instance fixedWrapCls [("equivalence", .heapRef eq2), ("value", .str b)])
    Jvm.runJvm cacheHooks 40 Equivalence_Wrapper_equals_prog
      (initCacheState [(0, .heapRef w1), (1, .heapRef w2)] h3) = some (.i32 0) :=
  Jvm.runJvm_of_runJvmValFast0 _
    (fun v t e => by dsimp only [cacheHooks, mkCacheHooks]; cases v.asI32? with | none => rfl | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl)
    (fun v t e => by dsimp only [cacheHooks, mkCacheHooks]; cases v.asI32? with | none => rfl | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl)
    40 _ _ _ rfl rfl

theorem equivalence_wrapper_hashCode_equiv (hashFn : String → UInt32) (a : String) :
    let (eq1, h0) := ({} : Jvm.JvmHeap Empty).alloc (.instance eqCls [])
    let (w1, h1) := h0.alloc
      (.instance fixedWrapCls [("equivalence", .heapRef eq1), ("value", .str a)])
    Jvm.runJvm (mkCacheHooks (hashFn := hashFn)) 20 Equivalence_Wrapper_hashCode_prog
      (initCacheState [(0, .heapRef w1)] h1) = some (.i32 (hashFn a)) := rfl

theorem equivalence_fixedWrapper_clinit_equiv :
    Jvm.runJvm cacheHooks 10 Equivalence_FixedWrapper_clinit_prog (initCacheState []) = some .unit := rfl

theorem equivalence_fixedWrapper_init_equiv (eqRef : CacheVal) (hnn : eqRef.isNull = false) (v : CacheVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance fixedWrapCls [])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 25 Equivalence_FixedWrapper_init_prog
        (initCacheState [(0, .heapRef selfAddr), (1, eqRef), (2, v)] h) =
        some (.unit, endSt) ∧
      cGetField? endSt.jvmHeap selfAddr fixedWrapCls "equivalence" = some eqRef ∧
      cGetField? endSt.jvmHeap selfAddr fixedWrapCls "value" = some v := by
  dsimp only
  let h0 : Jvm.JvmHeap Empty := ⟨#[.instance fixedWrapCls []], []⟩
  let h1 : Jvm.JvmHeap Empty := ⟨#[.instance fixedWrapCls [("equivalence", eqRef)]], []⟩
  let h2 : Jvm.JvmHeap Empty := ⟨#[.instance fixedWrapCls [("value", v), ("equivalence", eqRef)]], []⟩
  let locs := (initCacheState [(0, .heapRef 0), (1, eqRef), (2, v)] h0).locals
  have hfast :
      Jvm.runJvmResFast cacheHooks 25 Equivalence_FixedWrapper_init_prog 0 Equivalence_FixedWrapper_init_prog
        (initCacheState [(0, .heapRef 0), (1, eqRef), (2, v)] h0) =
      some (.unit, ⟨9, [], locs, h2, ()⟩) := by
    rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 2 25]
    change Jvm.runJvmResFast cacheHooks 23 Equivalence_FixedWrapper_init_prog 2
      (Equivalence_FixedWrapper_init_prog.drop 2) ⟨2, [.str "equivalence", eqRef], locs, h0, ()⟩ = _
    conv => lhs; arg 5; whnf
    rw [show (23 : Nat) = 22 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokestatic_step cacheHooks (stk' := []) (jh' := h0) (hp' := ())
      (by simp [Jvm.stepInvokeStaticGeneric, hnn])]
    rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 2 22]
    change Jvm.runJvmResFast cacheHooks 20 Equivalence_FixedWrapper_init_prog 5
      (Equivalence_FixedWrapper_init_prog.drop 5) ⟨5, [eqRef, .heapRef 0], locs, h0, ()⟩ = _
    conv => lhs; arg 5; whnf
    rw [show (20 : Nat) = 19 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokespecial_step cacheHooks (stk' := []) (jh' := h1) (hp' := ())
      (by
        change (if cHasInstanceType h0 0 wrapCls && !eqRef.isNull then
          Sum.inl (some (Jvm.JvmState.mk 6 [] locs (cSetField h0 0 wrapCls "equivalence" eqRef) ())) else Sum.inr none) = _
        simp [cHasInstanceType, cIsSubtype, cSetField, wrapCls, fixedWrapCls, h0, h1, hnn,
          Jvm.JvmHeap.get?, Jvm.HeapObj.setField, Jvm.JvmHeap.set])]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 25 _ _ _ rfl hfast, rfl, rfl⟩

theorem equivalence_fixedWrapper_getValue_equiv (v : CacheVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance fixedWrapCls [("value", v)])
    Jvm.runJvm cacheHooks 10 Equivalence_FixedWrapper_getValue_prog
      (initCacheState [(0, .heapRef selfAddr)] h) = some v := rfl

theorem equivalence_reusableWrapper_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 10 Equivalence_ReusableWrapper_clinit_prog (initCacheState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? reuseWrapCls "$stable" = some (.i32 8) :=
  ⟨_, rfl, rfl⟩

theorem equivalence_reusableWrapper_init_equiv (eqRef : CacheVal) (hnn : eqRef.isNull = false) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance reuseWrapCls [])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 20 Equivalence_ReusableWrapper_init_prog
        (initCacheState [(0, .heapRef selfAddr), (1, eqRef)] h) = some (.unit, endSt) ∧
      cGetField? endSt.jvmHeap selfAddr wrapCls "equivalence" = some eqRef := by
  dsimp only
  let h0 : Jvm.JvmHeap Empty := ⟨#[.instance reuseWrapCls []], []⟩
  let h1 : Jvm.JvmHeap Empty := ⟨#[.instance reuseWrapCls [("equivalence", eqRef)]], []⟩
  let locs := (initCacheState [(0, .heapRef 0), (1, eqRef)] h0).locals
  have hfast :
      Jvm.runJvmResFast cacheHooks 20 Equivalence_ReusableWrapper_init_prog 0 Equivalence_ReusableWrapper_init_prog
        (initCacheState [(0, .heapRef 0), (1, eqRef)] h0) =
      some (.unit, ⟨6, [], locs, h1, ()⟩) := by
    rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 2 20]
    change Jvm.runJvmResFast cacheHooks 18 Equivalence_ReusableWrapper_init_prog 2
      (Equivalence_ReusableWrapper_init_prog.drop 2) ⟨2, [.str "equivalence", eqRef], locs, h0, ()⟩ = _
    conv => lhs; arg 5; whnf
    rw [show (18 : Nat) = 17 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokestatic_step cacheHooks (stk' := []) (jh' := h0) (hp' := ())
      (by simp [Jvm.stepInvokeStaticGeneric, hnn])]
    rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 2 17]
    change Jvm.runJvmResFast cacheHooks 15 Equivalence_ReusableWrapper_init_prog 5
      (Equivalence_ReusableWrapper_init_prog.drop 5) ⟨5, [eqRef, .heapRef 0], locs, h0, ()⟩ = _
    conv => lhs; arg 5; whnf
    rw [show (15 : Nat) = 14 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokespecial_step cacheHooks (stk' := []) (jh' := h1) (hp' := ())
      (by
        change (if cHasInstanceType h0 0 wrapCls && !eqRef.isNull then
          Sum.inl (some (Jvm.JvmState.mk 6 [] locs (cSetField h0 0 wrapCls "equivalence" eqRef) ())) else Sum.inr none) = _
        simp [cHasInstanceType, cIsSubtype, cSetField, wrapCls, reuseWrapCls, h0, h1, hnn,
          Jvm.JvmHeap.get?, Jvm.HeapObj.setField, Jvm.JvmHeap.set])]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 20 _ _ _ rfl hfast, rfl⟩

theorem equivalence_reusableWrapper_getValue_uninit_throws :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance reuseWrapCls [("_value", .null)])
    Jvm.runJvm cacheHooks 30 Equivalence_ReusableWrapper_getValue_prog
      (initCacheState [(0, .heapRef selfAddr)] h) = none := rfl

theorem equivalence_reusableWrapper_getValue_init_equiv (s : String) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance reuseWrapCls [("_value", .str s)])
    Jvm.runJvm cacheHooks 20 Equivalence_ReusableWrapper_getValue_prog
      (initCacheState [(0, .heapRef selfAddr)] h) = some (.str s) := rfl

theorem equivalence_reusableWrapper_set_equiv (s : String) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance reuseWrapCls [("_value", .null)])
    ∃ endSt,
      Jvm.runJvmRes cacheHooks 20 Equivalence_ReusableWrapper_set_prog
        (initCacheState [(0, .heapRef selfAddr), (1, .str s)] h) = some (.heapRef selfAddr, endSt) ∧
      cGetField? endSt.jvmHeap selfAddr reuseWrapCls "_value" = some (.str s) :=
  ⟨_, rfl, rfl⟩

theorem equivalence_reusableWrapper_toPermanentWrapper_equiv
    (eqRef : CacheVal) (hnn : eqRef.isNull = false) (s : String) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc
      (.instance reuseWrapCls [("equivalence", eqRef), ("_value", .str s)])
    ∃ fixedAddr endSt,
      Jvm.runJvmRes cacheHooks 25 Equivalence_ReusableWrapper_toPermanentWrapper_prog
        (initCacheState [(0, .heapRef selfAddr)] h) = some (.heapRef fixedAddr, endSt) ∧
      cGetField? endSt.jvmHeap fixedAddr fixedWrapCls "equivalence" = some eqRef ∧
      cGetField? endSt.jvmHeap fixedAddr fixedWrapCls "value" = some (.str s) := by
  dsimp only
  let h0 : Jvm.JvmHeap Empty :=
    ⟨#[.instance reuseWrapCls [("equivalence", eqRef), ("_value", .str s)]], []⟩
  let h1 : Jvm.JvmHeap Empty :=
    ⟨#[.instance reuseWrapCls [("equivalence", eqRef), ("_value", .str s)],
       .instance fixedWrapCls []], []⟩
  let h2 : Jvm.JvmHeap Empty :=
    ⟨#[.instance reuseWrapCls [("equivalence", eqRef), ("_value", .str s)],
       .instance fixedWrapCls [("value", .str s), ("equivalence", eqRef)]], []⟩
  let locs := (initCacheState [(0, .heapRef 0)] h0).locals
  have hfast :
      Jvm.runJvmResFast cacheHooks 25 Equivalence_ReusableWrapper_toPermanentWrapper_prog 0
        Equivalence_ReusableWrapper_toPermanentWrapper_prog
        (initCacheState [(0, .heapRef 0)] h0) =
      some (.heapRef 1, ⟨7, [.heapRef 1], locs, h2, ()⟩) := by
    rw [Jvm.runJvmResFast_stepBlockChunk cacheHooks 6 25]
    change Jvm.runJvmResFast cacheHooks 19 Equivalence_ReusableWrapper_toPermanentWrapper_prog 6
      (Equivalence_ReusableWrapper_toPermanentWrapper_prog.drop 6)
      ⟨6, [.str s, eqRef, .heapRef 1, .heapRef 1], locs, h1, ()⟩ = _
    conv => lhs; arg 5; whnf
    rw [show (19 : Nat) = 18 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokespecial_step cacheHooks (stk' := [.heapRef 1]) (jh' := h2) (hp' := ())
      (by
        change (if cHasInstanceType h1 1 fixedWrapCls && !eqRef.isNull then
          Sum.inl (some (Jvm.JvmState.mk 7 [.heapRef 1] locs
            (cSetField (cSetField h1 1 fixedWrapCls "equivalence" eqRef) 1 fixedWrapCls "value" (.str s)) ()))
          else Sum.inr none) = _
        simp [cHasInstanceType, cIsSubtype, cSetField, fixedWrapCls, h1, h2, hnn,
          Jvm.JvmHeap.get?, Jvm.HeapObj.setField, Jvm.JvmHeap.set])]
    rfl
  exact ⟨1, _, Jvm.runJvmRes_of_runJvmResFast0 cacheHooks 25 _ _ _ rfl hfast, rfl, rfl⟩

theorem equivalence_reusableWrapper_toPermanentWrapper_uninit_throws (eqRef : CacheVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc
      (.instance reuseWrapCls [("equivalence", eqRef), ("_value", .null)])
    Jvm.runJvm cacheHooks 25 Equivalence_ReusableWrapper_toPermanentWrapper_prog
      (initCacheState [(0, .heapRef selfAddr)] h) = none := rfl

end Algorithm.KotlinJvmVerification
