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

import proofs.KotlinJvmEquiv.FlatHashLifeBridge

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 12000

theorem fb_valFast_step {f pc : Nat} {prog rest : List Jvm.JvmInstr} {instr : Jvm.JvmInstr}
    {stk stk' : List FBVal} {locs locs' : Nat → FBVal}
    {jh jh' : Jvm.JvmHeap FlatBridgeExt} {hp hp' : FlatBridgeHeap}
    (hnbr : Jvm.isBranchInstr instr = false)
    (hnfus : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr fbHooks instr ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmValFast fbHooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmValFast fbHooks f prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmValFast_step_nonbranch fbHooks f prog pc instr rest ⟨pc, stk, locs, jh, hp⟩ hnbr hnfus, hstep]
  simp only [↓reduceIte]

private theorem fb_resFast_step {f pc : Nat} {prog rest : List Jvm.JvmInstr} {instr : Jvm.JvmInstr}
    {stk stk' : List FBVal} {locs locs' : Nat → FBVal}
    {jh jh' : Jvm.JvmHeap FlatBridgeExt} {hp hp' : FlatBridgeHeap}
    (hnbr : Jvm.isBranchInstr instr = false)
    (hnfus : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr fbHooks instr ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk', locs', jh', hp'⟩)) :
    Jvm.runJvmResFast fbHooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast fbHooks f prog (pc + 1) rest ⟨pc + 1, stk', locs', jh', hp'⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch fbHooks f prog pc instr rest ⟨pc, stk, locs, jh, hp⟩ hnbr hnfus, hstep]
  simp only [↓reduceIte]

theorem fb_step_iconst {pc : Nat} {c : UInt32} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.iconst c) ⟨pc, stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 c :: stk, locs, jh, hp⟩) := rfl

theorem fb_step_astore {pc slot : Nat} {v : FBVal} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.astore slot) ⟨pc, v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, stk, Jvm.setLocal locs slot v, jh, hp⟩) := rfl

private theorem fb_step_valueOf_i32 {pc : Nat} {v : UInt32} {stk : List FBVal} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap} :
    Jvm.stepInstr fbHooks (.invokestatic "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;")
      ⟨pc, .i32 v :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .boxedInt v :: stk, locs, jh, hp⟩) := rfl

private theorem fb_array_set_push {α : Type} (xs : Array α) (o1 o2 : α) :
    (xs.push o1).set xs.size o2 (by simp) = xs.push o2 := by
  apply Array.ext
  · simp
  · intro i h1 h2
    rw [Array.getElem_set]
    by_cases h : xs.size = i
    · subst h; simp
    · simp only [h, ↓reduceIte, Array.getElem_push]
      have hlt : i < xs.size := by simp at h2; omega
      simp [hlt]

private theorem fb_heap_set_push (jh : Jvm.JvmHeap FlatBridgeExt) (o1 o2 : Jvm.HeapObj FlatBridgeExt) :
    ({ jh with objects := jh.objects.push o1 } : Jvm.JvmHeap FlatBridgeExt).set jh.objects.size o2 =
      { jh with objects := jh.objects.push o2 } := by
  cases jh with
  | mk objs statics =>
    simp [Jvm.JvmHeap.set, fb_array_set_push]

private theorem fb_get_push_self (jh : Jvm.JvmHeap FlatBridgeExt) (o : Jvm.HeapObj FlatBridgeExt) :
    ({ jh with objects := jh.objects.push o } : Jvm.JvmHeap FlatBridgeExt).get? jh.objects.size = some o := by
  cases jh with
  | mk objs statics =>
    simp [Jvm.JvmHeap.get?]

private theorem fb_get_push_isSome (jh : Jvm.JvmHeap FlatBridgeExt) (o : Jvm.HeapObj FlatBridgeExt)
    (addr : Nat) (h : (jh.get? addr).isSome = true) :
    (({ jh with objects := jh.objects.push o } : Jvm.JvmHeap FlatBridgeExt).get? addr).isSome = true := by
  cases jh with
  | mk objs statics =>
    simp only [Jvm.JvmHeap.get?, Option.isSome_iff_exists] at h ⊢
    obtain ⟨v, hv⟩ := h
    have hlt : addr < objs.size := (Array.getElem?_eq_some_iff.mp hv).1
    rw [Array.getElem?_eq_getElem hlt] at hv
    exact ⟨v, by rw [Array.getElem?_push_lt hlt]; exact hv⟩

def fbConsInstrs (sArr sHead sTail sOut : Nat) (rest : List Jvm.JvmInstr) : List Jvm.JvmInstr :=
  .iconst 3 :: .anewarray "java/lang/Object" :: .astore sArr ::
  .aload sArr :: .iconst 0 :: .iconst 1 :: .invokestatic "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;" :: .aastore ::
  .aload sArr :: .iconst 1 :: .aload sHead :: .aastore ::
  .aload sArr :: .iconst 2 :: .aload sTail :: .aastore ::
  .aload sArr :: .astore sOut :: rest

private theorem fb_cons_resFast {f pc sArr sHead sTail sOut headAddr tailAddr : Nat}
    {prog pCons rest : List Jvm.JvmInstr} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hpCons : pCons = fbConsInstrs sArr sHead sTail sOut rest)
    (hHead : locs sHead = .heapRef headAddr) (hTail : locs sTail = .heapRef tailAddr)
    (hNeH : sHead ≠ sArr) (hNeT : sTail ≠ sArr)
    (hHeadOk : (jh.get? headAddr).isSome = true) (hTailOk : (jh.get? tailAddr).isSome = true) :
    Jvm.runJvmResFast fbHooks (f + 18) prog pc pCons ⟨pc, [], locs, jh, hp⟩ =
    Jvm.runJvmResFast fbHooks f prog (pc + 18) rest
      ⟨pc + 18, [],
        Jvm.setLocal (Jvm.setLocal locs sArr (.heapRef jh.objects.size)) sOut (.heapRef jh.objects.size),
        { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .heapRef tailAddr]) },
        hp⟩ := by
  rw [hpCons]; unfold fbConsInstrs
  let addr := jh.objects.size
  let jh1 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.null, .null, .null]) }
  let jh2 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .null, .null]) }
  let jh3 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .null]) }
  let jh4 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .heapRef tailAddr]) }
  let locs1 := Jvm.setLocal locs sArr (.heapRef addr)
  have h1 : Jvm.stepInstr fbHooks (.anewarray "java/lang/Object") ⟨pc + 1, [.i32 3], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1 + 1, [.heapRef addr], locs, jh1, hp⟩) :=
    Jvm.stepInstr_anewarray fbHooks "java/lang/Object" rfl
  have hget1 : jh1.get? addr = some (.objArray "java/lang/Object" #[.null, .null, .null]) := fb_get_push_self jh _
  have hset1 : jh1.set addr (.objArray "java/lang/Object" #[.boxedInt 1, .null, .null]) = jh2 := fb_heap_set_push jh _ _
  have haas1 : Jvm.stepInstr fbHooks .aastore ⟨pc + 7, [.boxedInt 1, .i32 0, .heapRef addr], locs1, jh1, hp⟩ =
      Sum.inl (some ⟨pc + 7 + 1, [], locs1, jh2, hp⟩) := by
    simpa [hset1] using Jvm.stepInstr_aastore fbHooks (v := .boxedInt 1) (idx := 0) (hcompat := rfl) (hget := hget1) (hslt := rfl) (hlt := by decide)
  have hget2 : jh2.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 1, .null, .null]) := fb_get_push_self jh _
  have hset2 : jh2.set addr (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .null]) = jh3 := fb_heap_set_push jh _ _
  have hcompat2 : Jvm.isArrayElemCompat fbHooks jh2 "java/lang/Object" (.heapRef headAddr) = true :=
    fb_get_push_isSome jh _ headAddr hHeadOk
  have haas2 : Jvm.stepInstr fbHooks .aastore ⟨pc + 11, [.heapRef headAddr, .i32 1, .heapRef addr], locs1, jh2, hp⟩ =
      Sum.inl (some ⟨pc + 11 + 1, [], locs1, jh3, hp⟩) := by
    simpa [hset2] using Jvm.stepInstr_aastore fbHooks (idx := 1) (hcompat := hcompat2) (hget := hget2) (hslt := rfl) (hlt := by decide)
  have hget3 : jh3.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .null]) := fb_get_push_self jh _
  have hset3 : jh3.set addr (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .heapRef tailAddr]) = jh4 := fb_heap_set_push jh _ _
  have hcompat3 : Jvm.isArrayElemCompat fbHooks jh3 "java/lang/Object" (.heapRef tailAddr) = true :=
    fb_get_push_isSome jh _ tailAddr hTailOk
  have haas3 : Jvm.stepInstr fbHooks .aastore ⟨pc + 15, [.heapRef tailAddr, .i32 2, .heapRef addr], locs1, jh3, hp⟩ =
      Sum.inl (some ⟨pc + 15 + 1, [], locs1, jh4, hp⟩) := by
    simpa [hset3] using Jvm.stepInstr_aastore fbHooks (idx := 2) (hcompat := hcompat3) (hget := hget3) (hslt := rfl) (hlt := by simp)
  have hlArr : locs1 sArr = .heapRef addr := by simp [locs1, Jvm.setLocal]
  have hlHead : locs1 sHead = .heapRef headAddr := by simp [locs1, Jvm.setLocal, hNeH, hHead]
  have hlTail : locs1 sTail = .heapRef tailAddr := by simp [locs1, Jvm.setLocal, hNeT, hTail]
  rw [show f + 18 = (f + 17) + 1 by omega, fb_resFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_resFast_step rfl (by simp) h1]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_resFast_step rfl (by simp) fb_step_astore]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_resFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_resFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 13 = (f + 12) + 1 by omega, fb_resFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_resFast_step rfl (by simp) fb_step_valueOf_i32]
  rw [show pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 = pc + 7 by omega]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_resFast_step rfl (by simp) haas1]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_resFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_resFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_resFast_step rfl (by simp) (fb_step_aload hlHead)]
  rw [show pc + 7 + 1 + 1 + 1 + 1 = pc + 11 by omega]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_resFast_step rfl (by simp) haas2]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_resFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_resFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_resFast_step rfl (by simp) (fb_step_aload hlTail)]
  rw [show pc + 11 + 1 + 1 + 1 + 1 = pc + 15 by omega]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_resFast_step rfl (by simp) haas3]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_resFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [fb_resFast_step rfl (by simp) fb_step_astore]

theorem fb_cons_valFast {f pc sArr sHead sTail sOut headAddr tailAddr : Nat}
    {prog pCons rest : List Jvm.JvmInstr} {locs : Nat → FBVal}
    {jh : Jvm.JvmHeap FlatBridgeExt} {hp : FlatBridgeHeap}
    (hpCons : pCons = fbConsInstrs sArr sHead sTail sOut rest)
    (hHead : locs sHead = .heapRef headAddr) (hTail : locs sTail = .heapRef tailAddr)
    (hNeH : sHead ≠ sArr) (hNeT : sTail ≠ sArr)
    (hHeadOk : (jh.get? headAddr).isSome = true) (hTailOk : (jh.get? tailAddr).isSome = true) :
    Jvm.runJvmValFast fbHooks (f + 18) prog pc pCons ⟨pc, [], locs, jh, hp⟩ =
    Jvm.runJvmValFast fbHooks f prog (pc + 18) rest
      ⟨pc + 18, [],
        Jvm.setLocal (Jvm.setLocal locs sArr (.heapRef jh.objects.size)) sOut (.heapRef jh.objects.size),
        { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .heapRef tailAddr]) },
        hp⟩ := by
  rw [hpCons]; unfold fbConsInstrs
  let addr := jh.objects.size
  let jh1 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.null, .null, .null]) }
  let jh2 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .null, .null]) }
  let jh3 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .null]) }
  let jh4 : Jvm.JvmHeap FlatBridgeExt := { jh with objects := jh.objects.push (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .heapRef tailAddr]) }
  let locs1 := Jvm.setLocal locs sArr (.heapRef addr)
  have h1 : Jvm.stepInstr fbHooks (.anewarray "java/lang/Object") ⟨pc + 1, [.i32 3], locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1 + 1, [.heapRef addr], locs, jh1, hp⟩) :=
    Jvm.stepInstr_anewarray fbHooks "java/lang/Object" rfl
  have hget1 : jh1.get? addr = some (.objArray "java/lang/Object" #[.null, .null, .null]) := fb_get_push_self jh _
  have hset1 : jh1.set addr (.objArray "java/lang/Object" #[.boxedInt 1, .null, .null]) = jh2 := fb_heap_set_push jh _ _
  have haas1 : Jvm.stepInstr fbHooks .aastore ⟨pc + 7, [.boxedInt 1, .i32 0, .heapRef addr], locs1, jh1, hp⟩ =
      Sum.inl (some ⟨pc + 7 + 1, [], locs1, jh2, hp⟩) := by
    simpa [hset1] using Jvm.stepInstr_aastore fbHooks (v := .boxedInt 1) (idx := 0) (hcompat := rfl) (hget := hget1) (hslt := rfl) (hlt := by decide)
  have hget2 : jh2.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 1, .null, .null]) := fb_get_push_self jh _
  have hset2 : jh2.set addr (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .null]) = jh3 := fb_heap_set_push jh _ _
  have hcompat2 : Jvm.isArrayElemCompat fbHooks jh2 "java/lang/Object" (.heapRef headAddr) = true :=
    fb_get_push_isSome jh _ headAddr hHeadOk
  have haas2 : Jvm.stepInstr fbHooks .aastore ⟨pc + 11, [.heapRef headAddr, .i32 1, .heapRef addr], locs1, jh2, hp⟩ =
      Sum.inl (some ⟨pc + 11 + 1, [], locs1, jh3, hp⟩) := by
    simpa [hset2] using Jvm.stepInstr_aastore fbHooks (idx := 1) (hcompat := hcompat2) (hget := hget2) (hslt := rfl) (hlt := by decide)
  have hget3 : jh3.get? addr = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .null]) := fb_get_push_self jh _
  have hset3 : jh3.set addr (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef headAddr, .heapRef tailAddr]) = jh4 := fb_heap_set_push jh _ _
  have hcompat3 : Jvm.isArrayElemCompat fbHooks jh3 "java/lang/Object" (.heapRef tailAddr) = true :=
    fb_get_push_isSome jh _ tailAddr hTailOk
  have haas3 : Jvm.stepInstr fbHooks .aastore ⟨pc + 15, [.heapRef tailAddr, .i32 2, .heapRef addr], locs1, jh3, hp⟩ =
      Sum.inl (some ⟨pc + 15 + 1, [], locs1, jh4, hp⟩) := by
    simpa [hset3] using Jvm.stepInstr_aastore fbHooks (idx := 2) (hcompat := hcompat3) (hget := hget3) (hslt := rfl) (hlt := by simp)
  have hlArr : locs1 sArr = .heapRef addr := by simp [locs1, Jvm.setLocal]
  have hlHead : locs1 sHead = .heapRef headAddr := by simp [locs1, Jvm.setLocal, hNeH, hHead]
  have hlTail : locs1 sTail = .heapRef tailAddr := by simp [locs1, Jvm.setLocal, hNeT, hTail]
  rw [show f + 18 = (f + 17) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 17 = (f + 16) + 1 by omega, fb_valFast_step rfl (by simp) h1]
  rw [show f + 16 = (f + 15) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_astore]
  rw [show f + 15 = (f + 14) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [show f + 14 = (f + 13) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 13 = (f + 12) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 12 = (f + 11) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_valueOf_i32]
  rw [show pc + 1 + 1 + 1 + 1 + 1 + 1 + 1 = pc + 7 by omega]
  rw [show f + 11 = (f + 10) + 1 by omega, fb_valFast_step rfl (by simp) haas1]
  rw [show f + 10 = (f + 9) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [show f + 9 = (f + 8) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 8 = (f + 7) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hlHead)]
  rw [show pc + 7 + 1 + 1 + 1 + 1 = pc + 11 by omega]
  rw [show f + 7 = (f + 6) + 1 by omega, fb_valFast_step rfl (by simp) haas2]
  rw [show f + 6 = (f + 5) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [show f + 5 = (f + 4) + 1 by omega, fb_valFast_step rfl (by simp) fb_step_iconst]
  rw [show f + 4 = (f + 3) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hlTail)]
  rw [show pc + 11 + 1 + 1 + 1 + 1 = pc + 15 by omega]
  rw [show f + 3 = (f + 2) + 1 by omega, fb_valFast_step rfl (by simp) haas3]
  rw [show f + 2 = (f + 1) + 1 by omega, fb_valFast_step rfl (by simp) (fb_step_aload hlArr)]
  rw [fb_valFast_step rfl (by simp) fb_step_astore]

private def fbIterNodeJh371 (cls : String) (extraFields : List (String × FBVal))
    (nwId neId swId seId : UInt32) : Jvm.JvmHeap FlatBridgeExt :=
  { objects := #[
      .instance arenaCls [
        ("cellCount", .i32 1), ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
        ("cellNw", .heapRef 3), ("cellNe", .heapRef 4), ("cellSw", .heapRef 5), ("cellSe", .heapRef 6)
      ],
      .byteArray #[5], .longArray #[1],
      .intArray #[nwId], .intArray #[neId], .intArray #[swId], .intArray #[seId],
      .objArray "java/lang/Object" #[.boxedInt 0],
      .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 0), ("y0", .i64 0), ("fuel", .i32 4)],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 8, .heapRef 7],
      .instance cls ([("arena", .heapRef 0)] ++ extraFields ++
        [("stack", .heapRef 9), ("mask", .i64 0), ("x0", .i64 0), ("y0", .i64 0)]),
      .instance cellFrameL4Cls [("id", .i32 nwId), ("x0", .i64 0), ("y0", .i64 0)],
      .instance cellFrameL4Cls [("id", .i32 neId), ("x0", .i64 16), ("y0", .i64 0)],
      .instance cellFrameL4Cls [("id", .i32 swId), ("x0", .i64 0), ("y0", .i64 16)],
      .instance cellFrameL4Cls [("id", .i32 seId), ("x0", .i64 16), ("y0", .i64 16)]
    ] }

private def fbIterNodeJh443 (cls : String) (extraFields : List (String × FBVal))
    (nwId neId swId seId : UInt32) : Jvm.JvmHeap FlatBridgeExt :=
  { objects := #[
      .instance arenaCls [
        ("cellCount", .i32 1), ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
        ("cellNw", .heapRef 3), ("cellNe", .heapRef 4), ("cellSw", .heapRef 5), ("cellSe", .heapRef 6)
      ],
      .byteArray #[5], .longArray #[1],
      .intArray #[nwId], .intArray #[neId], .intArray #[swId], .intArray #[seId],
      .objArray "java/lang/Object" #[.boxedInt 0],
      .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 0), ("y0", .i64 0), ("fuel", .i32 4)],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 8, .heapRef 7],
      .instance cls ([("arena", .heapRef 0)] ++ extraFields ++
        [("stack", .heapRef 9), ("mask", .i64 0), ("x0", .i64 0), ("y0", .i64 0)]),
      .instance cellFrameL4Cls [("id", .i32 nwId), ("x0", .i64 0), ("y0", .i64 0)],
      .instance cellFrameL4Cls [("id", .i32 neId), ("x0", .i64 16), ("y0", .i64 0)],
      .instance cellFrameL4Cls [("id", .i32 swId), ("x0", .i64 0), ("y0", .i64 16)],
      .instance cellFrameL4Cls [("id", .i32 seId), ("x0", .i64 16), ("y0", .i64 16)],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 14, .heapRef 7],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 13, .heapRef 15],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 12, .heapRef 16],
      .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 11, .heapRef 17]
    ] }

private theorem fb_allIter_node_0_371 (nwId neId swId seId : UInt32) :
    ∃ locs371,
      (∀ f, Jvm.runJvmResFast fbHooks (f + 199) AllCellsIterator_step_prog 0 AllCellsIterator_step_prog
        (initFBState [(0, .heapRef 10)] {} (fbIterNodeHeap allIterCls [] nwId neId swId seId)) =
      Jvm.runJvmResFast fbHooks f AllCellsIterator_step_prog 371 (AllCellsIterator_step_prog.drop 371)
        ⟨371, [], locs371, fbIterNodeJh371 allIterCls [] nwId neId swId seId, {}⟩) ∧
      locs371 0 = .heapRef 10 ∧ locs371 13 = .heapRef 7 ∧
      locs371 36 = .heapRef 11 ∧ locs371 60 = .heapRef 12 ∧
      locs371 63 = .heapRef 13 ∧ locs371 43 = .heapRef 14 :=
  ⟨_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fb_allIter_node_371_end (nwId neId swId seId : UInt32) (locs371 : Nat → FBVal)
    (hl0 : locs371 0 = .heapRef 10) (hl13 : locs371 13 = .heapRef 7)
    (hl36 : locs371 36 = .heapRef 11) (hl60 : locs371 60 = .heapRef 12)
    (hl63 : locs371 63 = .heapRef 13) (hl43 : locs371 43 = .heapRef 14) :
    ∃ endSt,
      Jvm.runJvmResFast fbHooks 121 AllCellsIterator_step_prog 371 (AllCellsIterator_step_prog.drop 371)
        ⟨371, [], locs371, fbIterNodeJh371 allIterCls [] nwId neId swId seId, {}⟩ = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 10 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 10 "stack" = some (.heapRef 18) ∧
      endSt.jvmHeap.get? 18 = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef 11, .heapRef 17]) ∧
      fbGetField? endSt.jvmHeap 11 "id" = some (.i32 nwId) ∧
      fbGetField? endSt.jvmHeap 12 "id" = some (.i32 neId) ∧
      fbGetField? endSt.jvmHeap 13 "id" = some (.i32 swId) ∧
      fbGetField? endSt.jvmHeap 14 "id" = some (.i32 seId) := by
  have hcons : Jvm.runJvmResFast fbHooks 121 AllCellsIterator_step_prog 371 (AllCellsIterator_step_prog.drop 371)
      ⟨371, [], locs371, fbIterNodeJh371 allIterCls [] nwId neId swId seId, {}⟩ =
      Jvm.runJvmResFast fbHooks 49 AllCellsIterator_step_prog 443 (AllCellsIterator_step_prog.drop 443)
        ⟨443, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal locs371 46 (.heapRef 15)) 44 (.heapRef 15))
            45 (.heapRef 16)) 46 (.heapRef 16)) 47 (.heapRef 17)) 45 (.heapRef 17))
            48 (.heapRef 18)) 47 (.heapRef 18),
          fbIterNodeJh443 allIterCls [] nwId neId swId seId, {}⟩ := by
    rw [show (121 : Nat) = 103 + 18 by omega,
      fb_cons_resFast (pCons := AllCellsIterator_step_prog.drop 371) (rest := AllCellsIterator_step_prog.drop 389)
        (sArr := 46) (sHead := 43) (sTail := 13) (sOut := 44) (headAddr := 14) (tailAddr := 7)
        rfl hl43 hl13 (by decide) (by decide) rfl rfl]
    rw [show (103 : Nat) = 85 + 18 by omega,
      fb_cons_resFast (pCons := AllCellsIterator_step_prog.drop 389) (rest := AllCellsIterator_step_prog.drop 407)
        (sArr := 45) (sHead := 63) (sTail := 44) (sOut := 46) (headAddr := 13) (tailAddr := 15)
        rfl (by simp [Jvm.setLocal, hl63]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show (85 : Nat) = 67 + 18 by omega,
      fb_cons_resFast (pCons := AllCellsIterator_step_prog.drop 407) (rest := AllCellsIterator_step_prog.drop 425)
        (sArr := 47) (sHead := 60) (sTail := 46) (sOut := 45) (headAddr := 12) (tailAddr := 16)
        rfl (by simp [Jvm.setLocal, hl60]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show (67 : Nat) = 49 + 18 by omega,
      fb_cons_resFast (pCons := AllCellsIterator_step_prog.drop 425) (rest := AllCellsIterator_step_prog.drop 443)
        (sArr := 48) (sHead := 36) (sTail := 45) (sOut := 47) (headAddr := 11) (tailAddr := 17)
        rfl (by simp [Jvm.setLocal, hl36]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rfl
  rw [hcons]
  let ls443 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal locs371 46 (.heapRef 15)) 44 (.heapRef 15))
    45 (.heapRef 16)) 46 (.heapRef 16)) 47 (.heapRef 17)) 45 (.heapRef 17))
    48 (.heapRef 18)) 47 (.heapRef 18)
  have hwrap : ls443 = Jvm.setLocal (Jvm.setLocal ls443 0 (.heapRef 10)) 47 (.heapRef 18) := by
    funext i
    by_cases h47 : i = 47; · subst h47; rfl
    by_cases h0 : i = 0; · subst h0; simp [ls443, Jvm.setLocal, hl0]
    simp [Jvm.setLocal, h47, h0]
  change ∃ endSt, Jvm.runJvmResFast fbHooks 49 AllCellsIterator_step_prog 443 (AllCellsIterator_step_prog.drop 443)
      ⟨443, [], ls443, fbIterNodeJh443 allIterCls [] nwId neId swId seId, {}⟩ = some (.unit, endSt) ∧ _
  rw [hwrap]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Equivalence of `AllCellsIterator.step()` on `CellFrame$Node` expansion (level 5 pushing 4
`CellFrame$L4` frames in NW/NE/SW/SE order and empty-population pruning). -/
theorem flat_allCellsIterator_step_node_equiv (nwId neId swId seId : UInt32) :
    let jhNode := fbIterNodeHeap allIterCls [] nwId neId swId seId
    let jhSkip : Jvm.JvmHeap FlatBridgeExt :=
      { objects := #[
          .instance arenaCls [("cellCount", .i32 1), ("cellLevel", .heapRef 1), ("cellPop", .heapRef 2),
            ("cellNw", .heapRef 3), ("cellNe", .heapRef 3), ("cellSw", .heapRef 3), ("cellSe", .heapRef 3)],
          .byteArray #[5], .longArray #[0], .intArray #[0],
          .objArray "java/lang/Object" #[.boxedInt 0],
          .instance cellFrameNodeCls [("id", .i32 0), ("x0", .i64 0), ("y0", .i64 0), ("fuel", .i32 4)],
          .objArray "java/lang/Object" #[.boxedInt 1, .heapRef 5, .heapRef 4],
          .instance allIterCls [("arena", .heapRef 0), ("stack", .heapRef 6), ("mask", .i64 0), ("x0", .i64 0), ("y0", .i64 0)]
        ] }
    (∃ endSt,
      Jvm.runJvmRes fbHooks 320 AllCellsIterator_step_prog (initFBState [(0, .heapRef 10)] {} jhNode) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 10 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 10 "stack" = some (.heapRef 18) ∧
      endSt.jvmHeap.get? 18 = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef 11, .heapRef 17]) ∧
      fbGetField? endSt.jvmHeap 11 "id" = some (.i32 nwId) ∧
      fbGetField? endSt.jvmHeap 12 "id" = some (.i32 neId) ∧
      fbGetField? endSt.jvmHeap 13 "id" = some (.i32 swId) ∧
      fbGetField? endSt.jvmHeap 14 "id" = some (.i32 seId)) ∧
    (∃ endSt,
      Jvm.runJvmRes fbHooks 180 AllCellsIterator_step_prog (initFBState [(0, .heapRef 7)] {} jhSkip) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 7 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 7 "stack" = some (.heapRef 4)) := by
  intro jhNode jhSkip
  refine ⟨?_, ?_⟩
  · obtain ⟨locs371, h0_371, hl0, hl13, hl36, hl60, hl63, hl43⟩ := fb_allIter_node_0_371 nwId neId swId seId
    obtain ⟨endSt, hf, h1, h2, h3, h4, h5, h6, h7⟩ :=
      fb_allIter_node_371_end nwId neId swId seId locs371 hl0 hl13 hl36 hl60 hl63 hl43
    rw [← h0_371 121] at hf
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, h1, h2, h3, h4, h5, h6, h7⟩
  · have hfast : ∃ endSt,
        Jvm.runJvmResFast fbHooks 180 AllCellsIterator_step_prog 0 AllCellsIterator_step_prog
          (initFBState [(0, .heapRef 7)] {} jhSkip) = some (.unit, endSt) ∧
        fbGetField? endSt.jvmHeap 7 "mask" = some (.i64 0) ∧
        fbGetField? endSt.jvmHeap 7 "stack" = some (.heapRef 4) := ⟨_, rfl, rfl, rfl⟩
    obtain ⟨endSt, hf, h1, h2⟩ := hfast
    exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, h1, h2⟩

/-- Equivalence of `AllCellsIterator.step()` on `CellFrame$L4` expansion (pushing 4 non-zero
`CellFrame$Leaf` frames at `(0,0),(8,0),(0,8),(8,8)`). -/
theorem flat_allCellsIterator_step_l4_equiv :
    let jhL4 := fbIterL4Heap allIterCls []
    ∃ endSt,
      Jvm.runJvmRes fbHooks 320 AllCellsIterator_step_prog (initFBState [(0, .heapRef 8)] {} jhL4) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 8 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 8 "stack" = some (.heapRef 16) ∧
      fbGetField? endSt.jvmHeap 15 "bits" = some (.i64 1) ∧
      fbGetField? endSt.jvmHeap 13 "bits" = some (.i64 2) ∧
      fbGetField? endSt.jvmHeap 11 "bits" = some (.i64 4) ∧
      fbGetField? endSt.jvmHeap 9 "bits" = some (.i64 8) := by
  intro jhL4
  have hfast : ∃ endSt,
      Jvm.runJvmResFast fbHooks 320 AllCellsIterator_step_prog 0 AllCellsIterator_step_prog
        (initFBState [(0, .heapRef 8)] {} jhL4) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 8 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 8 "stack" = some (.heapRef 16) ∧
      fbGetField? endSt.jvmHeap 15 "bits" = some (.i64 1) ∧
      fbGetField? endSt.jvmHeap 13 "bits" = some (.i64 2) ∧
      fbGetField? endSt.jvmHeap 11 "bits" = some (.i64 4) ∧
      fbGetField? endSt.jvmHeap 9 "bits" = some (.i64 8) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨endSt, hf, h1, h2, h3, h4, h5, h6⟩ := hfast
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, h1, h2, h3, h4, h5, h6⟩

private theorem fb_winIter_node_0_400 (nwId neId swId seId : UInt32) :
    ∃ locs400,
      (∀ f, Jvm.runJvmResFast fbHooks (f + 228) WindowCellsIterator_step_prog 0 WindowCellsIterator_step_prog
        (initFBState [(0, .heapRef 10)] {} (fbIterNodeHeap winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))] nwId neId swId seId)) =
      Jvm.runJvmResFast fbHooks f WindowCellsIterator_step_prog 400 (WindowCellsIterator_step_prog.drop 400)
        ⟨400, [], locs400, fbIterNodeJh371 winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))] nwId neId swId seId, {}⟩) ∧
      locs400 0 = .heapRef 10 ∧ locs400 17 = .heapRef 7 ∧
      locs400 49 = .heapRef 11 ∧ locs400 73 = .heapRef 12 ∧
      locs400 76 = .heapRef 13 ∧ locs400 56 = .heapRef 14 :=
  ⟨_, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem fb_winIter_node_400_end (nwId neId swId seId : UInt32) (locs400 : Nat → FBVal)
    (hl0 : locs400 0 = .heapRef 10) (hl17 : locs400 17 = .heapRef 7)
    (hl49 : locs400 49 = .heapRef 11) (hl73 : locs400 73 = .heapRef 12)
    (hl76 : locs400 76 = .heapRef 13) (hl56 : locs400 56 = .heapRef 14) :
    ∃ endSt,
      Jvm.runJvmResFast fbHooks 122 WindowCellsIterator_step_prog 400 (WindowCellsIterator_step_prog.drop 400)
        ⟨400, [], locs400, fbIterNodeJh371 winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))] nwId neId swId seId, {}⟩ =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 10 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 10 "stack" = some (.heapRef 18) ∧
      endSt.jvmHeap.get? 18 = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef 11, .heapRef 17]) ∧
      fbGetField? endSt.jvmHeap 11 "id" = some (.i32 nwId) ∧
      fbGetField? endSt.jvmHeap 14 "id" = some (.i32 seId) := by
  have hcons : Jvm.runJvmResFast fbHooks 122 WindowCellsIterator_step_prog 400 (WindowCellsIterator_step_prog.drop 400)
      ⟨400, [], locs400, fbIterNodeJh371 winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))] nwId neId swId seId, {}⟩ =
      Jvm.runJvmResFast fbHooks 50 WindowCellsIterator_step_prog 472 (WindowCellsIterator_step_prog.drop 472)
        ⟨472, [],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal locs400 59 (.heapRef 15)) 57 (.heapRef 15))
            58 (.heapRef 16)) 59 (.heapRef 16)) 60 (.heapRef 17)) 58 (.heapRef 17))
            61 (.heapRef 18)) 60 (.heapRef 18),
          fbIterNodeJh443 winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))] nwId neId swId seId, {}⟩ := by
    rw [show (122 : Nat) = 104 + 18 by omega,
      fb_cons_resFast (pCons := WindowCellsIterator_step_prog.drop 400) (rest := WindowCellsIterator_step_prog.drop 418)
        (sArr := 59) (sHead := 56) (sTail := 17) (sOut := 57) (headAddr := 14) (tailAddr := 7)
        rfl hl56 hl17 (by decide) (by decide) rfl rfl]
    rw [show (104 : Nat) = 86 + 18 by omega,
      fb_cons_resFast (pCons := WindowCellsIterator_step_prog.drop 418) (rest := WindowCellsIterator_step_prog.drop 436)
        (sArr := 58) (sHead := 76) (sTail := 57) (sOut := 59) (headAddr := 13) (tailAddr := 15)
        rfl (by simp [Jvm.setLocal, hl76]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show (86 : Nat) = 68 + 18 by omega,
      fb_cons_resFast (pCons := WindowCellsIterator_step_prog.drop 436) (rest := WindowCellsIterator_step_prog.drop 454)
        (sArr := 60) (sHead := 73) (sTail := 59) (sOut := 58) (headAddr := 12) (tailAddr := 16)
        rfl (by simp [Jvm.setLocal, hl73]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rw [show (68 : Nat) = 50 + 18 by omega,
      fb_cons_resFast (pCons := WindowCellsIterator_step_prog.drop 454) (rest := WindowCellsIterator_step_prog.drop 472)
        (sArr := 61) (sHead := 49) (sTail := 58) (sOut := 60) (headAddr := 11) (tailAddr := 17)
        rfl (by simp [Jvm.setLocal, hl49]) (by simp [Jvm.setLocal]; rfl) (by decide) (by decide) rfl rfl]
    rfl
  rw [hcons]
  let ls472 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal locs400 59 (.heapRef 15)) 57 (.heapRef 15))
    58 (.heapRef 16)) 59 (.heapRef 16)) 60 (.heapRef 17)) 58 (.heapRef 17))
    61 (.heapRef 18)) 60 (.heapRef 18)
  have hwrap : ls472 = Jvm.setLocal (Jvm.setLocal ls472 0 (.heapRef 10)) 60 (.heapRef 18) := by
    funext i
    by_cases h60 : i = 60; · subst h60; rfl
    by_cases h0 : i = 0; · subst h0; simp [ls472, Jvm.setLocal, hl0]
    simp [Jvm.setLocal, h60, h0]
  change ∃ endSt, Jvm.runJvmResFast fbHooks 50 WindowCellsIterator_step_prog 472 (WindowCellsIterator_step_prog.drop 472)
      ⟨472, [], ls472, fbIterNodeJh443 winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))] nwId neId swId seId, {}⟩ =
      some (.unit, endSt) ∧ _
  rw [hwrap]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Equivalence of `WindowCellsIterator.step()` on `CellFrame$Node` expansion (level 5 pushing 4
`CellFrame$L4` frames). -/
theorem flat_windowCellsIterator_step_node_equiv (nwId neId swId seId : UInt32) :
    let jhNode := fbIterNodeHeap winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))] nwId neId swId seId
    ∃ endSt,
      Jvm.runJvmRes fbHooks 350 WindowCellsIterator_step_prog (initFBState [(0, .heapRef 10)] {} jhNode) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 10 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 10 "stack" = some (.heapRef 18) ∧
      endSt.jvmHeap.get? 18 = some (.objArray "java/lang/Object" #[.boxedInt 1, .heapRef 11, .heapRef 17]) ∧
      fbGetField? endSt.jvmHeap 11 "id" = some (.i32 nwId) ∧
      fbGetField? endSt.jvmHeap 14 "id" = some (.i32 seId) := by
  intro jhNode
  obtain ⟨locs400, h0_400, hl0, hl17, hl49, hl73, hl76, hl56⟩ := fb_winIter_node_0_400 nwId neId swId seId
  obtain ⟨endSt, hf, h1, h2, h3, h4, h5⟩ :=
    fb_winIter_node_400_end nwId neId swId seId locs400 hl0 hl17 hl49 hl73 hl76 hl56
  rw [← h0_400 122] at hf
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, h1, h2, h3, h4, h5⟩

/-- Equivalence of `WindowCellsIterator.step()` on `CellFrame$L4` expansion (pushing 4 non-zero
`CellFrame$Leaf` frames). -/
theorem flat_windowCellsIterator_step_l4_equiv :
    let jhL4 := fbIterL4Heap winIterCls [("cellWindow", .ext (.intRect 0 0 64 64))]
    ∃ endSt,
      Jvm.runJvmRes fbHooks 340 WindowCellsIterator_step_prog (initFBState [(0, .heapRef 8)] {} jhL4) =
        some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 8 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 8 "stack" = some (.heapRef 16) ∧
      fbGetField? endSt.jvmHeap 15 "bits" = some (.i64 1) ∧
      fbGetField? endSt.jvmHeap 9 "bits" = some (.i64 8) := by
  intro jhL4
  have hfast : ∃ endSt,
      Jvm.runJvmResFast fbHooks 340 WindowCellsIterator_step_prog 0 WindowCellsIterator_step_prog
        (initFBState [(0, .heapRef 8)] {} jhL4) = some (.unit, endSt) ∧
      fbGetField? endSt.jvmHeap 8 "mask" = some (.i64 0) ∧
      fbGetField? endSt.jvmHeap 8 "stack" = some (.heapRef 16) ∧
      fbGetField? endSt.jvmHeap 15 "bits" = some (.i64 1) ∧
      fbGetField? endSt.jvmHeap 9 "bits" = some (.i64 8) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨endSt, hf, h1, h2, h3, h4⟩ := hfast
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 fbHooks _ _ _ _ rfl hf, h1, h2, h3, h4⟩


end Algorithm.KotlinJvmVerification
