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

import Jvm.Semantics
import Jvm.Proofs
import GestureUtilJvmSemantics
import KotlinJvmBytecode
import models.GestureAndUtilModel
import theorems.GestureAndUtilModelTheorems

namespace UiCommon.KotlinJvmVerification

open UiCommon.GestureUtilJvmSemantics
open UiCommon.KotlinJvmBytecode
open UiCommon.GestureAndUtilModel

set_option maxRecDepth 8000

/-- Hooks for `TrimWhitespace`, `CompositionLocalSharedTransitionScopeKt`, and `LayoutDirectionAwareScopeKt`,
    dispatching intra-module `<init>` calls directly to the lifted bytecode programs. -/
def sharedUtilHooks : Jvm.JvmHooks GestureExt GestureHeap :=
  { gestureBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/util/TrimWhitespace", "<init>", "()V", recv :: rest =>
        match Jvm.runJvmRes gestureBaseHooks 10 TrimWhitespace_init_prog
            (initGestureJvmState [(0, recv)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt$ParentClip$1",
          "<init>", "()V", recv :: rest =>
        match Jvm.runJvmRes gestureBaseHooks 10 CompositionLocalSharedTransitionScopeKt_ParentClip_1_init_prog
            (initGestureJvmState [(0, recv)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt$asLayoutDirectionAwareScope$1",
          "<init>", "(Landroidx/compose/ui/layout/MeasureScope;)V", ms :: recv :: rest =>
        match Jvm.runJvmRes gestureBaseHooks 10
            LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_init_prog
            (initGestureJvmState [(0, recv), (1, ms)] st.heap st.jvmHeap) with
        | some (_, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | none => .inr none
      | _, _, _, _ => gestureBaseHooks.stepInvokeSpecial st cls method desc }

private theorem sharedUtil_hiteZ (v : GVal) (t e : Option GVal) :
    sharedUtilHooks.iteZero? v t e =
      match sharedUtilHooks.isZero? v with | some true => t | some false => e | none => none := by
  dsimp only [sharedUtilHooks, gestureBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem sharedUtil_hiteNZ (v : GVal) (t e : Option GVal) :
    sharedUtilHooks.iteNonZero? v t e =
      match sharedUtilHooks.isZero? v with | some true => e | some false => t | none => none := by
  dsimp only [sharedUtilHooks, gestureBaseHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

/-! ### `LayoutDirectionAwareScopeKt` & `$asLayoutDirectionAwareScope$1` (3 methods) -/

theorem layoutDirScope_inner_init_equiv (isRtl : Bool) (hp : GestureHeap) :
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt$asLayoutDirectionAwareScope$1" []] }
    ∃ endSt,
      Jvm.runJvmRes sharedUtilHooks 15 LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_init_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .ext (.measureScope isRtl))] hp jh) =
        some (.unit, endSt) ∧
      gGetField? endSt.jvmHeap 0 "$this_asLayoutDirectionAwareScope" = some (.ext (.measureScope isRtl)) :=
  ⟨_, rfl, rfl⟩

theorem layoutDirScope_inner_getLayoutDirection_equiv (isRtl : Bool) (hp : GestureHeap) :
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt$asLayoutDirectionAwareScope$1"
          [("$this_asLayoutDirectionAwareScope", .ext (.measureScope isRtl))]] }
    Jvm.runJvm sharedUtilHooks 10
      LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_getLayoutDirection_prog
      (initGestureJvmState [(0, .heapRef 0)] hp jh) =
      some (.ext (.layoutDir (asLayoutDirectionAwareScopeModel isRtl).layoutDirection)) :=
  rfl

theorem layoutDirScope_asLayoutDirectionAwareScope_equiv (isRtl : Bool) (hp : GestureHeap) :
    ∃ endSt,
      Jvm.runJvmRes sharedUtilHooks 20 LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_prog
        (initGestureJvmState [(0, .ext (.measureScope isRtl))] hp {}) =
        some (.heapRef 0, endSt) ∧
      gGetField? endSt.jvmHeap 0 "$this_asLayoutDirectionAwareScope" = some (.ext (.measureScope isRtl)) ∧
      Jvm.runJvm sharedUtilHooks 10
        LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_getLayoutDirection_prog
        (initGestureJvmState [(0, .heapRef 0)] endSt.heap endSt.jvmHeap) =
        some (.ext (.layoutDir (asLayoutDirectionAwareScopeModel isRtl).layoutDirection)) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### `TrimWhitespace` & `TrimWhitespaceKt` (6 methods) -/

theorem trimWhitespace_init_and_clinit_equiv (hp : GestureHeap) :
    let jh0 : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    Jvm.runJvm sharedUtilHooks 10 TrimWhitespace_init_prog
      (initGestureJvmState [(0, .heapRef 0)] hp jh0) = some .unit ∧
    (∃ endSt,
      Jvm.runJvmRes sharedUtilHooks 15 TrimWhitespace_clinit_prog (initGestureJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/TrimWhitespace" "INSTANCE" =
        some (.heapRef 0)) :=
  ⟨rfl, _, rfl, rfl⟩

theorem trimWhitespace_applySemantics_and_keyboardOptions_equiv (hp : GestureHeap) :
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    (∃ endSt,
      Jvm.runJvmRes sharedUtilHooks 10 TrimWhitespace_applySemantics_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .ext .semanticsReceiver)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.semanticsApplied = true) ∧
    Jvm.runJvm sharedUtilHooks 10 TrimWhitespace_getKeyboardOptions_prog
      (initGestureJvmState [(0, .heapRef 0)] hp jh) = some .null :=
  ⟨⟨_, rfl, rfl⟩, rfl⟩

theorem trimWhitespaceKt_trimWhitespace_equiv (tag : String) (hp : GestureHeap) :
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []],
        statics := [("com/alexvanyo/composelife/ui/util/TrimWhitespace", "INSTANCE", .heapRef 0)] }
    Jvm.runJvm sharedUtilHooks 15 TrimWhitespaceKt_trimWhitespace_prog
      (initGestureJvmState [(0, .ext (.inputTransform tag))] hp jh) =
      some (.ext (.composedInputTransform (.inputTransform tag)
        (.inputTransform "com/alexvanyo/composelife/ui/util/TrimWhitespace"))) :=
  rfl

/-- BMP non-surrogate characters survive UTF-16 `charAt` roundtripping without unpaired surrogates. -/
def isBmpNonSurrogate (c : Char) : Prop :=
  c.toNat < 0xD800 ∨ (0xDFFF < c.toNat ∧ c.toNat ≤ 0xFFFF)

private theorem utf16UnitToChar_of_bmp {c : Char} (hbmp : isBmpNonSurrogate c) :
    Jvm.utf16UnitToChar? (UInt32.ofNat c.toNat) = some c := by
  unfold Jvm.utf16UnitToChar?
  dsimp only
  have hlt : c.toNat ≤ 0xFFFF := by
    rcases hbmp with h1 | ⟨_, h2⟩ <;> omega
  have htoNat : (UInt32.ofNat c.toNat).toNat = c.toNat := by
    simp [Nat.mod_eq_of_lt (show c.toNat < 2 ^ 32 by omega)]
  have hmask : (UInt32.ofNat c.toNat &&& 0xFFFF) = UInt32.ofNat c.toNat := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_and, htoNat]
    have h2 : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
    rw [h2, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  rw [hmask]
  have hns : ¬ (0xD800 ≤ UInt32.ofNat c.toNat ∧ UInt32.ofNat c.toNat ≤ 0xDFFF) := by
    intro ⟨hlo, hhi⟩
    have hlo' : 0xD800 ≤ c.toNat := by
      have := UInt32.le_iff_toNat_le.mp hlo
      rw [htoNat] at this; exact this
    have hhi' : c.toNat ≤ 0xDFFF := by
      have := UInt32.le_iff_toNat_le.mp hhi
      rw [htoNat] at this; exact this
    rcases hbmp with h1 | ⟨h2, _⟩ <;> omega
  have hcond : (decide (0xD800 ≤ UInt32.ofNat c.toNat) && decide (UInt32.ofNat c.toNat ≤ 0xDFFF)) = false := by
    cases hb : (decide (0xD800 ≤ UInt32.ofNat c.toNat) && decide (UInt32.ofNat c.toNat ≤ 0xDFFF)) with
    | false => rfl
    | true =>
      exfalso
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact hns hb
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, htoNat, Char.ofNat_toNat]

private theorem ui32_slt_of_lt {a b : Nat} (ha : a < b) (hb : b < 2 ^ 31) :
    (UInt32.ofNat a).toBitVec.slt (UInt32.ofNat b).toBitVec = true := by
  rw [BitVec.slt_eq_ult]
  have hm1 : (UInt32.ofNat a).toBitVec.msb = false := by
    rw [BitVec.msb_eq_toNat]
    simp [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]
    omega
  have hm2 : (UInt32.ofNat b).toBitVec.msb = false := by
    rw [BitVec.msb_eq_toNat]
    simp [Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
    omega
  simp [hm1, hm2, BitVec.ult, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), ha]

private theorem ui32_sle_false_of_lt {a b : Nat} (ha : a < b) (hb : b < 2 ^ 31) :
    (UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec = false := by
  have hslt := ui32_slt_of_lt ha hb
  rw [BitVec.slt_eq_decide] at hslt
  rw [BitVec.sle_eq_decide]
  simp only [decide_eq_true_eq] at hslt
  simp only [decide_eq_false_iff_not]
  omega

private theorem ui32_sle_refl (a : UInt32) : a.toBitVec.sle a.toBitVec = true := by
  simp [BitVec.sle_eq_decide]

private theorem ui32_ofNat_add_one (n : Nat) :
    UInt32.ofNat n + (1 : UInt32) = UInt32.ofNat (n + 1) := by
  apply UInt32.toNat_inj.mp
  simp [UInt32.toNat_add]

private def trimWsLocs (s : String) (j : Nat) (extra : Nat → GVal) : Nat → GVal :=
  setLocal (setLocal (setLocal extra 13 (.str s)) 14 (.heapRef 1)) 16 (.i32 (UInt32.ofNat j))

private def mkTrimWsHeap (buf : String) : Jvm.JvmHeap GestureExt :=
  { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" [], .stringBuilder buf] }

private theorem trimWsLocs_eq (s : String) (j : Nat) (locs : Nat → GVal)
    (h13 : locs 13 = .str s) (h14 : locs 14 = .heapRef 1) (h16 : locs 16 = .i32 (UInt32.ofNat j)) :
    locs = trimWsLocs s j locs := by
  funext i
  unfold trimWsLocs setLocal
  by_cases hi16 : i = 16
  · subst hi16; simp [h16]
  · by_cases hi14 : i = 14
    · subst hi14; simp [h14]
    · by_cases hi13 : i = 13
      · subst hi13; simp [h13]
      · simp [hi16, hi14, hi13]

private theorem trimWs_fast_if_icmpge (f : Nat) (a b : UInt32) (locs : Nat → GVal)
    (jh : Jvm.JvmHeap GestureExt) (hp : GestureHeap) :
    Jvm.runJvmResFast sharedUtilHooks (f + 1) TrimWhitespace_transformInput_prog 57
      (TrimWhitespace_transformInput_prog.drop 57) ⟨57, [.i32 b, .i32 a], locs, jh, hp⟩ =
    if b.toBitVec.sle a.toBitVec then
      Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 75
        (TrimWhitespace_transformInput_prog.drop 75) ⟨75, [], locs, jh, hp⟩
    else
      Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 58
        (TrimWhitespace_transformInput_prog.drop 58) ⟨58, [], locs, jh, hp⟩ := by
  have hd : TrimWhitespace_transformInput_prog.drop 57 =
      .if_icmpge 75 :: TrimWhitespace_transformInput_prog.drop 58 := rfl
  rw [hd]
  rfl

private theorem trimWs_inner_done (s buf : String) (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    Jvm.runJvmResFast sharedUtilHooks (f + 8) TrimWhitespace_transformInput_prog 54
      (TrimWhitespace_transformInput_prog.drop 54)
      ⟨54, [], trimWsLocs s s.toList.length extra, mkTrimWsHeap buf, hp⟩ =
    Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 79
      (TrimWhitespace_transformInput_prog.drop 79)
      ⟨79, [], setLocal (trimWsLocs s s.toList.length extra) 20 (.str buf), mkTrimWsHeap buf, hp⟩ := by
  have h1 : Jvm.runJvmResFast sharedUtilHooks (f + 8) TrimWhitespace_transformInput_prog 54
      (TrimWhitespace_transformInput_prog.drop 54)
      ⟨54, [], trimWsLocs s s.toList.length extra, mkTrimWsHeap buf, hp⟩ =
    Jvm.runJvmResFast sharedUtilHooks (f + 5) TrimWhitespace_transformInput_prog 57
      (TrimWhitespace_transformInput_prog.drop 57)
      ⟨57, [.i32 (UInt32.ofNat s.toList.length), .i32 (UInt32.ofNat s.toList.length)],
        trimWsLocs s s.toList.length extra, mkTrimWsHeap buf, hp⟩ := rfl
  rw [h1, trimWs_fast_if_icmpge (f + 4), ui32_sle_refl]
  rfl

private theorem trimWs_inner_iter (s buf : String) (j : Nat) (ch : Char)
    (hlt : j < s.toList.length) (hlen : s.toList.length < 2 ^ 31)
    (hget : s.toList[j]? = some ch) (hbmp : isBmpNonSurrogate ch)
    (extra : Nat → GVal) (hp : GestureHeap) (f : Nat) :
    let locs := trimWsLocs s j extra
    let buf' := if hp.isWhitespace ch then buf else buf ++ String.singleton ch
    let locs1 := setLocal (setLocal (setLocal locs 17 (.i32 (UInt32.ofNat ch.toNat)))
      18 (.i32 (UInt32.ofNat ch.toNat))) 19 (.i32 0)
    let locs' := setLocal locs1 16 (.i32 (UInt32.ofNat (j + 1)))
    Jvm.runJvmResFast sharedUtilHooks (f + (if hp.isWhitespace ch then 17 else 21))
      TrimWhitespace_transformInput_prog 54 (TrimWhitespace_transformInput_prog.drop 54)
      ⟨54, [], locs, mkTrimWsHeap buf, hp⟩ =
    Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 54
      (TrimWhitespace_transformInput_prog.drop 54)
      ⟨54, [], locs', mkTrimWsHeap buf', hp⟩ := by
  dsimp only
  have hsle := ui32_sle_false_of_lt hlt hlen
  have hjnat : (UInt32.ofNat j).toNat = j := by
    simp [Nat.mod_eq_of_lt (show j < 2 ^ 32 by omega)]
  have hch := utf16UnitToChar_of_bmp hbmp
  have h16_add : UInt32.ofNat j + (1 : UInt32) = UInt32.ofNat (j + 1) := ui32_ofNat_add_one j
  have hpre : ∀ k,
      Jvm.runJvmResFast sharedUtilHooks (k + 4) TrimWhitespace_transformInput_prog 54
        (TrimWhitespace_transformInput_prog.drop 54)
        ⟨54, [], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks k TrimWhitespace_transformInput_prog 58
        (TrimWhitespace_transformInput_prog.drop 58)
        ⟨58, [], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ := by
    intro k
    have ha : Jvm.runJvmResFast sharedUtilHooks (k + 4) TrimWhitespace_transformInput_prog 54
        (TrimWhitespace_transformInput_prog.drop 54)
        ⟨54, [], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks (k + 1) TrimWhitespace_transformInput_prog 57
        (TrimWhitespace_transformInput_prog.drop 57)
        ⟨57, [.i32 (UInt32.ofNat s.toList.length), .i32 (UInt32.ofNat j)],
          trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ := rfl
    rw [ha, trimWs_fast_if_icmpge k, hsle]
    rfl
  have hcharAt : ∀ k,
      Jvm.runJvmResFast sharedUtilHooks (k + 3) TrimWhitespace_transformInput_prog 58
        (TrimWhitespace_transformInput_prog.drop 58)
        ⟨58, [], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks k TrimWhitespace_transformInput_prog 61
        (TrimWhitespace_transformInput_prog.drop 61)
        ⟨61, [.i32 (UInt32.ofNat ch.toNat)], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ := by
    intro k
    have ha : Jvm.runJvmResFast sharedUtilHooks (k + 3) TrimWhitespace_transformInput_prog 58
        (TrimWhitespace_transformInput_prog.drop 58)
        ⟨58, [], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks (k + 1) TrimWhitespace_transformInput_prog 60
        (TrimWhitespace_transformInput_prog.drop 60)
        ⟨60, [.i32 (UInt32.ofNat j), .str s], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ := rfl
    rw [ha]
    have hd60 : TrimWhitespace_transformInput_prog.drop 60 =
        .invokeinterface "java/lang/CharSequence" "charAt" "(I)C" ::
          TrimWhitespace_transformInput_prog.drop 61 := rfl
    rw [hd60]
    have hst : Jvm.stepInstr sharedUtilHooks (.invokeinterface "java/lang/CharSequence" "charAt" "(I)C")
        ⟨60, [.i32 (UInt32.ofNat j), .str s], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
        match s.toList[(UInt32.ofNat j).toNat]? with
        | some ch' => .inl (some ⟨61, [.i32 (UInt32.ofNat ch'.toNat)], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩)
        | none => .inr none := rfl
    rw [hjnat, hget] at hst
    conv => lhs; unfold Jvm.runJvmResFast
    dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    rw [hst]
    rfl
  let locs1 := setLocal (setLocal (setLocal (trimWsLocs s j extra) 17 (.i32 (UInt32.ofNat ch.toNat)))
    18 (.i32 (UInt32.ofNat ch.toNat))) 19 (.i32 0)
  have hwsStep : ∀ k,
      Jvm.runJvmResFast sharedUtilHooks (k + 7) TrimWhitespace_transformInput_prog 61
        (TrimWhitespace_transformInput_prog.drop 61)
        ⟨61, [.i32 (UInt32.ofNat ch.toNat)], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks k TrimWhitespace_transformInput_prog 68
        (TrimWhitespace_transformInput_prog.drop 68)
        ⟨68, [.bool (hp.isWhitespace ch)], locs1, mkTrimWsHeap buf, hp⟩ := by
    intro k
    have ha : Jvm.runJvmResFast sharedUtilHooks (k + 7) TrimWhitespace_transformInput_prog 61
        (TrimWhitespace_transformInput_prog.drop 61)
        ⟨61, [.i32 (UInt32.ofNat ch.toNat)], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks (k + 1) TrimWhitespace_transformInput_prog 67
        (TrimWhitespace_transformInput_prog.drop 67)
        ⟨67, [.i32 (UInt32.ofNat ch.toNat)], locs1, mkTrimWsHeap buf, hp⟩ := rfl
    rw [ha]
    have hd67 : TrimWhitespace_transformInput_prog.drop 67 =
        .invokestatic "kotlin/text/CharsKt" "isWhitespace" "(C)Z" ::
          TrimWhitespace_transformInput_prog.drop 68 := rfl
    rw [hd67]
    have hst : Jvm.stepInstr sharedUtilHooks (.invokestatic "kotlin/text/CharsKt" "isWhitespace" "(C)Z")
        ⟨67, [.i32 (UInt32.ofNat ch.toNat)], locs1, mkTrimWsHeap buf, hp⟩ =
        match Jvm.utf16UnitToChar? (UInt32.ofNat ch.toNat) with
        | some ch' => .inl (some ⟨68, [.bool (hp.isWhitespace ch')], locs1, mkTrimWsHeap buf, hp⟩)
        | none => .inr none := rfl
    rw [hch] at hst
    conv => lhs; unfold Jvm.runJvmResFast
    dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    rw [hst]
    rfl
  cases hws : hp.isWhitespace ch
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hsp : f + 21 = ((f + 7) + 7) + 3 + 4 := by omega
    rw [hsp, hpre, hcharAt, hwsStep, hws]
    have ha : Jvm.runJvmResFast sharedUtilHooks (f + 7) TrimWhitespace_transformInput_prog 68
        (TrimWhitespace_transformInput_prog.drop 68)
        ⟨68, [.bool false], locs1, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks (f + 4) TrimWhitespace_transformInput_prog 71
        (TrimWhitespace_transformInput_prog.drop 71)
        ⟨71, [.i32 (UInt32.ofNat ch.toNat), .heapRef 1], locs1, mkTrimWsHeap buf, hp⟩ := rfl
    rw [ha]
    have hd71 : TrimWhitespace_transformInput_prog.drop 71 =
        .invokeinterface "java/lang/Appendable" "append" "(C)Ljava/lang/Appendable;" ::
          TrimWhitespace_transformInput_prog.drop 72 := rfl
    rw [hd71]
    have h71 : Jvm.runJvmResFast sharedUtilHooks (f + 4) TrimWhitespace_transformInput_prog 71
        (.invokeinterface "java/lang/Appendable" "append" "(C)Ljava/lang/Appendable;" ::
          TrimWhitespace_transformInput_prog.drop 72)
        ⟨71, [.i32 (UInt32.ofNat ch.toNat), .heapRef 1], locs1, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks (f + 3) TrimWhitespace_transformInput_prog 72
        (TrimWhitespace_transformInput_prog.drop 72)
        ⟨72, [.heapRef 1], locs1, mkTrimWsHeap (buf ++ String.singleton ch), hp⟩ := by
      have hst : Jvm.stepInstr sharedUtilHooks
          (.invokeinterface "java/lang/Appendable" "append" "(C)Ljava/lang/Appendable;")
          ⟨71, [.i32 (UInt32.ofNat ch.toNat), .heapRef 1], locs1, mkTrimWsHeap buf, hp⟩ =
          .inl (some ⟨72, [.heapRef 1], locs1, mkTrimWsHeap (buf ++ String.singleton ch), hp⟩) := by
        have hstep : Jvm.stepInstr sharedUtilHooks
            (.invokeinterface "java/lang/Appendable" "append" "(C)Ljava/lang/Appendable;")
            ⟨71, [.i32 (UInt32.ofNat ch.toNat), .heapRef 1], locs1, mkTrimWsHeap buf, hp⟩ =
            match (some (.stringBuilder buf) : Option (Jvm.HeapObj GestureExt)),
                Jvm.utf16UnitToChar? (UInt32.ofNat ch.toNat) with
            | some (.stringBuilder b), some ch' =>
              .inl (some ⟨72, [.heapRef 1], locs1,
                (mkTrimWsHeap buf).set 1 (.stringBuilder (b ++ String.singleton ch')), hp⟩)
            | _, _ => .inr none := rfl
        rw [hstep, hch]
        rfl
      conv => lhs; unfold Jvm.runJvmResFast
      dsimp only [Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte]
      rw [hst]
      rfl
    rw [h71]
    have h72 : Jvm.runJvmResFast sharedUtilHooks (f + 3) TrimWhitespace_transformInput_prog 72
        (TrimWhitespace_transformInput_prog.drop 72)
        ⟨72, [.heapRef 1], locs1, mkTrimWsHeap (buf ++ String.singleton ch), hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 54
        (TrimWhitespace_transformInput_prog.drop 54)
        ⟨54, [], setLocal locs1 16 (.i32 (UInt32.ofNat j + 1)),
          mkTrimWsHeap (buf ++ String.singleton ch), hp⟩ := rfl
    rw [h72, h16_add]
  · simp only [↓reduceIte]
    have hsp : f + 17 = ((f + 3) + 7) + 3 + 4 := by omega
    rw [hsp, hpre, hcharAt, hwsStep, hws]
    have h68 : Jvm.runJvmResFast sharedUtilHooks (f + 3) TrimWhitespace_transformInput_prog 68
        (TrimWhitespace_transformInput_prog.drop 68)
        ⟨68, [.bool true], locs1, mkTrimWsHeap buf, hp⟩ =
      Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 54
        (TrimWhitespace_transformInput_prog.drop 54)
        ⟨54, [], setLocal locs1 16 (.i32 (UInt32.ofNat j + 1)), mkTrimWsHeap buf, hp⟩ := rfl
    rw [h68, h16_add]

private theorem trimWs_inner_loop_equiv (s : String) (hp : GestureHeap)
    (hlen : s.toList.length < 2 ^ 31) (hbmp : ∀ c ∈ s.toList, isBmpNonSurrogate c) :
    ∀ (rem : List Char) (j : Nat) (buf : String) (extra : Nat → GVal) (fuel : Nat),
      s.toList.drop j = rem →
      j ≤ s.toList.length →
      21 * rem.length + 8 ≤ fuel →
      ∃ locs' f',
        fuel - (21 * rem.length + 8) ≤ f' ∧
        locs' 1 = extra 1 ∧ locs' 2 = extra 2 ∧ locs' 4 = extra 4 ∧
        locs' 9 = extra 9 ∧ locs' 10 = extra 10 ∧ locs' 11 = extra 11 ∧
        locs' 20 = .str (buf ++ filterNonWhitespace hp.isWhitespace (String.ofList rem)) ∧
        Jvm.runJvmResFast sharedUtilHooks fuel TrimWhitespace_transformInput_prog 54
          (TrimWhitespace_transformInput_prog.drop 54)
          ⟨54, [], trimWsLocs s j extra, mkTrimWsHeap buf, hp⟩ =
        Jvm.runJvmResFast sharedUtilHooks f' TrimWhitespace_transformInput_prog 79
          (TrimWhitespace_transformInput_prog.drop 79)
          ⟨79, [], locs', mkTrimWsHeap (buf ++ filterNonWhitespace hp.isWhitespace (String.ofList rem)), hp⟩ := by
  intro rem
  induction rem with
  | nil =>
    intro j buf extra fuel hdrop hjle hfuel
    have hj : j = s.toList.length := by
      have := congrArg List.length hdrop
      simp at this
      omega
    subst hj
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hfuel
    refine ⟨setLocal (trimWsLocs s s.toList.length extra) 20 (.str buf), m, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [trimWsLocs, setLocal]
    · simp [trimWsLocs, setLocal]
    · simp [trimWsLocs, setLocal]
    · simp [trimWsLocs, setLocal]
    · simp [trimWsLocs, setLocal]
    · simp [trimWsLocs, setLocal]
    · simp [setLocal, filterNonWhitespace]
    · simpa [filterNonWhitespace] using trimWs_inner_done s buf extra hp m
  | cons ch rest ih =>
    intro j buf extra fuel hdrop hjle hfuel
    have hlt : j < s.toList.length := by
      have := congrArg List.length hdrop
      simp at this
      omega
    have hget : s.toList[j]? = some ch := by
      have h1 : (s.toList.drop j)[0]? = some ch := by rw [hdrop]; rfl
      simpa using h1
    have hmem : ch ∈ s.toList := by
      have : s.toList[j] = ch := by
        have := List.getElem?_eq_getElem hlt
        rw [this] at hget
        exact Option.some.inj hget
      rw [← this]
      exact List.getElem_mem hlt
    have hbmpCh : isBmpNonSurrogate ch := hbmp ch hmem
    have hdrop' : s.toList.drop (j + 1) = rest := by
      have h1 : s.toList.drop (j + 1) = (s.toList.drop j).tail := by
        rw [← List.drop_drop, List.drop_one]
      rw [h1, hdrop]
      rfl
    let stepCost := if hp.isWhitespace ch then 17 else 21
    have hcostLe : stepCost ≤ 21 := by dsimp [stepCost]; split <;> omega
    have hsplit : fuel = (fuel - stepCost) + stepCost := by simp at hfuel; omega
    rw [hsplit, trimWs_inner_iter s buf j ch hlt hlen hget hbmpCh extra hp]
    let buf' := if hp.isWhitespace ch then buf else buf ++ String.singleton ch
    let locs1 := setLocal (setLocal (setLocal (trimWsLocs s j extra) 17 (.i32 (UInt32.ofNat ch.toNat)))
      18 (.i32 (UInt32.ofNat ch.toNat))) 19 (.i32 0)
    let locs' := setLocal locs1 16 (.i32 (UInt32.ofNat (j + 1)))
    have hlocsEq : locs' = trimWsLocs s (j + 1) locs' :=
      trimWsLocs_eq s (j + 1) locs'
        (by simp [locs', locs1, trimWsLocs, setLocal])
        (by simp [locs', locs1, trimWsLocs, setLocal])
        (by simp [locs', setLocal])
    have hfuel' : 21 * rest.length + 8 ≤ fuel - stepCost := by simp at hfuel; omega
    obtain ⟨locs'', f'', hf'', h1, h2, h4, h9, h10, h11, h20, hrun⟩ :=
      ih (j + 1) buf' locs' (fuel - stepCost) hdrop' (by omega) hfuel'
    have hbufEq : buf' ++ filterNonWhitespace hp.isWhitespace (String.ofList rest) =
        buf ++ filterNonWhitespace hp.isWhitespace (String.ofList (ch :: rest)) := by
      unfold filterNonWhitespace
      dsimp only [buf']
      rw [String.toList_ofList, String.toList_ofList]
      cases hws : hp.isWhitespace ch
      · simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, hws, Bool.not_false]
        rw [String.append_assoc]
        congr 1
        apply String.toList_inj.mp
        rw [String.toList_append, String.toList_ofList, String.toList_ofList]
        have hsg : (String.singleton ch).toList = [ch] := by
          unfold String.singleton
          simp
        rw [hsg]
        rfl
      · simp only [↓reduceIte, List.filter_cons, hws]
        rfl
    rw [hbufEq] at h20 hrun
    rw [← hlocsEq] at hrun
    refine ⟨locs'', f'', by simp at hfuel ⊢; omega, ?_, ?_, ?_, ?_, ?_, ?_, h20, hrun⟩
    · simpa [locs', locs1, trimWsLocs, setLocal] using h1
    · simpa [locs', locs1, trimWsLocs, setLocal] using h2
    · simpa [locs', locs1, trimWsLocs, setLocal] using h4
    · simpa [locs', locs1, trimWsLocs, setLocal] using h9
    · simpa [locs', locs1, trimWsLocs, setLocal] using h10
    · simpa [locs', locs1, trimWsLocs, setLocal] using h11

/-- Universal bytecode equivalence of `TrimWhitespace.transformInput` for empty change lists. -/
theorem trimWhitespace_transformInput_empty_equiv (text : String) (isWs : Char → Bool) :
    let hp : GestureHeap := { bufferText := text, textRanges := [], isWhitespace := isWs }
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    ∃ endSt,
      Jvm.runJvmRes sharedUtilHooks 20 TrimWhitespace_transformInput_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .ext .textFieldBuffer)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.textReplacements = trimWhitespaceReplacements isWs (buildTextChangeEntries text []) := by
  dsimp only
  let hp : GestureHeap := { bufferText := text, textRanges := [], isWhitespace := isWs }
  let jh : Jvm.JvmHeap GestureExt :=
    { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
  let st0 := initGestureJvmState [(0, .heapRef 0), (1, .ext .textFieldBuffer)] hp jh
  let locsEnd := setLocal (setLocal (setLocal st0.locals 2 (.ext .textChangeList)) 3 (.i32 0)) 4 (.i32 0)
  have hfast : Jvm.runJvmResFast sharedUtilHooks 20 TrimWhitespace_transformInput_prog 0
      TrimWhitespace_transformInput_prog st0 = some (.unit, ⟨90, [], locsEnd, jh, hp⟩) := rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hfast, rfl⟩

private theorem trimWs_step_0_to_26 (text : String) (sIdx eIdx : UInt32) (isWs : Char → Bool) (f : Nat) :
    let hp : GestureHeap := { bufferText := text, textRanges := [(sIdx, eIdx)], isWhitespace := isWs }
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    let st0 := initGestureJvmState [(0, .heapRef 0), (1, .ext .textFieldBuffer)] hp jh
    let r := packTextRange sIdx eIdx
    let locs26 := setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 2 (.ext .textChangeList))
      3 (.i32 0)) 4 (.i32 0)) 5 (.i64 r)) 7 (.i32 0)
    Jvm.runJvmResFast sharedUtilHooks (f + 26) TrimWhitespace_transformInput_prog 0
      TrimWhitespace_transformInput_prog st0 =
    Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 26
      (TrimWhitespace_transformInput_prog.drop 26)
      ⟨26, [.bool (textRangeCollapsed r)], locs26, jh, hp⟩ := rfl

private theorem trimWs_step_26_collapsed (text : String) (sIdx eIdx : UInt32) (isWs : Char → Bool)
    (extra : Nat → GVal) :
    let hp : GestureHeap := { bufferText := text, textRanges := [(sIdx, eIdx)], isWhitespace := isWs }
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    let locs26 := setLocal (setLocal extra 2 (.ext .textChangeList)) 4 (.i32 0)
    Jvm.runJvmResFast sharedUtilHooks 14 TrimWhitespace_transformInput_prog 26
      (TrimWhitespace_transformInput_prog.drop 26) ⟨26, [.bool true], locs26, jh, hp⟩ =
    some (.unit, ⟨90, [], setLocal locs26 4 (.i32 1), jh, hp⟩) := rfl

/-- Universal bytecode equivalence of `TrimWhitespace.transformInput` for any single collapsed range. -/
theorem trimWhitespace_transformInput_single_collapsed_equiv (text : String) (pos : UInt32) (isWs : Char → Bool) :
    let hp : GestureHeap := { bufferText := text, textRanges := [(pos, pos)], isWhitespace := isWs }
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    ∃ endSt,
      Jvm.runJvmRes sharedUtilHooks 40 TrimWhitespace_transformInput_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .ext .textFieldBuffer)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.textReplacements = trimWhitespaceReplacements isWs (buildTextChangeEntries text [(pos, pos)]) := by
  have hcol : textRangeCollapsed (packTextRange pos pos) = true := by
    unfold textRangeCollapsed unpackTextRangeStart unpackTextRangeEnd packTextRange
    have h1 : ((pos.toUInt64 <<< 32 ||| pos.toUInt64 &&& 4294967295) >>> 32).toUInt32 = pos := by
      cases pos with | ofBitVec pb =>
      apply UInt32.eq_of_toBitVec_eq
      ext i hi
      have h1 : 32 + i < 64 := by omega
      have h2 : ¬ (32 + i < 32) := by omega
      have h3 : i < 64 := by omega
      simp [hi, h1, h2, h3, BitVec.getLsbD_eq_getElem]
    have h2 : ((pos.toUInt64 <<< 32 ||| pos.toUInt64 &&& 4294967295) &&& 4294967295).toUInt32 = pos := by
      cases pos with | ofBitVec pb =>
      apply UInt32.eq_of_toBitVec_eq
      ext i hi
      simp only [UInt64.toBitVec_toUInt32]
      have hmask : (4294967295#32)[i] = true := by
        rw [show (4294967295#32) = BitVec.allOnes 32 from by decide]
        exact BitVec.getElem_allOnes i hi
      simp [hmask]
    rw [h1, h2, beq_self_eq_true]
  dsimp only [buildTextChangeEntries, List.map, trimWhitespaceReplacements]
  rw [hcol]
  simp only [↓reduceIte]
  let hp : GestureHeap := { bufferText := text, textRanges := [(pos, pos)], isWhitespace := isWs }
  let jh : Jvm.JvmHeap GestureExt :=
    { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
  let st0 := initGestureJvmState [(0, .heapRef 0), (1, .ext .textFieldBuffer)] hp jh
  have hfast : ∃ endSt,
      Jvm.runJvmResFast sharedUtilHooks 40 TrimWhitespace_transformInput_prog 0
        TrimWhitespace_transformInput_prog st0 = some (.unit, endSt) ∧
      endSt.heap.textReplacements = [] := by
    have h1 := trimWs_step_0_to_26 text pos pos isWs 14
    dsimp only at h1
    rw [hcol] at h1
    let locs26 := setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 2 (.ext .textChangeList))
      3 (.i32 0)) 4 (.i32 0)) 5 (.i64 (packTextRange pos pos))) 7 (.i32 0)
    have hlocsEq : locs26 = setLocal (setLocal locs26 2 (.ext .textChangeList)) 4 (.i32 0) := by
      funext i; unfold setLocal
      by_cases hi4 : i = 4
      · subst hi4; rfl
      · by_cases hi2 : i = 2
        · subst hi2; simp [hi4, locs26, setLocal]
        · simp [hi4, hi2]
    have h2 := trimWs_step_26_collapsed text pos pos isWs locs26
    dsimp only at h2
    rw [← hlocsEq] at h2
    exact ⟨_, by rw [h1, h2], rfl⟩
  obtain ⟨endSt, hrun, hrep⟩ := hfast
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hrun, hrep⟩

private theorem trimWs_step_26_to_40 (r : UInt64) (locs26 : Nat → GVal)
    (h1 : locs26 1 = .ext .textFieldBuffer) (h5 : locs26 5 = .i64 r)
    (hp : GestureHeap) (f : Nat) :
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    let sub := stringSliceByRange hp.bufferText r
    let locs40 := setLocal (setLocal (setLocal (setLocal locs26
      8 (.str sub)) 9 (.i32 (textRangeMax r))) 10 (.i32 (textRangeMin r))) 11 (.ext .textFieldBuffer)
    Jvm.runJvmResFast sharedUtilHooks (f + 14) TrimWhitespace_transformInput_prog 26
      (TrimWhitespace_transformInput_prog.drop 26) ⟨26, [.bool false], locs26, jh, hp⟩ =
    Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 40
      (TrimWhitespace_transformInput_prog.drop 40) ⟨40, [], locs40, jh, hp⟩ := by
  have heq : locs26 = setLocal (setLocal locs26 1 (.ext .textFieldBuffer)) 5 (.i64 r) := by
    funext i
    unfold setLocal
    by_cases hi5 : i = 5
    · subst hi5; simp [h5]
    · by_cases hi1 : i = 1
      · subst hi1; simp [h1, hi5]
      · simp [hi5, hi1]
  rw [heq]
  rfl

private theorem trimWs_step_40_to_54 (sub : String) (locs40 : Nat → GVal) (h8 : locs40 8 = .str sub)
    (hp : GestureHeap) (f : Nat) :
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs40
      12 (.i32 0)) 13 (.str sub)) 14 (.heapRef 1)) 15 (.i32 0)) 16 (.i32 0)
    Jvm.runJvmResFast sharedUtilHooks (f + 14) TrimWhitespace_transformInput_prog 40
      (TrimWhitespace_transformInput_prog.drop 40) ⟨40, [], locs40, jh, hp⟩ =
    Jvm.runJvmResFast sharedUtilHooks f TrimWhitespace_transformInput_prog 54
      (TrimWhitespace_transformInput_prog.drop 54) ⟨54, [], locs54, mkTrimWsHeap "", hp⟩ := by
  have heq : locs40 = setLocal locs40 8 (.str sub) := by
    funext i
    unfold setLocal
    by_cases hi : i = 8
    · subst hi; simp [h8]
    · simp [hi]
  rw [heq]
  rfl

private theorem trimWs_step_79_to_end (text : String) (sIdx eIdx lo hi : UInt32) (resStr : String)
    (isWs : Char → Bool) (extra : Nat → GVal) (m : Nat) :
    let hp : GestureHeap := { bufferText := text, textRanges := [(sIdx, eIdx)], isWhitespace := isWs }
    let tailLocs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal extra
      2 (.ext .textChangeList)) 4 (.i32 0)) 9 (.i32 hi))
      10 (.i32 lo)) 11 (.ext .textFieldBuffer)) 20 (.str resStr)) 1 (.ext .textFieldBuffer)
    Jvm.runJvmResFast sharedUtilHooks (m + 16) TrimWhitespace_transformInput_prog 79
      (TrimWhitespace_transformInput_prog.drop 79) ⟨79, [], tailLocs, mkTrimWsHeap resStr, hp⟩ =
    some (.unit, ⟨90, [], setLocal tailLocs 4 (.i32 1), mkTrimWsHeap resStr,
      { hp with textReplacements := [(lo, hi, resStr)] }⟩) := rfl

/-- Universal bytecode equivalence of `TrimWhitespace.transformInput` for any single non-collapsed BMP range
    via loop induction over the character-filtering `StringBuilder` loop. -/
theorem trimWhitespace_transformInput_single_nonCollapsed_equiv (text : String) (sIdx eIdx : UInt32)
    (isWs : Char → Bool)
    (hne : textRangeCollapsed (packTextRange sIdx eIdx) = false)
    (hlen : (stringSliceByRange text (packTextRange sIdx eIdx)).toList.length < 2 ^ 31)
    (hbmp : ∀ c ∈ (stringSliceByRange text (packTextRange sIdx eIdx)).toList, isBmpNonSurrogate c) :
    let r := packTextRange sIdx eIdx
    let sub := stringSliceByRange text r
    let hp : GestureHeap := { bufferText := text, textRanges := [(sIdx, eIdx)], isWhitespace := isWs }
    let jh : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
    ∃ endSt,
      Jvm.runJvmRes sharedUtilHooks (21 * sub.toList.length + 79) TrimWhitespace_transformInput_prog
        (initGestureJvmState [(0, .heapRef 0), (1, .ext .textFieldBuffer)] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.textReplacements = trimWhitespaceReplacements isWs (buildTextChangeEntries text [(sIdx, eIdx)]) := by
  dsimp only
  let r := packTextRange sIdx eIdx
  let sub := stringSliceByRange text r
  let hp : GestureHeap := { bufferText := text, textRanges := [(sIdx, eIdx)], isWhitespace := isWs }
  let jh : Jvm.JvmHeap GestureExt :=
    { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []] }
  let st0 := initGestureJvmState [(0, .heapRef 0), (1, .ext .textFieldBuffer)] hp jh
  have hfast : ∃ endSt,
      Jvm.runJvmResFast sharedUtilHooks (21 * sub.toList.length + 79) TrimWhitespace_transformInput_prog 0
        TrimWhitespace_transformInput_prog st0 = some (.unit, endSt) ∧
      endSt.heap.textReplacements = trimWhitespaceReplacements isWs (buildTextChangeEntries text [(sIdx, eIdx)]) := by
    have hsplit1 : 21 * sub.toList.length + 79 = (((21 * sub.toList.length + 25) + 14) + 14) + 26 := by omega
    rw [hsplit1, trimWs_step_0_to_26 text sIdx eIdx isWs]
    change ∃ endSt,
      Jvm.runJvmResFast sharedUtilHooks (((21 * sub.toList.length + 25) + 14) + 14)
        TrimWhitespace_transformInput_prog 26 (TrimWhitespace_transformInput_prog.drop 26)
        ⟨26, [.bool (textRangeCollapsed r)], _, jh, hp⟩ = some (.unit, endSt) ∧ _
    rw [hne]
    let locs26 := setLocal (setLocal (setLocal (setLocal (setLocal st0.locals 2 (.ext .textChangeList))
      3 (.i32 0)) 4 (.i32 0)) 5 (.i64 r)) 7 (.i32 0)
    rw [trimWs_step_26_to_40 r locs26 rfl rfl hp]
    let locs40 := setLocal (setLocal (setLocal (setLocal locs26
      8 (.str sub)) 9 (.i32 (textRangeMax r))) 10 (.i32 (textRangeMin r))) 11 (.ext .textFieldBuffer)
    rw [trimWs_step_40_to_54 sub locs40 (by simp [locs40, setLocal]) hp]
    let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs40
      12 (.i32 0)) 13 (.str sub)) 14 (.heapRef 1)) 15 (.i32 0)) 16 (.i32 0)
    have hlocs54Eq : locs54 = trimWsLocs sub 0 locs54 :=
      trimWsLocs_eq sub 0 locs54 rfl rfl rfl
    obtain ⟨locs79, f79, hf79, h1', h2', h4', h9', h10', h11', h20', hrunLoop⟩ :=
      trimWs_inner_loop_equiv sub hp hlen hbmp sub.toList 0 "" locs54
        (21 * sub.toList.length + 25) (by simp) (by omega) (by omega)
    rw [← hlocs54Eq] at hrunLoop
    rw [hrunLoop]
    have hf16 : 16 ≤ f79 := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hf16
    have hstr : "" ++ filterNonWhitespace hp.isWhitespace (String.ofList sub.toList) =
        filterNonWhitespace isWs sub := by
      simp [hp, String.ofList_toList]
    rw [hstr] at h20' ⊢
    let resStr := filterNonWhitespace isWs sub
    let tailLocs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs79
      2 (.ext .textChangeList)) 4 (.i32 0)) 9 (.i32 (textRangeMax r)))
      10 (.i32 (textRangeMin r))) 11 (.ext .textFieldBuffer)) 20 (.str resStr)) 1 (.ext .textFieldBuffer)
    have htailLocsEq : locs79 = tailLocs := by
      funext i
      unfold tailLocs setLocal
      by_cases hi1 : i = 1
      · subst hi1; exact h1'
      · by_cases hi20 : i = 20
        · subst hi20; exact h20'
        · by_cases hi11 : i = 11
          · subst hi11; exact h11'
          · by_cases hi10 : i = 10
            · subst hi10; exact h10'
            · by_cases hi9 : i = 9
              · subst hi9; exact h9'
              · by_cases hi4 : i = 4
                · subst hi4; exact h4'
                · by_cases hi2 : i = 2
                  · subst hi2; exact h2'
                  · simp [hi1, hi20, hi11, hi10, hi9, hi4, hi2]
    rw [htailLocsEq]
    refine ⟨_, trimWs_step_79_to_end text sIdx eIdx (textRangeMin r) (textRangeMax r) resStr isWs locs79 m, ?_⟩
    simp [buildTextChangeEntries, trimWhitespaceReplacements, r, sub, resStr, hne]
  obtain ⟨endSt, hrun, hrep⟩ := hfast
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hrun, hrep⟩

/-! ### `CompositionLocalSharedTransitionScopeKt` & `$ParentClip$1` (17 methods) -/

private def sharedCompStatics : List (String × String × GVal) :=
  [ ("com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt",
      "LocalSharedTransitionScope", .ext (.compLocal "LocalSharedTransitionScope")),
    ("com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt",
      "LocalAnimatedVisibilityScope", .ext (.compLocal "LocalAnimatedVisibilityScope")),
    ("com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt",
      "DefaultBoundsTransform", .ext (.boundsTransform "DefaultBoundsTransform")),
    ("com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt",
      "ParentClip", .ext (.overlayClip "ParentClip")) ]

theorem sharedTransition_getters_and_annotations_equiv (hp : GestureHeap) :
    let jh : Jvm.JvmHeap GestureExt := { statics := sharedCompStatics }
    Jvm.runJvm sharedUtilHooks 5 CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_prog
      (initGestureJvmState [] hp jh) = some (.ext (.compLocal "LocalSharedTransitionScope")) ∧
    Jvm.runJvm sharedUtilHooks 5
      CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_annotations_prog
      (initGestureJvmState [] hp jh) = some .unit ∧
    Jvm.runJvm sharedUtilHooks 5 CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_prog
      (initGestureJvmState [] hp jh) = some (.ext (.compLocal "LocalAnimatedVisibilityScope")) ∧
    Jvm.runJvm sharedUtilHooks 5
      CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_annotations_prog
      (initGestureJvmState [] hp jh) = some .unit ∧
    Jvm.runJvm sharedUtilHooks 5 CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_prog
      (initGestureJvmState [] hp jh) = some (.ext (.boundsTransform "DefaultBoundsTransform")) ∧
    Jvm.runJvm sharedUtilHooks 5
      CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_annotations_prog
      (initGestureJvmState [] hp jh) = some .unit ∧
    Jvm.runJvm sharedUtilHooks 5 CompositionLocalSharedTransitionScopeKt_getParentClip_prog
      (initGestureJvmState [] hp jh) = some (.ext (.overlayClip "ParentClip")) ∧
    Jvm.runJvm sharedUtilHooks 5
      CompositionLocalSharedTransitionScopeKt_getParentClip_annotations_prog
      (initGestureJvmState [] hp jh) = some .unit :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sharedTransition_lambdas_and_clinit_equiv (hp : GestureHeap) :
    Jvm.runJvm sharedUtilHooks 5 CompositionLocalSharedTransitionScopeKt_LocalSharedTransitionScope_lambda_0_prog
      (initGestureJvmState [] hp {}) = some .null ∧
    Jvm.runJvm sharedUtilHooks 5 CompositionLocalSharedTransitionScopeKt_LocalAnimatedVisibilityScope_lambda_0_prog
      (initGestureJvmState [] hp {}) = some .null ∧
    Jvm.runJvm sharedUtilHooks 25 CompositionLocalSharedTransitionScopeKt_DefaultBoundsTransform_lambda_0_prog
      (initGestureJvmState [(0, .ext (.rect "r0")), (1, .ext (.rect "r1"))] hp {}) =
      some (.ext (.springSpec (Float32.ofBits 1137180672) "VisibilityThreshold")) ∧
    (∃ endSt,
      Jvm.runJvmRes sharedUtilHooks 30 CompositionLocalSharedTransitionScopeKt_clinit_prog
        (initGestureJvmState [] hp {}) = some (.unit, endSt) ∧
      (endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt"
        "LocalSharedTransitionScope").isSome = true ∧
      (endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt"
        "LocalAnimatedVisibilityScope").isSome = true ∧
      (endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt"
        "DefaultBoundsTransform").isSome = true ∧
      endSt.jvmHeap.getStatic? "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt"
        "ParentClip" = some (.heapRef 0)) :=
  ⟨rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl⟩

theorem parentClip_init_and_getClipPath_equiv (parentClip : Option (Option String)) (hp : GestureHeap) :
    let jh0 : Jvm.JvmHeap GestureExt :=
      { objects := #[.instance
          "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt$ParentClip$1" []] }
    let expected : GVal :=
      match parentClipPathModel parentClip with
      | some p => .ext (.clipPath p)
      | none => .null
    Jvm.runJvm sharedUtilHooks 10 CompositionLocalSharedTransitionScopeKt_ParentClip_1_init_prog
      (initGestureJvmState [(0, .heapRef 0)] hp jh0) = some .unit ∧
    Jvm.runJvm sharedUtilHooks 30 CompositionLocalSharedTransitionScopeKt_ParentClip_1_getClipPath_prog
      (initGestureJvmState
        [(0, .heapRef 0), (1, .ext (.sharedContentState parentClip)),
         (2, .ext (.rect "bounds")), (3, .ext (.layoutDir false)), (4, .ext (.density "1x"))] hp jh0) =
      some expected := by
  refine ⟨rfl, ?_⟩
  cases parentClip with
  | none => rfl
  | some c => cases c <;> rfl

private def composeModThen (a b : GestureExt) : GestureExt :=
  if b == .modifier "Modifier" then a else .modifierThen a b

theorem trySharedElement_equiv (baseTag key : String) (animScope sharedScope : Option Nat)
    (useDefaults : Bool) :
    let hp : GestureHeap := { animScopeLocal := animScope, sharedScopeLocal := sharedScope }
    let jh : Jvm.JvmHeap GestureExt := { statics := sharedCompStatics }
    let defMask : UInt32 := if useDefaults then 62 else 0
    let psTag := if useDefaults then "ContentSize" else "CustomSize"
    let expected := trySharedElementModel composeModThen (.modifier "Modifier")
      (fun sid aid => .modifier ("sharedElement:" ++ key ++ ":" ++ toString sid ++ ":" ++ toString aid ++ ":" ++ psTag))
      (.modifier baseTag) animScope sharedScope
    Jvm.runJvm sharedUtilHooks 180 CompositionLocalSharedTransitionScopeKt_trySharedElement_prog
      (initGestureJvmState
        [(0, .ext (.modifier baseTag)), (1, .str key),
         (2, .ext (.boundsTransform "Custom")), (3, .ext (.placeholderSize "CustomSize")),
         (4, .i32 1), (5, .f32 (Float32.ofBits 0)), (6, .ext (.overlayClip "CustomClip")),
         (7, .ext .composer), (8, .i32 0), (9, .i32 defMask)] hp jh) =
      some (.ext expected) := by
  apply Jvm.runJvm_of_runJvmValFast0 sharedUtilHooks sharedUtil_hiteZ sharedUtil_hiteNZ _ _ _ _ rfl
  cases useDefaults <;> cases animScope <;> cases sharedScope <;> rfl

theorem trySharedBounds_equiv (baseTag key : String) (animScope sharedScope : Option Nat)
    (useDefaults : Bool) :
    let hp : GestureHeap := { animScopeLocal := animScope, sharedScopeLocal := sharedScope }
    let jh : Jvm.JvmHeap GestureExt := { statics := sharedCompStatics }
    let defMask : UInt32 := if useDefaults then 510 else 0
    let enTag := if useDefaults then "fadeIn" else "CustomEn"
    let exTag := if useDefaults then "fadeOut" else "CustomEx"
    let rmTag := if useDefaults then "FillWidth:Center" else "CustomRm"
    let psTag := if useDefaults then "ContentSize" else "CustomSize"
    let expected := trySharedBoundsModel composeModThen (.modifier "Modifier")
      (fun sid aid => .modifier ("sharedBounds:" ++ key ++ ":" ++ toString sid ++ ":" ++ toString aid ++ ":" ++
        enTag ++ ":" ++ exTag ++ ":" ++ rmTag ++ ":" ++ psTag))
      (.modifier baseTag) animScope sharedScope
    Jvm.runJvm sharedUtilHooks 220 CompositionLocalSharedTransitionScopeKt_trySharedBounds_prog
      (initGestureJvmState
        [(0, .ext (.modifier baseTag)), (1, .str key),
         (2, .ext (.enterTransition "CustomEn")), (3, .ext (.exitTransition "CustomEx")),
         (4, .ext (.boundsTransform "Custom")), (5, .ext (.resizeMode "CustomRm")),
         (6, .ext (.placeholderSize "CustomSize")), (7, .i32 1),
         (8, .f32 (Float32.ofBits 0)), (9, .ext (.overlayClip "CustomClip")),
         (10, .ext .composer), (11, .i32 0), (12, .i32 defMask)] hp jh) =
      some (.ext expected) := by
  apply Jvm.runJvm_of_runJvmValFast0 sharedUtilHooks sharedUtil_hiteZ sharedUtil_hiteNZ _ _ _ _ rfl
  cases useDefaults <;> cases animScope <;> cases sharedScope <;> rfl

theorem trySharedElementWithCallerManagedVisibility_equiv (baseTag key : String)
    (visible : Bool) (sharedScope : Option Nat) (useDefaults : Bool) :
    let hp : GestureHeap := { sharedScopeLocal := sharedScope }
    let jh : Jvm.JvmHeap GestureExt := { statics := sharedCompStatics }
    let defMask : UInt32 := if useDefaults then 124 else 0
    let psTag := if useDefaults then "ContentSize" else "CustomSize"
    let vStr := if visible then "true" else "false"
    let expected := trySharedElementWithCallerManagedVisibilityModel composeModThen (.modifier "Modifier")
      (fun sid => .modifier ("sharedCallerVis:" ++ key ++ ":" ++ toString sid ++ ":" ++ vStr ++ ":" ++ psTag))
      (.modifier baseTag) sharedScope
    Jvm.runJvm sharedUtilHooks 160
      CompositionLocalSharedTransitionScopeKt_trySharedElementWithCallerManagedVisibility_prog
      (initGestureJvmState
        [(0, .ext (.modifier baseTag)), (1, .str key),
         (2, .bool visible), (3, .ext (.boundsTransform "Custom")),
         (4, .ext (.placeholderSize "CustomSize")), (5, .i32 1),
         (6, .f32 (Float32.ofBits 0)), (7, .ext (.overlayClip "CustomClip")),
         (8, .ext .composer), (9, .i32 0), (10, .i32 defMask)] hp jh) =
      some (.ext expected) := by
  apply Jvm.runJvm_of_runJvmValFast0 sharedUtilHooks sharedUtil_hiteZ sharedUtil_hiteNZ _ _ _ _ rfl
  cases useDefaults <;> cases visible <;> cases sharedScope <;> rfl

end UiCommon.KotlinJvmVerification
