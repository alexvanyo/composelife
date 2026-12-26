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

import proofs.KotlinJvmEquiv.Common

namespace ParameterizedString.KotlinJvmVerification

open ParameterizedString.JvmVerification
open ParameterizedString.KotlinJvmBytecode
open ParameterizedString.Model

set_option maxRecDepth 4000

local macro "step_rfl" : tactic => `(tactic| rw [runJvmRes_step_inl rfl rfl rfl])

private theorem u16_toUInt32_and_ffff' (c : UInt16) : c.toUInt32 &&& 0xFFFF = c.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (c.toUInt32 &&& 0xFFFF).toNat = c.toUInt32.toNat
  rw [UInt32.toNat_and]
  have h1 : c.toUInt32.toNat = c.toNat := by simp
  have h2 : (0xFFFF : UInt32).toNat = 2 ^ 16 - 1 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt c.toBitVec.isLt

private theorem u16_toUInt32_mask_toUInt16 (c : UInt16) : (c.toUInt32 &&& 0xFFFF).toUInt16 = c := by
  rw [u16_toUInt32_and_ffff']
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change c.toUInt32.toNat % 65536 = c.toNat
  have h1 : c.toUInt32.toNat = c.toNat := by simp
  rw [h1]; exact Nat.mod_eq_of_lt c.toBitVec.isLt

/-! ### `ParameterizedString_desktopKt.getParameterizedString` (Universal Recursive Proof) -/

/-- Maps a pure `Model.ResolvedArg` to the exact boxed/string `PsVal` added to `ArrayList` in JVM bytecode. -/
def resolvedArgToJvmVal : ResolvedArg → PsVal
  | .str s => .str s
  | .int i => .boxedInt i.toUInt32
  | .float f => .ext (.boxedFloat f)
  | .double d => .ext (.boxedDouble d)
  | .char c => .ext (.boxedChar c)

private theorem decodeResolvedArgs?_map (rs : List ResolvedArg) :
    decodeResolvedArgs? (rs.map resolvedArgToJvmVal) = some rs := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have h1 : jvmValToResolvedArg? (resolvedArgToJvmVal r) = some r := by
      cases r with
      | int i => cases i; rfl
      | str _ | float _ | double _ | char _ => rfl
    simp [decodeResolvedArgs?, h1, ih]

private theorem psHooks_step_newArrayList {subFuel depth pc : Nat}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth) (.newClass "java/util/ArrayList")
        ⟨pc, rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .allocRef "java/util/ArrayList" :: rest, locs, jh, hp⟩) := by
  cases depth <;> rfl

/-- Fuel budget required per call frame of `getParameterizedString` for a node with `maxArgs` arguments. -/
def getPsFrameFuel (maxArgs : Nat) : Nat := 80 + 45 * maxArgs

private theorem psHooks_isSubtypeOf (subFuel depth : Nat) :
    (psHooks subFuel depth).isSubtypeOf = psIsSubtypeOf := by
  cases depth <;> rfl

private theorem psHooks_isZero?_i32 (subFuel depth : Nat) (v : UInt32) :
    (psHooks subFuel depth).isZero? (.i32 v) = some (v == 0) := by
  cases depth <;> rfl

private theorem psHooks_step_swap_resolved {subFuel depth pc listAddr : Nat} {r : ResolvedArg}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth) .swap
        ⟨pc, .heapRef listAddr :: resolvedArgToJvmVal r :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, resolvedArgToJvmVal r :: .heapRef listAddr :: rest, locs, jh, hp⟩) := by
  cases r <;> rfl

private theorem psHooks_getArgs {subFuel depth pc addr : Nat} {argsVal : PsVal} {valStr : String}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance clsBasicString [("args", argsVal), ("value", .str valStr)])) :
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokevirtual clsParameterizedString "getArgs$ComposeLife_parameterized_string" "()Ljava/util/List;")
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, argsVal :: rest, locs, jh, hp⟩) := by
  cases depth <;>
    (change (match jh.get? addr with
      | some (.instance objCls fields) =>
        if objCls == clsBasicString then
          match (fields.find? (fun (p : String × PsVal) => p.1 == "args")).map Prod.snd with
          | some v => Sum.inl (some (⟨pc + 1, v :: rest, locs, jh, hp⟩ : PsState))
          | none => Sum.inr none
        else Sum.inr none
      | _ => Sum.inr none) = _
     rw [hget]; rfl)

private theorem psHooks_getValue {subFuel depth pc addr : Nat} {cls desc : String} {v : PsVal}
    {fields : List (String × PsVal)} {rest : List PsVal} {locs : Nat → PsVal}
    {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hcls : (cls == clsBasicString || cls == clsParamStrArg || cls == clsStringArg ||
      cls == clsIntArg || cls == clsFloatArg || cls == clsDoubleArg || cls == clsCharArg) = true)
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (p : String × PsVal) => p.1 == "value")).map Prod.snd = some v) :
    Jvm.stepInstr (psHooks subFuel depth) (.invokevirtual cls "getValue" desc)
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hcls
  cases depth <;>
    (rcases hcls with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
      (change (match jh.get? addr with
        | some (.instance objCls fs) =>
          if objCls == _ then
            match (fs.find? (fun (p : String × PsVal) => p.1 == "value")).map Prod.snd with
            | some vv => Sum.inl (some (⟨pc + 1, vv :: rest, locs, jh, hp⟩ : PsState))
            | none => Sum.inr none
          else Sum.inr none
        | _ => Sum.inr none) = _
       rw [hget]; simp [hfind]))

private theorem psHooks_step_valueOf_float {subFuel depth pc : Nat} {v : Float32}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth) (.invokestatic "java/lang/Float" "valueOf" "(F)Ljava/lang/Float;")
        ⟨pc, .f32 v :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.boxedFloat v) :: rest, locs, jh, hp⟩) := by
  cases depth <;> rfl

private theorem psHooks_step_valueOf_double {subFuel depth pc : Nat} {v : Float}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth) (.invokestatic "java/lang/Double" "valueOf" "(D)Ljava/lang/Double;")
        ⟨pc, .f64 v :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.boxedDouble v) :: rest, locs, jh, hp⟩) := by
  cases depth <;> rfl

private theorem psHooks_step_valueOf_int {subFuel depth pc : Nat} {v : UInt32}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth) (.invokestatic "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;")
        ⟨pc, .i32 v :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .boxedInt v :: rest, locs, jh, hp⟩) := by
  cases depth <;> rfl

private theorem psHooks_step_valueOf_char {subFuel depth pc : Nat} {c : UInt16}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth) (.invokestatic "java/lang/Character" "valueOf" "(C)Ljava/lang/Character;")
        ⟨pc, .i32 c.toUInt32 :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.boxedChar c) :: rest, locs, jh, hp⟩) := by
  cases depth <;>
    (change Sum.inl (some (⟨pc + 1, .ext (.boxedChar (c.toUInt32 &&& 0xFFFF).toUInt16) :: rest, locs, jh, hp⟩ : PsState)) = _;
     rw [u16_toUInt32_mask_toUInt16])

theorem psHooks_step_rec_getPs {subFuel d pc : Nat} {localeTag resStr : String} {innerAddr : Nat}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} {endSt : PsState}
    (hrec : Jvm.runJvmRes (psHooks subFuel d) subFuel
      ParameterizedString_desktopKt_getParameterizedString_prog
      (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef innerAddr)] hp jh) =
      some (.str resStr, endSt)) :
    Jvm.stepInstr (psHooks subFuel (d + 1))
        (.invokestatic "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt"
          "getParameterizedString"
          "(Landroidx/compose/ui/text/intl/Locale;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Ljava/lang/String;")
        ⟨pc, .heapRef innerAddr :: .ext (.composeLocale localeTag) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .str resStr :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  change (match Jvm.runJvmRes (psHooks subFuel d) subFuel
      ParameterizedString_desktopKt_getParameterizedString_prog
      (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef innerAddr)] hp jh) with
    | some (retVal, eSt) => Sum.inl (some (⟨pc + 1, retVal :: rest, locs, eSt.jvmHeap, eSt.heap⟩ : PsState))
    | none => Sum.inr none) = _
  rw [hrec]

private theorem psHooks_step_toLanguageTag {subFuel depth pc : Nat} {tag : String}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokevirtual "androidx/compose/ui/text/intl/Locale" "toLanguageTag" "()Ljava/lang/String;")
        ⟨pc, .ext (.composeLocale tag) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .str tag :: rest, locs, jh, hp⟩) := by
  cases depth <;> rfl

private theorem psHooks_step_forLanguageTag {subFuel depth pc : Nat} {tag : String}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} :
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokestatic "java/util/Locale" "forLanguageTag" "(Ljava/lang/String;)Ljava/util/Locale;")
        ⟨pc, .str tag :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .ext (.javaLocale tag) :: rest, locs, jh, hp⟩) := by
  cases depth <;> rfl

private theorem psHooks_step_stringFormat {subFuel depth pc arrAddr : Nat}
    {tag pattern : String} {elemCls : String} {rs : List ResolvedArg}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (harr : jh.get? arrAddr = some (.objArray elemCls (rs.map resolvedArgToJvmVal).toArray)) :
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokestatic "java/lang/String" "format"
          "(Ljava/util/Locale;Ljava/lang/String;[Ljava/lang/Object;)Ljava/lang/String;")
        ⟨pc, .heapRef arrAddr :: .str pattern :: .ext (.javaLocale tag) :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .str (hp.formatFn tag pattern rs) :: rest, locs, jh, hp⟩) := by
  cases depth <;>
    (change (match jh.get? arrAddr with
      | some (.objArray _ elems) =>
        match decodeResolvedArgs? elems.toList with
        | some resolved => Sum.inl (some (⟨pc + 1, .str (hp.formatFn tag pattern resolved) :: rest, locs, jh, hp⟩ : PsState))
        | none => Sum.inr none
      | _ => Sum.inr none) = _
     rw [harr]
     dsimp only
     rw [decodeResolvedArgs?_map])

private theorem psHooks_step_collectionSizeOrDefault {subFuel depth pc listAddr : Nat} {dflt : PsVal}
    {elems : Array PsVal} {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hex : Jvm.extractListArray? jh listAddr = some elems) :
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokestatic "kotlin/collections/CollectionsKt" "collectionSizeOrDefault" "(Ljava/lang/Iterable;I)I")
        ⟨pc, dflt :: .heapRef listAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (UInt32.ofNat elems.size) :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
  simp [hex]

private theorem psHooks_step_arrayListInit {subFuel depth pc : Nat} {cap : UInt32}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hslt : cap.toBitVec.slt 0#32 = false) :
    let arrAddr := jh.objects.size
    let h1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
    let listAddr := h1.objects.size
    let h2 := (h1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)])).2
    Jvm.stepInstr (psHooks subFuel depth) (.invokespecial "java/util/ArrayList" "<init>" "(I)V")
        ⟨pc, .i32 cap :: .allocRef "java/util/ArrayList" :: .allocRef "java/util/ArrayList" :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef listAddr :: rest, locs, h2, hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeSpecialGeneric
  simp [hslt, Jvm.JvmHeap.alloc]

private theorem psHooks_step_iterator {subFuel depth pc listAddr arrAddr : Nat}
    {elems : Array PsVal} {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hlist : jh.get? listAddr = some (.instance "java/util/List" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    let itAddr := jh.objects.size
    let h1 := (jh.alloc (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)])).2
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokeinterface "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;")
        ⟨pc, .heapRef listAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef itAddr :: rest, locs, h1, hp⟩) := by
  have hex : Jvm.extractListArray? jh listAddr = some elems := by
    simp [Jvm.extractListArray?, hlist, harr]
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  simp [hex, hlist, Jvm.JvmHeap.alloc]

private theorem psHooks_step_hasNext {subFuel depth pc itAddr arrAddr : Nat} {idx : UInt32}
    {elems : Array PsVal} {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hit : jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 idx)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInstr (psHooks subFuel depth) (.invokeinterface "java/util/Iterator" "hasNext" "()Z")
        ⟨pc, .heapRef itAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if idx.toNat < elems.size then 1 else 0) :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  simp [hit, harr]

private theorem psHooks_step_next {subFuel depth pc itAddr arrAddr : Nat} {idx : UInt32}
    {elems : Array PsVal} {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hit : jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 idx)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hlt : idx.toNat < elems.size) :
    Jvm.stepInstr (psHooks subFuel depth) (.invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;")
        ⟨pc, .heapRef itAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, elems[idx.toNat] :: rest, locs,
        jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))]), hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  simp [hit, harr, hlt]

private theorem psHooks_step_collectionAdd {subFuel depth pc listAddr arrAddr : Nat}
    {elems : Array PsVal} {elem : PsVal} {rest : List PsVal} {locs : Nat → PsVal}
    {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hlist : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hcompat : Jvm.isArrayElemCompat (psHooks subFuel depth) jh "java/lang/Object" elem = true) :
    Jvm.stepInstr (psHooks subFuel depth) (.invokeinterface "java/util/Collection" "add" "(Ljava/lang/Object;)Z")
        ⟨pc, elem :: .heapRef listAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs, jh.set arrAddr (.objArray "java/lang/Object" (elems.push elem)), hp⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeInterfaceGeneric
  simp [hlist, harr, hcompat]

private theorem psHooks_step_toArray {subFuel depth pc tmplAddr colAddr : Nat}
    {elems : Array PsVal} {tmplElems : Array PsVal} {rest : List PsVal} {locs : Nat → PsVal}
    {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hex : Jvm.extractListArray? jh colAddr = some elems)
    (htmpl : jh.get? tmplAddr = some (.objArray "java/lang/Object" tmplElems)) :
    let newArrAddr := jh.objects.size
    let h' := (jh.alloc (.objArray "java/lang/Object" elems)).2
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokeinterface "java/util/Collection" "toArray" "([Ljava/lang/Object;)[Ljava/lang/Object;")
        ⟨pc, .heapRef tmplAddr :: .heapRef colAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef newArrAddr :: rest, locs, h', hp⟩) := by
  cases depth <;>
    (change (match Jvm.extractListArray? jh colAddr, jh.get? tmplAddr with
      | some es, some (.objArray elemCls _) =>
        let (na, h') := jh.alloc (.objArray elemCls es)
        Sum.inl (some (⟨pc + 1, .heapRef na :: rest, locs, h', hp⟩ : PsState))
      | _, _ => Sum.inr none) = _
     rw [hex, htmpl]; rfl)

private theorem psHooks_step_arraysCopyOf {subFuel depth pc arrAddr : Nat}
    {elems : Array PsVal} {rest : List PsVal} {locs : Nat → PsVal}
    {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hsz : elems.size < 2 ^ 31) :
    let newAddr := jh.objects.size
    let h' := (jh.alloc (.objArray "java/lang/Object" elems)).2
    Jvm.stepInstr (psHooks subFuel depth)
        (.invokestatic "java/util/Arrays" "copyOf" "([Ljava/lang/Object;I)[Ljava/lang/Object;")
        ⟨pc, .i32 (UInt32.ofNat elems.size) :: .heapRef arrAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef newAddr :: rest, locs, h', hp⟩) := by
  have hslt := Jvm.ui32_slt_zero_of_lt elems.size hsz
  have htonat := Jvm.ui32_ofNat_toNat_of_lt elems.size hsz
  have hcopy : (Array.ofFn fun (i : Fin (UInt32.ofNat elems.size).toNat) =>
      if h : i.val < elems.size then elems[i.val] else Jvm.JvmVal.null) = elems := by
    apply Array.ext
    · simp [htonat]
    · intro i h1 h2
      simp [h2]
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
  simp only [Jvm.JvmVal.asI32?_i32, hslt, Bool.false_eq_true, ↓reduceIte, harr, Jvm.JvmHeap.alloc]
  rw [hcopy]

private theorem psHooks_step_arraylength {subFuel depth pc arrAddr : Nat}
    {elems : Array PsVal} {rest : List PsVal} {locs : Nat → PsVal}
    {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInstr (psHooks subFuel depth) .arraylength
        ⟨pc, .heapRef arrAddr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (UInt32.ofNat elems.size) :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  simp [harr, Jvm.HeapObj.arrayLength?]

private theorem isArrayElemCompat_resolvedArg {subFuel depth : Nat} {jh : Jvm.JvmHeap PsExt} (r : ResolvedArg) :
    Jvm.isArrayElemCompat (psHooks subFuel depth) jh "java/lang/Object" (resolvedArgToJvmVal r) = true := by
  cases r <;> rfl

private theorem argsDepth_getElem_le {args : List ParameterizedStringArgModel} {i : Nat} (hi : i < args.length) :
    argDepth args[i] ≤ argsDepth args := by
  induction args generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero, argsDepth]; exact Nat.le_max_left _ _
    | succ k =>
      have hk := ih (i := k) (by simp at hi; omega)
      simp only [List.getElem_cons_succ, argsDepth]
      omega

private theorem argsMaxArgsLen_getElem_le {args : List ParameterizedStringArgModel} {i : Nat} (hi : i < args.length) :
    argMaxArgsLen args[i] ≤ argsMaxArgsLen args := by
  induction args generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => simp only [List.getElem_cons_zero, argsMaxArgsLen]; exact Nat.le_max_left _ _
    | succ k =>
      have hk := ih (i := k) (by simp at hi; omega)
      simp only [List.getElem_cons_succ, argsMaxArgsLen]
      omega

/-- Helper: executes the epilogue of `getParameterizedString` (PC 103..154) after the argument loop finishes. -/
private theorem getPs_epilogue
    {subFuel depth fuel psAddr resListAddr resArrAddr : Nat}
    {localeTag valStr : String} {argsVal : PsVal} {resolved : List ResolvedArg}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hfuel : 45 ≤ fuel)
    (h0 : locs 0 = .ext (.composeLocale localeTag))
    (h1 : locs 1 = .heapRef psAddr)
    (h6 : locs 6 = .heapRef resListAddr)
    (hps : jh.get? psAddr = some (.instance clsBasicString [("args", argsVal), ("value", .str valStr)]))
    (hresList : jh.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]))
    (hresArr : jh.get? resArrAddr = some (.objArray "java/lang/Object" (resolved.map resolvedArgToJvmVal).toArray))
    (hsz : resolved.length < 2 ^ 31) :
    ∃ endSt,
      Jvm.runJvmRes (psHooks subFuel depth) fuel
        ParameterizedString_desktopKt_getParameterizedString_prog
        ⟨103, [], locs, jh, hp⟩ =
        some (.str (hp.formatFn localeTag valStr resolved), endSt) ∧
      endSt.heap = hp ∧
      HeapExtends jh endSt.jvmHeap := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 45 := ⟨fuel - 45, by omega⟩
  have hsub : (psHooks subFuel depth).isSubtypeOf = psIsSubtypeOf := psHooks_isSubtypeOf subFuel depth
  let elems := (resolved.map resolvedArgToJvmVal).toArray
  have hszE : elems.size < 2 ^ 31 := by simpa [elems] using hsz
  let locsA := setLocal (setLocal (setLocal locs 3 (.heapRef resListAddr)) 4 (.i32 0)) 5 (.heapRef resListAddr)
  have hstep103 : Jvm.runJvmRes (psHooks subFuel depth) (f + 45) ParameterizedString_desktopKt_getParameterizedString_prog
      ⟨103, [], locs, jh, hp⟩ =
      Jvm.runJvmRes (psHooks subFuel depth) (f + 33) ParameterizedString_desktopKt_getParameterizedString_prog
        ⟨115, [.i32 0, .heapRef resListAddr], locsA, jh, hp⟩ := by
    step_rfl; dsimp only; rw [h6]
    rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hresList (by rw [hsub]; decide))]
    step_rfl
    rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hresList (by rw [hsub]; decide))]
    step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
    step_rfl
    rfl
  let tmplAddr := jh.objects.size
  let jh1 := (jh.alloc (.objArray "java/lang/Object" (Array.replicate 0 .null))).2
  have hext01 : HeapExtends jh jh1 := HeapExtends.alloc jh _
  have htmpl1 : jh1.get? tmplAddr = some (.objArray "java/lang/Object" (Array.replicate 0 .null)) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  have hex1 : Jvm.extractListArray? jh1 resListAddr = some elems := by
    apply hext01.extractListArray?_of_some
    simp [Jvm.extractListArray?, hresList, hresArr, elems]
  let arr2Addr := jh1.objects.size
  let jh2 := (jh1.alloc (.objArray "java/lang/Object" elems)).2
  have hext12 : HeapExtends jh1 jh2 := HeapExtends.alloc jh1 _
  have hext02 : HeapExtends jh jh2 := hext01.trans hext12
  have harr2 : jh2.get? arr2Addr = some (.objArray "java/lang/Object" elems) :=
    Jvm.jvmHeap_get?_alloc_self jh1 _
  have hps2 : jh2.get? psAddr = some (.instance clsBasicString [("args", argsVal), ("value", .str valStr)]) :=
    hext02.get?_of_some hps
  let locsB := setLocal locsA 2 (.heapRef arr2Addr)
  have hB0 : locsB 0 = .ext (.composeLocale localeTag) := by simp [locsB, locsA, setLocal, h0]
  have hB1 : locsB 1 = .heapRef psAddr := by simp [locsB, locsA, setLocal, h1]
  have hB2 : locsB 2 = .heapRef arr2Addr := by simp [locsB, setLocal]
  let locsB3 := setLocal locsB 3 (.heapRef psAddr)
  have hB3_0 : locsB3 0 = .ext (.composeLocale localeTag) := by simp [locsB3, setLocal, hB0]
  have hB3_1 : locsB3 1 = .heapRef psAddr := by simp [locsB3, setLocal, hB1]
  have hB3_2 : locsB3 2 = .heapRef arr2Addr := by simp [locsB3, setLocal, hB2]
  have hB3_3 : locsB3 3 = .heapRef psAddr := by simp [locsB3, setLocal]
  let locsC := setLocal (setLocal locsB3 4 (.str valStr)) 5 (.ext (.javaLocale localeTag))
  have hC2 : locsC 2 = .heapRef arr2Addr := by simp [locsC, setLocal, hB3_2]
  have hC4 : locsC 4 = .str valStr := by simp [locsC, setLocal]
  have hC5 : locsC 5 = .ext (.javaLocale localeTag) := by simp [locsC, setLocal]
  let copy1Addr := jh2.objects.size
  let jh3 := (jh2.alloc (.objArray "java/lang/Object" elems)).2
  have hext23 : HeapExtends jh2 jh3 := HeapExtends.alloc jh2 _
  have harr3 : jh3.get? copy1Addr = some (.objArray "java/lang/Object" elems) :=
    Jvm.jvmHeap_get?_alloc_self jh2 _
  let locsD := setLocal locsC 6 (.heapRef copy1Addr)
  have hD4 : locsD 4 = .str valStr := by simp [locsD, setLocal, hC4]
  have hD5 : locsD 5 = .ext (.javaLocale localeTag) := by simp [locsD, setLocal, hC5]
  have hD6 : locsD 6 = .heapRef copy1Addr := by simp [locsD, setLocal]
  let copy2Addr := jh3.objects.size
  let jh4 := (jh3.alloc (.objArray "java/lang/Object" elems)).2
  have hext34 : HeapExtends jh3 jh4 := HeapExtends.alloc jh3 _
  have harr4 : jh4.get? copy2Addr = some (.objArray "java/lang/Object" elems) :=
    Jvm.jvmHeap_get?_alloc_self jh3 _
  rw [hstep103]
  rw [runJvmRes_step_inl rfl rfl (Jvm.stepInstr_anewarray (psHooks subFuel depth) "java/lang/Object" (by decide))]
  rw [show (0 : UInt32).toNat = 0 from rfl]
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_toArray hex1 htmpl1)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes (psHooks subFuel depth) (f + 30) _ ⟨118, [], locsB, jh2, hp⟩ = _ ∧ _ ∧ _
  step_rfl; dsimp only; rw [hB1]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes (psHooks subFuel depth) (f + 28) _ ⟨120, [], locsB3, jh2, hp⟩ = _ ∧ _ ∧ _
  step_rfl; dsimp only; rw [hB3_3]
  rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hps2)]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  step_rfl; dsimp only; rw [hB3_1]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hps2 (by simp))]
  rw [runJvmRes_step_inl rfl rfl (psHooks_getValue (by decide) hps2 rfl)]
  step_rfl; step_rfl
  have hB3_0' : setLocal locsB3 4 (.str valStr) 0 = .ext (.composeLocale localeTag) := by simp [setLocal, hB3_0]
  dsimp only; rw [hB3_0']
  rw [runJvmRes_step_inl rfl rfl psHooks_step_toLanguageTag]
  rw [runJvmRes_step_inl rfl rfl psHooks_step_forLanguageTag]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes (psHooks subFuel depth) (f + 17) _ ⟨131, [], locsC, jh2, hp⟩ = _ ∧ _ ∧ _
  step_rfl; dsimp only; rw [hC2]
  step_rfl; dsimp only; rw [hC2]
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_arraylength harr2)]
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_arraysCopyOf harr2 hszE)]
  step_rfl
  change ∃ endSt, Jvm.runJvmRes (psHooks subFuel depth) (f + 12) _ ⟨136, [], locsD, jh3, hp⟩ = _ ∧ _ ∧ _
  step_rfl; dsimp only; rw [hD5]
  step_rfl; dsimp only; rw [hD4]
  step_rfl; dsimp only; rw [hD6]
  step_rfl; dsimp only; rw [hD6]
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_arraylength harr3)]
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_arraysCopyOf harr3 hszE)]
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_stringFormat harr4)]
  step_rfl; step_rfl; step_rfl
  rw [runJvmRes_goto rfl]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl, (hext02.trans hext23).trans hext34⟩

/-- Helper: executes the argument-dispatch switch body (PC 42..102 -> PC 27) for a single argument `arg`. -/
private theorem getPs_arg_dispatch
    {subFuel depth resListAddr resArrAddr argAddr : Nat}
    {localeTag : String} {arg : ParameterizedStringArgModel}
    {acc : List ResolvedArg} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (h0 : locs 0 = .ext (.composeLocale localeTag))
    (h10 : locs 10 = .heapRef argAddr)
    (h12 : locs 12 = .heapRef argAddr)
    (h13 : locs 13 = .heapRef resListAddr)
    (harg : RepresentsArg jh (.heapRef argAddr) arg)
    (hresList : jh.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]))
    (hresArr : jh.get? resArrAddr = some (.objArray "java/lang/Object" (acc.map resolvedArgToJvmVal).toArray))
    (hrec : ∀ (inner : ParameterizedStringModel) (innerAddr : Nat),
      arg = .paramStrArg inner →
      RepresentsPs jh innerAddr inner →
      ∃ d', depth = d' + 1 ∧
        ∃ endSt,
          Jvm.runJvmRes (psHooks subFuel d') subFuel
            ParameterizedString_desktopKt_getParameterizedString_prog
            (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef innerAddr)] hp jh) =
            some (.str (resolveParameterizedString hp.formatFn localeTag inner), endSt) ∧
          endSt.heap = hp ∧
          HeapExtends jh endSt.jvmHeap) :
    ∃ (k : Nat) (jhNext : Jvm.JvmHeap PsExt),
      k ≤ 30 ∧
      jh.objects.size ≤ jhNext.objects.size ∧
      jhNext.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]) ∧
      jhNext.get? resArrAddr =
        some (.objArray "java/lang/Object" ((acc ++ [resolveArg hp.formatFn localeTag arg]).map resolvedArgToJvmVal).toArray) ∧
      (∀ a, a ≠ resArrAddr → a < jh.objects.size → jhNext.get? a = jh.get? a) ∧
      (∀ (fuel : Nat),
        Jvm.runJvmRes (psHooks subFuel depth) (fuel + k)
          ParameterizedString_desktopKt_getParameterizedString_prog
          ⟨42, [], locs, jh, hp⟩ =
          Jvm.runJvmRes (psHooks subFuel depth) fuel
            ParameterizedString_desktopKt_getParameterizedString_prog
            ⟨27, [], locs, jhNext, hp⟩) := by
  have hsub : (psHooks subFuel depth).isSubtypeOf = psIsSubtypeOf := psHooks_isSubtypeOf subFuel depth
  have hpush : ∀ (r : ResolvedArg),
      (acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r) =
        ((acc ++ [r]).map resolvedArgToJvmVal).toArray := by
    intro r
    apply Array.toList_inj.mp
    simp [List.map_append]
  have hneRL : resListAddr ≠ resArrAddr := by
    intro h; subst h; rw [hresList] at hresArr; cases hresArr
  have finish97 : ∀ (fuel : Nat) (r : ResolvedArg) (jhM : Jvm.JvmHeap PsExt),
      jhM.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]) →
      jhM.get? resArrAddr = some (.objArray "java/lang/Object" (acc.map resolvedArgToJvmVal).toArray) →
      let jhN := jhM.set resArrAddr (.objArray "java/lang/Object" ((acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r)))
      Jvm.runJvmRes (psHooks subFuel depth) (fuel + 6)
        ParameterizedString_desktopKt_getParameterizedString_prog
        ⟨97, [resolvedArgToJvmVal r], locs, jhM, hp⟩ =
        Jvm.runJvmRes (psHooks subFuel depth) fuel
          ParameterizedString_desktopKt_getParameterizedString_prog
          ⟨27, [], locs, jhN, hp⟩ := by
    intro fuel r jhM hRL hRA jhN
    step_rfl; step_rfl; dsimp only; rw [h13]
    rw [runJvmRes_step_inl rfl rfl psHooks_step_swap_resolved]
    rw [runJvmRes_step_inl rfl rfl (psHooks_step_collectionAdd hRL hRA (isArrayElemCompat_resolvedArg r))]
    step_rfl
    rw [runJvmRes_goto rfl]
  have hsetSize : ∀ (jhM : Jvm.JvmHeap PsExt) (obj : Jvm.HeapObj PsExt),
      (jhM.set resArrAddr obj).objects.size = jhM.objects.size := by
    intro jhM obj; unfold Jvm.JvmHeap.set; split <;> simp
  have hstep_inst_false : ∀ (f pc target : Nat) (objCls checkCls : String) (fs : List (String × PsVal)),
      ParameterizedString_desktopKt_getParameterizedString_prog[pc]? = some (.aload 12) →
      ParameterizedString_desktopKt_getParameterizedString_prog[pc + 1]? = some (.instanceof checkCls) →
      ParameterizedString_desktopKt_getParameterizedString_prog[pc + 2]? = some (.ifeq target) →
      jh.get? argAddr = some (.instance objCls fs) →
      (checkCls == objCls || checkCls == "java/lang/Object" || psIsSubtypeOf objCls checkCls) = false →
      Jvm.runJvmRes (psHooks subFuel depth) (f + 3)
        ParameterizedString_desktopKt_getParameterizedString_prog ⟨pc, [], locs, jh, hp⟩ =
      Jvm.runJvmRes (psHooks subFuel depth) f
        ParameterizedString_desktopKt_getParameterizedString_prog ⟨target, [], locs, jh, hp⟩ := by
    intro f pc target objCls checkCls fs hfa hfi hfq hget hfalse
    rw [runJvmRes_step_inl hfa rfl rfl]; dsimp only; rw [h12]
    rw [runJvmRes_step_inl hfi rfl (step_instanceof_instance hget)]
    rw [hsub, hfalse]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runJvmRes_ifeq (b := true) hfq (by rw [psHooks_isZero?_i32]; rfl)]; simp only [↓reduceIte]
  cases arg with
  | floatArg f =>
    rcases harg with ⟨a, ha, hget⟩; cases ha
    let r : ResolvedArg := .float f
    let jhN := jh.set resArrAddr (.objArray "java/lang/Object" ((acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r)))
    refine ⟨14, jhN, by omega, by rw [hsetSize]; exact Nat.le_refl _, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [Jvm.jvmHeap_get?_set_ne jh _ hneRL, hresList]
    · rw [Jvm.jvmHeap_get?_set_self hresArr, hpush]; rfl
    · intro x hne _; exact Jvm.jvmHeap_get?_set_ne jh _ hne
    · step_rfl; dsimp only; rw [h12]
      rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hget)]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h10]
      rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget (by simp))]
      rw [runJvmRes_step_inl rfl rfl (psHooks_getValue (by decide) hget rfl)]
      rw [runJvmRes_step_inl rfl rfl psHooks_step_valueOf_float]
      rw [runJvmRes_goto rfl]
      exact finish97 fuel r jh hresList hresArr
  | doubleArg d =>
    rcases harg with ⟨a, ha, hget⟩; cases ha
    let r : ResolvedArg := .double d
    let jhN := jh.set resArrAddr (.objArray "java/lang/Object" ((acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r)))
    refine ⟨17, jhN, by omega, by rw [hsetSize]; exact Nat.le_refl _, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [Jvm.jvmHeap_get?_set_ne jh _ hneRL, hresList]
    · rw [Jvm.jvmHeap_get?_set_self hresArr, hpush]; rfl
    · intro x hne _; exact Jvm.jvmHeap_get?_set_ne jh _ hne
    · rw [hstep_inst_false _ 42 50 _ _ _ rfl rfl rfl hget (by decide)]
      step_rfl; dsimp only; rw [h12]
      rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hget)]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h10]
      rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget (by simp))]
      rw [runJvmRes_step_inl rfl rfl (psHooks_getValue (by decide) hget rfl)]
      rw [runJvmRes_step_inl rfl rfl psHooks_step_valueOf_double]
      rw [runJvmRes_goto rfl]
      exact finish97 fuel r jh hresList hresArr
  | intArg i =>
    rcases harg with ⟨a, ha, hget⟩; cases ha
    let r : ResolvedArg := .int i
    let jhN := jh.set resArrAddr (.objArray "java/lang/Object" ((acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r)))
    refine ⟨20, jhN, by omega, by rw [hsetSize]; exact Nat.le_refl _, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [Jvm.jvmHeap_get?_set_ne jh _ hneRL, hresList]
    · rw [Jvm.jvmHeap_get?_set_self hresArr, hpush]; rfl
    · intro x hne _; exact Jvm.jvmHeap_get?_set_ne jh _ hne
    · rw [hstep_inst_false _ 42 50 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 50 58 _ _ _ rfl rfl rfl hget (by decide)]
      step_rfl; dsimp only; rw [h12]
      rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hget)]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h10]
      rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget (by simp))]
      rw [runJvmRes_step_inl rfl rfl (psHooks_getValue (by decide) hget rfl)]
      rw [runJvmRes_step_inl rfl rfl psHooks_step_valueOf_int]
      rw [runJvmRes_goto rfl]
      exact finish97 fuel r jh hresList hresArr
  | charArg c =>
    rcases harg with ⟨a, ha, hget⟩; cases ha
    let r : ResolvedArg := .char c
    let jhN := jh.set resArrAddr (.objArray "java/lang/Object" ((acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r)))
    refine ⟨23, jhN, by omega, by rw [hsetSize]; exact Nat.le_refl _, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [Jvm.jvmHeap_get?_set_ne jh _ hneRL, hresList]
    · rw [Jvm.jvmHeap_get?_set_self hresArr, hpush]; rfl
    · intro x hne _; exact Jvm.jvmHeap_get?_set_ne jh _ hne
    · rw [hstep_inst_false _ 42 50 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 50 58 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 58 66 _ _ _ rfl rfl rfl hget (by decide)]
      step_rfl; dsimp only; rw [h12]
      rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hget)]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h10]
      rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget (by simp))]
      rw [runJvmRes_step_inl rfl rfl (psHooks_getValue (by decide) hget rfl)]
      rw [runJvmRes_step_inl rfl rfl psHooks_step_valueOf_char]
      rw [runJvmRes_goto rfl]
      exact finish97 fuel r jh hresList hresArr
  | paramStrArg inner =>
    rcases harg with ⟨a, innerAddr, ha, hget, hinner⟩; cases ha
    rcases hrec inner innerAddr rfl hinner with ⟨d', rfl, recEnd, hrecRun, hrecHp, hrecExt⟩
    let r : ResolvedArg := .str (resolveParameterizedString hp.formatFn localeTag inner)
    let jhM := recEnd.jvmHeap
    have hRLM := hrecExt.get?_of_some hresList
    have hRAM := hrecExt.get?_of_some hresArr
    let jhN := jhM.set resArrAddr (.objArray "java/lang/Object" ((acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r)))
    refine ⟨27, jhN, by omega, by rw [hsetSize]; exact hrecExt.1, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [Jvm.jvmHeap_get?_set_ne jhM _ hneRL, hRLM]
    · rw [Jvm.jvmHeap_get?_set_self hRAM, hpush]; rfl
    · intro x hne hlt
      rw [Jvm.jvmHeap_get?_set_ne jhM _ hne, hrecExt.2 x hlt]
    · rw [hstep_inst_false _ 42 50 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 50 58 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 58 66 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 66 74 _ _ _ rfl rfl rfl hget (by decide)]
      step_rfl; dsimp only; rw [h12]
      rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hget)]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h0]
      step_rfl; dsimp only; rw [h10]
      rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget (by simp))]
      rw [runJvmRes_step_inl rfl rfl (psHooks_getValue (by decide) hget rfl)]
      rw [runJvmRes_step_inl rfl rfl (psHooks_step_rec_getPs hrecRun)]
      rw [hrecHp]
      rw [runJvmRes_goto rfl]
      exact finish97 fuel r jhM hRLM hRAM
  | stringArg s =>
    rcases harg with ⟨a, ha, hget⟩; cases ha
    let r : ResolvedArg := .str s
    let jhN := jh.set resArrAddr (.objArray "java/lang/Object" ((acc.map resolvedArgToJvmVal).toArray.push (resolvedArgToJvmVal r)))
    refine ⟨28, jhN, by omega, by rw [hsetSize]; exact Nat.le_refl _, ?_, ?_, ?_, fun fuel => ?_⟩
    · rw [Jvm.jvmHeap_get?_set_ne jh _ hneRL, hresList]
    · rw [Jvm.jvmHeap_get?_set_self hresArr, hpush]; rfl
    · intro x hne _; exact Jvm.jvmHeap_get?_set_ne jh _ hne
    · rw [hstep_inst_false _ 42 50 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 50 58 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 58 66 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 66 74 _ _ _ rfl rfl rfl hget (by decide)]
      rw [hstep_inst_false _ 74 83 _ _ _ rfl rfl rfl hget (by decide)]
      step_rfl; dsimp only; rw [h12]
      rw [runJvmRes_step_inl rfl rfl (step_instanceof_instance hget)]
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
      rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h10]
      rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hget (by simp))]
      rw [runJvmRes_step_inl rfl rfl (psHooks_getValue (by decide) hget rfl)]
      rw [runJvmRes_goto rfl]
      exact finish97 fuel r jh hresList hresArr

private theorem representsArg_checkcast {jh : Jvm.JvmHeap PsExt} {v : PsVal} {arg : ParameterizedStringArgModel}
    (h : RepresentsArg jh v arg) :
    ∃ argAddr objCls fs,
      v = .heapRef argAddr ∧
      jh.get? argAddr = some (.instance objCls fs) ∧
      (clsParameterizedStringArg == objCls || clsParameterizedStringArg == "java/lang/Object" ||
        psIsSubtypeOf objCls clsParameterizedStringArg) = true := by
  cases arg with
  | paramStrArg _ => rcases h with ⟨a, _, hv, hg, _⟩; exact ⟨a, _, _, hv, hg, by decide⟩
  | stringArg _ => rcases h with ⟨a, hv, hg⟩; exact ⟨a, _, _, hv, hg, by decide⟩
  | intArg _ => rcases h with ⟨a, hv, hg⟩; exact ⟨a, _, _, hv, hg, by decide⟩
  | floatArg _ => rcases h with ⟨a, hv, hg⟩; exact ⟨a, _, _, hv, hg, by decide⟩
  | doubleArg _ => rcases h with ⟨a, hv, hg⟩; exact ⟨a, _, _, hv, hg, by decide⟩
  | charArg _ => rcases h with ⟨a, hv, hg⟩; exact ⟨a, _, _, hv, hg, by decide⟩

private theorem resolveArgs_take_succ (fmt : FormatFn) (tag : String)
    (args : List ParameterizedStringArgModel) {i : Nat} (hi : i < args.length) :
    resolveArgs fmt tag (args.take (i + 1)) =
      resolveArgs fmt tag (args.take i) ++ [resolveArg fmt tag args[i]] := by
  rw [List.take_succ_eq_append_getElem hi, resolveArgs_append]
  rfl

private theorem ui32_add_one_toNat {idx : UInt32} (hlt : idx.toNat < 2 ^ 31) :
    (idx + 1).toNat = idx.toNat + 1 := by
  rw [UInt32.toNat_add]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1, Nat.mod_eq_of_lt (by omega)]

/-- Helper: executes the argument-mapping loop from PC 27 to completion (including the epilogue PC 103..154). -/
private theorem getPs_loop
    {subFuel depth psAddr listAddr arrAddr resListAddr resArrAddr itAddr : Nat}
    {localeTag valStr : String} {elems : Array PsVal} {args : List ParameterizedStringArgModel}
    {hp : PsHeap} {jh0 : Jvm.JvmHeap PsExt}
    (hbaseRA : jh0.objects.size ≤ resArrAddr)
    (hbaseIt : jh0.objects.size ≤ itAddr)
    (hneItRA : itAddr ≠ resArrAddr)
    (hszE : elems.size < 2 ^ 31)
    (hlen : elems.size = args.length)
    (hps0 : jh0.get? psAddr = some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]))
    (harr0 : jh0.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hargs0 : RepresentsArgs jh0 elems.toList args)
    (hrec : ∀ (i : Nat) (hi : i < args.length) (inner : ParameterizedStringModel) (innerAddr : Nat)
        (jh' : Jvm.JvmHeap PsExt),
      args[i] = .paramStrArg inner →
      RepresentsPs jh' innerAddr inner →
      ∃ d', depth = d' + 1 ∧
        ∃ endSt,
          Jvm.runJvmRes (psHooks subFuel d') subFuel
            ParameterizedString_desktopKt_getParameterizedString_prog
            (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef innerAddr)] hp jh') =
            some (.str (resolveParameterizedString hp.formatFn localeTag inner), endSt) ∧
          endSt.heap = hp ∧
          HeapExtends jh' endSt.jvmHeap) :
    ∀ (rem : Nat) (idx : UInt32) (fuel : Nat) (locs : Nat → PsVal) (jh : Jvm.JvmHeap PsExt),
      idx.toNat + rem = elems.size →
      45 * rem + 48 ≤ fuel →
      HeapExtends jh0 jh →
      locs 0 = .ext (.composeLocale localeTag) →
      locs 1 = .heapRef psAddr →
      locs 6 = .heapRef resListAddr →
      locs 8 = .heapRef itAddr →
      jh.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]) →
      jh.get? resArrAddr = some (.objArray "java/lang/Object" ((resolveArgs hp.formatFn localeTag (args.take idx.toNat)).map resolvedArgToJvmVal).toArray) →
      jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 idx)]) →
      ∃ endSt,
        Jvm.runJvmRes (psHooks subFuel depth) fuel
          ParameterizedString_desktopKt_getParameterizedString_prog
          ⟨27, [], locs, jh, hp⟩ =
          some (.str (hp.formatFn localeTag valStr (resolveArgs hp.formatFn localeTag args)), endSt) ∧
        endSt.heap = hp ∧
        HeapExtends jh0 endSt.jvmHeap := by
  intro rem
  induction rem with
  | zero =>
    intro idx fuel locs jh hrem hfuel hext h0 h1 h6 h8 hRL hRA hIt
    have hps := hext.get?_of_some hps0
    have harr := hext.get?_of_some harr0
    have hidxEq : idx.toNat = elems.size := by omega
    have hnotLt : ¬ idx.toNat < elems.size := by omega
    have htake : args.take idx.toNat = args := List.take_of_length_le (by omega)
    rw [htake] at hRA
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
    step_rfl; dsimp only; rw [h8]
    rw [runJvmRes_step_inl rfl rfl (psHooks_step_hasNext hIt harr)]
    simp only [hnotLt, ↓reduceIte]
    rw [runJvmRes_ifeq (b := true) rfl (by rw [psHooks_isZero?_i32]; rfl)]
    simp only [↓reduceIte]
    have hlenR : (resolveArgs hp.formatFn localeTag args).length < 2 ^ 31 := by
      rw [resolveArgs_map_eq, List.length_map]; omega
    rcases getPs_epilogue (fuel := f) (by omega) h0 h1 h6 hps hRL hRA hlenR with ⟨endSt, hrun, hhp, hextE⟩
    exact ⟨endSt, hrun, hhp, hext.trans hextE⟩
  | succ rem' ih =>
    intro idx fuel locs jh hrem hfuel hext h0 h1 h6 h8 hRL hRA hIt
    have harr := hext.get?_of_some harr0
    have hargs := RepresentsArgs.mono hext hargs0
    have hltE : idx.toNat < elems.size := by omega
    have hltA : idx.toNat < args.length := by omega
    have hargAt : RepresentsArg jh elems[idx.toNat] args[idx.toNat] := by
      have h1' := hargs.getElem (i := idx.toNat) (by simpa using hltE) hltA
      simpa using h1'
    rcases representsArg_checkcast hargAt with ⟨argAddr, argCls, argFs, hveq, hgetArg, hargSub⟩
    have hneRLIt : resListAddr ≠ itAddr := by
      intro h; subst h; rw [hRL] at hIt; simp at hIt
    have hneArgIt : argAddr ≠ itAddr := by
      intro h; subst h; rw [hgetArg] at hIt
      injection hIt with h1; injection h1 with hcls _
      subst hcls; exact absurd hargSub (by decide)
    -- Heap after Iterator.next() updates itAddr
    let jh1 := jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))])
    have hsz1 : jh1.objects.size = jh.objects.size := by unfold jh1 Jvm.JvmHeap.set; split <;> simp
    have hget1_ne : ∀ a, a ≠ itAddr → jh1.get? a = jh.get? a := fun a hne => Jvm.jvmHeap_get?_set_ne jh _ hne
    have hext01 : HeapExtends jh0 jh1 :=
      ⟨by rw [hsz1]; exact hext.1, fun a ha => by rw [hget1_ne a (by omega), hext.2 a ha]⟩
    have hIt1 : jh1.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))]) :=
      Jvm.jvmHeap_get?_set_self hIt
    have hRL1 : jh1.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]) := by
      rw [hget1_ne _ hneRLIt, hRL]
    have hRA1 : jh1.get? resArrAddr =
        some (.objArray "java/lang/Object" ((resolveArgs hp.formatFn localeTag (args.take idx.toNat)).map resolvedArgToJvmVal).toArray) := by
      rw [hget1_ne _ (Ne.symm hneItRA), hRA]
    have hgetArg1 : jh1.get? argAddr = some (.instance argCls argFs) := by
      rw [hget1_ne _ hneArgIt, hgetArg]
    have hargs1 : RepresentsArgs jh1 elems.toList args := RepresentsArgs.mono hext01 hargs0
    have hargAt1 : RepresentsArg jh1 (.heapRef argAddr) args[idx.toNat] := by
      rw [← hveq]
      have h1' := hargs1.getElem (i := idx.toNat) (by simpa using hltE) hltA
      simpa using h1'
    -- Execute PC 27..41 (15 steps)
    let locsIter := setLocal (setLocal (setLocal (setLocal (setLocal locs 9 (.heapRef argAddr))
      10 (.heapRef argAddr)) 13 (.heapRef resListAddr)) 11 (.i32 0)) 12 (.heapRef argAddr)
    have hL0 : locsIter 0 = .ext (.composeLocale localeTag) := by simp [locsIter, setLocal, h0]
    have hL1 : locsIter 1 = .heapRef psAddr := by simp [locsIter, setLocal, h1]
    have hL6 : locsIter 6 = .heapRef resListAddr := by simp [locsIter, setLocal, h6]
    have hL8 : locsIter 8 = .heapRef itAddr := by simp [locsIter, setLocal, h8]
    have hL10 : locsIter 10 = .heapRef argAddr := by simp [locsIter, setLocal]
    have hL12 : locsIter 12 = .heapRef argAddr := by simp [locsIter, setLocal]
    have hL13 : locsIter 13 = .heapRef resListAddr := by simp [locsIter, setLocal]
    have hsub : (psHooks subFuel depth).isSubtypeOf = psIsSubtypeOf := psHooks_isSubtypeOf subFuel depth
    have hrec1 : ∀ (inner : ParameterizedStringModel) (innerAddr : Nat),
        args[idx.toNat] = .paramStrArg inner → RepresentsPs jh1 innerAddr inner →
        ∃ d', depth = d' + 1 ∧
          ∃ endSt,
            Jvm.runJvmRes (psHooks subFuel d') subFuel
              ParameterizedString_desktopKt_getParameterizedString_prog
              (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef innerAddr)] hp jh1) =
              some (.str (resolveParameterizedString hp.formatFn localeTag inner), endSt) ∧
            endSt.heap = hp ∧
            HeapExtends jh1 endSt.jvmHeap :=
      fun inner innerAddr haeq hin => hrec idx.toNat hltA inner innerAddr jh1 haeq hin
    obtain ⟨fRem, rfl⟩ : ∃ fRem, fuel = fRem + 15 := ⟨fuel - 15, by omega⟩
    have hpre : Jvm.runJvmRes (psHooks subFuel depth) (fRem + 15)
        ParameterizedString_desktopKt_getParameterizedString_prog ⟨27, [], locs, jh, hp⟩ =
        Jvm.runJvmRes (psHooks subFuel depth) fRem
          ParameterizedString_desktopKt_getParameterizedString_prog ⟨42, [], locsIter, jh1, hp⟩ := by
      step_rfl; dsimp only; rw [h8]
      rw [runJvmRes_step_inl rfl rfl (psHooks_step_hasNext hIt harr)]
      simp only [hltE, ↓reduceIte]
      rw [runJvmRes_ifeq (b := false) rfl (by rw [psHooks_isZero?_i32]; rfl)]; simp only [Bool.false_eq_true, ↓reduceIte]
      step_rfl; dsimp only; rw [h8]
      rw [runJvmRes_step_inl rfl rfl (psHooks_step_next hIt harr hltE)]
      rw [hveq]
      step_rfl; step_rfl; dsimp only [setLocal]; simp only [h6]
      step_rfl; dsimp only [setLocal]; simp only [↓reduceIte]
      rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hgetArg1 (by rw [hsub]; exact hargSub))]
      step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
      dsimp only [setLocal]; simp only [↓reduceIte]
      step_rfl
      rfl
    rw [hpre]
    rcases getPs_arg_dispatch hL0 hL10 hL12 hL13 hargAt1 hRL1 hRA1 hrec1 with
      ⟨k, jh2, hkLe, hsz12, hRL2, hRA2, hpres12, hdispRun⟩
    have hfeq : fRem = (fRem - k) + k := by omega
    rw [hfeq, hdispRun (fRem - k)]
    have hext02 : HeapExtends jh0 jh2 :=
      ⟨Nat.le_trans hext01.1 hsz12, fun a ha => by
        rw [hpres12 a (by omega) (Nat.lt_of_lt_of_le ha hext01.1), hext01.2 a ha]⟩
    have hItLt1 : itAddr < jh1.objects.size := by
      rw [hsz1]
      exact Jvm.jvmHeap_get?_some_lt hIt
    have hIt2 : jh2.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))]) := by
      rw [hpres12 itAddr hneItRA hItLt1, hIt1]
    have hidxNext : (idx + 1).toNat = idx.toNat + 1 := ui32_add_one_toNat (by omega)
    have hRA2' : jh2.get? resArrAddr =
        some (.objArray "java/lang/Object" ((resolveArgs hp.formatFn localeTag (args.take (idx + 1).toNat)).map resolvedArgToJvmVal).toArray) := by
      rw [hidxNext, resolveArgs_take_succ hp.formatFn localeTag args hltA]
      exact hRA2
    exact ih (idx + 1) (fRem - k) locsIter jh2 (by omega) (by omega) hext02 hL0 hL1 hL6 hL8 hRL2 hRA2' hIt2

/-- Helper: executes the prologue of `getParameterizedString` (PC 0..26 -> PC 27) for any `depth`. -/
private theorem getPs_prologue
    {subFuel depth psAddr listAddr arrAddr fLoop : Nat}
    {localeTag valStr : String} {elems : Array PsVal}
    {hp : PsHeap} {jh : Jvm.JvmHeap PsExt}
    (hps : jh.get? psAddr = some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str valStr)]))
    (hlist : jh.get? listAddr = some (.instance "java/util/List" [("arr", .heapRef arrAddr)]))
    (harr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hszE : elems.size < 2 ^ 31) :
    let locs0 := (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh).locals
    let resArrAddr := jh.objects.size
    let jh1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
    let resListAddr := jh1.objects.size
    let jh2 := (jh1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)])).2
    let itAddr := jh2.objects.size
    let jh3 := (jh2.alloc (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)])).2
    let locsLoop := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs0 3 (.heapRef listAddr))
      4 (.i32 0)) 5 (.heapRef listAddr)) 6 (.heapRef resListAddr)) 7 (.i32 0)) 8 (.heapRef itAddr)
    Jvm.runJvmRes (psHooks subFuel depth) (fLoop + 27)
      ParameterizedString_desktopKt_getParameterizedString_prog ⟨0, [], locs0, jh, hp⟩ =
      Jvm.runJvmRes (psHooks subFuel depth) fLoop
        ParameterizedString_desktopKt_getParameterizedString_prog ⟨27, [], locsLoop, jh3, hp⟩ := by
  intro locs0 resArrAddr jh1 resListAddr jh2 itAddr jh3 locsLoop
  have hsub : (psHooks subFuel depth).isSubtypeOf = psIsSubtypeOf := psHooks_isSubtypeOf subFuel depth
  have hex0 : Jvm.extractListArray? jh listAddr = some elems := by
    simp [Jvm.extractListArray?, hlist, harr]
  have hext02 : HeapExtends jh jh2 := (HeapExtends.alloc jh _).trans (HeapExtends.alloc jh1 _)
  have hlist2 := hext02.get?_of_some hlist
  have harr2 := hext02.get?_of_some harr
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change Jvm.runJvmRes (psHooks subFuel depth) (fLoop + 20) _ ⟨7, [.heapRef psAddr], locs0, jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (psHooks_getArgs hps)]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance hlist (by rw [hsub]; decide))]
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  rw [runJvmRes_step_inl rfl rfl psHooks_step_newArrayList]
  step_rfl; step_rfl; step_rfl
  change Jvm.runJvmRes (psHooks subFuel depth) (fLoop + 9) _
    ⟨18, [.i32 10, .heapRef listAddr, .allocRef "java/util/ArrayList", .allocRef "java/util/ArrayList"],
      setLocal (setLocal (setLocal locs0 3 (.heapRef listAddr)) 4 (.i32 0)) 5 (.heapRef listAddr), jh, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_collectionSizeOrDefault hex0)]
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_arrayListInit (Jvm.ui32_slt_zero_of_lt elems.size hszE))]
  rw [runJvmRes_step_inl rfl rfl (step_checkcast_instance (Jvm.jvmHeap_get?_alloc_self jh1 _) (by rw [hsub]; decide))]
  step_rfl; step_rfl; step_rfl; step_rfl
  change Jvm.runJvmRes (psHooks subFuel depth) (fLoop + 2) _
    ⟨25, [.heapRef listAddr],
      setLocal (setLocal (setLocal (setLocal (setLocal locs0 3 (.heapRef listAddr)) 4 (.i32 0))
        5 (.heapRef listAddr)) 6 (.heapRef resListAddr)) 7 (.i32 0), jh2, hp⟩ = _
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_iterator hlist2 harr2)]
  step_rfl

/-- Universal recursive JVM bytecode equivalence for `ParameterizedString_desktopKt.getParameterizedString`. -/
theorem getParameterizedString_equiv
    (d subFuel : Nat) :
    ∀ (ps : ParameterizedStringModel) (psAddr fuel : Nat) (localeTag : String)
      (hp : PsHeap) (jh : Jvm.JvmHeap PsExt),
      psDepth ps ≤ d →
      getPsFrameFuel (psMaxArgsLen ps) ≤ subFuel →
      getPsFrameFuel (psMaxArgsLen ps) ≤ fuel →
      RepresentsPs jh psAddr ps →
      ∃ endSt,
        Jvm.runJvmRes (psHooks subFuel d) fuel
          ParameterizedString_desktopKt_getParameterizedString_prog
          (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh) =
          some (.str (resolveParameterizedString hp.formatFn localeTag ps), endSt) ∧
        endSt.heap = hp ∧
        HeapExtends jh endSt.jvmHeap := by
  induction d with
  | zero =>
    intro ps psAddr fuel localeTag hp jh hdepth _ hfuel hrep
    cases ps with
    | basicString value args =>
      rcases hrep with ⟨listAddr, arrAddr, elems, hps, hlist, harr, hszE, hargs⟩
      have hlen : elems.size = args.length := by simpa using hargs.length_eq
      have hmax : args.length ≤ psMaxArgsLen (.basicString value args) := by
        simp only [psMaxArgsLen]; exact Nat.le_max_left _ _
      let locs0 := (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh).locals
      let resArrAddr := jh.objects.size
      let jh1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
      let resListAddr := jh1.objects.size
      let jh2 := (jh1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)])).2
      have hext02 : HeapExtends jh jh2 := (HeapExtends.alloc jh _).trans (HeapExtends.alloc jh1 _)
      let itAddr := jh2.objects.size
      let jh3 := (jh2.alloc (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)])).2
      have hext03 : HeapExtends jh jh3 := hext02.trans (HeapExtends.alloc jh2 _)
      have hRL3 : jh3.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]) := by
        rw [Jvm.jvmHeap_get?_alloc_old jh2 _ (by simp [jh2, resListAddr, Jvm.JvmHeap.alloc])]
        exact Jvm.jvmHeap_get?_alloc_self jh1 _
      have hRA3 : jh3.get? resArrAddr = some (.objArray "java/lang/Object" #[]) := by
        have hlt1 : resArrAddr < jh1.objects.size := by simp [resArrAddr, jh1, Jvm.JvmHeap.alloc]
        have hlt2 : resArrAddr < jh2.objects.size := by simp [resArrAddr, jh2, jh1, Jvm.JvmHeap.alloc]; omega
        rw [Jvm.jvmHeap_get?_alloc_old jh2 _ hlt2, Jvm.jvmHeap_get?_alloc_old jh1 _ hlt1]
        exact Jvm.jvmHeap_get?_alloc_self jh _
      have hIt3 : jh3.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)]) :=
        Jvm.jvmHeap_get?_alloc_self jh2 _
      have hneItRA : itAddr ≠ resArrAddr := by
        simp [itAddr, resArrAddr, jh2, jh1, Jvm.JvmHeap.alloc]; omega
      have hbaseRA : jh.objects.size ≤ resArrAddr := Nat.le_refl _
      have hbaseIt : jh.objects.size ≤ itAddr := by simp [itAddr, jh2, jh1, Jvm.JvmHeap.alloc]; omega
      have hrec0 : ∀ (i : Nat) (hi : i < args.length) (inner : ParameterizedStringModel) (innerAddr : Nat)
          (jh' : Jvm.JvmHeap PsExt),
          args[i] = .paramStrArg inner → RepresentsPs jh' innerAddr inner →
          ∃ d', 0 = d' + 1 ∧
            ∃ endSt,
              Jvm.runJvmRes (psHooks subFuel d') subFuel
                ParameterizedString_desktopKt_getParameterizedString_prog
                (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef innerAddr)] hp jh') =
                some (.str (resolveParameterizedString hp.formatFn localeTag inner), endSt) ∧
              endSt.heap = hp ∧
              HeapExtends jh' endSt.jvmHeap := by
        intro i hi inner _ _ haeq _
        have hd := argsDepth_getElem_le hi
        rw [haeq] at hd
        simp only [argDepth, psDepth] at hd hdepth
        omega
      obtain ⟨fLoop, rfl⟩ : ∃ fLoop, fuel = fLoop + 27 := ⟨fuel - 27, by unfold getPsFrameFuel at hfuel; omega⟩
      let locsLoop := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs0 3 (.heapRef listAddr))
        4 (.i32 0)) 5 (.heapRef listAddr)) 6 (.heapRef resListAddr)) 7 (.i32 0)) 8 (.heapRef itAddr)
      change ∃ endSt, Jvm.runJvmRes (psHooks subFuel 0) (fLoop + 27) _ ⟨0, [], locs0, jh, hp⟩ = _ ∧ _ ∧ _
      rw [getPs_prologue hps hlist harr hszE]
      exact getPs_loop hbaseRA hbaseIt hneItRA hszE hlen hps harr hargs hrec0 elems.size 0 fLoop locsLoop jh3
        (by simp) (by unfold getPsFrameFuel at hfuel; omega) hext03
        (by simp [locsLoop, locs0, initPsJvmState, Jvm.initJvmState, setLocal])
        (by simp [locsLoop, locs0, initPsJvmState, Jvm.initJvmState, setLocal])
        (by simp [locsLoop, setLocal]) (by simp [locsLoop, setLocal])
        hRL3 (by simpa [resolveArgs] using hRA3) hIt3
  | succ d' ih =>
    intro ps psAddr fuel localeTag hp jh hdepth hsubFuel hfuel hrep
    cases ps with
    | basicString value args =>
      rcases hrep with ⟨listAddr, arrAddr, elems, hps, hlist, harr, hszE, hargs⟩
      have hlen : elems.size = args.length := by simpa using hargs.length_eq
      have hmax : args.length ≤ psMaxArgsLen (.basicString value args) := by
        simp only [psMaxArgsLen]; exact Nat.le_max_left _ _
      let locs0 := (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh).locals
      let resArrAddr := jh.objects.size
      let jh1 := (jh.alloc (.objArray "java/lang/Object" #[])).2
      let resListAddr := jh1.objects.size
      let jh2 := (jh1.alloc (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)])).2
      have hext02 : HeapExtends jh jh2 := (HeapExtends.alloc jh _).trans (HeapExtends.alloc jh1 _)
      let itAddr := jh2.objects.size
      let jh3 := (jh2.alloc (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)])).2
      have hext03 : HeapExtends jh jh3 := hext02.trans (HeapExtends.alloc jh2 _)
      have hRL3 : jh3.get? resListAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef resArrAddr)]) := by
        rw [Jvm.jvmHeap_get?_alloc_old jh2 _ (by simp [jh2, resListAddr, Jvm.JvmHeap.alloc])]
        exact Jvm.jvmHeap_get?_alloc_self jh1 _
      have hRA3 : jh3.get? resArrAddr = some (.objArray "java/lang/Object" #[]) := by
        have hlt1 : resArrAddr < jh1.objects.size := by simp [resArrAddr, jh1, Jvm.JvmHeap.alloc]
        have hlt2 : resArrAddr < jh2.objects.size := by simp [resArrAddr, jh2, jh1, Jvm.JvmHeap.alloc]; omega
        rw [Jvm.jvmHeap_get?_alloc_old jh2 _ hlt2, Jvm.jvmHeap_get?_alloc_old jh1 _ hlt1]
        exact Jvm.jvmHeap_get?_alloc_self jh _
      have hIt3 : jh3.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 0)]) :=
        Jvm.jvmHeap_get?_alloc_self jh2 _
      have hneItRA : itAddr ≠ resArrAddr := by
        simp [itAddr, resArrAddr, jh2, jh1, Jvm.JvmHeap.alloc]; omega
      have hbaseRA : jh.objects.size ≤ resArrAddr := Nat.le_refl _
      have hbaseIt : jh.objects.size ≤ itAddr := by simp [itAddr, jh2, jh1, Jvm.JvmHeap.alloc]; omega
      have hrecS : ∀ (i : Nat) (hi : i < args.length) (inner : ParameterizedStringModel) (innerAddr : Nat)
          (jh' : Jvm.JvmHeap PsExt),
          args[i] = .paramStrArg inner → RepresentsPs jh' innerAddr inner →
          ∃ d'', d' + 1 = d'' + 1 ∧
            ∃ endSt,
              Jvm.runJvmRes (psHooks subFuel d'') subFuel
                ParameterizedString_desktopKt_getParameterizedString_prog
                (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef innerAddr)] hp jh') =
                some (.str (resolveParameterizedString hp.formatFn localeTag inner), endSt) ∧
              endSt.heap = hp ∧
              HeapExtends jh' endSt.jvmHeap := by
        intro i hi inner innerAddr jh' haeq hin
        have hd := argsDepth_getElem_le hi
        rw [haeq] at hd
        have hm := argsMaxArgsLen_getElem_le hi
        rw [haeq] at hm
        simp only [argDepth, psDepth] at hd hdepth
        simp only [argMaxArgsLen, psMaxArgsLen] at hm hsubFuel
        refine ⟨d', rfl, ih inner innerAddr subFuel localeTag hp jh' (by omega)
          (by unfold getPsFrameFuel at hsubFuel ⊢; omega)
          (by unfold getPsFrameFuel at hsubFuel ⊢; omega) hin⟩
      obtain ⟨fLoop, rfl⟩ : ∃ fLoop, fuel = fLoop + 27 := ⟨fuel - 27, by unfold getPsFrameFuel at hfuel; omega⟩
      let locsLoop := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs0 3 (.heapRef listAddr))
        4 (.i32 0)) 5 (.heapRef listAddr)) 6 (.heapRef resListAddr)) 7 (.i32 0)) 8 (.heapRef itAddr)
      change ∃ endSt, Jvm.runJvmRes (psHooks subFuel (d' + 1)) (fLoop + 27) _ ⟨0, [], locs0, jh, hp⟩ = _ ∧ _ ∧ _
      rw [getPs_prologue hps hlist harr hszE]
      exact getPs_loop hbaseRA hbaseIt hneItRA hszE hlen hps harr hargs hrecS elems.size 0 fLoop locsLoop jh3
        (by simp) (by unfold getPsFrameFuel at hfuel; omega) hext03
        (by simp [locsLoop, locs0, initPsJvmState, Jvm.initJvmState, setLocal])
        (by simp [locsLoop, locs0, initPsJvmState, Jvm.initJvmState, setLocal])
        (by simp [locsLoop, setLocal]) (by simp [locsLoop, setLocal])
        hRL3 (by simpa [resolveArgs] using hRA3) hIt3

/-! ### `ParameterizedString_desktopKt` Lambda Function (1 method) -/

theorem parameterizedStringResolver_lambda_0_0_equiv
    (d subFuel psAddr : Nat) (localeTag : String) (ps : ParameterizedStringModel)
    (hp : PsHeap) (jh : Jvm.JvmHeap PsExt)
    (hdepth : psDepth ps ≤ d)
    (hsubFuel : getPsFrameFuel (psMaxArgsLen ps) ≤ subFuel)
    (hrep : RepresentsPs jh psAddr ps) :
    ∃ endSt,
      Jvm.runJvmRes (psHooks subFuel (d + 1)) 15
        ParameterizedString_desktopKt_parameterizedStringResolver_lambda_0_0_prog
        (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh) =
        some (.str (parameterizedStringResolverModel hp.formatFn localeTag ps), endSt) ∧
      endSt.heap = hp ∧
      HeapExtends jh endSt.jvmHeap := by
  let locs := (initPsJvmState [(0, .ext (.composeLocale localeTag)), (1, .heapRef psAddr)] hp jh).locals
  rcases getParameterizedString_equiv d subFuel ps psAddr subFuel localeTag hp jh hdepth hsubFuel hsubFuel hrep with
    ⟨recEnd, hrecRun, hrecHp, hrecExt⟩
  change ∃ endSt, Jvm.runJvmRes (psHooks subFuel (d + 1)) 15 _ ⟨0, [], locs, jh, hp⟩ = _ ∧ _ ∧ _
  step_rfl; step_rfl; step_rfl; step_rfl; step_rfl
  change ∃ endSt, Jvm.runJvmRes (psHooks subFuel (d + 1)) 10 _
    ⟨5, [.heapRef psAddr, .ext (.composeLocale localeTag)], locs, jh, hp⟩ = _ ∧ _ ∧ _
  rw [runJvmRes_step_inl rfl rfl (psHooks_step_rec_getPs hrecRun)]
  rw [hrecHp]
  exact ⟨_, runJvmRes_step_inr rfl rfl rfl, rfl, hrecExt⟩

end ParameterizedString.KotlinJvmVerification
