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

import proofs.KotlinJvmEquiv.BackstackHooks

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Navigation.KotlinModel
open Jvm (setLocal)

set_option maxRecDepth 4000

/-! ### MutableBackstackNavigationControllerKt proofs (23 programs) -/

private abbrev remMapLamTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.rememberBackstackMap$lambda$1$0:(Ljava/util/List;)Ljava/util/Map;"

private abbrev remCtrlLamTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/navigation/MutableBackstackNavigationControllerKt.rememberMutableBackstackNavigationController$lambda$1$0:(Ljava/util/List;)Landroidx/compose/runtime/MutableState;"

private def remCtrlSerObj : Jvm.HeapObj BsExt :=
  .instance surrSerCls [
    ("descriptor", .ext (.serialDesc "com.alexvanyo.composelife.navigation.BackstackMap" "ListSerializer")),
    ("$convertToSurrogate", .ext (.fn1
      "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.BackstackMapSerializer$lambda$0:(Lkotlin/jvm/functions/Function1;Ljava/util/Map;)Ljava/util/List;"
      [.kfn "rememberMutableBackstackNavigationController$cache$lambda$1"])),
    ("$convertFromSurrogate", .ext (.fn1
      "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.BackstackMapSerializer$lambda$1:(Ljava/util/List;)Ljava/util/Map;"
      [])),
    ("$surrogateSerializer", .ext (.kser "ListSerializer"))
  ]

def remCtrlBaseHeap (idA : String) : Bool → Jvm.JvmHeap BsExt
  | false =>
    { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)]] }
  | true =>
    { objects := #[.instance entryCls [("id", .ext (.uuid idA))],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)], remCtrlSerObj] }

def remCtrlSerVal : Bool → BsVal
  | false => .ext (.kser "mapSer")
  | true => .heapRef 3

private def remMapPostObjs (idA : String) (n : Nat) : Array (Jvm.HeapObj BsExt) :=
  #[
    .objArray "java/lang/Object" #[],
    .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
    .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef (n + 1))],
    .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
    .instance "java/util/LinkedHashMap" [("entries", .heapRef (n + 3))],
    .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
  ]

set_option maxHeartbeats 600000 in
private theorem remMapLam10_step_false (idA : String) (hp : BsHeap) :
    let hBase := remCtrlBaseHeap idA false
    let h91 : Jvm.JvmHeap BsExt := { objects := hBase.objects.push (.objArray "java/lang/Object" #[]) }
    let hOut : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA 3 }
    ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 220 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef 2)] h91 hp) =
        some (.heapRef 5, endSt) ∧
      endSt.jvmHeap = hOut ∧
      endSt.heap = hp := by
  let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
  let hBase := remCtrlBaseHeap idA false
  let h91 : Jvm.JvmHeap BsExt := { objects := hBase.objects.push (.objArray "java/lang/Object" #[]) }
  let st0 := initBsSt [(0, .heapRef 2)] h91 hp
  let h30 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)]
      ] }
  let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 1 (.heapRef 5)) 2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 2)) 5 (.heapRef 5))
    6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 2)) 9 (.heapRef 7)) 10 (.i32 0)
  let h54 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 4)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 6)],
        .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
      ] }
  let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
    11 (.heapRef 8)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 7)) 15 (.i32 0)
  have h0to30 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 30) p st0 =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } :=
    fun _ => rfl
  have h30to54 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 27) p
        { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } :=
    fun _ => rfl
  have h54end : ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 163 p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } =
        some (.heapRef 5, endSt) ∧
      endSt.jvmHeap = { objects := hBase.objects ++ remMapPostObjs idA 3 } ∧
      endSt.heap = hp :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endSt, hrun, hjh, hhp⟩ := h54end
  refine ⟨endSt, ?_, hjh, hhp⟩
  rw [h0to30 190, h30to54 163, hrun]

set_option maxHeartbeats 600000 in
private theorem remMapLam10_step_true (idA : String) (hp : BsHeap) :
    let hBase := remCtrlBaseHeap idA true
    let h91 : Jvm.JvmHeap BsExt := { objects := hBase.objects.push (.objArray "java/lang/Object" #[]) }
    let hOut : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA 4 }
    ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 220 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef 2)] h91 hp) =
        some (.heapRef 6, endSt) ∧
      endSt.jvmHeap = hOut ∧
      endSt.heap = hp := by
  let p := BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
  let hBase := remCtrlBaseHeap idA true
  let h91 : Jvm.JvmHeap BsExt := { objects := hBase.objects.push (.objArray "java/lang/Object" #[]) }
  let st0 := initBsSt [(0, .heapRef 2)] h91 hp
  let h30 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 5)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 7)]
      ] }
  let locs30 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
    st0.locals 1 (.heapRef 6)) 2 (.heapRef 6)) 3 (.i32 0)) 4 (.heapRef 2)) 5 (.heapRef 6))
    6 (.i32 0)) 7 (.i32 16)) 8 (.heapRef 2)) 9 (.heapRef 8)) 10 (.i32 0)
  let h54 : Jvm.JvmHeap BsExt :=
    { objects := h91.objects ++ #[
        .objArray "java/lang/Object" #[],
        .instance "androidx/compose/runtime/snapshots/SnapshotStateMap" [("entries", .heapRef 5)],
        .objArray "java/lang/Object" #[.pair (.ext (.uuid idA)) (.heapRef 0)],
        .instance "java/util/LinkedHashMap" [("entries", .heapRef 7)],
        .instance "java/util/Iterator" [("arr", .heapRef 1), ("idx", .i32 1)]
      ] }
  let locs54 := setLocal (setLocal (setLocal (setLocal (setLocal locs30
    11 (.heapRef 9)) 12 (.heapRef 0)) 13 (.heapRef 0)) 14 (.heapRef 8)) 15 (.i32 0)
  have h0to30 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 30) p st0 =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } :=
    fun _ => rfl
  have h30to54 : ∀ m, Jvm.runJvmRes mkBsBaseHooks (m + 27) p
        { st0 with pc := 30, locals := locs30, stack := [], jvmHeap := h30 } =
      Jvm.runJvmRes mkBsBaseHooks m p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } :=
    fun _ => rfl
  have h54end : ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 163 p { st0 with pc := 54, locals := locs54, stack := [], jvmHeap := h54 } =
        some (.heapRef 6, endSt) ∧
      endSt.jvmHeap = { objects := hBase.objects ++ remMapPostObjs idA 4 } ∧
      endSt.heap = hp :=
    ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endSt, hrun, hjh, hhp⟩ := h54end
  refine ⟨endSt, ?_, hjh, hhp⟩
  rw [h0to30 190, h30to54 163, hrun]

private theorem remMapLam10_step (idA : String) (isReified : Bool) (hp : BsHeap) :
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let h91 : Jvm.JvmHeap BsExt := { objects := hBase.objects.push (.objArray "java/lang/Object" #[]) }
    let hOut : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
    ∃ endSt,
      Jvm.runJvmRes mkBsBaseHooks 220 BackstackStateKt_rememberBackstackMap_lambda_1_0_prog
        (initBsSt [(0, .heapRef 2)] h91 hp) =
        some (.heapRef (n + 2), endSt) ∧
      endSt.jvmHeap = hOut ∧
      endSt.heap = hp := by
  cases isReified
  · exact remMapLam10_step_false idA hp
  · exact remMapLam10_step_true idA hp

private theorem rememberBackstackMap_1_step (d : Nat) (idA : String) (isReified : Bool)
    (hp : BsHeap) (hrem : hp.rememberedSlots = []) :
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let mapIdx := n + 2
    let hOut : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
    let hpOut : BsHeap :=
      { hp with writtenRemembered := hp.writtenRemembered ++ [.ext (.fn0 remMapLamTag [.heapRef 2])] }
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (d + 1) 220) 220
        BackstackStateKt_rememberBackstackMap_1_prog
        (initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)] hBase hp) =
        some (.heapRef mapIdx, endSt) ∧
      endSt.jvmHeap = hOut ∧
      endSt.heap = hpOut := by
  rcases hp with ⟨bi, ba, rem, wr, ln, rp, ye, sp⟩
  simp only at hrem; subst hrem
  dsimp only
  let hooks := mkBackstackStateHooks (d + 1) 220
  let p := BackstackStateKt_rememberBackstackMap_1_prog
  let hBase := remCtrlBaseHeap idA isReified
  let n := hBase.objects.size
  let h91 : Jvm.JvmHeap BsExt := { objects := hBase.objects.push (.objArray "java/lang/Object" #[]) }
  let hOut : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
  let hp0 : BsHeap := ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
  let hpOut : BsHeap := { hp0 with writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])] }
  let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)] hBase hp0
  let stk91 : List BsVal :=
    [.i32 4, .i32 0, .ext (.composer 0), .ext (.fn0 remMapLamTag [.heapRef 2]),
     .null, remCtrlSerVal isReified, .heapRef n]
  have h0to91 :
      ∃ locs91 : Nat → BsVal,
        locs91 2 = .ext (.composer 0) ∧
        (∀ m, Jvm.runJvmRes hooks (m + 83) p st0 =
          Jvm.runJvmRes hooks m p ⟨91, stk91, locs91, h91, hpOut⟩) := by
    cases isReified <;> exact ⟨_, rfl, fun _ => rfl⟩
  obtain ⟨locs91, hloc2, hreach91⟩ := h0to91
  obtain ⟨endLam, hLamRun, hLamJh, hLamHp⟩ := remMapLam10_step idA isReified hpOut
  have hstep91 :
      Jvm.stepInstr hooks
        (.invokestatic "androidx/compose/runtime/saveable/RememberSerializableKt" "rememberSerializable"
          "([Ljava/lang/Object;Lkotlinx/serialization/KSerializer;Landroidx/savedstate/serialization/SavedStateConfiguration;Lkotlin/jvm/functions/Function0;Landroidx/compose/runtime/Composer;II)Ljava/lang/Object;")
        ⟨91, stk91, locs91, h91, hpOut⟩ =
      Sum.inl (some (⟨92, [.heapRef (n + 2)], locs91, hOut, hpOut⟩ : BsState)) := by
    have hs := stepInstr_mkBackstackStateHooks_rememberSerializable_map d 220
      ⟨91, stk91, locs91, h91, hpOut⟩ 0 2 (remCtrlSerVal isReified) (.heapRef n) (.i32 4) (.i32 0) .null []
      rfl (by cases isReified <;> rfl) (.heapRef (n + 2)) endLam hLamRun
    rw [hLamJh, hLamHp] at hs
    exact hs
  have h92end :
      ∃ endSt,
        Jvm.runJvmRes hooks 136 p ⟨92, [.heapRef (n + 2)], locs91, hOut, hpOut⟩ =
          some (.heapRef (n + 2), endSt) ∧
        endSt.jvmHeap = hOut ∧
        endSt.heap = hpOut := by
    have h92to97 :
        Jvm.runJvmRes hooks 136 p ⟨92, [.heapRef (n + 2)], locs91, hOut, hpOut⟩ =
        Jvm.runJvmRes hooks 132 p ⟨97, [], setLocal locs91 4 (.heapRef (n + 2)), hOut, hpOut⟩ := by
      cases isReified <;> rfl
    have hloc2' : setLocal locs91 4 (.heapRef (n + 2)) 2 = .ext (.composer 0) := by
      simp [setLocal, hloc2]
    have h97to98 :
        Jvm.runJvmRes hooks 132 p ⟨97, [], setLocal locs91 4 (.heapRef (n + 2)), hOut, hpOut⟩ =
        Jvm.runJvmRes hooks 131 p
          ⟨98, [.ext (.composer 0)], setLocal locs91 4 (.heapRef (n + 2)), hOut, hpOut⟩ := by
      rw [Jvm.runJvmRes_nonbranch hooks 131 p _ _ rfl rfl]
      change Jvm.runJvmRes hooks 131 p
        ⟨98, [setLocal locs91 4 (.heapRef (n + 2)) 2], setLocal locs91 4 (.heapRef (n + 2)), hOut, hpOut⟩ = _
      rw [hloc2']
    have h98end :
        ∃ endSt,
          Jvm.runJvmRes hooks 131 p
            ⟨98, [.ext (.composer 0)], setLocal locs91 4 (.heapRef (n + 2)), hOut, hpOut⟩ =
            some (.heapRef (n + 2), endSt) ∧
          endSt.jvmHeap = hOut ∧
          endSt.heap = hpOut :=
      ⟨_, rfl, rfl, rfl⟩
    obtain ⟨endSt, hrun, hjh, hhp⟩ := h98end
    exact ⟨endSt, by rw [h92to97, h97to98, hrun], hjh, hhp⟩
  obtain ⟨endSt, hrun, hjh, hhp⟩ := h92end
  refine ⟨endSt, ?_, hjh, hhp⟩
  rw [hreach91 137, Jvm.runJvmRes_nonbranch hooks 136 p _ _ rfl rfl, hstep91]
  exact hrun

private theorem remCtrl1_steps_42_111 (d m : Nat) (idA : String) (isReified : Bool) (bi : Bool)
    (ba : Option (BsVal × BsVal)) (wr : List BsVal) (ln : Option NavCallRecord) (rp : List (String × BsVal))
    (ye : List BsVal) (sp : List (String × String × BsVal)) :
    let hooks := mkBackstackStateHooks (d + 2) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
    let h42 : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
    let hp42 : BsHeap :=
      { blockInvoked := bi, blockInvokedArgs := ba, rememberedSlots := [],
        writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln,
        restoredPrevs := rp, yieldedEntries := ye, serializedPayloads := sp }
    let st42 : BsState := { st0 with pc := 42, stack := [.heapRef (n + 2)], jvmHeap := h42, heap := hp42 }
    let h111 : Jvm.JvmHeap BsExt := { objects := h42.objects.push (.objArray "java/lang/Object" #[]) }
    let hp111 : BsHeap :=
      { hp42 with writtenRemembered := hp42.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs85 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st42.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs111 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs85
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 6))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    Jvm.runJvmRes hooks (m + 66) p1 st42 =
      Jvm.runJvmRes hooks m p1
        { st42 with
          pc := 111
          locals := locs111
          stack := [.i32 0, .ext (.composer 0), .ext (.fn0 remCtrlLamTag [.heapRef 2]),
            .ext (.saver "UuidSaver"), .heapRef (n + 6)]
          jvmHeap := h111
          heap := hp111 } := by
  dsimp only
  let hooks := mkBackstackStateHooks (d + 2) 220
  let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
  let hBase := remCtrlBaseHeap idA isReified
  let n := hBase.objects.size
  let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
    hBase ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
  let h42 : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
  let hp42 : BsHeap :=
    { blockInvoked := bi, blockInvokedArgs := ba, rememberedSlots := [],
      writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln,
      restoredPrevs := rp, yieldedEntries := ye, serializedPayloads := sp }
  let st42 : BsState := { st0 with pc := 42, stack := [.heapRef (n + 2)], jvmHeap := h42, heap := hp42 }
  let h111 : Jvm.JvmHeap BsExt := { objects := h42.objects.push (.objArray "java/lang/Object" #[]) }
  let hp111 : BsHeap :=
    { hp42 with writtenRemembered := hp42.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
  let locs85 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st42.locals
    4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
  have h42_85 : ∀ r, Jvm.runJvmRes hooks (r + 41) p1 st42 =
      Jvm.runJvmRes hooks r p1
        { st42 with
          pc := 85
          locals := locs85
          stack := [.ext (.saver "UuidSaver"), .heapRef (n + 6)]
          jvmHeap := h111
          heap := hp42 } :=
    fun _ => by cases isReified <;> rfl
  let locs111 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs85
    16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 6))) 12 (.i32 0))
    17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
    6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
  have h85_111 : ∀ r, Jvm.runJvmRes hooks (r + 25) p1
      { st42 with
        pc := 85
        locals := locs85
        stack := [.ext (.saver "UuidSaver"), .heapRef (n + 6)]
        jvmHeap := h111
        heap := hp42 } =
      Jvm.runJvmRes hooks r p1
        { st42 with
          pc := 111
          locals := locs111
          stack := [.i32 0, .ext (.composer 0), .ext (.fn0 remCtrlLamTag [.heapRef 2]),
            .ext (.saver "UuidSaver"), .heapRef (n + 6)]
          jvmHeap := h111
          heap := hp111 } :=
    fun _ => by cases isReified <;> rfl
  exact (h42_85 (m + 25)).trans (h85_111 m)

private theorem remCtrl1_steps_111_138 (d m : Nat) (idA : String) (isReified : Bool) (bi : Bool)
    (ba : Option (BsVal × BsVal)) (wr : List BsVal) (ln : Option NavCallRecord) (rp : List (String × BsVal))
    (ye : List BsVal) (sp : List (String × String × BsVal)) :
    let hooks := mkBackstackStateHooks (d + 2) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
    let h42 : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
    let hp42 : BsHeap :=
      { blockInvoked := bi, blockInvokedArgs := ba, rememberedSlots := [],
        writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln,
        restoredPrevs := rp, yieldedEntries := ye, serializedPayloads := sp }
    let st42 : BsState := { st0 with pc := 42, stack := [.heapRef (n + 2)], jvmHeap := h42, heap := hp42 }
    let h111 : Jvm.JvmHeap BsExt := { objects := h42.objects.push (.objArray "java/lang/Object" #[]) }
    let hp111 : BsHeap :=
      { hp42 with writtenRemembered := hp42.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs85 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st42.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs111 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs85
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 6))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let h136 : Jvm.JvmHeap BsExt :=
      { objects := (h111.objects.push (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idA))])).push
          (.instance ctrlImplCls []) }
    let locs138 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs111
      5 (.heapRef (n + 7))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    Jvm.runJvmRes hooks (m + 27) p1
      { st42 with
        pc := 111
        locals := locs111
        stack := [.i32 0, .ext (.composer 0), .ext (.fn0 remCtrlLamTag [.heapRef 2]),
          .ext (.saver "UuidSaver"), .heapRef (n + 6)]
        jvmHeap := h111
        heap := hp111 } =
    Jvm.runJvmRes hooks m p1
      { st42 with
        pc := 138
        locals := locs138
        stack := [.heapRef (n + 7), .heapRef (n + 2), .heapRef (n + 8), .heapRef (n + 8)]
        jvmHeap := h136
        heap := hp111 } := by
  cases isReified <;> rfl

private theorem remCtrl1_steps_138_139 (d m : Nat) (idA : String) (isReified : Bool) (bi : Bool)
    (ba : Option (BsVal × BsVal)) (wr : List BsVal) (ln : Option NavCallRecord) (rp : List (String × BsVal))
    (ye : List BsVal) (sp : List (String × String × BsVal)) :
    let hooks := mkBackstackStateHooks (d + 2) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
    let h42 : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
    let hp42 : BsHeap :=
      { blockInvoked := bi, blockInvokedArgs := ba, rememberedSlots := [],
        writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln,
        restoredPrevs := rp, yieldedEntries := ye, serializedPayloads := sp }
    let st42 : BsState := { st0 with pc := 42, stack := [.heapRef (n + 2)], jvmHeap := h42, heap := hp42 }
    let h111 : Jvm.JvmHeap BsExt := { objects := h42.objects.push (.objArray "java/lang/Object" #[]) }
    let hp111 : BsHeap :=
      { hp42 with writtenRemembered := hp42.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs85 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st42.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs111 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs85
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 6))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let h136 : Jvm.JvmHeap BsExt :=
      { objects := (h111.objects.push (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idA))])).push
          (.instance ctrlImplCls []) }
    let locs138 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs111
      5 (.heapRef (n + 7))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    let hPostInit : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ remMapPostObjs idA n ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idA))],
          .instance ctrlImplCls [("$currentBackstackEntryId$delegate", .heapRef (n + 7)), ("$backstackMap", .heapRef (n + 2))]
        ] }
    Jvm.runJvmRes hooks (m + 1) p1
      { st42 with
        pc := 138
        locals := locs138
        stack := [.heapRef (n + 7), .heapRef (n + 2), .heapRef (n + 8), .heapRef (n + 8)]
        jvmHeap := h136
        heap := hp111 } =
    Jvm.runJvmRes hooks m p1
      { st42 with pc := 139, locals := locs138, stack := [.heapRef (n + 8)], jvmHeap := hPostInit, heap := hp111 } := by
  cases isReified <;> rfl

private theorem remCtrl1_steps_139_151 (d m : Nat) (idA : String) (isReified : Bool) (bi : Bool)
    (ba : Option (BsVal × BsVal)) (wr : List BsVal) (ln : Option NavCallRecord) (rp : List (String × BsVal))
    (ye : List BsVal) (sp : List (String × String × BsVal)) :
    let hooks := mkBackstackStateHooks (d + 2) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
    let h42 : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
    let hp42 : BsHeap :=
      { blockInvoked := bi, blockInvokedArgs := ba, rememberedSlots := [],
        writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln,
        restoredPrevs := rp, yieldedEntries := ye, serializedPayloads := sp }
    let st42 : BsState := { st0 with pc := 42, stack := [.heapRef (n + 2)], jvmHeap := h42, heap := hp42 }
    let hp111 : BsHeap :=
      { hp42 with writtenRemembered := hp42.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs85 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st42.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs111 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs85
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 6))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let locs138 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs111
      5 (.heapRef (n + 7))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    let hPostInit : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ remMapPostObjs idA n ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idA))],
          .instance ctrlImplCls [("$currentBackstackEntryId$delegate", .heapRef (n + 7)), ("$backstackMap", .heapRef (n + 2))]
        ] }
    let hp151 : BsHeap := { hp111 with writtenRemembered := hp111.writtenRemembered ++ [.heapRef (n + 8)] }
    let locs151 := setLocal (setLocal locs138 14 (.heapRef (n + 8))) 7 (.heapRef (n + 8))
    Jvm.runJvmRes hooks (m + 11) p1
      { st42 with pc := 139, locals := locs138, stack := [.heapRef (n + 8)], jvmHeap := hPostInit, heap := hp111 } =
    Jvm.runJvmRes hooks m p1
      { st42 with pc := 151, locals := locs151, stack := [], jvmHeap := hPostInit, heap := hp151 } := by
  cases isReified <;> rfl

private theorem remCtrl1_steps_151_end (d k : Nat) (idA : String) (isReified : Bool) (bi : Bool)
    (ba : Option (BsVal × BsVal)) (wr : List BsVal) (ln : Option NavCallRecord) (rp : List (String × BsVal))
    (ye : List BsVal) (sp : List (String × String × BsVal)) :
    let hooks := mkBackstackStateHooks (d + 2) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
    let h42 : Jvm.JvmHeap BsExt := { objects := hBase.objects ++ remMapPostObjs idA n }
    let hp42 : BsHeap :=
      { blockInvoked := bi, blockInvokedArgs := ba, rememberedSlots := [],
        writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln,
        restoredPrevs := rp, yieldedEntries := ye, serializedPayloads := sp }
    let st42 : BsState := { st0 with pc := 42, stack := [.heapRef (n + 2)], jvmHeap := h42, heap := hp42 }
    let hp111 : BsHeap :=
      { hp42 with writtenRemembered := hp42.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs85 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st42.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs111 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs85
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 6))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let locs138 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs111
      5 (.heapRef (n + 7))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    let hPostInit : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ remMapPostObjs idA n ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idA))],
          .instance ctrlImplCls [("$currentBackstackEntryId$delegate", .heapRef (n + 7)), ("$backstackMap", .heapRef (n + 2))]
        ] }
    let hp151 : BsHeap := { hp111 with writtenRemembered := hp111.writtenRemembered ++ [.heapRef (n + 8)] }
    let locs151 := setLocal (setLocal locs138 14 (.heapRef (n + 8))) 7 (.heapRef (n + 8))
    ∃ endSt,
      Jvm.runJvmRes hooks (k + 16) p1
        { st42 with pc := 151, locals := locs151, stack := [], jvmHeap := hPostInit, heap := hp151 } =
        some (.heapRef (n + 8), endSt) ∧
      endSt.jvmHeap = hPostInit := by
  dsimp only
  cases isReified <;> exact ⟨_, rfl, rfl⟩

theorem rememberController_1_step (d : Nat) (idA : String) (isReified : Bool)
    (hp : BsHeap) (hrem : hp.rememberedSlots = []) (fuel : Nat) (hf : 150 ≤ fuel) :
    let hBase := remCtrlBaseHeap idA isReified
    let n := hBase.objects.size
    let hOut : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ remMapPostObjs idA n ++ #[
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid idA))],
          .instance ctrlImplCls [("$currentBackstackEntryId$delegate", .heapRef (n + 7)), ("$backstackMap", .heapRef (n + 2))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (d + 2) 220) fuel
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        (initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)] hBase hp) =
        some (.heapRef (n + 8), endSt) ∧
      endSt.jvmHeap = hOut := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases hp with ⟨bi, ba, rem, wr, ln, rp, ye, sp⟩
  simp only at hrem; subst hrem
  dsimp only
  let hooks := mkBackstackStateHooks (d + 2) 220
  let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
  let hBase := remCtrlBaseHeap idA isReified
  let n := hBase.objects.size
  let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
    hBase ⟨bi, ba, [], wr, ln, rp, ye, sp⟩
  have h0to41 : ∀ m, Jvm.runJvmRes hooks (m + 28) p1 st0 =
      Jvm.runJvmRes hooks m p1
        { st0 with pc := 41, stack := [.i32 0, .ext (.composer 0), remCtrlSerVal isReified, .heapRef 2] } :=
    fun _ => by cases isReified <;> rfl
  obtain ⟨endMap, hMapRun, hMapHeap, hMapAux⟩ :=
    rememberBackstackMap_1_step d idA isReified ⟨bi, ba, [], wr, ln, rp, ye, sp⟩ rfl
  let st41 : BsState := { st0 with pc := 41, stack := [.i32 0, .ext (.composer 0), remCtrlSerVal isReified, .heapRef 2] }
  have hStep41 : Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
        "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;")
      st41 =
      .inl (some { st0 with pc := 42, stack := [.heapRef (n + 2)], jvmHeap := endMap.jvmHeap, heap := endMap.heap }) :=
    stepInstr_mkBackstackStateHooks_resolved_fast (d + 1) 220 st41
      "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
      "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;"
      BackstackStateKt_rememberBackstackMap_1_prog 4 false rfl rfl (Nat.le_refl 4) _ (.heapRef (n + 2)) endMap hMapRun
  obtain ⟨endSt, h151End, hHeap⟩ := remCtrl1_steps_151_end d k idA isReified bi ba wr ln rp ye sp
  refine ⟨endSt, ?_, hHeap⟩
  rw [h0to41 (k + 122), Jvm.runJvmRes_nonbranch hooks (k + 121) p1 _ _ rfl rfl,
      hStep41, hMapHeap, hMapAux]
  dsimp only
  have h42 := remCtrl1_steps_42_111 d (k + 55) idA isReified bi ba wr ln rp ye sp
  have h111 := remCtrl1_steps_111_138 d (k + 28) idA isReified bi ba wr ln rp ye sp
  have h138 := remCtrl1_steps_138_139 d (k + 27) idA isReified bi ba wr ln rp ye sp
  have h139 := remCtrl1_steps_139_151 d (k + 16) idA isReified bi ba wr ln rp ye sp
  exact (((h42.trans h111).trans h138).trans h139).trans h151End

end Navigation.KotlinJvmVerification
