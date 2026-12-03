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
    ("$convertToSurrogate", .ext (.fn1
      "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.BackstackMapSerializer$lambda$0:(Lkotlin/jvm/functions/Function1;Ljava/util/Map;)Ljava/util/List;"
      [.none])),
    ("$convertFromSurrogate", .ext (.fn1
      "REF_invokeStatic com/alexvanyo/composelife/navigation/BackstackStateKt.BackstackMapSerializer$lambda$1:(Ljava/util/List;)Ljava/util/Map;"
      [])),
    ("$surrogateSerializer", .ext (.kser "ListSerializer")),
    ("serialName", .str "com.alexvanyo.composelife.navigation.BackstackMap")
  ]

def remCtrlBaseHeap : Bool → Jvm.JvmHeap BsExt
  | false =>
    { objects := #[.instance entryCls [("id", .ext (.uuid "a"))],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)]] }
  | true =>
    { objects := #[.instance entryCls [("id", .ext (.uuid "a"))],
        .objArray "java/lang/Object" #[.heapRef 0],
        .instance "java/util/List" [("arr", .heapRef 1)], remCtrlSerObj] }

def remCtrlSerVal : Bool → BsVal
  | false => .ext (.kser "mapSer")
  | true => .heapRef 3

private theorem rememberBackstackMap_1_step (d : Nat) (isReified : Bool)
    (hp : BsHeap) (hrem : hp.rememberedSlots = []) :
    let hBase := remCtrlBaseHeap isReified
    let mapIdx := hBase.objects.size + 2
    let hOut : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (hBase.objects.size + 1))]
        ] }
    let hpOut : BsHeap :=
      { hp with writtenRemembered := hp.writtenRemembered ++ [.ext (.fn0 remMapLamTag [.heapRef 2])] }
    ∃ endSt,
      Jvm.runJvmResFast (mkBackstackStateHooks d 220) 220
        BackstackStateKt_rememberBackstackMap_1_prog 0
        BackstackStateKt_rememberBackstackMap_1_prog
        (initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)] hBase hp) =
        some (.heapRef mapIdx, endSt) ∧
      endSt.jvmHeap = hOut ∧
      endSt.heap = hpOut := by
  rcases hp with ⟨bi, rem, wr, ln⟩
  simp only at hrem; subst hrem
  cases isReified <;> cases d <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem remCtrl1_steps_45_114 (d m : Nat) (isReified : Bool) (bi : Bool)
    (wr : List BsVal) (ln : Option NavCallRecord) :
    let hooks := mkBackstackStateHooks (d + 1) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, [], wr, ln⟩
    let h45 : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))]
        ] }
    let hp45 : BsHeap :=
      { blockInvoked := bi, rememberedSlots := [], writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln }
    let st45 : BsState := { st0 with pc := 45, stack := [.heapRef (n + 2)], jvmHeap := h45, heap := hp45 }
    let h114 : Jvm.JvmHeap BsExt := { objects := h45.objects.push (.objArray "java/lang/Object" #[]) }
    let hp114 : BsHeap :=
      { hp45 with writtenRemembered := hp45.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs88 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st45.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs114 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs88
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 3))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    Jvm.runJvmRes hooks (m + 66) p1 st45 =
      Jvm.runJvmRes hooks m p1
        { st45 with
          pc := 114
          locals := locs114
          stack := [.i32 0, .ext (.composer 0), .ext (.fn0 remCtrlLamTag [.heapRef 2]),
            .ext (.saver "UuidSaver"), .heapRef (n + 3)]
          jvmHeap := h114
          heap := hp114 } := by
  dsimp only
  let hooks := mkBackstackStateHooks (d + 1) 220
  let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
  let hBase := remCtrlBaseHeap isReified
  let n := hBase.objects.size
  let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
    hBase ⟨bi, [], wr, ln⟩
  let h45 : Jvm.JvmHeap BsExt :=
    { objects := hBase.objects ++ #[
        .objArray "java/lang/Object" #[],
        .objArray "java/lang/Object" #[],
        .instance "java/util/Map" [("entries", .heapRef (n + 1))]
      ] }
  let hp45 : BsHeap :=
    { blockInvoked := bi, rememberedSlots := [], writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln }
  let st45 : BsState := { st0 with pc := 45, stack := [.heapRef (n + 2)], jvmHeap := h45, heap := hp45 }
  let h114 : Jvm.JvmHeap BsExt := { objects := h45.objects.push (.objArray "java/lang/Object" #[]) }
  let hp114 : BsHeap :=
    { hp45 with writtenRemembered := hp45.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
  let locs88 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st45.locals
    4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
  have h45_88 : ∀ r, Jvm.runJvmRes hooks (r + 41) p1 st45 =
      Jvm.runJvmRes hooks r p1
        { st45 with
          pc := 88
          locals := locs88
          stack := [.ext (.saver "UuidSaver"), .heapRef (n + 3)]
          jvmHeap := h114
          heap := hp45 } :=
    fun _ => by cases isReified <;> rfl
  let locs114 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs88
    16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 3))) 12 (.i32 0))
    17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
    6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
  have h88_114 : ∀ r, Jvm.runJvmRes hooks (r + 25) p1
      { st45 with
        pc := 88
        locals := locs88
        stack := [.ext (.saver "UuidSaver"), .heapRef (n + 3)]
        jvmHeap := h114
        heap := hp45 } =
      Jvm.runJvmRes hooks r p1
        { st45 with
          pc := 114
          locals := locs114
          stack := [.i32 0, .ext (.composer 0), .ext (.fn0 remCtrlLamTag [.heapRef 2]),
            .ext (.saver "UuidSaver"), .heapRef (n + 3)]
          jvmHeap := h114
          heap := hp114 } :=
    fun _ => by cases isReified <;> rfl
  exact (h45_88 (m + 25)).trans (h88_114 m)

private theorem remCtrl1_steps_114_141 (d m : Nat) (isReified : Bool) (bi : Bool)
    (wr : List BsVal) (ln : Option NavCallRecord) :
    let hooks := mkBackstackStateHooks (d + 1) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, [], wr, ln⟩
    let h45 : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))]
        ] }
    let hp45 : BsHeap :=
      { blockInvoked := bi, rememberedSlots := [], writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln }
    let st45 : BsState := { st0 with pc := 45, stack := [.heapRef (n + 2)], jvmHeap := h45, heap := hp45 }
    let h114 : Jvm.JvmHeap BsExt := { objects := h45.objects.push (.objArray "java/lang/Object" #[]) }
    let hp114 : BsHeap :=
      { hp45 with writtenRemembered := hp45.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs88 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st45.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs114 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs88
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 3))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let h139 : Jvm.JvmHeap BsExt :=
      { objects := (h114.objects.push (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid "a"))])).push
          (.instance ctrlImplCls []) }
    let locs141 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs114
      5 (.heapRef (n + 4))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    Jvm.runJvmRes hooks (m + 27) p1
      { st45 with
        pc := 114
        locals := locs114
        stack := [.i32 0, .ext (.composer 0), .ext (.fn0 remCtrlLamTag [.heapRef 2]),
          .ext (.saver "UuidSaver"), .heapRef (n + 3)]
        jvmHeap := h114
        heap := hp114 } =
    Jvm.runJvmRes hooks m p1
      { st45 with
        pc := 141
        locals := locs141
        stack := [.heapRef (n + 4), .heapRef (n + 2), .heapRef (n + 5), .heapRef (n + 5)]
        jvmHeap := h139
        heap := hp114 } := by
  cases isReified <;> rfl

private theorem remCtrl1_steps_141_142 (d m : Nat) (isReified : Bool) (bi : Bool)
    (wr : List BsVal) (ln : Option NavCallRecord) :
    let hooks := mkBackstackStateHooks (d + 1) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, [], wr, ln⟩
    let h45 : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))]
        ] }
    let hp45 : BsHeap :=
      { blockInvoked := bi, rememberedSlots := [], writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln }
    let st45 : BsState := { st0 with pc := 45, stack := [.heapRef (n + 2)], jvmHeap := h45, heap := hp45 }
    let h114 : Jvm.JvmHeap BsExt := { objects := h45.objects.push (.objArray "java/lang/Object" #[]) }
    let hp114 : BsHeap :=
      { hp45 with writtenRemembered := hp45.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs88 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st45.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs114 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs88
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 3))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let h139 : Jvm.JvmHeap BsExt :=
      { objects := (h114.objects.push (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid "a"))])).push
          (.instance ctrlImplCls []) }
    let locs141 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs114
      5 (.heapRef (n + 4))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    let hPostInit : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))],
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid "a"))],
          .instance ctrlImplCls [("$currentEntryId$delegate", .heapRef (n + 4)), ("entryMap", .heapRef (n + 2))]
        ] }
    Jvm.runJvmRes hooks (m + 1) p1
      { st45 with
        pc := 141
        locals := locs141
        stack := [.heapRef (n + 4), .heapRef (n + 2), .heapRef (n + 5), .heapRef (n + 5)]
        jvmHeap := h139
        heap := hp114 } =
    Jvm.runJvmRes hooks m p1
      { st45 with pc := 142, locals := locs141, stack := [.heapRef (n + 5)], jvmHeap := hPostInit, heap := hp114 } := by
  cases isReified <;> rfl

private theorem remCtrl1_steps_142_154 (d m : Nat) (isReified : Bool) (bi : Bool)
    (wr : List BsVal) (ln : Option NavCallRecord) :
    let hooks := mkBackstackStateHooks (d + 1) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, [], wr, ln⟩
    let h45 : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))]
        ] }
    let hp45 : BsHeap :=
      { blockInvoked := bi, rememberedSlots := [], writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln }
    let st45 : BsState := { st0 with pc := 45, stack := [.heapRef (n + 2)], jvmHeap := h45, heap := hp45 }
    let hp114 : BsHeap :=
      { hp45 with writtenRemembered := hp45.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs88 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st45.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs114 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs88
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 3))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let locs141 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs114
      5 (.heapRef (n + 4))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    let hPostInit : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))],
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid "a"))],
          .instance ctrlImplCls [("$currentEntryId$delegate", .heapRef (n + 4)), ("entryMap", .heapRef (n + 2))]
        ] }
    let hp154 : BsHeap := { hp114 with writtenRemembered := hp114.writtenRemembered ++ [.heapRef (n + 5)] }
    let locs154 := setLocal (setLocal locs141 14 (.heapRef (n + 5))) 7 (.heapRef (n + 5))
    Jvm.runJvmRes hooks (m + 11) p1
      { st45 with pc := 142, locals := locs141, stack := [.heapRef (n + 5)], jvmHeap := hPostInit, heap := hp114 } =
    Jvm.runJvmRes hooks m p1
      { st45 with pc := 154, locals := locs154, stack := [], jvmHeap := hPostInit, heap := hp154 } := by
  cases isReified <;> rfl

private theorem remCtrl1_steps_154_end (d k : Nat) (isReified : Bool) (bi : Bool)
    (wr : List BsVal) (ln : Option NavCallRecord) :
    let hooks := mkBackstackStateHooks (d + 1) 220
    let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
    let hBase := remCtrlBaseHeap isReified
    let n := hBase.objects.size
    let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
      hBase ⟨bi, [], wr, ln⟩
    let h45 : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))]
        ] }
    let hp45 : BsHeap :=
      { blockInvoked := bi, rememberedSlots := [], writtenRemembered := wr ++ [.ext (.fn0 remMapLamTag [.heapRef 2])], lastNavCall := ln }
    let st45 : BsState := { st0 with pc := 45, stack := [.heapRef (n + 2)], jvmHeap := h45, heap := hp45 }
    let hp114 : BsHeap :=
      { hp45 with writtenRemembered := hp45.writtenRemembered ++ [.ext (.fn0 remCtrlLamTag [.heapRef 2])] }
    let locs88 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal st45.locals
      4 (.heapRef (n + 2))) 7 (.ext (.composer 0))) 8 (.i32 0)) 9 (.i32 0)) 10 (.ext .composerEmpty)) 11 (.i32 0)
    let locs114 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs88
      16 (.ext (.saver "UuidSaver"))) 15 (.heapRef (n + 3))) 12 (.i32 0))
      17 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))) 13 (.ext (.fn0 remCtrlLamTag [.heapRef 2])))
      6 (.ext (.fn0 remCtrlLamTag [.heapRef 2]))
    let locs141 := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs114
      5 (.heapRef (n + 4))) 8 (.ext (.composer 0))) 9 (.i32 0)) 10 (.i32 0))
      11 (.ext .composerEmpty)) 12 (.i32 0)) 13 (.i32 0)
    let hPostInit : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))],
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid "a"))],
          .instance ctrlImplCls [("$currentEntryId$delegate", .heapRef (n + 4)), ("entryMap", .heapRef (n + 2))]
        ] }
    let hp154 : BsHeap := { hp114 with writtenRemembered := hp114.writtenRemembered ++ [.heapRef (n + 5)] }
    let locs154 := setLocal (setLocal locs141 14 (.heapRef (n + 5))) 7 (.heapRef (n + 5))
    ∃ endSt,
      Jvm.runJvmRes hooks (k + 14) p1
        { st45 with pc := 154, locals := locs154, stack := [], jvmHeap := hPostInit, heap := hp154 } =
        some (.heapRef (n + 5), endSt) ∧
      endSt.jvmHeap = hPostInit := by
  dsimp only
  cases isReified <;> exact ⟨_, rfl, rfl⟩

theorem rememberController_1_step (d : Nat) (isReified : Bool)
    (hp : BsHeap) (hrem : hp.rememberedSlots = []) (fuel : Nat) (hf : 150 ≤ fuel) :
    let hBase := remCtrlBaseHeap isReified
    let n := hBase.objects.size
    let hOut : Jvm.JvmHeap BsExt :=
      { objects := hBase.objects ++ #[
          .objArray "java/lang/Object" #[],
          .objArray "java/lang/Object" #[],
          .instance "java/util/Map" [("entries", .heapRef (n + 1))],
          .objArray "java/lang/Object" #[],
          .instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid "a"))],
          .instance ctrlImplCls [("$currentEntryId$delegate", .heapRef (n + 4)), ("entryMap", .heapRef (n + 2))]
        ] }
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks (d + 1) 220) fuel
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
        (initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)] hBase hp) =
        some (.heapRef (n + 5), endSt) ∧
      endSt.jvmHeap = hOut := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  rcases hp with ⟨bi, rem, wr, ln⟩
  simp only at hrem; subst hrem
  dsimp only
  let hooks := mkBackstackStateHooks (d + 1) 220
  let p1 := MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_1_prog
  let hBase := remCtrlBaseHeap isReified
  let n := hBase.objects.size
  let st0 := initBsSt [(0, .heapRef 2), (1, remCtrlSerVal isReified), (2, .ext (.composer 0)), (3, .i32 0)]
    hBase ⟨bi, [], wr, ln⟩
  have h0to44 : ∀ m, Jvm.runJvmRes hooks (m + 30) p1 st0 =
      Jvm.runJvmRes hooks m p1
        { st0 with pc := 44, stack := [.i32 0, .ext (.composer 0), remCtrlSerVal isReified, .heapRef 2] } :=
    fun _ => by cases isReified <;> rfl
  obtain ⟨endMap, hMapRun, hMapHeap, hMapAux⟩ :=
    rememberBackstackMap_1_step d isReified ⟨bi, [], wr, ln⟩ rfl
  let st44 : BsState := { st0 with pc := 44, stack := [.i32 0, .ext (.composer 0), remCtrlSerVal isReified, .heapRef 2] }
  have hStep44 : Jvm.stepInstr hooks
      (.invokestatic "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
        "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;")
      st44 =
      .inl (some { st0 with pc := 45, stack := [.heapRef (n + 2)], jvmHeap := endMap.jvmHeap, heap := endMap.heap }) :=
    stepInstr_mkBackstackStateHooks_resolved_fast d 220 st44
      "com/alexvanyo/composelife/navigation/BackstackStateKt" "rememberBackstackMap"
      "(Ljava/util/List;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Ljava/util/Map;"
      BackstackStateKt_rememberBackstackMap_1_prog 4 false rfl rfl (Nat.le_refl 4) _ (.heapRef (n + 2)) endMap hMapRun
  obtain ⟨endSt, h154End, hHeap⟩ := remCtrl1_steps_154_end d k isReified bi wr ln
  refine ⟨endSt, ?_, hHeap⟩
  rw [h0to44 (k + 120), Jvm.runJvmRes_nonbranch hooks (k + 119) p1 _ _ rfl rfl,
      hStep44, hMapHeap, hMapAux]
  dsimp only
  have h45 := remCtrl1_steps_45_114 d (k + 53) isReified bi wr ln
  have h114 := remCtrl1_steps_114_141 d (k + 26) isReified bi wr ln
  have h141 := remCtrl1_steps_141_142 d (k + 25) isReified bi wr ln
  have h142 := remCtrl1_steps_142_154 d (k + 14) isReified bi wr ln
  exact (((h45.trans h114).trans h141).trans h142).trans h154End

end Navigation.KotlinJvmVerification
