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

import Jvm.Audit
import ComposeLife.Navigation.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.BackstackNavigation
import proofs.KotlinJvmEquiv.BackstackState
import proofs.KotlinJvmEquiv.BackstackInnerClasses
import proofs.KotlinJvmEquiv.BackstackSerializer
import proofs.KotlinJvmEquiv.SceneStrategy
import proofs.KotlinJvmEquiv.SceneSetupDecorator
import proofs.KotlinJvmEquiv.NavEntryDecorators
import proofs.KotlinJvmEquiv.DecoratedNavEntries
import proofs.KotlinJvmEquiv.SurrogatesAndNavState
import proofs.KotlinJvmEquiv.SceneStateHelper
import proofs.KotlinJvmEquiv.BrowserHistoryDesktop
import proofs.KotlinJvmEquiv.NavDisplayInnerEquiv
import proofs.KotlinJvmEquiv.NavDisplayTransitionEquiv
import proofs.KotlinJvmEquiv.NavDisplayMainEquiv

namespace Navigation.KotlinJvmVerification

/-- Bundled cross-module contract discharge for `:navigation` combining
    `BackstackNavigationKt.{navigate, popBackstack, popUpTo}` and
    `BackstackStateKt` / `MutableBackstackNavigationControllerKt` queries. -/
theorem navigation_satisfies_contract
    (resolveProg : String → Option (List Navigation.JvmVerification.JvmInstr))
    (d subFuel : Nat) (hd : 1 ≤ d) :
    ComposeLife.Navigation.Contract.NavigationCalleeContract
      (fun (hp : Navigation.JvmVerification.NavHeap) mid => hp.maps[mid]?)
      (fun (v : Navigation.JvmVerification.JvmVal) => match v with | .ext (.uuid id) => some id | _ => none)
      (fun hp cid vf => IsValueFactoryClosure resolveProg d subFuel hp.closures cid vf)
      (fun hp cid pred => IsEntryPredClosure resolveProg d subFuel hp.closures cid pred)
      (fun mid curId vfCid freshId jh hp =>
        (Jvm.runJvmRes (Navigation.JvmVerification.mkNavHooks resolveProg (d + 1) subFuel) 45
          Navigation.KotlinJvmBytecode.BackstackNavigationKt_navigate_prog
          (Navigation.JvmVerification.initNavJvmState
            [(0, .ext (.mapRef mid)), (1, .ext (.uuid curId)),
             (2, .ext (.closureRef vfCid)), (3, .ext (.uuid freshId))] hp jh)).map
          fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun mid curId jh hp =>
        (Jvm.runJvmRes (Navigation.JvmVerification.mkNavHooks resolveProg d subFuel) 40
          Navigation.KotlinJvmBytecode.BackstackNavigationKt_popBackstack_prog
          (Navigation.JvmVerification.initNavJvmState
            [(0, .ext (.mapRef mid)), (1, .ext (.uuid curId))] hp jh)).map
          fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun mid curId predCid inclusive jh hp =>
        let fuel :=
          match hp.maps[mid]? with
          | some m =>
            match Navigation.Model.mapLookup m curId with
            | some head => 26 * head.depth + 20
            | none => 20
          | none => 20
        (Jvm.runJvmRes (Navigation.JvmVerification.mkNavHooks resolveProg (d + 1) subFuel) fuel
          Navigation.KotlinJvmBytecode.BackstackNavigationKt_popUpTo_prog
          (Navigation.JvmVerification.initNavJvmState
            [(0, .ext (.mapRef mid)), (1, .ext (.uuid curId)),
             (2, .ext (.closureRef predCid)), (3, .i32 (if inclusive then 1 else 0))] hp jh)).map
          fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun idA =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
        let (cAddr, h2) := h1.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
        Jvm.runJvm bsHooks 30 Navigation.KotlinJvmBytecode.MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
          (initBsSt [(0, .heapRef cAddr)] h2))
      (fun idA idB =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0)])
        let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]
        let (cAddr, h3) := h2.alloc (.instance ctrlCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idB))])
        Jvm.runJvm bsHooks 30 Navigation.KotlinJvmBytecode.MutableBackstackNavigationControllerKt_getCanNavigateBack_prog
          (initBsSt [(0, .heapRef cAddr)] h3))
      (fun idA =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (mAddr, h1) := allocMap h0 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0)]
        let (sAddr, h2) := h1.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idA))])
        Jvm.runJvm bsHooks 30 Navigation.KotlinJvmBytecode.BackstackStateKt_getPreviousEntryId_prog
          (initBsSt [(0, .heapRef sAddr)] h2))
      (fun idA idB =>
        let (e0, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance entryCls [("id", .ext (.uuid idA)), ("previous", .null)])
        let (e1, h1) := h0.alloc (.instance entryCls [("id", .ext (.uuid idB)), ("previous", .heapRef e0)])
        let (mAddr, h2) := allocMap h1 "java/util/Map" #[(.ext (.uuid idA), .heapRef e0), (.ext (.uuid idB), .heapRef e1)]
        let (sAddr, h3) := h2.alloc (.instance bsStateCls [("entryMap", .heapRef mAddr), ("currentEntryId", .ext (.uuid idB))])
        Jvm.runJvm bsHooks 30 Navigation.KotlinJvmBytecode.BackstackStateKt_getPreviousEntryId_prog
          (initBsSt [(0, .heapRef sAddr)] h3))
      (fun (v : BsVal) => match v with | .ext (.uuid s) => some s | _ => none) :=
  { navigate := navigate_satisfies_contract resolveProg d subFuel hd
    popBackstack := popBackstack_satisfies_contract resolveProg d subFuel hd
    popUpTo := popUpTo_satisfies_contract resolveProg d subFuel hd
    stateQueries := backstackStateQueries_satisfies_contract }

end Navigation.KotlinJvmVerification

#audit_jvm_equiv_axioms Navigation.KotlinJvmVerification Navigation.KotlinJvmBytecode
