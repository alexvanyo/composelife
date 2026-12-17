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

import proofs.KotlinJvmEquiv.SessionValueHolder

namespace SessionValue.KotlinJvmVerification

open SessionValue.KotlinJvmSemantics
open SessionValue.KotlinJvmBytecode
open SessionValue.HolderModel

set_option maxRecDepth 4000

private abbrev enqueueLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$1$0:(Landroidx/compose/runtime/snapshots/SnapshotStateList;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lcom/alexvanyo/composelife/sessionvalue/SessionValue;)Lkotlin/Unit;"

private def mkAsyncPre138Heap (s : State Nat) (oldFnId : Nat) : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
        [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
      .instance "MutableState" [("value", .ext (.st s))],
      .instance "MutableState" [("value", .ext (.fn2 oldFnId))],
      .objArray "java/lang/Object" #[],
      .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" []
    ],
    statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
      .ext (.companion "SessionValueHolderImpl$Companion"))] }

private def mkAsyncPost138Heap (updatedState : State Nat) (lid serId : Nat) : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
        [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
      .instance "MutableState" [("value", .ext (.st updatedState))],
      .instance "MutableState" [("value", .ext (.lambda enqueueLambdaTag (.listRef lid) 2))],
      .objArray "java/lang/Object" #[],
      .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" [],
      .objArray "java/lang/Object" #[],
      .instance
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1"
        [("descriptor", .ext (.serialDescriptor "com.alexvanyo.composelife.sessionvalue")),
         ("$convertToSurrogate", .ext (.lambda "SessionValueHolderImpl$Companion$serializer$1" .none 1)),
         ("$convertFromSurrogate", .ext (.lambda
           "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
           (.listLambda enqueueLambdaTag lid) 1)),
         ("$surrogateSerializer", .ext (.kSerializer (serId + 2)))]
    ],
    statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
      .ext (.companion "SessionValueHolderImpl$Companion"))] }

private abbrev initListLambdaTag : String :=
  "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberAsyncSessionValueHolder$lambda$0$0:()Landroidx/compose/runtime/snapshots/SnapshotStateList;"

private def asyncLocals138 (upVal : SessionValue Nat) (fn3Id serId compId lid : Nat) (i : Nat) : HVal :=
  match i with
  | 0 => .ext (.sv upVal)
  | 1 => .ext (.fn3 fn3Id)
  | 2 => .ext (.kSerializer serId)
  | 3 => .ext (.composer compId)
  | 4 => .i32 0
  | 5 => .ext (.mutableListRef lid)
  | 6 => .ext (.lambda initListLambdaTag .none 0)
  | 7 => .ext (.lambda enqueueLambdaTag (.listRef lid) 2)
  | 8 => .ext (.composer compId)
  | 9 => .bool true
  | 10 => .i32 0
  | 11 => .ext .composerEmpty
  | 12 => .i32 0
  | 13 => .i32 0
  | 14 => .ext (.lambda enqueueLambdaTag (.listRef lid) 2)
  | 15 => .ext (.sv upVal)
  | 16 => .ext (.kSerializer (serId + 1 + (serId + 1) + 100))
  | 17 => .null
  | 18 => .ext (.lambda initListLambdaTag .none 0)
  | _ => .i32 0

private theorem rememberSessionValueHolder_1_for_async
    (upVal : SessionValue Nat) (oldFnId lid serId compId : Nat) (s : State Nat) (hp : HolderHeap) :
    let updatedState := SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid
    ∃ endSt,
      Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 260) 260
        SessionValueHolderKt_rememberSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.lambda enqueueLambdaTag (.listRef lid) 2)),
           (2, .ext (.kSerializer serId)), (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := [] }
          (mkAsyncPre138Heap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = mkAsyncPost138Heap updatedState lid serId ∧
      endSt.heap = { hp with
        nextRandomUuid := advanceUuid hp.nextRandomUuid
        rememberedHolder := some (.heapRef 0)
        composerChanged := true
        composerRemembered := []
        composerUpdated := some (.ext (.lambda
          "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
          (.svAndListLambda upVal enqueueLambdaTag lid) 0)) } := by
  exact ⟨_, rfl, rfl, rfl⟩

private theorem rememberAsync_0to138
    (upVal : SessionValue Nat) (oldFnId fn3Id serId compId lid : Nat) (s : State Nat) (hp : HolderHeap) (k : Nat) :
    let hp0 : HolderHeap :=
      { hp with
        rememberedList := some lid
        rememberedHolder := some (.heapRef 0)
        composerChanged := true
        composerRemembered := [] }
    let st0 : HState :=
      initHolderJvmState
        [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
         (3, .ext (.composer compId)), (4, .i32 0)] hp0 (mkHolderHeap s oldFnId)
    let hp138 : HolderHeap :=
      { hp0 with
        composerUpdated := some (.ext (.lambda enqueueLambdaTag (.listRef lid) 2)) }
    let stk138 : List HVal :=
      [.i32 0, .ext (.composer compId), .ext (.kSerializer serId),
       .ext (.lambda enqueueLambdaTag (.listRef lid) 2), .ext (.sv upVal)]
    Jvm.runJvmRes holderHooks3 (k + 127) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog st0 =
    Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
      ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPre138Heap s oldFnId, hp138⟩ := by
  intro hp0 st0 hp138 stk138
  have hPre :
      ∃ locs138 : Nat → HVal,
        Jvm.runJvmRes holderHooks3 (k + 127) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog st0 =
          Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
            ⟨138, stk138, locs138, mkAsyncPre138Heap s oldFnId, hp138⟩ ∧
        locs138 = asyncLocals138 upVal fn3Id serId compId lid := by
    refine ⟨_, rfl, ?_⟩
    funext i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
    | n + 19 =>
      simp [st0, initHolderJvmState, Jvm.initJvmState, setLocal, asyncLocals138]
  obtain ⟨locs138, hrun, hloc⟩ := hPre
  rw [hloc] at hrun
  exact hrun

private theorem rememberAsync_139toEnd
    (upVal : SessionValue Nat) (fn3Id serId compId lid : Nat) (st : State Nat) (hp : HolderHeap) :
    let hp139 : HolderHeap :=
      { hp with
        rememberedList := some lid
        rememberedHolder := some (.heapRef 0)
        composerChanged := true
        composerRemembered := [] }
    ∃ endSt,
      Jvm.runJvmRes holderHooks3 132 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap st lid serId, hp139⟩ =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st st)) ∧
      getField? endSt.jvmHeap 2 "value" = some (.ext (.lambda enqueueLambdaTag (.listRef lid) 2)) ∧
      endSt.heap.launchedEffectKey = some st.info.localSessionId ∧
      endSt.heap.launchedEffectBlock? = some (lid, .heapAddr 0, fn3Id) ∧
      endSt.heap.nextListId = hp.nextListId := by
  intro hp139
  let key : Uuid := st.info.localSessionId
  let locs143 : Nat → HVal := setLocal (asyncLocals138 upVal fn3Id serId compId lid) 6 (.heapRef 0)
  have h139to143 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 4) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap st lid serId, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨143, [.ext (.uuid key)], locs143, mkAsyncPost138Heap st lid serId, hp139⟩ := fun _ => rfl
  let locs166 : Nat → HVal := setLocal locs143 8 (.ext (.composer compId))
  have h143to155 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 12) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨143, [.ext (.uuid key)], locs143, mkAsyncPost138Heap st lid serId, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨155, [.bool true, .bool true, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid serId, hp139⟩ :=
    fun _ => rfl
  have h155to166 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 11) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨155, [.bool true, .bool true, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid serId, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨166, [.bool true, .i32 1, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid serId, hp139⟩ :=
    fun _ => rfl
  let locs185 : Nat → HVal :=
    setLocal (setLocal (setLocal (setLocal locs166 9 (.i32 1))
      10 (.i32 0)) 11 (.ext .composerEmpty)) 12 (.i32 0)
  have h166to185 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 13) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨166, [.bool true, .i32 1, .ext (.uuid key)], locs166, mkAsyncPost138Heap st lid serId, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨185, [.i32 1, .ext (.uuid key)], locs185, mkAsyncPost138Heap st lid serId, hp139⟩ :=
    fun _ => rfl
  rw [h139to143 128, h143to155 116, h155to166 105, h166to185 92]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verifies `rememberAsyncSessionValueHolder` on recomposition (`rememberedList = some lid`,
`rememberedHolder = some 0`): reuses the remembered `SnapshotStateList` `lid` without allocating a
fresh list (`nextListId` unchanged), updates holder state, installs the enqueue lambda capturing
`lid`, and launches `LaunchedEffect` keyed on the post-update `localSessionId` with the exact
captured `(lid, holder, fn3Id)` triple. -/
theorem rememberAsyncSessionValueHolder_1_equiv
    (upVal : SessionValue Nat) (oldFnId fn3Id serId compId lid : Nat) (s : State Nat) (hp : HolderHeap) :
    let updatedState := SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid
    ∃ endSt,
      Jvm.runJvmRes holderHooks3 260 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with
            rememberedList := some lid
            rememberedHolder := some (.heapRef 0)
            composerChanged := true
            composerRemembered := [] }
          (mkHolderHeap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st updatedState)) ∧
      getField? endSt.jvmHeap 2 "value" =
        some (.ext (.lambda enqueueLambdaTag (.listRef lid) 2)) ∧
      endSt.heap.launchedEffectKey = some updatedState.info.localSessionId ∧
      endSt.heap.launchedEffectBlock? = some (lid, .heapAddr 0, fn3Id) ∧
      endSt.heap.nextListId = hp.nextListId := by
  intro updatedState
  let hp0 : HolderHeap :=
    { hp with
      rememberedList := some lid
      rememberedHolder := some (.heapRef 0)
      composerChanged := true
      composerRemembered := [] }
  let hp138 : HolderHeap :=
    { hp0 with
      composerUpdated := some (.ext (.lambda enqueueLambdaTag (.listRef lid) 2)) }
  let stk138 : List HVal :=
    [.i32 0, .ext (.composer compId), .ext (.kSerializer serId),
     .ext (.lambda enqueueLambdaTag (.listRef lid) 2), .ext (.sv upVal)]
  obtain ⟨endInner, hInnerRun, hInnerJh, hInnerHp⟩ :=
    rememberSessionValueHolder_1_for_async upVal oldFnId lid serId compId s hp138
  let hp139 : HolderHeap :=
    { hp138 with
      nextRandomUuid := advanceUuid hp.nextRandomUuid
      composerUpdated := some (.ext (.lambda
        "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
        (.svAndListLambda upVal enqueueLambdaTag lid) 0)) }
  have h138to139 :
      Jvm.runJvmRes holderHooks3 133 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPre138Heap s oldFnId, hp138⟩ =
      Jvm.runJvmRes holderHooks3 132 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap updatedState lid serId, hp139⟩ := by
    have hstep :
        Jvm.stepInstr holderHooks3
          (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberSessionValueHolder"
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
          ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPre138Heap s oldFnId, hp138⟩ =
        .inl (some ⟨139, [.heapRef 0], asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPost138Heap updatedState lid serId, hp139⟩) := by
      have hStepEq := stepInstr_mkHolderHooksDepth_rememberSessionValueHolder holderResolveProg 2 260
        ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncPre138Heap s oldFnId, hp138⟩
        (.ext (.sv upVal)) (.ext (.lambda enqueueLambdaTag (.listRef lid) 2))
        (.ext (.kSerializer serId)) (.ext (.composer compId)) (.i32 0) [] rfl
      rw [show holderHooks3 = mkHolderHooksDepth holderResolveProg 3 260 from rfl,
          hStepEq, runResolvedSub_some rfl hInnerRun, hInnerJh, hInnerHp]
      rfl
    rw [Jvm.runJvmRes_nonbranch holderHooks3 132 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog _ _ rfl rfl,
        hstep]
  rw [rememberAsync_0to138 upVal oldFnId fn3Id serId compId lid s hp 133, h138to139]
  exact rememberAsync_139toEnd upVal fn3Id serId compId lid updatedState hp139

private def mkAsyncInitPre138Heap : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .objArray "java/lang/Object" #[],
      .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" []
    ],
    statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
      .ext (.companion "SessionValueHolderImpl$Companion"))] }

private def mkAsyncInitPost138Heap (updatedState : State Nat) (lid serId : Nat) : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .objArray "java/lang/Object" #[],
      .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" [],
      .objArray "java/lang/Object" #[],
      .instance
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1"
        [("descriptor", .ext (.serialDescriptor "com.alexvanyo.composelife.sessionvalue")),
         ("$convertToSurrogate", .ext (.lambda "SessionValueHolderImpl$Companion$serializer$1" .none 1)),
         ("$convertFromSurrogate", .ext (.lambda
           "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
           (.listLambda enqueueLambdaTag lid) 1)),
         ("$surrogateSerializer", .ext (.kSerializer (serId + 2)))],
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
        [("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 7)),
         ("state$delegate", .ext (.mutableStateRef 6))],
      .instance "com/alexvanyo/composelife/sessionvalue/SessionValueState" [],
      .instance "MutableState" [("value", .ext (.st updatedState))],
      .instance "MutableState" [("value", .ext (.lambda enqueueLambdaTag (.listRef lid) 2))]
    ],
    statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
      .ext (.companion "SessionValueHolderImpl$Companion"))] }

private theorem rememberSessionValueHolder_1_init_for_async
    (upVal : SessionValue Nat) (lid serId compId : Nat) (hp : HolderHeap) :
    let initState : State Nat := ⟨upVal.sessionId, upVal, hp.nextRandomUuid, none⟩
    let updatedState := SessionValue.stepSetValueFromUpstream initState upVal (advanceUuid hp.nextRandomUuid)
    ∃ endSt,
      Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 260) 260
        SessionValueHolderKt_rememberSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.lambda enqueueLambdaTag (.listRef lid) 2)),
           (2, .ext (.kSerializer serId)), (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with rememberedHolder := none, composerChanged := true, composerRemembered := [] }
          mkAsyncInitPre138Heap) =
        some (.heapRef 4, endSt) ∧
      endSt.jvmHeap = mkAsyncInitPost138Heap updatedState lid serId ∧
      endSt.heap = { hp with
        nextRandomUuid := advanceUuid (advanceUuid hp.nextRandomUuid)
        rememberedHolder := none
        composerChanged := true
        composerRemembered := []
        composerUpdated := some (.ext (.lambda
          "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
          (.svAndListLambda upVal enqueueLambdaTag lid) 0)) } := by
  exact ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
/-- Verifies `rememberAsyncSessionValueHolder` on initial composition (`rememberedList = none`,
`rememberedHolder = none`): executes lifted `rememberAsyncSessionValueHolder$lambda$0$0` to allocate
a fresh `SnapshotStateList` at `hp.nextListId`, executes lifted `rememberSessionValueHolder$lambda$0$0`
to construct a fresh `SessionValueHolderImpl`, installs the enqueue lambda capturing that list, and
launches `LaunchedEffect` keyed on the post-update `localSessionId`. -/
theorem rememberAsyncSessionValueHolder_1_init_equiv
    (upVal : SessionValue Nat) (fn3Id serId compId : Nat) (hp : HolderHeap) :
    let initJh : Jvm.JvmHeap HolderExt :=
      { statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
          .ext (.companion "SessionValueHolderImpl$Companion"))] }
    let initState : State Nat := ⟨upVal.sessionId, upVal, hp.nextRandomUuid, none⟩
    let updatedState := SessionValue.stepSetValueFromUpstream initState upVal (advanceUuid hp.nextRandomUuid)
    ∃ holderAddr stateAddr fnAddr endSt,
      Jvm.runJvmRes holderHooks3 260 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)]
          { hp with
            rememberedList := none
            rememberedHolder := none
            composerChanged := true
            composerRemembered := [] }
          initJh) =
        some (.heapRef holderAddr, endSt) ∧
      getField? endSt.jvmHeap holderAddr "state$delegate" = some (.ext (.mutableStateRef stateAddr)) ∧
      getField? endSt.jvmHeap stateAddr "value" = some (.ext (.st updatedState)) ∧
      getField? endSt.jvmHeap holderAddr "setUpstreamSessionValue$delegate" = some (.ext (.mutableStateRef fnAddr)) ∧
      getField? endSt.jvmHeap fnAddr "value" =
        some (.ext (.lambda enqueueLambdaTag (.listRef hp.nextListId) 2)) ∧
      endSt.heap.nextListId = hp.nextListId + 1 ∧
      endSt.heap.launchedEffectKey = some updatedState.info.localSessionId ∧
      endSt.heap.launchedEffectBlock? = some (hp.nextListId, .heapAddr holderAddr, fn3Id) := by
  intro initJh initState updatedState
  let lid := hp.nextListId
  let hp0 : HolderHeap :=
    { hp with
      rememberedList := none
      rememberedHolder := none
      composerChanged := true
      composerRemembered := [] }
  let hp138 : HolderHeap :=
    { hp0 with
      nextListId := lid + 1
      composerUpdated := some (.ext (.lambda enqueueLambdaTag (.listRef lid) 2)) }
  let stk138 : List HVal :=
    [.i32 0, .ext (.composer compId), .ext (.kSerializer serId),
     .ext (.lambda enqueueLambdaTag (.listRef lid) 2), .ext (.sv upVal)]
  have h0to138 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 127) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)] hp0 initJh) =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncInitPre138Heap, hp138⟩ := by
    intro k
    have hPre :
        ∃ locs138 : Nat → HVal,
          Jvm.runJvmRes holderHooks3 (k + 127) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
            (initHolderJvmState
              [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
               (3, .ext (.composer compId)), (4, .i32 0)] hp0 initJh) =
            Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
              ⟨138, stk138, locs138, mkAsyncInitPre138Heap, hp138⟩ ∧
          locs138 = asyncLocals138 upVal fn3Id serId compId lid := by
      refine ⟨_, rfl, ?_⟩
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
      | n + 19 =>
        simp [initHolderJvmState, Jvm.initJvmState, setLocal, asyncLocals138]
    obtain ⟨locs138, hrun, hloc⟩ := hPre
    rw [hloc] at hrun
    exact hrun
  obtain ⟨endInner, hInnerRun, hInnerJh, hInnerHp⟩ :=
    rememberSessionValueHolder_1_init_for_async upVal lid serId compId hp138
  let hp139 : HolderHeap :=
    { hp138 with
      nextRandomUuid := advanceUuid (advanceUuid hp.nextRandomUuid)
      composerUpdated := some (.ext (.lambda
        "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
        (.svAndListLambda upVal enqueueLambdaTag lid) 0)) }
  have h138to139 :
      Jvm.runJvmRes holderHooks3 133 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncInitPre138Heap, hp138⟩ =
      Jvm.runJvmRes holderHooks3 132 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨139, [.heapRef 4], asyncLocals138 upVal fn3Id serId compId lid,
         mkAsyncInitPost138Heap updatedState lid serId, hp139⟩ := by
    have hstep :
        Jvm.stepInstr holderHooks3
          (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberSessionValueHolder"
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
          ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncInitPre138Heap, hp138⟩ =
        .inl (some ⟨139, [.heapRef 4], asyncLocals138 upVal fn3Id serId compId lid,
          mkAsyncInitPost138Heap updatedState lid serId, hp139⟩) := by
      have hStepEq := stepInstr_mkHolderHooksDepth_rememberSessionValueHolder holderResolveProg 2 260
        ⟨138, stk138, asyncLocals138 upVal fn3Id serId compId lid, mkAsyncInitPre138Heap, hp138⟩
        (.ext (.sv upVal)) (.ext (.lambda enqueueLambdaTag (.listRef lid) 2))
        (.ext (.kSerializer serId)) (.ext (.composer compId)) (.i32 0) [] rfl
      rw [show holderHooks3 = mkHolderHooksDepth holderResolveProg 3 260 from rfl,
          hStepEq, runResolvedSub_some rfl hInnerRun, hInnerJh, hInnerHp]
      rfl
    rw [Jvm.runJvmRes_nonbranch holderHooks3 132 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog _ _ rfl rfl,
        hstep]
  let key : Uuid := updatedState.info.localSessionId
  let postJh := mkAsyncInitPost138Heap updatedState lid serId
  let locs143 : Nat → HVal := setLocal (asyncLocals138 upVal fn3Id serId compId lid) 6 (.heapRef 4)
  have h139to143 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 4) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨139, [.heapRef 4], asyncLocals138 upVal fn3Id serId compId lid, postJh, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨143, [.ext (.uuid key)], locs143, postJh, hp139⟩ := fun _ => rfl
  let locs166 : Nat → HVal := setLocal locs143 8 (.ext (.composer compId))
  have h143to155 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 12) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨143, [.ext (.uuid key)], locs143, postJh, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨155, [.bool true, .bool true, .ext (.uuid key)], locs166, postJh, hp139⟩ := fun _ => rfl
  have h155to166 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 11) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨155, [.bool true, .bool true, .ext (.uuid key)], locs166, postJh, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨166, [.bool true, .i32 1, .ext (.uuid key)], locs166, postJh, hp139⟩ := fun _ => rfl
  let locs185 : Nat → HVal :=
    setLocal (setLocal (setLocal (setLocal locs166 9 (.i32 1))
      10 (.i32 0)) 11 (.ext .composerEmpty)) 12 (.i32 0)
  have h166to185 : ∀ k,
      Jvm.runJvmRes holderHooks3 (k + 13) SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨166, [.bool true, .i32 1, .ext (.uuid key)], locs166, postJh, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        ⟨185, [.i32 1, .ext (.uuid key)], locs185, postJh, hp139⟩ := fun _ => rfl
  rw [h0to138 133, h138to139, h139to143 128, h143to155 116, h155to166 105, h166to185 92]
  exact ⟨4, 6, 7, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem rememberAsyncSessionValueHolder_reified_equiv
    (upVal : SessionValue Nat) (oldFnId fn3Id compId lid : Nat) (s : State Nat) (hp : HolderHeap) :
    let updatedState := SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid
    ∃ endSt,
      Jvm.runJvmRes holderHooks4 60 SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.composer compId)), (3, .i32 0)]
          { hp with
            rememberedList := some lid
            rememberedHolder := some (.heapRef 0)
            composerChanged := true
            composerRemembered := [] }
          (mkHolderHeap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st updatedState)) ∧
      endSt.heap.launchedEffectKey = some updatedState.info.localSessionId ∧
      endSt.heap.launchedEffectBlock? = some (lid, .heapAddr 0, fn3Id) := by
  intro updatedState
  let hp0 : HolderHeap :=
    { hp with
      rememberedList := some lid
      rememberedHolder := some (.heapRef 0)
      composerChanged := true
      composerRemembered := [] }
  let st0 := initHolderJvmState
    [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.composer compId)), (3, .i32 0)]
    hp0 (mkHolderHeap s oldFnId)
  have h0to12 : ∀ k,
      Jvm.runJvmRes holderHooks4 (k + 12) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog st0 =
      Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with pc := 12, locals := setLocal st0.locals 4 (.i32 0), stack := [] } :=
    fun _ => rfl
  have h12to21 : ∀ k,
      Jvm.runJvmRes holderHooks4 (k + 9) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with pc := 12, locals := setLocal st0.locals 4 (.i32 0), stack := [] } =
      Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 21
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } :=
    fun _ => rfl
  have h21to29 : ∀ k,
      Jvm.runJvmRes holderHooks4 (k + 8) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 21
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } =
      Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 29
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.i32 0, .ext (.composer compId), .ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } :=
    fun _ => rfl
  obtain ⟨endInner, hInnerRun, hInnerF1, _, hInnerKey, hInnerBlk, _⟩ :=
    rememberAsyncSessionValueHolder_1_equiv upVal oldFnId fn3Id 0 compId lid s hp
  have h29to30 : ∀ k,
      Jvm.runJvmRes holderHooks4 (k + 1) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 29
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.i32 0, .ext (.composer compId), .ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } =
      Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 30
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.heapRef 0]
          jvmHeap := endInner.jvmHeap
          heap := endInner.heap } := by
    intro k
    have hstep :
        Jvm.stepInstr holderHooks4
          (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberAsyncSessionValueHolder"
            "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function3;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
          { st0 with
            pc := 29
            locals := setLocal st0.locals 4 (.i32 0)
            stack := [.i32 0, .ext (.composer compId), .ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] } =
        .inl (some { st0 with
          pc := 30
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.heapRef 0]
          jvmHeap := endInner.jvmHeap
          heap := endInner.heap }) := by
      let st29 : HState :=
        { st0 with
          pc := 29
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.i32 0, .ext (.composer compId), .ext (.kSerializer 0), .ext (.fn3 fn3Id), .ext (.sv upVal)] }
      have hStepEq := stepInstr_mkHolderHooksDepth_rememberAsyncSessionValueHolder holderResolveProg 3 260
        st29 (.ext (.sv upVal)) (.ext (.fn3 fn3Id)) (.ext (.kSerializer 0)) (.ext (.composer compId)) (.i32 0) [] rfl
      have hInnerRun' :
          Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 3 260) 260
            SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
            (initHolderJvmState
              [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer 0)),
               (3, .ext (.composer compId)), (4, .i32 0)] st29.heap st29.jvmHeap) =
          some (.heapRef 0, endInner) := hInnerRun
      change Jvm.stepInstr (mkHolderHooksDepth holderResolveProg 4 260) _ st29 = _
      rw [hStepEq, runResolvedSub_some rfl hInnerRun']
      rfl
    rw [Jvm.runJvmRes_nonbranch holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog _ _ rfl rfl,
        hstep]
  have h30toEnd :
      Jvm.runJvmRes holderHooks4 30 SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
        { st0 with
          pc := 30
          locals := setLocal st0.locals 4 (.i32 0)
          stack := [.heapRef 0]
          jvmHeap := endInner.jvmHeap
          heap := endInner.heap } =
      some (.heapRef 0, { st0 with
        pc := 34
        locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
        stack := [.heapRef 0]
        jvmHeap := endInner.jvmHeap
        heap := endInner.heap }) := by
    have h30_32 : ∀ k,
        Jvm.runJvmRes holderHooks4 (k + 2) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 30
            locals := setLocal st0.locals 4 (.i32 0)
            stack := [.heapRef 0]
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } =
        Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 32
            locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
            stack := [.ext (.composer compId)]
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } := fun _ => rfl
    have h32_33 : ∀ k,
        Jvm.runJvmRes holderHooks4 (k + 1) SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 32
            locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
            stack := [.ext (.composer compId)]
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } =
        Jvm.runJvmRes holderHooks4 k SessionValueHolderKt_rememberAsyncSessionValueHolder_prog
          { st0 with
            pc := 33
            locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
            stack := []
            jvmHeap := endInner.jvmHeap
            heap := endInner.heap } := fun _ => rfl
    rw [h30_32 28, h32_33 27]; rfl
  refine ⟨{ st0 with
      pc := 34
      locals := setLocal (setLocal st0.locals 4 (.i32 0)) 5 (.heapRef 0)
      stack := [.heapRef 0]
      jvmHeap := endInner.jvmHeap
      heap := endInner.heap }, ?_, hInnerF1, hInnerKey, hInnerBlk⟩
  rw [h0to12 48, h12to21 39, h21to29 31, h29to30 30, h30toEnd]

/-! ### Recomposition cache-hit for `rememberAsyncSessionValueHolder` -/

abbrev asyncBlockCls : String :=
  "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1"

abbrev asyncPredCls : String :=
  "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2"

private theorem runJvmRes_step_inl {hooks : Jvm.JvmHooks HolderExt HolderHeap} {fuel : Nat}
    {prog : List JvmInstr} {st st' : HState} {instr : JvmInstr}
    (hinstr : prog[st.pc]? = some instr)
    (hnb : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hinstr hnb, hstep]

private theorem holder_iteZero {d sf : Nat} (v : HVal) (t e : Option HVal) :
    (mkHolderHooksDepth holderResolveProg d sf).iteZero? v t e =
    match (mkHolderHooksDepth holderResolveProg d sf).isZero? v with
    | some true => t | some false => e | none => none := by
  have h0 : holderBaseHooks.iteZero? v t e =
      match holderBaseHooks.isZero? v with | some true => t | some false => e | none => none := by
    cases v with
    | i32 x =>
      change Jvm.defaultIteVal (x == 0) t e = (match some (x == 0) with | some true => t | some false => e | none => none)
      rw [Jvm.defaultIteVal_eq_if]; cases x == 0 <;> rfl
    | bool b => cases b <;> exact Jvm.defaultIteVal_eq_if _ t e
    | _ => rfl
  cases d <;> exact h0

private theorem holder_iteNonZero {d sf : Nat} (v : HVal) (t e : Option HVal) :
    (mkHolderHooksDepth holderResolveProg d sf).iteNonZero? v t e =
    match (mkHolderHooksDepth holderResolveProg d sf).isZero? v with
    | some true => e | some false => t | none => none := by
  have h0 : holderBaseHooks.iteNonZero? v t e =
      match holderBaseHooks.isZero? v with | some true => e | some false => t | none => none := by
    cases v with
    | i32 x =>
      change Jvm.defaultIteVal (!(x == 0)) t e = (match some (x == 0) with | some true => e | some false => t | none => none)
      rw [Jvm.defaultIteVal_eq_if]; cases x == 0 <;> rfl
    | bool b => cases b <;> exact Jvm.defaultIteVal_eq_if _ t e
    | _ => rfl
  cases d <;> exact h0

/-- Verifies the Compose recomposition cache-hit path for `rememberAsyncSessionValueHolder`:
with all 4 Composer slots pre-populated (list init lambda, enqueue lambda, holder init lambda,
and cached `$1$1` coroutine block `.heapRef 3`) and `composerChanged = false`, zero
`updateRememberedValue` writes occur (`composerUpdated = none`), all 4 slots are consumed
(`composerRemembered = []`), and `LaunchedEffect` receives the cached coroutine block. -/
theorem rememberAsyncSessionValueHolder_1_cache_hit_equiv
    (upVal : SessionValue Nat) (oldFnId fn3Id serId compId lid : Nat) (s : State Nat) (hp : HolderHeap) :
    let updatedState := SessionValue.stepSetValueFromUpstream s upVal hp.nextRandomUuid
    let hInit : Jvm.JvmHeap HolderExt :=
      { objects := #[
          .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
            [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
          .instance "MutableState" [("value", .ext (.st s))],
          .instance "MutableState" [("value", .ext (.fn2 oldFnId))],
          .instance asyncBlockCls
            [("label", .i32 0), ("$updateList", .ext (.mutableListRef lid)),
             ("$sessionValueHolder", .heapRef 0), ("$setUpstreamSessionValue", .ext (.fn3 fn3Id))]
        ],
        statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
          .ext (.companion "SessionValueHolderImpl$Companion"))] }
    let hp0 : HolderHeap :=
      { hp with
        rememberedList := some lid
        rememberedHolder := some (.heapRef 0)
        composerChanged := false
        composerUpdated := none
        composerRemembered := [
          .ext (.lambda initListLambdaTag .none 0),
          .ext (.lambda enqueueLambdaTag (.listRef lid) 2),
          .ext (.lambda
            "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
            (.svAndListLambda upVal enqueueLambdaTag lid) 0),
          .heapRef 3
        ] }
    ∃ endSt,
      Jvm.runJvmRes holderHooks3 260 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
           (3, .ext (.composer compId)), (4, .i32 0)] hp0 hInit) =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st updatedState)) ∧
      endSt.heap.composerUpdated = none ∧
      endSt.heap.composerRemembered = [] ∧
      endSt.heap.launchedEffectKey = some updatedState.info.localSessionId ∧
      endSt.heap.launchedEffectBlock? = some (lid, .heapAddr 0, fn3Id) := by
  intro updatedState hInit hp0
  let p := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_prog
  let st0 := initHolderJvmState
    [(0, .ext (.sv upVal)), (1, .ext (.fn3 fn3Id)), (2, .ext (.kSerializer serId)),
     (3, .ext (.composer compId)), (4, .i32 0)] hp0 hInit
  let jh138 : Jvm.JvmHeap HolderExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
          [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
        .instance "MutableState" [("value", .ext (.st s))],
        .instance "MutableState" [("value", .ext (.fn2 oldFnId))],
        .instance asyncBlockCls
          [("label", .i32 0), ("$updateList", .ext (.mutableListRef lid)),
           ("$sessionValueHolder", .heapRef 0), ("$setUpstreamSessionValue", .ext (.fn3 fn3Id))],
        .objArray "java/lang/Object" #[],
        .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" []
      ],
      statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
        .ext (.companion "SessionValueHolderImpl$Companion"))] }
  let hp138 : HolderHeap :=
    { hp0 with
      composerRemembered := [
        .ext (.lambda
          "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
          (.svAndListLambda upVal enqueueLambdaTag lid) 0),
        .heapRef 3
      ] }
  let stk138 : List HVal :=
    [.i32 0, .ext (.composer compId), .ext (.kSerializer serId),
     .ext (.lambda enqueueLambdaTag (.listRef lid) 2), .ext (.sv upVal)]
  let locs138 : Nat → HVal := fun i =>
    match i with
    | 0 => .ext (.sv upVal)
    | 1 => .ext (.fn3 fn3Id)
    | 2 => .ext (.kSerializer serId)
    | 3 => .ext (.composer compId)
    | 4 => .i32 0
    | 5 => .ext (.mutableListRef lid)
    | 6 => .ext (.lambda initListLambdaTag .none 0)
    | 7 => .ext (.lambda enqueueLambdaTag (.listRef lid) 2)
    | 8 => .ext (.composer compId)
    | 9 => .bool false
    | 10 => .i32 0
    | 11 => .ext (.lambda enqueueLambdaTag (.listRef lid) 2)
    | 12 => .i32 0
    | _ => .i32 0
  have h0to138 : ∀ k, Jvm.runJvmRes holderHooks3 (k + 103) p st0 =
      Jvm.runJvmRes holderHooks3 k p ⟨138, stk138, locs138, jh138, hp138⟩ := by
    intro k
    have hPre : ∃ l : Nat → HVal,
        Jvm.runJvmRes holderHooks3 (k + 103) p st0 =
          Jvm.runJvmRes holderHooks3 k p ⟨138, stk138, l, jh138, hp138⟩ ∧
        l = locs138 := by
      refine ⟨_, rfl, ?_⟩
      funext i
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | n + 13 => simp [st0, initHolderJvmState, Jvm.initJvmState, setLocal, locs138]
    obtain ⟨l, hrun, hl⟩ := hPre
    rw [hl] at hrun
    exact hrun
  let jh139 : Jvm.JvmHeap HolderExt :=
    { objects := #[
        .instance "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl"
          [("state$delegate", .ext (.mutableStateRef 1)), ("setUpstreamSessionValue$delegate", .ext (.mutableStateRef 2))],
        .instance "MutableState" [("value", .ext (.st updatedState))],
        .instance "MutableState" [("value", .ext (.lambda enqueueLambdaTag (.listRef lid) 2))],
        .instance asyncBlockCls
          [("label", .i32 0), ("$updateList", .ext (.mutableListRef lid)),
           ("$sessionValueHolder", .heapRef 0), ("$setUpstreamSessionValue", .ext (.fn3 fn3Id))],
        .objArray "java/lang/Object" #[],
        .instance "androidx/savedstate/compose/serialization/serializers/SnapshotStateListSerializer" [],
        .objArray "java/lang/Object" #[],
        .instance
          "com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion$serializer$$inlined$SurrogatingSerializer$1"
          [("descriptor", .ext (.serialDescriptor "com.alexvanyo.composelife.sessionvalue")),
           ("$convertToSurrogate", .ext (.lambda "SessionValueHolderImpl$Companion$serializer$1" .none 1)),
           ("$convertFromSurrogate", .ext (.lambda
             "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Companion.serializer$lambda$0:(Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl$Surrogate;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
             (.listLambda enqueueLambdaTag lid) 1)),
           ("$surrogateSerializer", .ext (.kSerializer (serId + 2)))]
      ],
      statics := [("com/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl", "Companion",
        .ext (.companion "SessionValueHolderImpl$Companion"))] }
  let hp139 : HolderHeap :=
    { hp138 with
      nextRandomUuid := advanceUuid hp.nextRandomUuid
      composerRemembered := [.heapRef 3] }
  have hInner : ∃ endInner,
      Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 260) 260
        SessionValueHolderKt_rememberSessionValueHolder_1_prog
        (initHolderJvmState
          [(0, .ext (.sv upVal)), (1, .ext (.lambda enqueueLambdaTag (.listRef lid) 2)),
           (2, .ext (.kSerializer serId)), (3, .ext (.composer compId)), (4, .i32 0)]
          hp138 jh138) =
        some (.heapRef 0, endInner) ∧
      endInner.jvmHeap = jh139 ∧ endInner.heap = hp139 := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endInner, hInnerRun, hInnerJh, hInnerHp⟩ := hInner
  have hStep138 : Jvm.stepInstr holderHooks3
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "rememberSessionValueHolder"
        "(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;Lkotlinx/serialization/KSerializer;Landroidx/compose/runtime/Composer;I)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;")
      ⟨138, stk138, locs138, jh138, hp138⟩ =
      .inl (some ⟨139, [.heapRef 0], locs138, jh139, hp139⟩) := by
    have hStepEq := stepInstr_mkHolderHooksDepth_rememberSessionValueHolder holderResolveProg 2 260
      ⟨138, stk138, locs138, jh138, hp138⟩
      (.ext (.sv upVal)) (.ext (.lambda enqueueLambdaTag (.listRef lid) 2))
      (.ext (.kSerializer serId)) (.ext (.composer compId)) (.i32 0) [] rfl
    rw [show holderHooks3 = mkHolderHooksDepth holderResolveProg 3 260 from rfl,
        hStepEq, runResolvedSub_some rfl hInnerRun, hInnerJh, hInnerHp]
    rfl
  let key : Uuid := updatedState.info.localSessionId
  let locs143 : Nat → HVal := setLocal locs138 6 (.heapRef 0)
  have h139to143 : ∀ k, Jvm.runJvmRes holderHooks3 (k + 4) p ⟨139, [.heapRef 0], locs138, jh139, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k p ⟨143, [.ext (.uuid key)], locs143, jh139, hp139⟩ := fun _ => rfl
  let locs155 : Nat → HVal := setLocal locs143 8 (.ext (.composer compId))
  let locs180 : Nat → HVal := setLocal (setLocal locs155 9 (.i32 0)) 10 (.i32 0)
  have h143to155 : ∀ k, Jvm.runJvmRes holderHooks3 (k + 12) p ⟨143, [.ext (.uuid key)], locs143, jh139, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k p ⟨155, [.bool false, .bool false, .ext (.uuid key)], locs155, jh139, hp139⟩ :=
    fun _ => rfl
  have h155to166 : ∀ k, Jvm.runJvmRes holderHooks3 (k + 11) p
        ⟨155, [.bool false, .bool false, .ext (.uuid key)], locs155, jh139, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k p ⟨166, [.bool false, .i32 0, .ext (.uuid key)], locs155, jh139, hp139⟩ :=
    fun _ => rfl
  have h166to180 : ∀ k, Jvm.runJvmRes holderHooks3 (k + 12) p
        ⟨166, [.bool false, .i32 0, .ext (.uuid key)], locs155, jh139, hp139⟩ =
      Jvm.runJvmRes holderHooks3 k p ⟨180, [.ext (.composer compId), .ext (.uuid key)], locs180, jh139, hp139⟩ :=
    fun _ => rfl
  have hTailAll : ∃ endSt,
      Jvm.runJvmRes holderHooks3 117 p ⟨180, [.ext (.composer compId), .ext (.uuid key)], locs180, jh139, hp139⟩ =
        some (.heapRef 0, endSt) ∧
      getField? endSt.jvmHeap 1 "value" = some (.ext (.st updatedState)) ∧
      endSt.heap.composerUpdated = none ∧
      endSt.heap.composerRemembered = [] ∧
      endSt.heap.launchedEffectKey = some updatedState.info.localSessionId ∧
      endSt.heap.launchedEffectBlock? = some (lid, .heapAddr 0, fn3Id) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨endSt, hTail, h1, h2, h3, h4, h5⟩ := hTailAll
  refine ⟨endSt, ?_, h1, h2, h3, h4, h5⟩
  rw [h0to138 157, runJvmRes_step_inl rfl rfl hStep138, h139to143 152,
      h143to155 140, h155to166 129, h166to180 117]
  exact hTail

/-! ### Lifted coroutine state machine proofs for `rememberAsyncSessionValueHolder$1$1` & `$1$1$2` -/

private theorem asyncSetUpdateQueue_self (hp : HolderHeap) (id : Nat)
    (q : List (SessionValue Nat × SessionValue Nat)) :
    (setUpdateQueue hp id q).updateQueues id = q := by
  simp [setUpdateQueue]

def mkAsyncBlockHeap (lid holderId fn3Id : Nat) (label : UInt32) : Jvm.JvmHeap HolderExt :=
  { objects := #[
      .instance asyncBlockCls
        [("label", .i32 label), ("L$0", .null), ("L$1", .null),
         ("$updateList", .ext (.mutableListRef lid)),
         ("$sessionValueHolder", .ext (.holderRef holderId)),
         ("$setUpstreamSessionValue", .ext (.fn3 fn3Id))]
    ] }

theorem asyncEffectBlock_init_equiv (lid holderId fn3Id : Nat) (hp : HolderHeap) :
    let jh0 : Jvm.JvmHeap HolderExt := { objects := #[.instance asyncBlockCls []] }
    ∃ endSt,
      Jvm.runJvmRes holderBaseHooks 20 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_init_prog
        (initHolderJvmState
          [(0, .heapRef 0), (1, .ext (.mutableListRef lid)), (2, .ext (.holderRef holderId)),
           (3, .ext (.fn3 fn3Id)), (4, .null)] hp jh0) =
        some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "$updateList" = some (.ext (.mutableListRef lid)) ∧
      getField? endSt.jvmHeap 0 "$sessionValueHolder" = some (.ext (.holderRef holderId)) ∧
      getField? endSt.jvmHeap 0 "$setUpstreamSessionValue" = some (.ext (.fn3 fn3Id)) ∧
      getField? endSt.jvmHeap 0 "label" = some (.i32 0) := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem asyncEffectBlock_create_equiv (lid holderId fn3Id : Nat) (hp : HolderHeap) :
    ∃ newAddr endSt,
      Jvm.runJvmRes holderHooks 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_create_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .null)] hp
          (mkAsyncBlockHeap lid holderId fn3Id 0)) =
        some (.heapRef newAddr, endSt) ∧
      getField? endSt.jvmHeap newAddr "$updateList" = some (.ext (.mutableListRef lid)) ∧
      getField? endSt.jvmHeap newAddr "$sessionValueHolder" = some (.ext (.holderRef holderId)) ∧
      getField? endSt.jvmHeap newAddr "$setUpstreamSessionValue" = some (.ext (.fn3 fn3Id)) ∧
      getField? endSt.jvmHeap newAddr "label" = some (.i32 0) := by
  exact ⟨1, _, rfl, rfl, rfl, rfl, rfl⟩

private theorem setUpdateQueue_eq_self {hp : HolderHeap} {lid : Nat}
    {q : List (SessionValue Nat × SessionValue Nat)} (hq : hp.updateQueues lid = q) :
    setUpdateQueue hp lid q = hp := by
  cases hp
  simp only [setUpdateQueue, HolderHeap.mk.injEq, true_and, and_true]
  funext k
  by_cases hk : (k == lid) = true
  · simp only [hk, ↓reduceIte]; have hkl : k = lid := eq_of_beq hk; subst hkl; exact hq.symm
  · simp [hk]

private theorem step_isEmpty_d {d sf pc lid : Nat} {rest : List HVal} {locs : Nat → HVal}
    {jh : Jvm.JvmHeap HolderExt} {hp : HolderHeap} {q : List (SessionValue Nat × SessionValue Nat)}
    (hq : hp.updateQueues lid = q) :
    Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf)
      (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
      ⟨pc, .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .bool q.isEmpty :: rest, locs, jh, hp⟩) := by
  cases d
  · change Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.bool (hp.updateQueues lid).isEmpty :: rest) locs jh hp)) = _; rw [hq]
  · change Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.bool (hp.updateQueues lid).isEmpty :: rest) locs jh hp)) = _; rw [hq]

private theorem step_first_d {d sf pc lid : Nat} {rest : List HVal} {locs : Nat → HVal}
    {jh : Jvm.JvmHeap HolderExt} {hp : HolderHeap}
    {a b : SessionValue Nat} {tl : List (SessionValue Nat × SessionValue Nat)}
    (hq : hp.updateQueues lid = (a, b) :: tl) :
    Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf)
      (.invokestatic "kotlin/collections/CollectionsKt" "first" "(Ljava/util/List;)Ljava/lang/Object;")
      ⟨pc, .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .pair (.ext (HolderExt.sv a)) (.ext (HolderExt.sv b)) :: rest, locs, jh, hp⟩) := by
  cases d
  · change (match hp.updateQueues lid with
      | (x, y) :: _ => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) :: rest) locs jh hp))
      | [] => Sum.inr none) = _
    rw [hq]
  · change (match hp.updateQueues lid with
      | (x, y) :: _ => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) :: rest) locs jh hp))
      | [] => Sum.inr none) = _
    rw [hq]

private theorem step_removeFirst_d {d sf pc lid : Nat} {rest : List HVal} {locs : Nat → HVal}
    {jh : Jvm.JvmHeap HolderExt} {hp : HolderHeap}
    {a b : SessionValue Nat} {tl : List (SessionValue Nat × SessionValue Nat)}
    (hq : hp.updateQueues lid = (a, b) :: tl) :
    Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf)
      (.invokestatic "kotlin/collections/CollectionsKt" "removeFirst" "(Ljava/util/List;)Ljava/lang/Object;")
      ⟨pc, .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, .pair (.ext (HolderExt.sv a)) (.ext (HolderExt.sv b)) :: rest, locs, jh, setUpdateQueue hp lid tl⟩) := by
  cases d
  · change (match hp.updateQueues lid with
      | (x, y) :: t => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) :: rest) locs jh (setUpdateQueue hp lid t)))
      | [] => Sum.inr none) = _
    rw [hq]
  · change (match hp.updateQueues lid with
      | (x, y) :: t => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) :: rest) locs jh (setUpdateQueue hp lid t)))
      | [] => Sum.inr none) = _
    rw [hq]

private theorem step_firstOrNull_d {d sf pc lid : Nat} {rest : List HVal} {locs : Nat → HVal}
    {jh : Jvm.JvmHeap HolderExt} {hp : HolderHeap} {q : List (SessionValue Nat × SessionValue Nat)}
    (hq : hp.updateQueues lid = q) :
    Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf)
      (.invokestatic "kotlin/collections/CollectionsKt" "firstOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      ⟨pc, .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, (match q with | (x, y) :: _ => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | [] => .null) :: rest,
      locs, jh, hp⟩) := by
  have h1 : ∀ q' : List (SessionValue Nat × SessionValue Nat), q' = q →
      (match q' with | (x, y) :: _ => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | [] => .null : HVal) =
      (match q with | (x, y) :: _ => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | [] => .null) := by
    intro q' h; subst h; cases q' <;> rfl
  cases d
  · change Sum.inl (some (Jvm.JvmState.mk (pc + 1)
      ((match hp.updateQueues lid with | (x, y) :: _ => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | [] => .null) :: rest)
      locs jh hp)) = _
    rw [h1 _ hq]
  · change Sum.inl (some (Jvm.JvmState.mk (pc + 1)
      ((match hp.updateQueues lid with | (x, y) :: _ => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | [] => .null) :: rest)
      locs jh hp)) = _
    rw [h1 _ hq]

private theorem step_lastOrNull_d {d sf pc lid : Nat} {rest : List HVal} {locs : Nat → HVal}
    {jh : Jvm.JvmHeap HolderExt} {hp : HolderHeap} {q : List (SessionValue Nat × SessionValue Nat)}
    (hq : hp.updateQueues lid = q) :
    Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf)
      (.invokestatic "kotlin/collections/CollectionsKt" "lastOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      ⟨pc, .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ =
    Sum.inl (some ⟨pc + 1, (match q.getLast? with | some (x, y) => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | none => .null) :: rest,
      locs, jh, hp⟩) := by
  have h1 : ∀ q' : List (SessionValue Nat × SessionValue Nat), q' = q →
      (match q'.getLast? with | some (x, y) => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | none => .null : HVal) =
      (match q.getLast? with | some (x, y) => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | none => .null) := by
    rintro _ rfl; rfl
  cases d
  · change Sum.inl (some (Jvm.JvmState.mk (pc + 1)
      ((match (hp.updateQueues lid).getLast? with | some (x, y) => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | none => .null) :: rest)
      locs jh hp)) = _
    rw [h1 _ hq]
  · change Sum.inl (some (Jvm.JvmState.mk (pc + 1)
      ((match (hp.updateQueues lid).getLast? with | some (x, y) => .pair (.ext (HolderExt.sv x)) (.ext (HolderExt.sv y)) | none => .null) :: rest)
      locs jh hp)) = _
    rw [h1 _ hq]

private theorem step_removeStaleUpdates_d2 {pc lid : Nat} {info : LocalSessionInfo}
    {rest : List HVal} {locs : Nat → HVal} {jh : Jvm.JvmHeap HolderExt} {hp : HolderHeap}
    (hrem : ∃ endRem,
      Jvm.runJvmRes holderHooks 60 SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))] hp jh) =
        some (.unit, endRem) ∧
      endRem.jvmHeap = jh ∧
      endRem.heap = setUpdateQueue hp lid (removeStaleUpdates info (hp.updateQueues lid))) :
    Jvm.stepInstr holderHooks2
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "removeStaleUpdates"
        "(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V")
      ⟨pc, .ext (.info info) :: .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, rest, locs, jh,
      setUpdateQueue hp lid (removeStaleUpdates info (hp.updateQueues lid))⟩) := by
  obtain ⟨endRem, hrun, hjh, hhp⟩ := hrem
  have hsub : Jvm.stepInstr holderHooks2
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "removeStaleUpdates"
        "(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V")
      ⟨pc, .ext (.info info) :: .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ =
      runResolvedSub holderHooks 60 holderResolveProg
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.removeStaleUpdates:(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V"
        [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))]
        ⟨pc, .ext (.info info) :: .ext (.mutableListRef lid) :: rest, locs, jh, hp⟩ rest false := rfl
  rw [hsub, runResolvedSub_some rfl hrun, hjh, hhp]
  rfl

private theorem removeStaleUpdates_holderHooks_empty (lid : Nat) (info : LocalSessionInfo)
    (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt) (hq : hp.updateQueues lid = []) :
    ∃ endRem,
      Jvm.runJvmRes holderHooks 60 SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))] hp jh) =
        some (.unit, endRem) ∧
      endRem.jvmHeap = jh ∧
      endRem.heap = setUpdateQueue hp lid [] := by
  let st0 := initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))] hp jh
  have h1 : Jvm.runJvmRes holderHooks 60 SessionValueHolderKt_removeStaleUpdates_prog st0 =
      Jvm.runJvmRes holderHooks 52 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 8, stack := [.ext (.mutableListRef lid)] } := rfl
  have hs8 : Jvm.stepInstr holderHooks (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
      { st0 with pc := 8, stack := [.ext (.mutableListRef lid)] } =
      .inl (some { st0 with pc := 9, stack := [.bool true] }) :=
    step_isEmpty_d (d := 1) (sf := 60) hq
  have hEnd : ∃ endRem,
      Jvm.runJvmRes holderHooks 51 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 9, stack := [.bool true] } = some (.unit, endRem) ∧
      endRem.jvmHeap = jh ∧ endRem.heap = hp := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endRem, hTail, hJh, hHp⟩ := hEnd
  refine ⟨endRem, ?_, hJh, hHp.trans (setUpdateQueue_eq_self hq).symm⟩
  rw [h1, runJvmRes_step_inl rfl rfl hs8]
  exact hTail

private theorem removeStaleUpdates_holderHooks_fresh (lid : Nat) (info : LocalSessionInfo)
    (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt) (a b : SessionValue Nat)
    (tl : List (SessionValue Nat × SessionValue Nat))
    (hq : hp.updateQueues lid = (a, b) :: tl)
    (hFresh : info.isCurrentSessionUpdate b = true) :
    ∃ endRem,
      Jvm.runJvmRes holderHooks 60 SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))] hp jh) =
        some (.unit, endRem) ∧
      endRem.jvmHeap = jh ∧
      endRem.heap = setUpdateQueue hp lid ((a, b) :: tl) := by
  let st0 := initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))] hp jh
  have h1 : Jvm.runJvmRes holderHooks 60 SessionValueHolderKt_removeStaleUpdates_prog st0 =
      Jvm.runJvmRes holderHooks 52 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 8, stack := [.ext (.mutableListRef lid)] } := rfl
  have hs8 : Jvm.stepInstr holderHooks (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
      { st0 with pc := 8, stack := [.ext (.mutableListRef lid)] } =
      .inl (some { st0 with pc := 9, stack := [.bool false] }) :=
    step_isEmpty_d (d := 1) (sf := 60) hq
  have h9to16 :
      Jvm.runJvmRes holderHooks 51 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 9, stack := [.bool false] } =
      Jvm.runJvmRes holderHooks 45 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 16, stack := [.ext (.mutableListRef lid), .ext (.info info)] } := rfl
  have hs16 : Jvm.stepInstr holderHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "first" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 16, stack := [.ext (.mutableListRef lid), .ext (.info info)] } =
      .inl (some { st0 with pc := 17, stack := [.pair (.ext (.sv a)) (.ext (.sv b)), .ext (.info info)] }) :=
    step_first_d (d := 1) (sf := 60) hq
  have h17to21 :
      Jvm.runJvmRes holderHooks 44 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 17, stack := [.pair (.ext (.sv a)) (.ext (.sv b)), .ext (.info info)] } =
      Jvm.runJvmRes holderHooks 40 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 21, stack := [.bool (info.isCurrentSessionUpdate b)] } := rfl
  have hEnd : ∃ endRem,
      Jvm.runJvmRes holderHooks 40 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 21, stack := [.bool true] } = some (.unit, endRem) ∧
      endRem.jvmHeap = jh ∧ endRem.heap = hp := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endRem, hTail, hJh, hHp⟩ := hEnd
  refine ⟨endRem, ?_, hJh, hHp.trans (setUpdateQueue_eq_self hq).symm⟩
  rw [h1, runJvmRes_step_inl rfl rfl hs8, h9to16,
      runJvmRes_step_inl rfl rfl hs16, h17to21, hFresh]
  exact hTail

private theorem removeStaleUpdates_holderHooks_stale1 (lid : Nat) (info : LocalSessionInfo)
    (hp : HolderHeap) (jh : Jvm.JvmHeap HolderExt) (sa sb a b : SessionValue Nat)
    (tl : List (SessionValue Nat × SessionValue Nat))
    (hq : hp.updateQueues lid = (sa, sb) :: (a, b) :: tl)
    (hStale : info.isCurrentSessionUpdate sb = false)
    (hFresh : info.isCurrentSessionUpdate b = true) :
    ∃ endRem,
      Jvm.runJvmRes holderHooks 60 SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))] hp jh) =
        some (.unit, endRem) ∧
      endRem.jvmHeap = jh ∧
      endRem.heap = setUpdateQueue hp lid ((a, b) :: tl) := by
  let st0 := initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info info))] hp jh
  have h1 : Jvm.runJvmRes holderHooks 60 SessionValueHolderKt_removeStaleUpdates_prog st0 =
      Jvm.runJvmRes holderHooks 52 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 8, stack := [.ext (.mutableListRef lid)] } := rfl
  have hs8 : Jvm.stepInstr holderHooks (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
      { st0 with pc := 8, stack := [.ext (.mutableListRef lid)] } =
      .inl (some { st0 with pc := 9, stack := [.bool false] }) :=
    step_isEmpty_d (d := 1) (sf := 60) hq
  have h9to16 :
      Jvm.runJvmRes holderHooks 51 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 9, stack := [.bool false] } =
      Jvm.runJvmRes holderHooks 45 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 16, stack := [.ext (.mutableListRef lid), .ext (.info info)] } := rfl
  have hs16 : Jvm.stepInstr holderHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "first" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 16, stack := [.ext (.mutableListRef lid), .ext (.info info)] } =
      .inl (some { st0 with pc := 17, stack := [.pair (.ext (.sv sa)) (.ext (.sv sb)), .ext (.info info)] }) :=
    step_first_d (d := 1) (sf := 60) hq
  have h17to21 :
      Jvm.runJvmRes holderHooks 44 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 17, stack := [.pair (.ext (.sv sa)) (.ext (.sv sb)), .ext (.info info)] } =
      Jvm.runJvmRes holderHooks 40 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 21, stack := [.bool (info.isCurrentSessionUpdate sb)] } := rfl
  have h21to23 :
      Jvm.runJvmRes holderHooks 40 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 21, stack := [.bool false] } =
      Jvm.runJvmRes holderHooks 38 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 23, stack := [.ext (.mutableListRef lid)] } := rfl
  let hp1 := setUpdateQueue hp lid ((a, b) :: tl)
  have hq1 : hp1.updateQueues lid = (a, b) :: tl := asyncSetUpdateQueue_self hp lid _
  have hs23 : Jvm.stepInstr holderHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "removeFirst" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 23, stack := [.ext (.mutableListRef lid)] } =
      .inl (some { st0 with pc := 24, stack := [.pair (.ext (.sv sa)) (.ext (.sv sb))], heap := hp1 }) :=
    step_removeFirst_d (d := 1) (sf := 60) hq
  have h24to8 :
      Jvm.runJvmRes holderHooks 37 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 24, stack := [.pair (.ext (.sv sa)) (.ext (.sv sb))], heap := hp1 } =
      Jvm.runJvmRes holderHooks 33 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 8, stack := [.ext (.mutableListRef lid)], heap := hp1 } := rfl
  have hs8' : Jvm.stepInstr holderHooks (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
      { st0 with pc := 8, stack := [.ext (.mutableListRef lid)], heap := hp1 } =
      .inl (some { st0 with pc := 9, stack := [.bool false], heap := hp1 }) :=
    step_isEmpty_d (d := 1) (sf := 60) hq1
  have h9to16' :
      Jvm.runJvmRes holderHooks 32 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 9, stack := [.bool false], heap := hp1 } =
      Jvm.runJvmRes holderHooks 26 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 16, stack := [.ext (.mutableListRef lid), .ext (.info info)], heap := hp1 } := rfl
  have hs16' : Jvm.stepInstr holderHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "first" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 16, stack := [.ext (.mutableListRef lid), .ext (.info info)], heap := hp1 } =
      .inl (some { st0 with pc := 17, stack := [.pair (.ext (.sv a)) (.ext (.sv b)), .ext (.info info)], heap := hp1 }) :=
    step_first_d (d := 1) (sf := 60) hq1
  have h17to21' :
      Jvm.runJvmRes holderHooks 25 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 17, stack := [.pair (.ext (.sv a)) (.ext (.sv b)), .ext (.info info)], heap := hp1 } =
      Jvm.runJvmRes holderHooks 21 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 21, stack := [.bool (info.isCurrentSessionUpdate b)], heap := hp1 } := rfl
  have hEnd : ∃ endRem,
      Jvm.runJvmRes holderHooks 21 SessionValueHolderKt_removeStaleUpdates_prog
        { st0 with pc := 21, stack := [.bool true], heap := hp1 } = some (.unit, endRem) ∧
      endRem.jvmHeap = jh ∧ endRem.heap = hp1 := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endRem, hTail, hJh, hHp⟩ := hEnd
  refine ⟨endRem, ?_, hJh, hHp⟩
  rw [h1, runJvmRes_step_inl rfl rfl hs8, h9to16,
      runJvmRes_step_inl rfl rfl hs16, h17to21, hStale, h21to23,
      runJvmRes_step_inl rfl rfl hs23, h24to8,
      runJvmRes_step_inl rfl rfl hs8', h9to16',
      runJvmRes_step_inl rfl rfl hs16', h17to21', hFresh]
  exact hTail

/-- Verifies `rememberAsyncSessionValueHolder$1$1.invokeSuspend` batching from `label = 0`:
drops a stale prefix via lifted `removeStaleUpdates`, batches `firstUpdate.first` (`exp1`) with
`lastUpdate.second` (`v2`), clears `updateList`, invokes `$setUpstreamSessionValue(exp1, v2, this)`,
sets `label = 1` with nulled spill fields, and suspends returning `COROUTINE_SUSPENDED`. -/
theorem asyncEffectBlock_invokeSuspend_batch_suspend_equiv
    (lid holderId fn3Id : Nat)
    (staleExp staleV exp1 v1 exp2 v2 : SessionValue Nat)
    (hp : HolderHeap)
    (hStale : (hp.holderInfo holderId).isCurrentSessionUpdate staleV = false)
    (hFresh : (hp.holderInfo holderId).isCurrentSessionUpdate v1 = true) :
    let hp0 := setUpdateQueue { hp with suspendSetUpstream := true } lid
      [(staleExp, staleV), (exp1, v1), (exp2, v2)]
    ∃ endSt,
      Jvm.runJvmRes holderHooks2 120 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 (mkAsyncBlockHeap lid holderId fn3Id 0)) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.updateQueues lid = [] ∧
      endSt.heap.lastAsyncUpstreamUpdate = some (fn3Id, exp1, v2) ∧
      getField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
      getField? endSt.jvmHeap 0 "L$0" = some .null ∧
      getField? endSt.jvmHeap 0 "L$1" = some .null := by
  intro hp0
  let p := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
  let st0 := initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 (mkAsyncBlockHeap lid holderId fn3Id 0)
  let hp1 := setUpdateQueue hp0 lid [(exp1, v1), (exp2, v2)]
  have hq0 : hp0.updateQueues lid = [(staleExp, staleV), (exp1, v1), (exp2, v2)] := asyncSetUpdateQueue_self _ _ _
  have hq1 : hp1.updateQueues lid = [(exp1, v1), (exp2, v2)] := asyncSetUpdateQueue_self _ _ _
  have hRemEq : removeStaleUpdates (hp.holderInfo holderId) (hp0.updateQueues lid) = [(exp1, v1), (exp2, v2)] := by
    simp [hq0, removeStaleUpdates, hStale, hFresh]
  have hRem := removeStaleUpdates_holderHooks_stale1 lid (hp.holderInfo holderId) hp0
    (mkAsyncBlockHeap lid holderId fn3Id 0) staleExp staleV exp1 v1 [(exp2, v2)] hq0 hStale hFresh
  have hStep14 : Jvm.stepInstr holderHooks2
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "removeStaleUpdates"
        "(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V")
      { st0 with
        pc := 14
        locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
        stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } =
      .inl (some { st0 with
        pc := 15
        locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
        stack := []
        heap := hp1 }) := by
    have h := step_removeStaleUpdates_d2 (pc := 14) (lid := lid) (info := hp.holderInfo holderId)
      (rest := []) (locs := setLocal st0.locals 5 (.ext .coroutineSuspended))
      (jh := mkAsyncBlockHeap lid holderId fn3Id 0) (hp := hp0) (by rw [hRemEq]; exact hRem)
    rw [hRemEq] at h
    exact h
  have h0to14 : Jvm.runJvmRes holderHooks2 120 p st0 =
      Jvm.runJvmRes holderHooks2 106 p
        { st0 with
          pc := 14
          locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
          stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } := rfl
  have h15to18 : Jvm.runJvmRes holderHooks2 105 p
      { st0 with
        pc := 15
        locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
        stack := []
        heap := hp1 } =
      Jvm.runJvmRes holderHooks2 102 p
        { st0 with
          pc := 18
          locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
          stack := [.ext (.mutableListRef lid)]
          heap := hp1 } := rfl
  have hStep18 : Jvm.stepInstr holderHooks2
      (.invokestatic "kotlin/collections/CollectionsKt" "firstOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with
        pc := 18
        locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
        stack := [.ext (.mutableListRef lid)]
        heap := hp1 } =
      .inl (some { st0 with
        pc := 19
        locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
        stack := [.pair (.ext (.sv exp1)) (.ext (.sv v1))]
        heap := hp1 }) :=
    step_firstOrNull_d (d := 2) (sf := 60) hq1
  let locs2 := setLocal (setLocal st0.locals 5 (.ext .coroutineSuspended)) 2 (.pair (.ext (.sv exp1)) (.ext (.sv v1)))
  have h19to24 : Jvm.runJvmRes holderHooks2 101 p
      { st0 with
        pc := 19
        locals := setLocal st0.locals 5 (.ext .coroutineSuspended)
        stack := [.pair (.ext (.sv exp1)) (.ext (.sv v1))]
        heap := hp1 } =
      Jvm.runJvmRes holderHooks2 96 p
        { st0 with pc := 24, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } := rfl
  have hStep24 : Jvm.stepInstr holderHooks2
      (.invokestatic "kotlin/collections/CollectionsKt" "lastOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 24, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } =
      .inl (some { st0 with
        pc := 25
        locals := locs2
        stack := [.pair (.ext (.sv exp2)) (.ext (.sv v2))]
        heap := hp1 }) :=
    step_lastOrNull_d (d := 2) (sf := 60) hq1
  have h25toEnd :
      ∃ endSt,
        Jvm.runJvmRes holderHooks2 95 p
          { st0 with
            pc := 25
            locals := locs2
            stack := [.pair (.ext (.sv exp2)) (.ext (.sv v2))]
            heap := hp1 } =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.updateQueues lid = [] ∧
        endSt.heap.lastAsyncUpstreamUpdate = some (fn3Id, exp1, v2) ∧
        getField? endSt.jvmHeap 0 "label" = some (.i32 1) ∧
        getField? endSt.jvmHeap 0 "L$0" = some .null ∧
        getField? endSt.jvmHeap 0 "L$1" = some .null := by
    refine ⟨_, rfl, asyncSetUpdateQueue_self _ _ _, rfl, rfl, rfl, rfl⟩
  obtain ⟨endSt, hTail, hQ, hUpd, hLbl, hL0, hL1⟩ := h25toEnd
  refine ⟨endSt, ?_, hQ, hUpd, hLbl, hL0, hL1⟩
  rw [h0to14, runJvmRes_step_inl rfl rfl hStep14, h15to18,
      runJvmRes_step_inl rfl rfl hStep18, h19to24,
      runJvmRes_step_inl rfl rfl hStep24]
  exact hTail

/-- Verifies resumption at `label = 1` when `updateList` is empty: creates `snapshotFlow` +
predicate `$1$1$2`, calls `FlowKt.first`, sets `label = 2`, and suspends with `COROUTINE_SUSPENDED`. -/
theorem asyncEffectBlock_invokeSuspend_resume1_to_wait_equiv
    (lid holderId fn3Id : Nat) (hp : HolderHeap) :
    let hp0 := setUpdateQueue { hp with suspendFlowFirst := true } lid []
    ∃ endSt,
      Jvm.runJvmRes holderHooks2 120 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 (mkAsyncBlockHeap lid holderId fn3Id 1)) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.flowFirstCalled = true ∧
      getField? endSt.jvmHeap 0 "label" = some (.i32 2) := by
  intro hp0
  let p := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
  let st0 := initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 (mkAsyncBlockHeap lid holderId fn3Id 1)
  have hq0 : hp0.updateQueues lid = [] := asyncSetUpdateQueue_self _ _ _
  have hRemEq : removeStaleUpdates (hp.holderInfo holderId) (hp0.updateQueues lid) = [] := by
    simp [hq0, removeStaleUpdates]
  have hRem := removeStaleUpdates_holderHooks_empty lid (hp.holderInfo holderId) hp0
    (mkAsyncBlockHeap lid holderId fn3Id 1) hq0
  let locs1 := setLocal (setLocal (setLocal st0.locals 5 (.ext .coroutineSuspended)) 3 .null) 2 .null
  have h0to87 : Jvm.runJvmRes holderHooks2 120 p st0 =
      Jvm.runJvmRes holderHooks2 97 p
        { st0 with
          pc := 87
          locals := locs1
          stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } := rfl
  let hp1 := setUpdateQueue hp0 lid []
  have hq1 : hp1.updateQueues lid = [] := asyncSetUpdateQueue_self _ _ _
  have hStep87 : Jvm.stepInstr holderHooks2
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "removeStaleUpdates"
        "(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V")
      { st0 with
        pc := 87
        locals := locs1
        stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } =
      .inl (some { st0 with pc := 88, locals := locs1, stack := [], heap := hp1 }) := by
    have h := step_removeStaleUpdates_d2 (pc := 87) (lid := lid) (info := hp.holderInfo holderId)
      (rest := []) (locs := locs1) (jh := st0.jvmHeap) (hp := hp0)
      (by rw [hRemEq]; exact hRem)
    rw [hRemEq] at h
    exact h
  have h88to91 : Jvm.runJvmRes holderHooks2 96 p
      { st0 with pc := 88, locals := locs1, stack := [], heap := hp1 } =
      Jvm.runJvmRes holderHooks2 93 p
        { st0 with pc := 91, locals := locs1, stack := [.ext (.mutableListRef lid)], heap := hp1 } := rfl
  have hStep91 : Jvm.stepInstr holderHooks2
      (.invokestatic "kotlin/collections/CollectionsKt" "firstOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 91, locals := locs1, stack := [.ext (.mutableListRef lid)], heap := hp1 } =
      .inl (some { st0 with pc := 92, locals := locs1, stack := [.null], heap := hp1 }) :=
    step_firstOrNull_d (d := 2) (sf := 60) hq1
  let locs2 := setLocal locs1 2 .null
  have h92to97 : Jvm.runJvmRes holderHooks2 92 p
      { st0 with pc := 92, locals := locs1, stack := [.null], heap := hp1 } =
      Jvm.runJvmRes holderHooks2 87 p
        { st0 with pc := 97, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } := rfl
  have hStep97 : Jvm.stepInstr holderHooks2
      (.invokestatic "kotlin/collections/CollectionsKt" "lastOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 97, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } =
      .inl (some { st0 with pc := 98, locals := locs2, stack := [.null], heap := hp1 }) :=
    step_lastOrNull_d (d := 2) (sf := 60) hq1
  have h98toEnd :
      ∃ endSt,
        Jvm.runJvmRes holderHooks2 86 p
          { st0 with pc := 98, locals := locs2, stack := [.null], heap := hp1 } =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.flowFirstCalled = true ∧
        getField? endSt.jvmHeap 0 "label" = some (.i32 2) := by
    refine ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endSt, hTail, hFlow, hLbl⟩ := h98toEnd
  refine ⟨endSt, ?_, hFlow, hLbl⟩
  rw [h0to87, runJvmRes_step_inl rfl rfl hStep87, h88to91,
      runJvmRes_step_inl rfl rfl hStep91, h92to97,
      runJvmRes_step_inl rfl rfl hStep97]
  exact hTail

/-- Verifies resumption at `label = 2` (after `snapshotFlow.first` wakes up with queued updates):
loops back to PC 7, drains and batches `(exp1, v2)`, sets `label = 1`, and suspends. -/
theorem asyncEffectBlock_invokeSuspend_resume2_batch_equiv
    (lid holderId fn3Id : Nat) (exp1 v1 exp2 v2 : SessionValue Nat) (hp : HolderHeap)
    (hFresh : (hp.holderInfo holderId).isCurrentSessionUpdate v1 = true) :
    let hp0 := setUpdateQueue { hp with suspendSetUpstream := true } lid [(exp1, v1), (exp2, v2)]
    ∃ endSt,
      Jvm.runJvmRes holderHooks2 120 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .boxedInt 2)] hp0 (mkAsyncBlockHeap lid holderId fn3Id 2)) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.updateQueues lid = [] ∧
      endSt.heap.lastAsyncUpstreamUpdate = some (fn3Id, exp1, v2) ∧
      getField? endSt.jvmHeap 0 "label" = some (.i32 1) := by
  intro hp0
  let p := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
  let st0 := initHolderJvmState [(0, .heapRef 0), (1, .boxedInt 2)] hp0 (mkAsyncBlockHeap lid holderId fn3Id 2)
  have hq0 : hp0.updateQueues lid = [(exp1, v1), (exp2, v2)] := asyncSetUpdateQueue_self _ _ _
  have hRemEq : removeStaleUpdates (hp.holderInfo holderId) (hp0.updateQueues lid) = [(exp1, v1), (exp2, v2)] := by
    simp [hq0, removeStaleUpdates, hFresh]
  have hRem := removeStaleUpdates_holderHooks_fresh lid (hp.holderInfo holderId) hp0
    (mkAsyncBlockHeap lid holderId fn3Id 2) exp1 v1 [(exp2, v2)] hq0 hFresh
  let locs1 := setLocal (setLocal (setLocal st0.locals 5 (.ext .coroutineSuspended)) 3 .null) 2 .null
  have h0to14 : Jvm.runJvmRes holderHooks2 120 p st0 =
      Jvm.runJvmRes holderHooks2 95 p
        { st0 with
          pc := 14
          locals := locs1
          stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } := rfl
  let hp1 := setUpdateQueue hp0 lid [(exp1, v1), (exp2, v2)]
  have hq1 : hp1.updateQueues lid = [(exp1, v1), (exp2, v2)] := asyncSetUpdateQueue_self _ _ _
  have hStep14 : Jvm.stepInstr holderHooks2
      (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "removeStaleUpdates"
        "(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V")
      { st0 with
        pc := 14
        locals := locs1
        stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } =
      .inl (some { st0 with pc := 15, locals := locs1, stack := [], heap := hp1 }) := by
    have h := step_removeStaleUpdates_d2 (pc := 14) (lid := lid) (info := hp.holderInfo holderId)
      (rest := []) (locs := locs1) (jh := st0.jvmHeap) (hp := hp0)
      (by rw [hRemEq]; exact hRem)
    rw [hRemEq] at h
    exact h
  have h15to18 : Jvm.runJvmRes holderHooks2 94 p
      { st0 with pc := 15, locals := locs1, stack := [], heap := hp1 } =
      Jvm.runJvmRes holderHooks2 91 p
        { st0 with pc := 18, locals := locs1, stack := [.ext (.mutableListRef lid)], heap := hp1 } := rfl
  have hStep18 : Jvm.stepInstr holderHooks2
      (.invokestatic "kotlin/collections/CollectionsKt" "firstOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 18, locals := locs1, stack := [.ext (.mutableListRef lid)], heap := hp1 } =
      .inl (some { st0 with pc := 19, locals := locs1, stack := [.pair (.ext (.sv exp1)) (.ext (.sv v1))], heap := hp1 }) :=
    step_firstOrNull_d (d := 2) (sf := 60) hq1
  let locs2 := setLocal locs1 2 (.pair (.ext (.sv exp1)) (.ext (.sv v1)))
  have h19to24 : Jvm.runJvmRes holderHooks2 90 p
      { st0 with pc := 19, locals := locs1, stack := [.pair (.ext (.sv exp1)) (.ext (.sv v1))], heap := hp1 } =
      Jvm.runJvmRes holderHooks2 85 p
        { st0 with pc := 24, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } := rfl
  have hStep24 : Jvm.stepInstr holderHooks2
      (.invokestatic "kotlin/collections/CollectionsKt" "lastOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
      { st0 with pc := 24, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } =
      .inl (some { st0 with
        pc := 25
        locals := locs2
        stack := [.pair (.ext (.sv exp2)) (.ext (.sv v2))]
        heap := hp1 }) :=
    step_lastOrNull_d (d := 2) (sf := 60) hq1
  have h25toEnd :
      ∃ endSt,
        Jvm.runJvmRes holderHooks2 84 p
          { st0 with
            pc := 25
            locals := locs2
            stack := [.pair (.ext (.sv exp2)) (.ext (.sv v2))]
            heap := hp1 } =
          some (.ext .coroutineSuspended, endSt) ∧
        endSt.heap.updateQueues lid = [] ∧
        endSt.heap.lastAsyncUpstreamUpdate = some (fn3Id, exp1, v2) ∧
        getField? endSt.jvmHeap 0 "label" = some (.i32 1) := by
    refine ⟨_, rfl, asyncSetUpdateQueue_self _ _ _, rfl, rfl⟩
  obtain ⟨endSt, hTail, hQ, hUpd, hLbl⟩ := h25toEnd
  refine ⟨endSt, ?_, hQ, hUpd, hLbl⟩
  rw [h0to14, runJvmRes_step_inl rfl rfl hStep14, h15to18,
      runJvmRes_step_inl rfl rfl hStep18, h19to24,
      runJvmRes_step_inl rfl rfl hStep24]
  exact hTail

/-- Verifies `Result$Failure` `throwOnFailure` traps at labels 0, 1, 2 and invalid `label = 3` traps
with `IllegalStateException` in `rememberAsyncSessionValueHolder$1$1.invokeSuspend`. -/
theorem asyncEffectBlock_invokeSuspend_traps
    (lid holderId fn3Id : Nat) (msg : String) (hp : HolderHeap) :
    Jvm.runJvm holderHooks2 40 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext (.resultFailure msg))] hp
        (mkAsyncBlockHeap lid holderId fn3Id 0)) = none ∧
    Jvm.runJvm holderHooks2 40 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext (.resultFailure msg))] hp
        (mkAsyncBlockHeap lid holderId fn3Id 1)) = none ∧
    Jvm.runJvm holderHooks2 40 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext (.resultFailure msg))] hp
        (mkAsyncBlockHeap lid holderId fn3Id 2)) = none ∧
    Jvm.runJvm holderHooks2 40 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp
        (mkAsyncBlockHeap lid holderId fn3Id 3)) = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem asyncEffectBlock_sizeLambda_equiv (lid : Nat) (hp : HolderHeap) :
    Jvm.runJvm holderBaseHooks 15
      SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_lambda_0_prog
      (initHolderJvmState [(0, .ext (.mutableListRef lid))] hp {}) =
    some (.i32 (UInt32.ofNat (hp.updateQueues lid).length)) := by
  rfl

private theorem pred_invokeSuspend_symbolic (n : UInt32) (hp : HolderHeap)
    (jh : Jvm.JvmHeap HolderExt) (addr : Nat)
    (hObj : jh.get? addr = some (.instance asyncPredCls [("I$0", .i32 n), ("label", .i32 0)]) ∨
            jh.get? addr = some (.instance asyncPredCls [("label", .i32 0), ("I$0", .i32 n)]))
    (d sf fuel : Nat) (hf : 25 ≤ fuel) :
    ∃ endSt,
      Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) fuel
        SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog
        (initHolderJvmState [(0, .heapRef addr), (1, .ext .unitObj)] hp jh) =
        some (.boxedBool (!n.toBitVec.sle 0#32), endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
  let p := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog
  let st0 := initHolderJvmState [(0, .heapRef addr), (1, .ext .unitObj)] hp jh
  have hStepGetI0 : ∀ (pc : Nat) (rest : List HVal) (locs : Nat → HVal),
      Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf) (.getfield asyncPredCls "I$0" "I")
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 n :: rest, locs, jh, hp⟩) := by
    intro pc rest locs
    cases d <;> rcases hObj with h | h <;> (unfold Jvm.stepInstr; dsimp only; rw [h]; rfl)
  have hStepGetLbl : ∀ (pc : Nat) (rest : List HVal) (locs : Nat → HVal),
      Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf) (.getfield asyncPredCls "label" "I")
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .i32 0 :: rest, locs, jh, hp⟩) := by
    intro pc rest locs
    cases d <;> rcases hObj with h | h <;> (unfold Jvm.stepInstr; dsimp only; rw [h]; rfl)
  have h0to11 : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 25) p st0 =
      Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 14) p
        { st0 with pc := 11, locals := setLocal st0.locals 2 (.i32 n), stack := [.i32 n] } := by
    have hs1 : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 25) p st0 =
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 24) p
          { st0 with pc := 1, stack := [.heapRef addr] } := by cases d <;> rfl
    have hs2to6 : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 23) p
        { st0 with pc := 2, stack := [.i32 n] } =
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 19) p
          { st0 with pc := 6, locals := setLocal st0.locals 2 (.i32 n), stack := [.heapRef addr] } := by
      cases d <;> rfl
    have hs7to11 : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 18) p
        { st0 with pc := 7, locals := setLocal st0.locals 2 (.i32 n), stack := [.i32 0] } =
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 14) p
          { st0 with pc := 11, locals := setLocal st0.locals 2 (.i32 n), stack := [.i32 n] } := by
      cases d <;> rfl
    have hg1 : Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf) (.getfield asyncPredCls "I$0" "I")
        { st0 with pc := 1, stack := [.heapRef addr] } =
        Sum.inl (some { st0 with pc := 2, stack := [.i32 n] }) := hStepGetI0 1 [] st0.locals
    have hg6 : Jvm.stepInstr (mkHolderHooksDepth holderResolveProg d sf) (.getfield asyncPredCls "label" "I")
        { st0 with pc := 6, locals := setLocal st0.locals 2 (.i32 n), stack := [.heapRef addr] } =
        Sum.inl (some { st0 with pc := 7, locals := setLocal st0.locals 2 (.i32 n), stack := [.i32 0] }) :=
      hStepGetLbl 6 [] (setLocal st0.locals 2 (.i32 n))
    rw [hs1, runJvmRes_step_inl rfl rfl hg1, hs2to6, runJvmRes_step_inl rfl rfl hg6, hs7to11]
  cases h : n.toBitVec.sle 0#32
  · have hEnd : ∃ endSt,
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 13) p
          { st0 with pc := 12, locals := setLocal st0.locals 2 (.i32 n), stack := [] } =
          some (.boxedBool true, endSt) ∧ endSt.jvmHeap = jh ∧ endSt.heap = hp := by
      cases d <;> exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨endSt, hTail, hJh, hHp⟩ := hEnd
    refine ⟨endSt, ?_, hJh, hHp⟩
    rw [h0to11]
    simp only [Bool.not_false]
    rw [Jvm.runJvmRes, show p[11]? = some (.ifle 14) from rfl]
    simp only [Jvm.JvmVal.asI32?, h, Bool.false_eq_true, ↓reduceIte]
    exact hTail
  · have hEnd : ∃ endSt,
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg d sf) (k + 13) p
          { st0 with pc := 14, locals := setLocal st0.locals 2 (.i32 n), stack := [] } =
          some (.boxedBool false, endSt) ∧ endSt.jvmHeap = jh ∧ endSt.heap = hp := by
      cases d <;> exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨endSt, hTail, hJh, hHp⟩ := hEnd
    refine ⟨endSt, ?_, hJh, hHp⟩
    rw [h0to11]
    simp only [Bool.not_true]
    rw [Jvm.runJvmRes, show p[11]? = some (.ifle 14) from rfl]
    simp only [Jvm.JvmVal.asI32?, h, ↓reduceIte]
    exact hTail

/-- Verifies `invoke(CoroutineScope, Continuation)` and synthetic bridge `invoke(Object, Object)`
on `$1$1` dispatch through `create` and `invokeSuspend`. -/
theorem asyncEffectBlock_invoke_equiv
    (lid holderId fn3Id : Nat) (hp : HolderHeap) :
    let hp0 := setUpdateQueue { hp with suspendFlowFirst := true } lid []
    Jvm.runJvm holderHooks3 30 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .null)] hp0
        (mkAsyncBlockHeap lid holderId fn3Id 0)) = some (.ext .coroutineSuspended) ∧
    Jvm.runJvm holderHooks4 30 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_1_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .null)] hp0
        (mkAsyncBlockHeap lid holderId fn3Id 0)) = some (.ext .coroutineSuspended) := by
  intro hp0
  let pSusp := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invokeSuspend_prog
  let jh0 := mkAsyncBlockHeap lid holderId fn3Id 0
  let jh1 : Jvm.JvmHeap HolderExt :=
    { objects := #[
        .instance asyncBlockCls
          [("label", .i32 0), ("L$0", .null), ("L$1", .null),
           ("$updateList", .ext (.mutableListRef lid)),
           ("$sessionValueHolder", .ext (.holderRef holderId)),
           ("$setUpstreamSessionValue", .ext (.fn3 fn3Id))],
        .instance asyncBlockCls
          [("label", .i32 0), ("$setUpstreamSessionValue", .ext (.fn3 fn3Id)),
           ("$sessionValueHolder", .ext (.holderRef holderId)),
           ("$updateList", .ext (.mutableListRef lid))]
      ] }
  have hq0 : hp0.updateQueues lid = [] := asyncSetUpdateQueue_self _ _ _
  have hRemEq : removeStaleUpdates (hp.holderInfo holderId) (hp0.updateQueues lid) = [] := by
    simp [hq0, removeStaleUpdates]
  have hRem1 : ∃ endRem,
      Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 1 260) 260 SessionValueHolderKt_removeStaleUpdates_prog
        (initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info (hp.holderInfo holderId)))] hp0 jh1) =
        some (.unit, endRem) ∧
      endRem.jvmHeap = jh1 ∧
      endRem.heap = setUpdateQueue hp0 lid [] := by
    let stR0 := initHolderJvmState [(0, .ext (.mutableListRef lid)), (1, .ext (.info (hp.holderInfo holderId)))] hp0 jh1
    have h1 : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 1 260) 260 SessionValueHolderKt_removeStaleUpdates_prog stR0 =
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 1 260) 252 SessionValueHolderKt_removeStaleUpdates_prog
          { stR0 with pc := 8, stack := [.ext (.mutableListRef lid)] } := rfl
    have hs8 : Jvm.stepInstr (mkHolderHooksDepth holderResolveProg 1 260)
        (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
        { stR0 with pc := 8, stack := [.ext (.mutableListRef lid)] } =
        .inl (some { stR0 with pc := 9, stack := [.bool true] }) :=
      step_isEmpty_d (d := 1) (sf := 260) hq0
    have hEnd : ∃ endRem,
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 1 260) 251 SessionValueHolderKt_removeStaleUpdates_prog
          { stR0 with pc := 9, stack := [.bool true] } = some (.unit, endRem) ∧
        endRem.jvmHeap = jh1 ∧ endRem.heap = hp0 := ⟨_, rfl, rfl, rfl⟩
    obtain ⟨endRem, hTail, hJh, hHp⟩ := hEnd
    refine ⟨endRem, ?_, hJh, hHp.trans (setUpdateQueue_eq_self hq0).symm⟩
    rw [h1, runJvmRes_step_inl rfl rfl hs8]
    exact hTail
  let h2 := mkHolderHooksDepth holderResolveProg 2 260
  let stSusp0 := initHolderJvmState [(0, .heapRef 1), (1, .ext .unitObj)] hp0 jh1
  let hp1 := setUpdateQueue hp0 lid []
  have hq1 : hp1.updateQueues lid = [] := asyncSetUpdateQueue_self _ _ _
  have hSusp : ∃ endSt,
      Jvm.runJvmRes h2 260 pSusp stSusp0 = some (.ext .coroutineSuspended, endSt) := by
    have h0to14 : Jvm.runJvmRes h2 260 pSusp stSusp0 =
        Jvm.runJvmRes h2 246 pSusp
          { stSusp0 with
            pc := 14
            locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
            stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } := rfl
    obtain ⟨endRem, hRemRun, hRemJh, hRemHp⟩ := hRem1
    have hStep14 : Jvm.stepInstr h2
        (.invokestatic "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt" "removeStaleUpdates"
          "(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V")
        { stSusp0 with
          pc := 14
          locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
          stack := [.ext (.info (hp.holderInfo holderId)), .ext (.mutableListRef lid)] } =
        .inl (some { stSusp0 with
          pc := 15
          locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
          stack := []
          heap := hp1 }) := by
      change runResolvedSub (mkHolderHooksDepth holderResolveProg 1 260) 260 holderResolveProg
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.removeStaleUpdates:(Ljava/util/List;Lcom/alexvanyo/composelife/sessionvalue/LocalSessionInfo;)V"
        [(0, .ext (.mutableListRef lid)), (1, .ext (.info (hp.holderInfo holderId)))] _ [] false = _
      rw [runResolvedSub_some rfl hRemRun, hRemJh, hRemHp]
      rfl
    have h15to18 : Jvm.runJvmRes h2 245 pSusp
        { stSusp0 with
          pc := 15
          locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
          stack := []
          heap := hp1 } =
        Jvm.runJvmRes h2 242 pSusp
          { stSusp0 with
            pc := 18
            locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
            stack := [.ext (.mutableListRef lid)]
            heap := hp1 } := rfl
    have hStep18 : Jvm.stepInstr h2
        (.invokestatic "kotlin/collections/CollectionsKt" "firstOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
        { stSusp0 with
          pc := 18
          locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
          stack := [.ext (.mutableListRef lid)]
          heap := hp1 } =
        .inl (some { stSusp0 with
          pc := 19
          locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
          stack := [.null]
          heap := hp1 }) :=
      step_firstOrNull_d (d := 2) (sf := 260) hq1
    let locs2 := setLocal (setLocal stSusp0.locals 5 (.ext .coroutineSuspended)) 2 .null
    have h19to24 : Jvm.runJvmRes h2 241 pSusp
        { stSusp0 with
          pc := 19
          locals := setLocal stSusp0.locals 5 (.ext .coroutineSuspended)
          stack := [.null]
          heap := hp1 } =
        Jvm.runJvmRes h2 236 pSusp
          { stSusp0 with pc := 24, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } := rfl
    have hStep24 : Jvm.stepInstr h2
        (.invokestatic "kotlin/collections/CollectionsKt" "lastOrNull" "(Ljava/util/List;)Ljava/lang/Object;")
        { stSusp0 with pc := 24, locals := locs2, stack := [.ext (.mutableListRef lid)], heap := hp1 } =
        .inl (some { stSusp0 with pc := 25, locals := locs2, stack := [.null], heap := hp1 }) :=
      step_lastOrNull_d (d := 2) (sf := 260) hq1
    have h25toEnd : ∃ endSt,
        Jvm.runJvmRes h2 235 pSusp { stSusp0 with pc := 25, locals := locs2, stack := [.null], heap := hp1 } =
          some (.ext .coroutineSuspended, endSt) := ⟨_, rfl⟩
    obtain ⟨endSt, hTail⟩ := h25toEnd
    refine ⟨endSt, ?_⟩
    rw [h0to14, runJvmRes_step_inl rfl rfl hStep14, h15to18,
        runJvmRes_step_inl rfl rfl hStep18, h19to24,
        runJvmRes_step_inl rfl rfl hStep24]
    exact hTail
  obtain ⟨endSusp, hSuspRun⟩ := hSusp
  let pInv := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_prog
  let stI0 := initHolderJvmState [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .null)] hp0 jh0
  have h0to6 : ∀ k, Jvm.runJvmRes holderHooks3 (k + 6) pInv stI0 =
      Jvm.runJvmRes holderHooks3 k pInv
        { stI0 with pc := 6, stack := [.ext .unitObj, .heapRef 1], jvmHeap := jh1 } := fun _ => rfl
  have hStep6 : Jvm.stepInstr holderHooks3
      (.invokevirtual asyncBlockCls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
      { stI0 with pc := 6, stack := [.ext .unitObj, .heapRef 1], jvmHeap := jh1 } =
      .inl (some { stI0 with
        pc := 7
        stack := [.ext .coroutineSuspended]
        jvmHeap := endSusp.jvmHeap
        heap := endSusp.heap }) := by
    change runResolvedSub h2 260 holderResolveProg
      "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1.invokeSuspend:(Ljava/lang/Object;)Ljava/lang/Object;"
      [(0, .heapRef 1), (1, .ext .unitObj)] _ [] true = _
    rw [runResolvedSub_some rfl hSuspRun]
    rfl
  let endInv : HState := { stI0 with
    pc := 7
    stack := [.ext .coroutineSuspended]
    jvmHeap := endSusp.jvmHeap
    heap := endSusp.heap }
  have hInvRunAll : ∀ k, Jvm.runJvmRes holderHooks3 (k + 8) pInv stI0 =
      some (.ext .coroutineSuspended, endInv) := by
    intro k
    rw [show k + 8 = (k + 2) + 6 from by omega, h0to6 (k + 2), runJvmRes_step_inl rfl rfl hStep6]
    rfl
  constructor
  · rw [Jvm.runJvm_eq_runJvmRes holderHooks3 holder_iteZero holder_iteNonZero, hInvRunAll 22]; rfl
  · let pBr := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_invoke_1_prog
    have h0to5 : ∀ k, Jvm.runJvmRes holderHooks4 (k + 5) pBr stI0 =
        Jvm.runJvmRes holderHooks4 k pBr
          { stI0 with pc := 5, stack := [.null, .ext .coroutineScope, .heapRef 0] } := fun _ => rfl
    have hStep5 : Jvm.stepInstr holderHooks4
        (.invokevirtual asyncBlockCls "invoke"
          "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { stI0 with pc := 5, stack := [.null, .ext .coroutineScope, .heapRef 0] } =
        .inl (some { stI0 with
          pc := 6
          stack := [.ext .coroutineSuspended]
          jvmHeap := endInv.jvmHeap
          heap := endInv.heap }) := by
      change runResolvedSub holderHooks3 260 holderResolveProg
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1.invoke:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
        [(0, .heapRef 0), (1, .ext .coroutineScope), (2, .null)] _ [] true = _
      rw [runResolvedSub_some rfl (hInvRunAll 252)]
      rfl
    have hBr : Jvm.runJvmRes holderHooks4 30 pBr stI0 =
        some (.ext .coroutineSuspended, { stI0 with
          pc := 6
          stack := [.ext .coroutineSuspended]
          jvmHeap := endInv.jvmHeap
          heap := endInv.heap }) := by
      rw [h0to5 25, runJvmRes_step_inl rfl rfl hStep5]; rfl
    rw [Jvm.runJvm_eq_runJvmRes holderHooks4 holder_iteZero holder_iteNonZero, hBr]; rfl

/-- Verifies all 5 lifted methods of predicate `$1$1$2` (`it > 0` for `snapshotFlow { updateList.size }.first`):
`<init>`, `create`, `invokeSuspend` (for arbitrary signed 32-bit `n`, plus `Result$Failure` and invalid
label traps), `invoke(Int, Continuation)`, and bridge `invoke(Object, Object)`. -/
theorem asyncEffectPred_all_equiv (n : UInt32) (msg : String) (hp : HolderHeap) :
    let initJh : Jvm.JvmHeap HolderExt := { objects := #[.instance asyncPredCls []] }
    let predJh : Jvm.JvmHeap HolderExt := { objects := #[.instance asyncPredCls [("label", .i32 0), ("I$0", .i32 n)]] }
    let badLblJh : Jvm.JvmHeap HolderExt := { objects := #[.instance asyncPredCls [("label", .i32 1), ("I$0", .i32 n)]] }
    (∃ endSt,
      Jvm.runJvmRes holderBaseHooks 15 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_init_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .null)] hp initJh) = some (.unit, endSt) ∧
      getField? endSt.jvmHeap 0 "label" = some (.i32 0)) ∧
    (∃ newAddr endSt,
      Jvm.runJvmRes holderHooks 20 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_create_prog
        (initHolderJvmState [(0, .heapRef 0), (1, .boxedInt n), (2, .null)] hp predJh) =
        some (.heapRef newAddr, endSt) ∧
      getField? endSt.jvmHeap newAddr "I$0" = some (.i32 n)) ∧
    Jvm.runJvm holderBaseHooks 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp predJh) =
      some (.boxedBool (!n.toBitVec.sle 0#32)) ∧
    Jvm.runJvm holderBaseHooks 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext (.resultFailure msg))] hp predJh) = none ∧
    Jvm.runJvm holderBaseHooks 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invokeSuspend_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .ext .unitObj)] hp badLblJh) = none ∧
    Jvm.runJvm holderHooks2 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .i32 n), (2, .null)] hp predJh) =
      some (.boxedBool (!n.toBitVec.sle 0#32)) ∧
    Jvm.runJvm holderHooks3 25 SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_1_prog
      (initHolderJvmState [(0, .heapRef 0), (1, .boxedInt n), (2, .null)] hp predJh) =
      some (.boxedBool (!n.toBitVec.sle 0#32)) := by
  intro initJh predJh badLblJh
  let jhAfterCreate : Jvm.JvmHeap HolderExt :=
    { objects := #[
        .instance asyncPredCls [("label", .i32 0), ("I$0", .i32 n)],
        .instance asyncPredCls [("I$0", .i32 n), ("label", .i32 0)]
      ] }
  have hSuspBase := pred_invokeSuspend_symbolic n hp predJh 0 (Or.inr rfl) 0 0 25 (Nat.le_refl _)
  have hInvRes : ∀ (sf : Nat) (hsf : 25 ≤ sf) (fuel : Nat) (hf : 25 ≤ fuel)
      (hCr : ∃ endCr,
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 1 sf) sf
          SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_create_prog
          (initHolderJvmState [(0, .heapRef 0), (1, .boxedInt n), (2, .null)] hp predJh) =
          some (.heapRef 1, endCr) ∧
        endCr.jvmHeap = jhAfterCreate ∧ endCr.heap = hp),
      ∃ endSt,
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 sf) fuel
          SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_prog
          (initHolderJvmState [(0, .heapRef 0), (1, .i32 n), (2, .null)] hp predJh) =
          some (.boxedBool (!n.toBitVec.sle 0#32), endSt) ∧
        endSt.jvmHeap = jhAfterCreate ∧ endSt.heap = hp := by
    intro sf hsf fuel hf hCr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hf
    obtain ⟨endCr, hCrRun, hCrJh, hCrHp⟩ := hCr
    obtain ⟨endS, hSRun, hSJh, hSHp⟩ :=
      pred_invokeSuspend_symbolic n hp jhAfterCreate 1 (Or.inl rfl) 1 sf sf hsf
    let pInv := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_prog
    let stI0 := initHolderJvmState [(0, .heapRef 0), (1, .i32 n), (2, .null)] hp predJh
    have h0to7 : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 sf) (k + 25) pInv stI0 =
        Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 sf) (k + 18) pInv
          { stI0 with pc := 7, stack := [.ext .unitObj, .heapRef 1], jvmHeap := jhAfterCreate } := by
      have hStep4 : Jvm.stepInstr (mkHolderHooksDepth holderResolveProg 2 sf)
          (.invokevirtual asyncPredCls "create"
            "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
          { stI0 with pc := 4, stack := [.null, .boxedInt n, .heapRef 0] } =
          .inl (some { stI0 with pc := 5, stack := [.heapRef 1], jvmHeap := jhAfterCreate }) := by
        change runResolvedSub (mkHolderHooksDepth holderResolveProg 1 sf) sf holderResolveProg
          "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2.create:(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;"
          [(0, .heapRef 0), (1, .boxedInt n), (2, .null)] _ [] true = _
        rw [runResolvedSub_some rfl hCrRun, hCrJh, hCrHp]
        rfl
      have h0to4 : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 sf) (k + 25) pInv stI0 =
          Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 sf) (k + 21) pInv
            { stI0 with pc := 4, stack := [.null, .boxedInt n, .heapRef 0] } := rfl
      rw [h0to4, runJvmRes_step_inl rfl rfl hStep4]
      rfl
    have hStep7 : Jvm.stepInstr (mkHolderHooksDepth holderResolveProg 2 sf)
        (.invokevirtual asyncPredCls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
        { stI0 with pc := 7, stack := [.ext .unitObj, .heapRef 1], jvmHeap := jhAfterCreate } =
        .inl (some { stI0 with
          pc := 8
          stack := [.boxedBool (!n.toBitVec.sle 0#32)]
          jvmHeap := jhAfterCreate
          heap := hp }) := by
      change runResolvedSub (mkHolderHooksDepth holderResolveProg 1 sf) sf holderResolveProg
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2.invokeSuspend:(Ljava/lang/Object;)Ljava/lang/Object;"
        [(0, .heapRef 1), (1, .ext .unitObj)] _ [] true = _
      rw [runResolvedSub_some rfl hSRun, hSJh, hSHp]
      rfl
    have hEnd : Jvm.runJvmRes (mkHolderHooksDepth holderResolveProg 2 sf) (k + 17) pInv
        { stI0 with pc := 8, stack := [.boxedBool (!n.toBitVec.sle 0#32)], jvmHeap := jhAfterCreate, heap := hp } =
        some (.boxedBool (!n.toBitVec.sle 0#32),
          { stI0 with pc := 8, stack := [.boxedBool (!n.toBitVec.sle 0#32)], jvmHeap := jhAfterCreate, heap := hp }) := rfl
    refine ⟨{ stI0 with pc := 8, stack := [.boxedBool (!n.toBitVec.sle 0#32)], jvmHeap := jhAfterCreate, heap := hp },
      ?_, rfl, rfl⟩
    rw [h0to7, runJvmRes_step_inl rfl rfl hStep7]
    exact hEnd
  obtain ⟨_, hSB, _, _⟩ := hSuspBase
  obtain ⟨_, hI60, _, _⟩ := hInvRes 60 (by omega) 25 (Nat.le_refl _) ⟨_, rfl, rfl, rfl⟩
  obtain ⟨endI260, hI260, hI260Jh, hI260Hp⟩ := hInvRes 260 (by omega) 260 (by omega) ⟨_, rfl, rfl, rfl⟩
  refine ⟨⟨_, rfl, rfl⟩, ⟨1, _, rfl, rfl⟩, ?_, rfl, rfl, ?_, ?_⟩
  · rw [show holderBaseHooks = mkHolderHooksDepth holderResolveProg 0 0 from rfl,
        Jvm.runJvm_eq_runJvmRes _ holder_iteZero holder_iteNonZero, hSB]; rfl
  · rw [show holderHooks2 = mkHolderHooksDepth holderResolveProg 2 60 from rfl,
        Jvm.runJvm_eq_runJvmRes _ holder_iteZero holder_iteNonZero, hI60]; rfl
  · let pBr := SessionValueHolderKt_rememberAsyncSessionValueHolder_1_1_2_invoke_1_prog
    let stB0 := initHolderJvmState [(0, .heapRef 0), (1, .boxedInt n), (2, .null)] hp predJh
    have h0to6 : Jvm.runJvmRes holderHooks3 25 pBr stB0 =
        Jvm.runJvmRes holderHooks3 19 pBr
          { stB0 with pc := 6, stack := [.null, .i32 n, .heapRef 0] } := rfl
    have hStep6 : Jvm.stepInstr holderHooks3
        (.invokevirtual asyncPredCls "invoke" "(ILkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { stB0 with pc := 6, stack := [.null, .i32 n, .heapRef 0] } =
        .inl (some { stB0 with
          pc := 7
          stack := [.boxedBool (!n.toBitVec.sle 0#32)]
          jvmHeap := jhAfterCreate
          heap := hp }) := by
      change runResolvedSub (mkHolderHooksDepth holderResolveProg 2 260) 260 holderResolveProg
        "com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt$rememberAsyncSessionValueHolder$1$1$2.invoke:(ILkotlin/coroutines/Continuation;)Ljava/lang/Object;"
        [(0, .heapRef 0), (1, .i32 n), (2, .null)] _ [] true = _
      rw [runResolvedSub_some rfl hI260, hI260Jh, hI260Hp]
      rfl
    have hBr : Jvm.runJvmRes holderHooks3 25 pBr stB0 =
        some (.boxedBool (!n.toBitVec.sle 0#32), { stB0 with
          pc := 7
          stack := [.boxedBool (!n.toBitVec.sle 0#32)]
          jvmHeap := jhAfterCreate
          heap := hp }) := by
      rw [h0to6, runJvmRes_step_inl rfl rfl hStep6]; rfl
    rw [Jvm.runJvm_eq_runJvmRes holderHooks3 holder_iteZero holder_iteNonZero, hBr]; rfl

end SessionValue.KotlinJvmVerification
