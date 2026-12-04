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
          { hp with rememberedHolder := some (.heapRef 0), composerChanged := true, composerRemembered := none }
          (mkAsyncPre138Heap s oldFnId)) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap = mkAsyncPost138Heap updatedState lid serId ∧
      endSt.heap = { hp with
        nextRandomUuid := advanceUuid hp.nextRandomUuid
        rememberedHolder := some (.heapRef 0)
        composerChanged := true
        composerRemembered := none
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
        composerRemembered := none }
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
        composerRemembered := none }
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
            composerRemembered := none }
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
      composerRemembered := none }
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
          { hp with rememberedHolder := none, composerChanged := true, composerRemembered := none }
          mkAsyncInitPre138Heap) =
        some (.heapRef 4, endSt) ∧
      endSt.jvmHeap = mkAsyncInitPost138Heap updatedState lid serId ∧
      endSt.heap = { hp with
        nextRandomUuid := advanceUuid (advanceUuid hp.nextRandomUuid)
        rememberedHolder := none
        composerChanged := true
        composerRemembered := none
        composerUpdated := some (.ext (.lambda
          "REF_invokeStatic com/alexvanyo/composelife/sessionvalue/SessionValueHolderKt.rememberSessionValueHolder$lambda$0$0:(Lcom/alexvanyo/composelife/sessionvalue/SessionValue;Lkotlin/jvm/functions/Function2;)Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolderImpl;"
          (.svAndListLambda upVal enqueueLambdaTag lid) 0)) } := by
  exact ⟨_, rfl, rfl, rfl⟩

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
            composerRemembered := none }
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
      composerRemembered := none }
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
            composerRemembered := none }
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
      composerRemembered := none }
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

end SessionValue.KotlinJvmVerification
