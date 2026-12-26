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
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace DesktopApp.KotlinJvmVerification

open DesktopApp.KotlinJvmBytecode

set_option maxRecDepth 4096

/-! ### Domain Extension, State, and Real-Bytecode-Dispatching Hooks for `:desktop-app` Updatable Launchers -/

def dulClsAppUpdLauncher : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1$1$1$1"

def dulClsUiUpdLauncher : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1$1$1$1"

private def dulClsNothingEx : String :=
  "kotlin/KotlinNothingValueException"

private def dulClsIllegalStateEx : String :=
  "java/lang/IllegalStateException"

inductive DulExt where
  | coroSuspended
  | coroCompleted
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | updatable (id : Nat)

abbrev DulVal := Jvm.JvmVal DulExt

structure DulHeap where
  suspendUpdate : Bool := true
  lastSuspendLambdaInit : Option (UInt32 × DulVal) := none
  updatablesUpdated : List (Nat × DulVal) := []
  deriving Inhabited

abbrev DulState := Jvm.JvmState DulExt DulHeap

def dulInit (locals : List (Nat × DulVal))
    (jh : Jvm.JvmHeap DulExt := {})
    (hp : DulHeap := {}) : DulState :=
  Jvm.initJvmState locals .null hp jh

private def dulBeqRefExt : DulExt → DulExt → Option Bool
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def dulExtDisjointFromHeap : DulExt → Bool
  | .coroSuspended => true
  | _ => false

private def dulIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "kotlin/coroutines/Continuation" =>
    sub == dulClsAppUpdLauncher || sub == dulClsUiUpdLauncher
  | "kotlin/jvm/functions/Function2" =>
    sub == dulClsAppUpdLauncher || sub == dulClsUiUpdLauncher
  | "java/lang/Throwable" =>
    sub == dulClsNothingEx || sub == dulClsIllegalStateEx
  | _ => sub == sup

private def dulExtCheckCast (cls : String) (ext : DulExt) : Option DulVal :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
  | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
  | "com/alexvanyo/composelife/updatable/Updatable", .updatable _ => some (.ext ext)
  | _, _ => none

private def dulResolveStatic (_st : DulState) (cls field _desc : String) : Option DulVal :=
  match field, cls with
  | "INSTANCE", "kotlin/Unit" => some .unit
  | _, _ => none

private def dulStepNewClass (st : DulState) (cls : String) : Option DulState ⊕ Option DulVal :=
  let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })

private def dulBaseStepInvokeSpecial (st : DulState) (cls method _desc : String) :
    Option DulState ⊕ Option DulVal :=
  match method with
  | "<init>" =>
    match cls, st.stack with
    | "kotlin/coroutines/jvm/internal/SuspendLambda",
      cont :: .i32 arity :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "label" (.i32 0)
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := jh'
        heap := { st.heap with lastSuspendLambdaInit := some (arity, cont) } })
    | "kotlin/KotlinNothingValueException", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalStateException", .str msg :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _ => .inr none
  | _ => .inr none

private def dulStepInvokeStatic (st : DulState) (_cls method _desc : String) :
    Option DulState ⊕ Option DulVal :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroSuspended) with
  | some res => res
  | none => .inr none

private def dulStepInvokeInterface (st : DulState) (_cls method _desc : String) :
    Option DulState ⊕ Option DulVal :=
  match method, st.stack with
  | "update", cont :: .ext (.updatable uid) :: rest =>
    let ret : DulVal :=
      if st.heap.suspendUpdate then .ext .coroSuspended else .ext .coroCompleted
    .inl (some { st with
      pc := st.pc + 1
      stack := ret :: rest
      heap := { st.heap with updatablesUpdated := st.heap.updatablesUpdated ++ [(uid, cont)] } })
  | _, _ => .inr none

/-- Base hooks handling external coroutine/exception/updatable calls (used to execute lifted
    `<init>` and `invokeSuspend` programs). -/
private def dulBaseHooks : Jvm.JvmHooks DulExt DulHeap where
  beqRefExt := dulBeqRefExt
  extDisjointFromHeap := dulExtDisjointFromHeap
  stepNewClass := dulStepNewClass
  checkCast := Jvm.defaultCheckCast dulExtCheckCast
  isSubtypeOf := dulIsSubtypeOf
  resolveStatic := dulResolveStatic
  stepInvokeSpecial := dulBaseStepInvokeSpecial
  stepInvokeStatic := dulStepInvokeStatic
  stepInvokeInterface := dulStepInvokeInterface

/-- Dispatches `invokespecial <init>` on either launcher class to its real lifted `*_init_prog`. -/
private def dulCreateStepInvokeSpecial (st : DulState) (cls method desc : String) :
    Option DulState ⊕ Option DulVal :=
  if method == "<init>" && (cls == dulClsAppUpdLauncher || cls == dulClsUiUpdLauncher) then
    match st.stack with
    | cont :: upd :: .heapRef selfAddr :: rest =>
      let initProg :=
        if cls == dulClsAppUpdLauncher then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
      let subSt := dulInit [(0, .heapRef selfAddr), (1, upd), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast dulBaseHooks 15 initProg 0 initProg subSt with
      | some (_, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    | _ => .inr none
  else
    dulBaseStepInvokeSpecial st cls method desc

private def dulCreateHooks : Jvm.JvmHooks DulExt DulHeap :=
  { dulBaseHooks with stepInvokeSpecial := dulCreateStepInvokeSpecial }

/-- Dispatches `invokevirtual create` and `invokevirtual invokeSuspend` to the real lifted
    `*_create_prog` and `*_invokeSuspend_prog` bytecode. -/
private def dulInvokeStepInvokeVirtual (st : DulState) (cls method _desc : String) :
    Option DulState ⊕ Option DulVal :=
  match method, st.stack with
  | "create", cont :: arg :: .heapRef selfAddr :: rest =>
    if cls == dulClsAppUpdLauncher || cls == dulClsUiUpdLauncher then
      let createProg :=
        if cls == dulClsAppUpdLauncher then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
      let subSt := dulInit [(0, .heapRef selfAddr), (1, arg), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast dulCreateHooks 20 createProg 0 createProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | "invokeSuspend", arg :: .heapRef selfAddr :: rest =>
    if cls == dulClsAppUpdLauncher || cls == dulClsUiUpdLauncher then
      let suspProg :=
        if cls == dulClsAppUpdLauncher then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
      let subSt := dulInit [(0, .heapRef selfAddr), (1, arg)] st.jvmHeap st.heap
      match Jvm.runJvmResFast dulBaseHooks 35 suspProg 0 suspProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | _, _ => .inr none

private def dulInvokeHooks : Jvm.JvmHooks DulExt DulHeap :=
  { dulCreateHooks with stepInvokeVirtual := dulInvokeStepInvokeVirtual }

/-- Unified hooks for all 10 `Updatable` launcher methods: `invoke_1` dispatches to real lifted
    `invoke`, which dispatches to real lifted `create` (calling real lifted `<init>`) and real
    lifted `invokeSuspend`. -/
def dulHooks : Jvm.JvmHooks DulExt DulHeap :=
  { dulInvokeHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "invoke", cont :: scope :: .heapRef selfAddr :: rest =>
        if cls == dulClsAppUpdLauncher || cls == dulClsUiUpdLauncher then
          let invokeProg :=
            if cls == dulClsAppUpdLauncher then
              ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
            else
              ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          let subSt := dulInit [(0, .heapRef selfAddr), (1, scope), (2, cont)] st.jvmHeap st.heap
          match Jvm.runJvmResFast dulInvokeHooks 25 invokeProg 0 invokeProg subSt with
          | some (retVal, endSub) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := retVal :: rest
              jvmHeap := endSub.jvmHeap
              heap := endSub.heap })
          | none => .inl none
        else .inr none
      | _, _ => dulInvokeStepInvokeVirtual st cls method desc }

local instance : Jvm.HasDefaultIsZero dulHooks := ⟨rfl⟩

private theorem dulTableswitch_invalid_label (lbl : UInt32) (hl0 : lbl ≠ 0) (hl1 : lbl ≠ 1) :
    Jvm.tableswitchTarget lbl 0 [7, 20] 26 = 26 := by
  unfold Jvm.tableswitchTarget
  have hnot : ¬ (0 ≤ lbl.toBitVec.toInt - (0 : Int32).toInt ∧
      lbl.toBitVec.toInt - (0 : Int32).toInt < (([7, 20] : List Nat).length : Int)) := by
    intro ⟨hge, hlt⟩
    have h0 : (0 : Int32).toInt = 0 := by decide
    have hlen : (([7, 20] : List Nat).length : Int) = 2 := by decide
    rw [h0, Int.sub_zero] at hge hlt
    rw [hlen] at hlt
    have hval : lbl.toBitVec.toInt = 0 ∨ lbl.toBitVec.toInt = 1 := by omega
    rcases hval with hv0 | hv1
    · apply hl0
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq (by simpa using hv0))
    · apply hl1
      exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toInt_eq (by simpa using hv1))
  dsimp only
  split
  · next h => exact (hnot h).elim
  · rfl

private theorem dulRunWithHandlersFast_tableswitch
    (f pc : Nat) (prog rest : List Jvm.JvmInstr)
    (low : Int32) (targets : List Nat) (defaultTarget : Nat)
    (st : DulState) (kv : UInt32) (srest : List DulVal)
    (hstk : st.stack = .i32 kv :: srest) :
    Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) (f + 1) prog pc
      (.tableswitch low targets defaultTarget :: rest) st =
    Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) f prog
      (Jvm.tableswitchTarget kv low targets defaultTarget)
      (prog.drop (Jvm.tableswitchTarget kv low targets defaultTarget))
      { st with pc := Jvm.tableswitchTarget kv low targets defaultTarget, stack := srest } := by
  cases st with
  | mk spc sstk sloc sjh shp =>
    simp only at hstk
    subst hstk
    rfl

private theorem dulExistsWithHandlersFast {α : Type} {f pc : Nat}
    {prog instrs : List Jvm.JvmInstr} {st : DulState}
    {out : Jvm.JvmExecOutcome DulExt} {proj : DulState → α} {expected : α}
    (h : (Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) f prog pc instrs st).map
        (fun p => (p.1, proj p.2)) = some (out, expected)) :
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) f prog pc instrs st =
        some (out, endSt) ∧
      proj endSt = expected := by
  cases hrun : Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) f prog pc instrs st with
  | none => simp [hrun] at h
  | some p =>
    rcases p with ⟨ro, rs⟩
    simp only [hrun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rs, by rw [h.1], h.2⟩

/-! ### 1. `appUpdatables` Launcher SuspendLambda (`lambda$-1161379260$1$2$1$1$1$1`, 5 methods) -/

/-- `appUpdatables` launcher `SuspendLambda.<init>` stores `$updatable` and initializes
    `SuspendLambda(2, cont)` with `label = 0`. -/
theorem appUpdatableLauncher_init_equiv (uid contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast (.instance dulClsAppUpdLauncher [])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.updatable uid)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `appUpdatables` launcher `SuspendLambda.create` allocates a fresh clone via the real lifted
    `<init>` bytecode, preserving `$updatable` and initializing `label = 0`. -/
theorem appUpdatableLauncher_create_equiv (uid scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `appUpdatables` launcher `SuspendLambda.invokeSuspend` from `label = 0`: transitions
    `label: 0 → 1`, dispatches `Updatable.update(this)`, and returns `COROUTINE_SUSPENDED`
    when `update` suspends. -/
theorem appUpdatableLauncher_invokeSuspend_label0_suspend_equiv (uid : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 35
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0 { suspendUpdate := true }) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 0)] := by
  jvm_prove

/-- `appUpdatables` launcher `SuspendLambda.invokeSuspend` from `label = 0`: if `Updatable.update`
    ever returns a non-suspended value (violating `Nothing` return type), throws
    `kotlin.KotlinNothingValueException` after setting `label = 1` and invoking `update`. -/
theorem appUpdatableLauncher_invokeSuspend_label0_nonsuspend_throws_equiv (uid : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dulHooks [] (fun _ _ => none) 40
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0 { suspendUpdate := false }) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 0)] ∧
      endSt.jvmHeap.get? 1 = some (.instance dulClsNothingEx []) := by
  jvm_prove

/-- `appUpdatables` launcher `SuspendLambda.invokeSuspend` from `label = 1`: resuming after
    `Updatable.update(): Nothing` throws `kotlin.KotlinNothingValueException`. -/
theorem appUpdatableLauncher_invokeSuspend_label1_throws_equiv (uid : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 1)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dulHooks [] (fun _ _ => none) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.heap.updatablesUpdated = [] ∧
      endSt.jvmHeap.get? 1 = some (.instance dulClsNothingEx []) := by
  jvm_prove

/-- `appUpdatables` launcher `SuspendLambda.invokeSuspend` with any invalid `label ∉ {0, 1}`
    throws `java.lang.IllegalStateException("call to 'resume' before 'invoke' with coroutine")`. -/
theorem appUpdatableLauncher_invokeSuspend_invalidLabel_throws_equiv
    (uid : Nat) (lbl : UInt32) (hl0 : lbl ≠ 0) (hl1 : lbl ≠ 1) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 lbl)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dulHooks [] (fun _ _ => none) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.heap.updatablesUpdated = [] ∧
      endSt.jvmHeap.get? 1 = some (.instance dulClsIllegalStateEx
        [("message", .str "call to 'resume' before 'invoke' with coroutine")]) := by
  intro jh0
  have hprefix :
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0) =
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 19
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 6)
        { pc := 6,
          stack := [.i32 lbl],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
            1 .unit) 2 (.ext .coroSuspended),
          jvmHeap := jh0,
          heap := {} } := by
    dsimp only [dulInit, Jvm.initJvmState, List.foldl]
    jvm_rfl
  have hbranch :
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 19
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 6)
        { pc := 6,
          stack := [.i32 lbl],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
            1 .unit) 2 (.ext .coroSuspended),
          jvmHeap := jh0,
          heap := {} } =
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 18
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        26 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 26)
        { pc := 26,
          stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
            1 .unit) 2 (.ext .coroSuspended),
          jvmHeap := jh0,
          heap := {} } := by
    have hdrop6 :
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 6 =
        .tableswitch 0 [7, 20] 26 ::
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 7 := rfl
    rw [hdrop6, dulRunWithHandlersFast_tableswitch 18 6
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
      (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 7)
      0 [7, 20] 26 _ lbl [] rfl, dulTableswitch_invalid_label lbl hl0 hl1]
  have hthrow :
      ∃ endSt,
        Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 18
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
          26 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 26)
          { pc := 26,
            stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
              1 .unit) 2 (.ext .coroSuspended),
            jvmHeap := jh0,
            heap := {} } =
          some (.thrown (.heapRef 1), endSt) ∧
        (endSt.heap.updatablesUpdated, endSt.jvmHeap.get? 1) =
          ([], some (.instance dulClsIllegalStateEx
            [("message", .str "call to 'resume' before 'invoke' with coroutine")])) := by
    apply dulExistsWithHandlersFast (proj := fun st => (st.heap.updatablesUpdated, st.jvmHeap.get? 1))
    jvm_rfl
  obtain ⟨endSt, hrun, hproj⟩ := hthrow
  refine ⟨endSt, ?_, (Prod.mk.inj hproj).1, (Prod.mk.inj hproj).2⟩
  apply Jvm.runJvmResWithHandlers_of_fast0 (hpc := rfl)
  rw [hprefix, hbranch]
  exact hrun

/-- `appUpdatables` launcher `SuspendLambda.invoke(CoroutineScope, Continuation)` executes the
    real lifted `create` (`<init>`) and `invokeSuspend(Unit.INSTANCE)` bytecode: clones the
    coroutine, transitions `label: 0 → 1`, dispatches `Updatable.update` on `uid`, and returns
    `COROUTINE_SUSPENDED`. -/
theorem appUpdatableLauncher_invoke_equiv (uid scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 1)] := by
  jvm_prove

/-- Synthetic bridge `Function2.invoke(Object, Object)` on `appUpdatables` launcher casts to
    `(CoroutineScope, Continuation)` and executes the real lifted `invoke` -> `create` ->
    `<init>` -> `invokeSuspend` chain, transitioning `label: 0 → 1`, dispatching
    `Updatable.update`, and suspending. -/
theorem appUpdatableLauncher_invoke_1_equiv (uid scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 1)] := by
  jvm_prove

/-! ### 2. `uiUpdatables` Launcher SuspendLambda (`lambda$-1161379260$1$3$1$1$2$1$1$1$1`, 5 methods) -/

/-- `uiUpdatables` launcher `SuspendLambda.<init>` stores `$updatable` and initializes
    `SuspendLambda(2, cont)` with `label = 0`. -/
theorem uiUpdatableLauncher_init_equiv (uid contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast (.instance dulClsUiUpdLauncher [])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.updatable uid)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `uiUpdatables` launcher `SuspendLambda.create` allocates a fresh clone via the real lifted
    `<init>` bytecode, preserving `$updatable` and initializing `label = 0`. -/
theorem uiUpdatableLauncher_create_equiv (uid scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `uiUpdatables` launcher `SuspendLambda.invokeSuspend` from `label = 0`: transitions
    `label: 0 → 1`, dispatches `Updatable.update(this)`, and returns `COROUTINE_SUSPENDED`
    when `update` suspends. -/
theorem uiUpdatableLauncher_invokeSuspend_label0_suspend_equiv (uid : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 35
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0 { suspendUpdate := true }) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 0)] := by
  jvm_prove

/-- `uiUpdatables` launcher `SuspendLambda.invokeSuspend` from `label = 0`: if `Updatable.update`
    ever returns a non-suspended value (violating `Nothing` return type), throws
    `kotlin.KotlinNothingValueException` after setting `label = 1` and invoking `update`. -/
theorem uiUpdatableLauncher_invokeSuspend_label0_nonsuspend_throws_equiv (uid : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dulHooks [] (fun _ _ => none) 40
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0 { suspendUpdate := false }) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 0)] ∧
      endSt.jvmHeap.get? 1 = some (.instance dulClsNothingEx []) := by
  jvm_prove

/-- `uiUpdatables` launcher `SuspendLambda.invokeSuspend` from `label = 1`: resuming after
    `Updatable.update(): Nothing` throws `kotlin.KotlinNothingValueException`. -/
theorem uiUpdatableLauncher_invokeSuspend_label1_throws_equiv (uid : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 1)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dulHooks [] (fun _ _ => none) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.heap.updatablesUpdated = [] ∧
      endSt.jvmHeap.get? 1 = some (.instance dulClsNothingEx []) := by
  jvm_prove

/-- `uiUpdatables` launcher `SuspendLambda.invokeSuspend` with any invalid `label ∉ {0, 1}`
    throws `java.lang.IllegalStateException("call to 'resume' before 'invoke' with coroutine")`. -/
theorem uiUpdatableLauncher_invokeSuspend_invalidLabel_throws_equiv
    (uid : Nat) (lbl : UInt32) (hl0 : lbl ≠ 0) (hl1 : lbl ≠ 1) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 lbl)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dulHooks [] (fun _ _ => none) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.heap.updatablesUpdated = [] ∧
      endSt.jvmHeap.get? 1 = some (.instance dulClsIllegalStateEx
        [("message", .str "call to 'resume' before 'invoke' with coroutine")]) := by
  intro jh0
  have hprefix :
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (dulInit [(0, .heapRef 0), (1, .unit)] jh0) =
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 19
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 6)
        { pc := 6,
          stack := [.i32 lbl],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
            1 .unit) 2 (.ext .coroSuspended),
          jvmHeap := jh0,
          heap := {} } := by
    dsimp only [dulInit, Jvm.initJvmState, List.foldl]
    jvm_rfl
  have hbranch :
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 19
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 6)
        { pc := 6,
          stack := [.i32 lbl],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
            1 .unit) 2 (.ext .coroSuspended),
          jvmHeap := jh0,
          heap := {} } =
      Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 18
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        26 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 26)
        { pc := 26,
          stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
            1 .unit) 2 (.ext .coroSuspended),
          jvmHeap := jh0,
          heap := {} } := by
    have hdrop6 :
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 6 =
        .tableswitch 0 [7, 20] 26 ::
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 7 := rfl
    rw [hdrop6, dulRunWithHandlersFast_tableswitch 18 6
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
      (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 7)
      0 [7, 20] 26 _ lbl [] rfl, dulTableswitch_invalid_label lbl hl0 hl1]
  have hthrow :
      ∃ endSt,
        Jvm.runJvmResWithHandlersFast dulHooks [] (fun _ _ => none) 18
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
          26 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 26)
          { pc := 26,
            stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0))
              1 .unit) 2 (.ext .coroSuspended),
            jvmHeap := jh0,
            heap := {} } =
          some (.thrown (.heapRef 1), endSt) ∧
        (endSt.heap.updatablesUpdated, endSt.jvmHeap.get? 1) =
          ([], some (.instance dulClsIllegalStateEx
            [("message", .str "call to 'resume' before 'invoke' with coroutine")])) := by
    apply dulExistsWithHandlersFast (proj := fun st => (st.heap.updatablesUpdated, st.jvmHeap.get? 1))
    jvm_rfl
  obtain ⟨endSt, hrun, hproj⟩ := hthrow
  refine ⟨endSt, ?_, (Prod.mk.inj hproj).1, (Prod.mk.inj hproj).2⟩
  apply Jvm.runJvmResWithHandlers_of_fast0 (hpc := rfl)
  rw [hprefix, hbranch]
  exact hrun

/-- `uiUpdatables` launcher `SuspendLambda.invoke(CoroutineScope, Continuation)` executes the
    real lifted `create` (`<init>`) and `invokeSuspend(Unit.INSTANCE)` bytecode: clones the
    coroutine, transitions `label: 0 → 1`, dispatches `Updatable.update` on `uid`, and returns
    `COROUTINE_SUSPENDED`. -/
theorem uiUpdatableLauncher_invoke_equiv (uid scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 1)] := by
  jvm_prove

/-- Synthetic bridge `Function2.invoke(Object, Object)` on `uiUpdatables` launcher casts to
    `(CoroutineScope, Continuation)` and executes the real lifted `invoke` -> `create` ->
    `<init>` -> `invokeSuspend` chain, transitioning `label: 0 → 1`, dispatching
    `Updatable.update`, and suspending. -/
theorem uiUpdatableLauncher_invoke_1_equiv (uid scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DulExt).allocFast
      (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dulHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
        (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$updatable" = some (.ext (.updatable uid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) ∧
      endSt.heap.updatablesUpdated = [(uid, .heapRef 1)] := by
  jvm_prove

end DesktopApp.KotlinJvmVerification
