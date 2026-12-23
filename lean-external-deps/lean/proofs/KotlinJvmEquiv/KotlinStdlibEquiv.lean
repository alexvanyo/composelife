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
import Jvm.Tactics
import KotlinJvmBytecode
import ComposeLife.ExternalDeps.Model

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Kotlin Stdlib JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 41 lifted Kotlin stdlib methods:
- `kotlin/Pair` (10 methods)
- `kotlin/Triple` (12 methods)
- `kotlin/ResultKt` (14 methods)
- `kotlin/coroutines/intrinsics/IntrinsicsKt` & `IntrinsicsKt__IntrinsicsKt` (5 methods)
-/

/-- Symbolic non-null JVM object carrying arbitrary identity, `hashCode`, and `toString` text. -/
structure StdlibObj where
  id : Nat
  hash : UInt32
  str : String
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for Kotlin stdlib JVM bytecode verification. -/
inductive StdlibExt where
  | obj (id : Nat) (hash : UInt32) (str : String)
  | companion (cls : String)
  | coroutineSuspended
  | fn0 (fnId : Nat)
  | fn1 (fnId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Structural equality on `StdlibExt` values (reflexive on every constructor). -/
def stdlibBeqExt : StdlibExt → StdlibExt → Bool
  | .obj id1 _ _, .obj id2 _ _ => id1 == id2
  | .companion c1, .companion c2 => c1 == c2
  | .coroutineSuspended, .coroutineSuspended => true
  | .fn0 a, .fn0 b => a == b
  | .fn1 a, .fn1 b => a == b
  | _, _ => false

/-- Higher-order callback environment and invocation trace for `ResultKt` verification. -/
structure StdlibEnv where
  fn0Eval : Nat → JvmVal StdlibExt := fun _ => .null
  fn1Eval : Nat → JvmVal StdlibExt → JvmVal StdlibExt := fun _ _ => .null
  invoked : List (Nat × Option (JvmVal StdlibExt)) := []

/-- Lift a nullable symbolic `StdlibObj` into `JvmVal StdlibExt`. -/
def stdlibOptVal : Option StdlibObj → JvmVal StdlibExt
  | none => .null
  | some o => .ext (.obj o.id o.hash o.str)

/-- Pure Kotlin `Any?.hashCode()` specification for `Option StdlibObj`. -/
def stdlibOptHash : Option StdlibObj → UInt32
  | none => 0
  | some o => o.hash

/-- Pure Java `String.valueOf(Object)` specification for `Option StdlibObj`. -/
def stdlibOptStr : Option StdlibObj → String
  | none => "null"
  | some o => o.str

/-- Pure Kotlin `Intrinsics.areEqual` specification for `Option StdlibObj`. -/
def stdlibOptEq : Option StdlibObj → Option StdlibObj → Bool
  | none, none => true
  | some a, some b => a.id == b.id
  | _, _ => false

/-- Pure `String.valueOf(Object)` conversion used by `StringBuilder.append(Object)`. -/
def stdlibValToString? : JvmVal StdlibExt → Option String
  | .null => some "null"
  | .str s => some s
  | .boxedInt n => some (i32ToDecimalString n)
  | .boxedLong n => some (i64ToDecimalString n)
  | .boxedBool b => some (if b then "true" else "false")
  | .ext (.obj _ _ s) => some s
  | .ext .coroutineSuspended => some "COROUTINE_SUSPENDED"
  | _ => none

/-- Pure `Object.hashCode()` for non-null modeled values. -/
def stdlibValHashCode? : JvmVal StdlibExt → Option UInt32
  | .ext (.obj _ h _) => some h
  | .boxedInt n => some n
  | .boxedLong n => some (n ^^^ (n >>> 32)).toUInt32
  | .boxedBool b => some (if b then 1231 else 1237)
  | _ => none

/-- Check whether `v` is a heap-allocated instance of exact class `cls`. -/
def stdlibIsInstance (h : JvmHeap StdlibExt) (cls : String) (v : JvmVal StdlibExt) : Bool :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

/-- Extract the wrapped `exception` field if `v` is a `kotlin/Result$Failure` instance. -/
def stdlibReadFailureException? (h : JvmHeap StdlibExt) (v : JvmVal StdlibExt) :
    Option (JvmVal StdlibExt) :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance "kotlin/Result$Failure" fields) =>
      (fields.find? (fun (f, _) => f == "exception")).map Prod.snd
    | _ => none
  | _ => none

/-- Initial JVM state builder for Kotlin stdlib verification. -/
def stdlibInitState (slots : List (Nat × JvmVal StdlibExt))
    (jvmHeap : JvmHeap StdlibExt := {})
    (env : StdlibEnv := {}) : JvmState StdlibExt StdlibEnv :=
  initJvmState slots (.i32 0) env jvmHeap

/-- Self-contained JVM hooks for `Pair`, `Triple`, `ResultKt`, and `IntrinsicsKt`. -/
def stdlibHooks : JvmHooks StdlibExt StdlibEnv where
  beqExt := stdlibBeqExt
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "kotlin/Pair", "java/io/Serializable" => true
    | "kotlin/Triple", "java/io/Serializable" => true
    | "kotlin/Result$Failure", "java/io/Serializable" => true
    | "kotlin/NotImplementedError", "java/lang/Error" => true
    | "kotlin/NotImplementedError", "java/lang/Throwable" => true
    | "java/lang/Error", "java/lang/Throwable" => true
    | "java/lang/Exception", "java/lang/Throwable" => true
    | "java/lang/RuntimeException", "java/lang/Exception" => true
    | "java/lang/RuntimeException", "java/lang/Throwable" => true
    | "kotlin/coroutines/intrinsics/IntrinsicsKt",
        "kotlin/coroutines/intrinsics/IntrinsicsKt__IntrinsicsKt" => true
    | "kotlin/coroutines/intrinsics/IntrinsicsKt__IntrinsicsKt",
        "kotlin/coroutines/intrinsics/IntrinsicsKt__IntrinsicsJvmKt" => true
    | "kotlin/coroutines/intrinsics/CoroutineSingletons", "java/lang/Enum" => true
    | _, _ => defaultIsSubtypeOf subCls supCls
  resolveStatic _st cls field desc :=
    match cls, field, desc with
    | "kotlin/Result", "Companion", "Lkotlin/Result$Companion;" =>
      some (.ext (.companion "kotlin/Result$Companion"))
    | "kotlin/coroutines/intrinsics/CoroutineSingletons", "COROUTINE_SUSPENDED",
        "Lkotlin/coroutines/intrinsics/CoroutineSingletons;" =>
      some (.ext .coroutineSuspended)
    | _, _, _ => none
  stepNewClass st cls :=
    match cls with
    | "kotlin/Pair" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("first", .null), ("second", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/Triple" =>
      let (addr, h') :=
        st.jvmHeap.allocFast (.instance cls [("first", .null), ("second", .null), ("third", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/Result$Failure" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("exception", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/NotImplementedError" =>
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("detailMessage", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/Pair", "<init>", "(Ljava/lang/Object;Ljava/lang/Object;)V",
        snd :: fst :: .heapRef addr :: rest =>
      if stdlibIsInstance st.jvmHeap "kotlin/Pair" (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr (.instance "kotlin/Pair" [("first", fst), ("second", snd)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "kotlin/Triple", "<init>", "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)V",
        thd :: snd :: fst :: .heapRef addr :: rest =>
      if stdlibIsInstance st.jvmHeap "kotlin/Triple" (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr
          (.instance "kotlin/Triple" [("first", fst), ("second", snd), ("third", thd)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "kotlin/Result$Failure", "<init>", "(Ljava/lang/Throwable;)V",
        ex :: .heapRef addr :: rest =>
      if stdlibIsInstance st.jvmHeap "kotlin/Result$Failure" (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr (.instance "kotlin/Result$Failure" [("exception", ex)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "kotlin/NotImplementedError", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      if stdlibIsInstance st.jvmHeap "kotlin/NotImplementedError" (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr
          (.instance "kotlin/NotImplementedError" [("detailMessage", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "kotlin/coroutines/intrinsics/IntrinsicsKt__IntrinsicsKt", "<init>", "()V",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/intrinsics/IntrinsicsKt__IntrinsicsJvmKt", "<init>", "()V",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/StringBuilder", "append", "(Ljava/lang/Object;)Ljava/lang/StringBuilder;",
        arg :: .heapRef addr :: rest =>
      match st.jvmHeap.objects.toList[addr]?, stdlibValToString? arg with
      | some (.stringBuilder buf), some s =>
        let h' := st.jvmHeap.setFast addr (.stringBuilder (buf ++ s))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "java/lang/Object", "hashCode", "()I", recv :: rest =>
      match stdlibValHashCode? recv with
      | some h => .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | none => .inr none
    | "kotlin/Pair", "copy", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;",
        snd :: fst :: .heapRef addr :: rest =>
      if stdlibIsInstance st.jvmHeap "kotlin/Pair" (.heapRef addr) then
        let (newAddr, h') :=
          st.jvmHeap.allocFast (.instance "kotlin/Pair" [("first", fst), ("second", snd)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      else .inr none
    | "kotlin/Triple", "copy",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Triple;",
        thd :: snd :: fst :: .heapRef addr :: rest =>
      if stdlibIsInstance st.jvmHeap "kotlin/Triple" (.heapRef addr) then
        let (newAddr, h') := st.jvmHeap.allocFast
          (.instance "kotlin/Triple" [("first", fst), ("second", snd), ("third", thd)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/Result", "constructor-impl", "(Ljava/lang/Object;)Ljava/lang/Object;", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | "kotlin/Result", "exceptionOrNull-impl", "(Ljava/lang/Object;)Ljava/lang/Throwable;",
        v :: rest =>
      let ex := (stdlibReadFailureException? st.jvmHeap v).getD .null
      .inl (some { st with pc := st.pc + 1, stack := ex :: rest })
    | "kotlin/Result", "isFailure-impl", "(Ljava/lang/Object;)Z", v :: rest =>
      let flag : UInt32 := if (stdlibReadFailureException? st.jvmHeap v).isSome then 1 else 0
      .inl (some { st with pc := st.pc + 1, stack := .i32 flag :: rest })
    | "kotlin/Result", "isSuccess-impl", "(Ljava/lang/Object;)Z", v :: rest =>
      let flag : UInt32 := if (stdlibReadFailureException? st.jvmHeap v).isSome then 0 else 1
      .inl (some { st with pc := st.pc + 1, stack := .i32 flag :: rest })
    | "kotlin/ResultKt", "createFailure", "(Ljava/lang/Throwable;)Ljava/lang/Object;", ex :: rest =>
      if ex.isNull then .inr none
      else
        let (addr, h') := st.jvmHeap.allocFast (.instance "kotlin/Result$Failure" [("exception", ex)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", v :: rest =>
      if (stdlibReadFailureException? st.jvmHeap v).isSome then .inr none
      else .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/functions/Function0", "invoke", "()Ljava/lang/Object;",
        .ext (.fn0 fid) :: rest =>
      let res := st.heap.fn0Eval fid
      let hp' := { st.heap with invoked := st.heap.invoked ++ [(fid, none)] }
      .inl (some { st with pc := st.pc + 1, stack := res :: rest, heap := hp' })
    | "kotlin/jvm/functions/Function1", "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        arg :: .ext (.fn1 fid) :: rest =>
      let res := st.heap.fn1Eval fid arg
      let hp' := { st.heap with invoked := st.heap.invoked ++ [(fid, some arg)] }
      .inl (some { st with pc := st.pc + 1, stack := res :: rest, heap := hp' })
    | _, _, _, _ => .inr none

/-- Throw hook modeling `ResultKt.throwOnFailure` throwing the wrapped exception of a `Result$Failure`. -/
def stdlibThrowOnFailureHook : JvmThrowHook StdlibExt StdlibEnv
  | st, .invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" =>
    match st.stack with
    | v :: _ =>
      match stdlibReadFailureException? st.jvmHeap v with
      | some ex => some (ex, st.jvmHeap, st.heap)
      | none => none
    | _ => none
  | _, _ => none

/-- Throw hook modeling a `Function0` callback throwing exception `ex` when invoked. -/
def stdlibFn0ThrowHook (ex : JvmVal StdlibExt) : JvmThrowHook StdlibExt StdlibEnv
  | st, .invokeinterface "kotlin/jvm/functions/Function0" "invoke" "()Ljava/lang/Object;" =>
    match st.stack with
    | .ext (.fn0 fid) :: _ =>
      some (ex, st.jvmHeap, { st.heap with invoked := st.heap.invoked ++ [(fid, none)] })
    | _ => none
  | _, _ => none

/-- Throw hook modeling a `Function1` callback throwing exception `ex` when invoked. -/
def stdlibFn1ThrowHook (ex : JvmVal StdlibExt) : JvmThrowHook StdlibExt StdlibEnv
  | st, .invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" =>
    match st.stack with
    | arg :: .ext (.fn1 fid) :: _ =>
      some (ex, st.jvmHeap, { st.heap with invoked := st.heap.invoked ++ [(fid, some arg)] })
    | _ => none
  | _, _ => none

/-! ### Helper Lemmas -/

private instance : HasDefaultIsZero stdlibHooks := ⟨rfl⟩

private theorem stdlib_equalsModeled_opt (h : JvmHeap StdlibExt) (x : Option StdlibObj) :
    (stdlibOptVal x).equalsModeled h (fun e => stdlibBeqExt e e) = true := by
  cases x <;> simp [stdlibOptVal, JvmVal.equalsModeled, stdlibBeqExt]

private theorem stdlib_beqVal_opt (x y : Option StdlibObj) :
    JvmVal.beqVal stdlibBeqExt (stdlibOptVal x) (stdlibOptVal y) = stdlibOptEq x y := by
  cases x <;> cases y <;> rfl

private theorem stdlib_valToString?_opt (x : Option StdlibObj) :
    stdlibValToString? (stdlibOptVal x) = some (stdlibOptStr x) := by
  cases x <;> rfl

private theorem stdlib_readFailureException?_opt (h : JvmHeap StdlibExt) (x : Option StdlibObj) :
    stdlibReadFailureException? h (stdlibOptVal x) = none := by
  cases x <;> rfl

private theorem stdlib_runJvmResFast_areEqual_opt {f pc : Nat} {prog rest : List JvmInstr}
    {x y : Option StdlibObj} {srest : List (JvmVal StdlibExt)}
    {locs : Nat → JvmVal StdlibExt} {jh : JvmHeap StdlibExt} {hp : StdlibEnv} :
    runJvmResFast stdlibHooks (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
        ⟨pc, stdlibOptVal y :: stdlibOptVal x :: srest, locs, jh, hp⟩ =
      runJvmResFast stdlibHooks f prog (pc + 1) rest
        ⟨pc + 1, .bool (stdlibOptEq x y) :: srest, locs, jh, hp⟩ :=
  runJvmResFast_step_of_stepInstr stdlibHooks rfl (by simp)
    (by
      rw [stepInstr_areEqual stdlibHooks
        (stdlib_equalsModeled_opt jh x) (stdlib_equalsModeled_opt jh y)]
      dsimp only [stdlibHooks]
      rw [stdlib_beqVal_opt]) rfl

private theorem stdlib_runJvmResFast_sbAppendObj_opt {f pc addr : Nat}
    {prog rest : List JvmInstr} {buf : String} {x : Option StdlibObj}
    {srest : List (JvmVal StdlibExt)} {locs : Nat → JvmVal StdlibExt}
    {jh : JvmHeap StdlibExt} {hp : StdlibEnv}
    (hbuf : jh.objects.toList[addr]? = some (.stringBuilder buf)) :
    runJvmResFast stdlibHooks (f + 1) prog pc
        (.invokevirtual "java/lang/StringBuilder" "append"
          "(Ljava/lang/Object;)Ljava/lang/StringBuilder;" :: rest)
        ⟨pc, stdlibOptVal x :: .heapRef addr :: srest, locs, jh, hp⟩ =
      runJvmResFast stdlibHooks f prog (pc + 1) rest
        ⟨pc + 1, .heapRef addr :: srest, locs,
          jh.setFast addr (.stringBuilder (buf ++ stdlibOptStr x)), hp⟩ :=
  runJvmResFast_step_of_stepInstr stdlibHooks rfl (by simp)
    (by
      change (match jh.objects.toList[addr]?, stdlibValToString? (stdlibOptVal x) with
        | some (.stringBuilder b), some s =>
          Sum.inl (some (JvmState.mk (pc + 1) (.heapRef addr :: srest) locs
            (jh.setFast addr (.stringBuilder (b ++ s))) hp))
        | _, _ => Sum.inr none) = _
      rw [hbuf, stdlib_valToString?_opt]) rfl

private theorem stdlib_runJvmResFast_ifne_bool_true {f pc target : Nat} {prog rest : List JvmInstr}
    {srest : List (JvmVal StdlibExt)} {locs : Nat → JvmVal StdlibExt}
    {jh : JvmHeap StdlibExt} {hp : StdlibEnv} :
    runJvmResFast stdlibHooks (f + 1) prog pc (.ifne target :: rest)
        ⟨pc, .bool true :: srest, locs, jh, hp⟩ =
      runJvmResFast stdlibHooks f prog target (prog.drop target)
        ⟨target, srest, locs, jh, hp⟩ := rfl

private theorem stdlib_runJvmResFast_ifne_bool_false {f pc target : Nat} {prog rest : List JvmInstr}
    {srest : List (JvmVal StdlibExt)} {locs : Nat → JvmVal StdlibExt}
    {jh : JvmHeap StdlibExt} {hp : StdlibEnv} :
    runJvmResFast stdlibHooks (f + 1) prog pc (.ifne target :: rest)
        ⟨pc, .bool false :: srest, locs, jh, hp⟩ =
      runJvmResFast stdlibHooks f prog (pc + 1) rest
        ⟨pc + 1, srest, locs, jh, hp⟩ := rfl

/-! ### Part 1: `kotlin/Pair` (10 methods) -/

/-- 1/41: `Pair.<init>(Object, Object)` initializes `first` and `second` fields and returns `Unit`. -/
theorem stdlib_pair_init_equiv (a b : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", .null), ("second", .null)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Pair_init_prog
        (stdlibInitState [(0, .heapRef 0), (1, a), (2, b)] h0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some a ∧
      endSt.jvmHeap.readField? (.heapRef 0) "second" = some b := by
  intro h0
  jvm_prove

/-- 2/41: `Pair.getFirst()` reads the `first` field. -/
theorem stdlib_pair_getFirst_equiv (a b : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", a), ("second", b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Pair_getFirst_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (a, endSt) := by
  intro h0
  jvm_prove

/-- 3/41: `Pair.getSecond()` reads the `second` field. -/
theorem stdlib_pair_getSecond_equiv (a b : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", a), ("second", b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Pair_getSecond_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (b, endSt) := by
  intro h0
  jvm_prove

/-- 4/41: `Pair.toString()` formats `"(first, second)"` for arbitrary nullable elements. -/
theorem stdlib_pair_toString_equiv (a b : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", stdlibOptVal a), ("second", stdlibOptVal b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 30 Pair_toString_prog
        (stdlibInitState [(0, .heapRef 0)] h0) =
        some (.str ("(" ++ stdlibOptStr a ++ ", " ++ stdlibOptStr b ++ ")"), endSt) := by
  intro h0
  jvm_to_fast
  dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
  jvm_auto_step
  rw [stdlib_runJvmResFast_sbAppendObj_opt (buf := "(") (by rfl)]
  jvm_auto_step
  rw [stdlib_runJvmResFast_sbAppendObj_opt (buf := "(" ++ stdlibOptStr a ++ ", ") (by rfl)]
  jvm_auto_step

/-- 5/41: `Pair.component1()` returns the `first` field. -/
theorem stdlib_pair_component1_equiv (a b : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", a), ("second", b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Pair_component1_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (a, endSt) := by
  intro h0
  jvm_prove

/-- 6/41: `Pair.component2()` returns the `second` field. -/
theorem stdlib_pair_component2_equiv (a b : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", a), ("second", b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Pair_component2_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (b, endSt) := by
  intro h0
  jvm_prove

/-- 7/41: `Pair.copy(first, second)` allocates a new `kotlin/Pair` with the replacement fields. -/
theorem stdlib_pair_copy_equiv (origA origB newA newB : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", origA), ("second", origB)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Pair_copy_prog
        (stdlibInitState [(0, .heapRef 0), (1, newA), (2, newB)] h0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "first" = some newA ∧
      endSt.jvmHeap.readField? (.heapRef 1) "second" = some newB := by
  intro h0
  jvm_prove

/-- 8/41: `Pair.copy$default` defaults `first` when `mask & 1 ≠ 0` and `second` when `mask & 2 ≠ 0`. -/
theorem stdlib_pair_copy_default_equiv (origA origB newA newB : JvmVal StdlibExt) (mask : UInt32) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", origA), ("second", origB)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 40 Pair_copy_default_prog
        (stdlibInitState [(0, .heapRef 0), (1, newA), (2, newB), (3, .i32 mask), (4, .null)] h0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "first" =
        some (if mask &&& 1 == 0 then newA else origA) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "second" =
        some (if mask &&& 2 == 0 then newB else origB) := by
  intro h0
  cases hm1 : (mask &&& 1 == 0) <;> cases hm2 : (mask &&& 2 == 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte]
  · jvm_to_fast
    dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
    jvm_auto_step
    rw [runJvmResFast_ifeq_fallthrough stdlibHooks hm1]
    jvm_auto_step
    rw [runJvmResFast_ifeq_fallthrough stdlibHooks hm2]
    jvm_auto_step
    constructor <;> rfl
  · jvm_to_fast
    dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
    jvm_auto_step
    rw [runJvmResFast_ifeq_fallthrough stdlibHooks hm1]
    jvm_auto_step
    rw [runJvmResFast_ifeq_branch stdlibHooks (beq_iff_eq.mp hm2)]
    dsimp only [Pair_copy_default_prog, List.drop]
    jvm_auto_step
    constructor <;> rfl
  · jvm_to_fast
    dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
    jvm_auto_step
    rw [runJvmResFast_ifeq_branch stdlibHooks (beq_iff_eq.mp hm1)]
    dsimp only [Pair_copy_default_prog, List.drop]
    jvm_auto_step
    rw [runJvmResFast_ifeq_fallthrough stdlibHooks hm2]
    jvm_auto_step
    constructor <;> rfl
  · jvm_to_fast
    dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
    jvm_auto_step
    rw [runJvmResFast_ifeq_branch stdlibHooks (beq_iff_eq.mp hm1)]
    dsimp only [Pair_copy_default_prog, List.drop]
    jvm_auto_step
    rw [runJvmResFast_ifeq_branch stdlibHooks (beq_iff_eq.mp hm2)]
    dsimp only [Pair_copy_default_prog, List.drop]
    jvm_auto_step
    constructor <;> rfl

/-- 9/41: `Pair.hashCode()` computes `hash(first) * 31 + hash(second)` with `null ↦ 0`. -/
theorem stdlib_pair_hashCode_equiv (a b : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", stdlibOptVal a), ("second", stdlibOptVal b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 40 Pair_hashCode_prog
        (stdlibInitState [(0, .heapRef 0)] h0) =
        some (.i32 (stdlibOptHash a * 31 + stdlibOptHash b), endSt) := by
  intro h0
  cases a <;> cases b <;> jvm_prove

/-- 10a/41: `Pair.equals(this)` returns `true` (`1`) by reference identity short-circuit. -/
theorem stdlib_pair_equals_self_equiv (a b : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", stdlibOptVal a), ("second", stdlibOptVal b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Pair_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .heapRef 0)] h0) = some (.i32 1, endSt) := by
  intro h0
  jvm_prove

/-- 10b/41: `Pair.equals(null)` returns `false` (`0`). -/
theorem stdlib_pair_equals_null_equiv (a b : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Pair" [("first", stdlibOptVal a), ("second", stdlibOptVal b)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Pair_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .null)] h0) = some (.i32 0, endSt) := by
  intro h0
  jvm_prove

/-- 10c/41: `Pair.equals(nonPair)` returns `false` (`0`) when `other` is not an instance of `Pair`. -/
theorem stdlib_pair_equals_nonPair_equiv (a b : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "kotlin/Pair" [("first", stdlibOptVal a), ("second", stdlibOptVal b)],
          .instance "java/lang/Object" []
        ] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Pair_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .heapRef 1)] h0) = some (.i32 0, endSt) := by
  intro h0
  jvm_prove

/-- 10d/41: `Pair.equals(otherPair)` compares `first` and `second` structurally via `Intrinsics.areEqual`. -/
theorem stdlib_pair_equals_pair_equiv (a1 b1 a2 b2 : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "kotlin/Pair" [("first", stdlibOptVal a1), ("second", stdlibOptVal b1)],
          .instance "kotlin/Pair" [("first", stdlibOptVal a2), ("second", stdlibOptVal b2)]
        ] }
    ∃ endSt,
      runJvmRes stdlibHooks 50 Pair_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .heapRef 1)] h0) =
        some (.i32 (if stdlibOptEq a1 a2 && stdlibOptEq b1 b2 then 1 else 0), endSt) := by
  intro h0
  cases h1 : stdlibOptEq a1 a2
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
    jvm_step_n 13; dsimp only
    rw [stdlib_runJvmResFast_areEqual_opt, h1, stdlib_runJvmResFast_ifne_bool_false]
    jvm_auto_step
  · cases h2 : stdlibOptEq b1 b2
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
      jvm_step_n 13; dsimp only
      rw [stdlib_runJvmResFast_areEqual_opt, h1, stdlib_runJvmResFast_ifne_bool_true]
      dsimp only [Pair_equals_prog, List.drop]
      jvm_step_n 4; dsimp only
      rw [stdlib_runJvmResFast_areEqual_opt, h2, stdlib_runJvmResFast_ifne_bool_false]
      jvm_auto_step
    · simp only [Bool.true_and, ↓reduceIte]
      jvm_to_fast
      dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
      jvm_step_n 13; dsimp only
      rw [stdlib_runJvmResFast_areEqual_opt, h1, stdlib_runJvmResFast_ifne_bool_true]
      dsimp only [Pair_equals_prog, List.drop]
      jvm_step_n 4; dsimp only
      rw [stdlib_runJvmResFast_areEqual_opt, h2, stdlib_runJvmResFast_ifne_bool_true]
      dsimp only [Pair_equals_prog, List.drop]
      jvm_auto_step

/-! ### Part 2: `kotlin/Triple` (12 methods) -/

/-- 11/41: `Triple.<init>(Object, Object, Object)` initializes `first`, `second`, and `third`. -/
theorem stdlib_triple_init_equiv (a b c : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", .null), ("second", .null), ("third", .null)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Triple_init_prog
        (stdlibInitState [(0, .heapRef 0), (1, a), (2, b), (3, c)] h0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "first" = some a ∧
      endSt.jvmHeap.readField? (.heapRef 0) "second" = some b ∧
      endSt.jvmHeap.readField? (.heapRef 0) "third" = some c := by
  intro h0
  jvm_prove

/-- 12/41: `Triple.getFirst()` reads the `first` field. -/
theorem stdlib_triple_getFirst_equiv (a b c : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Triple_getFirst_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (a, endSt) := by
  intro h0
  jvm_prove

/-- 13/41: `Triple.getSecond()` reads the `second` field. -/
theorem stdlib_triple_getSecond_equiv (a b c : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Triple_getSecond_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (b, endSt) := by
  intro h0
  jvm_prove

/-- 14/41: `Triple.getThird()` reads the `third` field. -/
theorem stdlib_triple_getThird_equiv (a b c : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Triple_getThird_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (c, endSt) := by
  intro h0
  jvm_prove

/-- 15/41: `Triple.toString()` formats `"(first, second, third)"` for arbitrary nullable elements. -/
theorem stdlib_triple_toString_equiv (a b c : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple"
          [("first", stdlibOptVal a), ("second", stdlibOptVal b), ("third", stdlibOptVal c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 40 Triple_toString_prog
        (stdlibInitState [(0, .heapRef 0)] h0) =
        some (.str ("(" ++ stdlibOptStr a ++ ", " ++ stdlibOptStr b ++ ", " ++ stdlibOptStr c ++ ")"),
          endSt) := by
  intro h0
  jvm_to_fast
  dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
  jvm_auto_step
  rw [stdlib_runJvmResFast_sbAppendObj_opt (buf := "(") (by rfl)]
  jvm_auto_step
  rw [stdlib_runJvmResFast_sbAppendObj_opt (buf := "(" ++ stdlibOptStr a ++ ", ") (by rfl)]
  jvm_auto_step
  rw [stdlib_runJvmResFast_sbAppendObj_opt
    (buf := "(" ++ stdlibOptStr a ++ ", " ++ stdlibOptStr b ++ ", ") (by rfl)]
  jvm_auto_step

/-- 16/41: `Triple.component1()` returns the `first` field. -/
theorem stdlib_triple_component1_equiv (a b c : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Triple_component1_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (a, endSt) := by
  intro h0
  jvm_prove

/-- 17/41: `Triple.component2()` returns the `second` field. -/
theorem stdlib_triple_component2_equiv (a b c : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Triple_component2_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (b, endSt) := by
  intro h0
  jvm_prove

/-- 18/41: `Triple.component3()` returns the `third` field. -/
theorem stdlib_triple_component3_equiv (a b c : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", a), ("second", b), ("third", c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 Triple_component3_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (c, endSt) := by
  intro h0
  jvm_prove

/-- 19/41: `Triple.copy(first, second, third)` allocates a new `kotlin/Triple` with the replacement fields. -/
theorem stdlib_triple_copy_equiv (origA origB origC newA newB newC : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", origA), ("second", origB), ("third", origC)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Triple_copy_prog
        (stdlibInitState [(0, .heapRef 0), (1, newA), (2, newB), (3, newC)] h0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "first" = some newA ∧
      endSt.jvmHeap.readField? (.heapRef 1) "second" = some newB ∧
      endSt.jvmHeap.readField? (.heapRef 1) "third" = some newC := by
  intro h0
  jvm_prove

/-- 20/41: `Triple.copy$default` defaults `first`, `second`, and `third` per bits 0, 1, and 2 of `mask`. -/
theorem stdlib_triple_copy_default_equiv
    (origA origB origC newA newB newC : JvmVal StdlibExt) (mask : UInt32) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple" [("first", origA), ("second", origB), ("third", origC)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 60 Triple_copy_default_prog
        (stdlibInitState
          [(0, .heapRef 0), (1, newA), (2, newB), (3, newC), (4, .i32 mask), (5, .null)] h0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "first" =
        some (if mask &&& 1 == 0 then newA else origA) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "second" =
        some (if mask &&& 2 == 0 then newB else origB) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "third" =
        some (if mask &&& 4 == 0 then newC else origC) := by
  intro h0
  let v1 := if mask &&& 1 == 0 then newA else origA
  let v2 := if mask &&& 2 == 0 then newB else origB
  let v3 := if mask &&& 4 == 0 then newC else origC
  let proj : JvmState StdlibExt StdlibEnv →
      Option (JvmVal StdlibExt) × Option (JvmVal StdlibExt) × Option (JvmVal StdlibExt) :=
    fun s =>
      (s.jvmHeap.readField? (.heapRef 1) "first",
       s.jvmHeap.readField? (.heapRef 1) "second",
       s.jvmHeap.readField? (.heapRef 1) "third")
  have h21 : ∀ (f : Nat) (a b c : JvmVal StdlibExt),
      let locs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
        (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 b) 3 c) 4 (.i32 mask)) 5 .null
      (runJvmResFast stdlibHooks (f + 8) Triple_copy_default_prog 21 (Triple_copy_default_prog.drop 21)
        ⟨21, [], locs, h0, {}⟩).map (fun p => (p.1, proj p.2)) =
        some (.heapRef 1, (some a, some b, some c)) := by
    intro f a b c locs
    dsimp only [Triple_copy_default_prog, List.drop, locs, h0, proj]
    jvm_auto_step
  have h14 : ∀ (f : Nat) (a b : JvmVal StdlibExt),
      let locs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
        (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 b) 3 newC) 4 (.i32 mask)) 5 .null
      (runJvmResFast stdlibHooks (f + 16) Triple_copy_default_prog 14 (Triple_copy_default_prog.drop 14)
        ⟨14, [], locs, h0, {}⟩).map (fun p => (p.1, proj p.2)) =
        some (.heapRef 1, (some a, some b, some v3)) := by
    intro f a b locs
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (mask &&& 4 == 0))) (fun hm3 => ?_) (fun hm3 => ?_)
    · dsimp only [Triple_copy_default_prog, List.drop, locs, h0]
      jvm_step_n 3; dsimp only
      rw [runJvmResFast_ifeq_fallthrough stdlibHooks hm3]
      jvm_step_n 3; dsimp only
      have hloc : setLocal locs 3 origC =
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
            (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 b) 3 origC) 4 (.i32 mask)) 5 .null := by
        funext k; dsimp only [locs, setLocal]
        by_cases k5 : k = 5 <;> by_cases k4 : k = 4 <;> by_cases k3 : k = 3 <;> simp [k5, k4, k3]
      dsimp only [locs] at hloc
      rw [hloc]
      have htail := h21 (f + 1) a b origC
      dsimp only [Triple_copy_default_prog, List.drop, h0] at htail ⊢
      rw [htail]; simp only [v3, hm3, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [Triple_copy_default_prog, List.drop, locs, h0]
      jvm_step_n 3; dsimp only
      rw [runJvmResFast_ifeq_branch stdlibHooks (beq_iff_eq.mp hm3)]
      have htail := h21 (f + 4) a b newC
      dsimp only [Triple_copy_default_prog, List.drop, h0] at htail ⊢
      rw [htail]; simp only [v3, hm3, ↓reduceIte]
  have h7 : ∀ (f : Nat) (a : JvmVal StdlibExt),
      let locs := setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
        (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 newB) 3 newC) 4 (.i32 mask)) 5 .null
      (runJvmResFast stdlibHooks (f + 24) Triple_copy_default_prog 7 (Triple_copy_default_prog.drop 7)
        ⟨7, [], locs, h0, {}⟩).map (fun p => (p.1, proj p.2)) =
        some (.heapRef 1, (some a, some v2, some v3)) := by
    intro f a locs
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (mask &&& 2 == 0))) (fun hm2 => ?_) (fun hm2 => ?_)
    · dsimp only [Triple_copy_default_prog, List.drop, locs, h0]
      jvm_step_n 3; dsimp only
      rw [runJvmResFast_ifeq_fallthrough stdlibHooks hm2]
      jvm_step_n 3; dsimp only
      have hloc : setLocal locs 2 origB =
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
            (fun _ => .i32 0) 0 (.heapRef 0)) 1 a) 2 origB) 3 newC) 4 (.i32 mask)) 5 .null := by
        funext k; dsimp only [locs, setLocal]
        by_cases k5 : k = 5 <;> by_cases k4 : k = 4 <;> by_cases k3 : k = 3 <;> by_cases k2 : k = 2 <;>
          simp [k5, k4, k3, k2]
      dsimp only [locs] at hloc
      rw [hloc]
      have htail := h14 (f + 1) a origB
      dsimp only [Triple_copy_default_prog, List.drop, h0] at htail ⊢
      rw [htail]; simp only [v2, hm2, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [Triple_copy_default_prog, List.drop, locs, h0]
      jvm_step_n 3; dsimp only
      rw [runJvmResFast_ifeq_branch stdlibHooks (beq_iff_eq.mp hm2)]
      have htail := h14 (f + 4) a newB
      dsimp only [Triple_copy_default_prog, List.drop, h0] at htail ⊢
      rw [htail]; simp only [v2, hm2, ↓reduceIte]
  have hmain :
      (runJvmResFast stdlibHooks 60 Triple_copy_default_prog 0 Triple_copy_default_prog
        (stdlibInitState
          [(0, .heapRef 0), (1, newA), (2, newB), (3, newC), (4, .i32 mask), (5, .null)] h0)).map
        (fun p => (p.1, proj p.2)) =
        some (.heapRef 1, (some v1, some v2, some v3)) := by
    refine Or.elim (Or.symm (Bool.eq_false_or_eq_true (mask &&& 1 == 0))) (fun hm1 => ?_) (fun hm1 => ?_)
    · dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
      jvm_step_n 3; dsimp only
      rw [runJvmResFast_ifeq_fallthrough stdlibHooks hm1]
      jvm_step_n 3; dsimp only
      have hloc : setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
            (fun _ => .i32 0) 0 (.heapRef 0)) 1 newA) 2 newB) 3 newC) 4 (.i32 mask)) 5 .null) 1 origA =
          setLocal (setLocal (setLocal (setLocal (setLocal (setLocal
            (fun _ => .i32 0) 0 (.heapRef 0)) 1 origA) 2 newB) 3 newC) 4 (.i32 mask)) 5 .null := by
        funext k; dsimp only [setLocal]
        by_cases k5 : k = 5 <;> by_cases k4 : k = 4 <;> by_cases k3 : k = 3 <;>
          by_cases k2 : k = 2 <;> by_cases k1 : k = 1 <;> simp [k5, k4, k3, k2, k1]
      rw [hloc]
      have htail := h7 29 origA
      dsimp only [Triple_copy_default_prog, List.drop, h0] at htail ⊢
      rw [htail]; simp only [v1, hm1, Bool.false_eq_true, ↓reduceIte]
    · dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
      jvm_step_n 3; dsimp only
      rw [runJvmResFast_ifeq_branch stdlibHooks (beq_iff_eq.mp hm1)]
      have htail := h7 32 newA
      dsimp only [Triple_copy_default_prog, List.drop, h0] at htail ⊢
      rw [htail]; simp only [v1, hm1, ↓reduceIte]
  obtain ⟨endSt, hr, hproj⟩ :=
    runJvmRes_exists_of_proj stdlibHooks 60 Triple_copy_default_prog _ (.heapRef 1) proj
      (some v1, some v2, some v3) rfl hmain
  dsimp only [proj] at hproj
  injection hproj with hf1 hrest
  injection hrest with hf2 hf3
  exact ⟨endSt, hr, hf1, hf2, hf3⟩

/-- 21/41: `Triple.hashCode()` computes `(hash(first) * 31 + hash(second)) * 31 + hash(third)`. -/
theorem stdlib_triple_hashCode_equiv (a b c : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple"
          [("first", stdlibOptVal a), ("second", stdlibOptVal b), ("third", stdlibOptVal c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 60 Triple_hashCode_prog
        (stdlibInitState [(0, .heapRef 0)] h0) =
        some (.i32 ((stdlibOptHash a * 31 + stdlibOptHash b) * 31 + stdlibOptHash c), endSt) := by
  intro h0
  cases a <;> cases b <;> cases c <;> jvm_prove

/-- 22a/41: `Triple.equals(this)` returns `true` (`1`) by reference identity short-circuit. -/
theorem stdlib_triple_equals_self_equiv (a b c : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple"
          [("first", stdlibOptVal a), ("second", stdlibOptVal b), ("third", stdlibOptVal c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Triple_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .heapRef 0)] h0) = some (.i32 1, endSt) := by
  intro h0
  jvm_prove

/-- 22b/41: `Triple.equals(null)` returns `false` (`0`). -/
theorem stdlib_triple_equals_null_equiv (a b c : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/Triple"
          [("first", stdlibOptVal a), ("second", stdlibOptVal b), ("third", stdlibOptVal c)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Triple_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .null)] h0) = some (.i32 0, endSt) := by
  intro h0
  jvm_prove

/-- 22c/41: `Triple.equals(nonTriple)` returns `false` (`0`). -/
theorem stdlib_triple_equals_nonTriple_equiv (a b c : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "kotlin/Triple"
            [("first", stdlibOptVal a), ("second", stdlibOptVal b), ("third", stdlibOptVal c)],
          .instance "java/lang/Object" []
        ] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 Triple_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .heapRef 1)] h0) = some (.i32 0, endSt) := by
  intro h0
  jvm_prove

/-- 22d/41: `Triple.equals(otherTriple)` compares all three fields via `Intrinsics.areEqual`. -/
theorem stdlib_triple_equals_triple_equiv (a1 b1 c1 a2 b2 c2 : Option StdlibObj) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "kotlin/Triple"
            [("first", stdlibOptVal a1), ("second", stdlibOptVal b1), ("third", stdlibOptVal c1)],
          .instance "kotlin/Triple"
            [("first", stdlibOptVal a2), ("second", stdlibOptVal b2), ("third", stdlibOptVal c2)]
        ] }
    ∃ endSt,
      runJvmRes stdlibHooks 60 Triple_equals_prog
        (stdlibInitState [(0, .heapRef 0), (1, .heapRef 1)] h0) =
        some (.i32 (if stdlibOptEq a1 a2 && stdlibOptEq b1 b2 && stdlibOptEq c1 c2 then 1 else 0),
          endSt) := by
  intro h0
  cases h1 : stdlibOptEq a1 a2
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
    jvm_step_n 13; dsimp only
    rw [stdlib_runJvmResFast_areEqual_opt, h1, stdlib_runJvmResFast_ifne_bool_false]
    jvm_auto_step
  · cases h2 : stdlibOptEq b1 b2
    · simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
      jvm_step_n 13; dsimp only
      rw [stdlib_runJvmResFast_areEqual_opt, h1, stdlib_runJvmResFast_ifne_bool_true]
      dsimp only [Triple_equals_prog, List.drop]
      jvm_step_n 4; dsimp only
      rw [stdlib_runJvmResFast_areEqual_opt, h2, stdlib_runJvmResFast_ifne_bool_false]
      jvm_auto_step
    · cases h3 : stdlibOptEq c1 c2
      · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        jvm_to_fast
        dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
        jvm_step_n 13; dsimp only
        rw [stdlib_runJvmResFast_areEqual_opt, h1, stdlib_runJvmResFast_ifne_bool_true]
        dsimp only [Triple_equals_prog, List.drop]
        jvm_step_n 4; dsimp only
        rw [stdlib_runJvmResFast_areEqual_opt, h2, stdlib_runJvmResFast_ifne_bool_true]
        dsimp only [Triple_equals_prog, List.drop]
        jvm_step_n 4; dsimp only
        rw [stdlib_runJvmResFast_areEqual_opt, h3, stdlib_runJvmResFast_ifne_bool_false]
        jvm_auto_step
      · simp only [Bool.true_and, ↓reduceIte]
        jvm_to_fast
        dsimp only [stdlibInitState, initJvmState, List.foldl, h0]
        jvm_step_n 13; dsimp only
        rw [stdlib_runJvmResFast_areEqual_opt, h1, stdlib_runJvmResFast_ifne_bool_true]
        dsimp only [Triple_equals_prog, List.drop]
        jvm_step_n 4; dsimp only
        rw [stdlib_runJvmResFast_areEqual_opt, h2, stdlib_runJvmResFast_ifne_bool_true]
        dsimp only [Triple_equals_prog, List.drop]
        jvm_step_n 4; dsimp only
        rw [stdlib_runJvmResFast_areEqual_opt, h3, stdlib_runJvmResFast_ifne_bool_true]
        dsimp only [Triple_equals_prog, List.drop]
        jvm_auto_step

/-! ### Part 3: `kotlin/ResultKt` (14 methods) -/

/-- 23/41: `ResultKt.createFailure(Throwable)` wraps a non-null `Throwable` in `Result$Failure`. -/
theorem stdlib_resultKt_createFailure_equiv (msg : String) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "java/lang/Throwable" [("detailMessage", .str msg)]] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 ResultKt_createFailure_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "exception" = some (.heapRef 0) := by
  intro h0
  jvm_prove

/-- 24a/41: `ResultKt.throwOnFailure` returns `Unit` when given a non-`Result$Failure` value. -/
theorem stdlib_resultKt_throwOnFailure_success_equiv (v : Option StdlibObj) :
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks [] (fun _ _ => none) 20 ResultKt_throwOnFailure_prog
        (stdlibInitState [(0, stdlibOptVal v)]) = some (.returned .unit, endSt) := by
  cases v <;> jvm_prove

/-- 24b/41: `ResultKt.throwOnFailure` throws the wrapped `exception` when given a `Result$Failure`. -/
theorem stdlib_resultKt_throwOnFailure_failure_equiv (msg : String) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks [] (fun _ _ => none) 20 ResultKt_throwOnFailure_prog
        (stdlibInitState [(0, .heapRef 1)] h0) = some (.thrown (.heapRef 0), endSt) := by
  intro h0
  jvm_prove

/-- 25a/41: `ResultKt.runCatching(block)` returns `block()` as a success `Result` when it does not throw. -/
theorem stdlib_resultKt_runCatching_success_equiv (fid : Nat) (res : JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn0Eval := fun _ => res }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_runCatching_handlers (fun _ _ => none) 30
        ResultKt_runCatching_prog (stdlibInitState [(0, .ext (.fn0 fid))] {} env0) =
        some (.returned res, endSt) ∧
      endSt.heap.invoked = [(fid, none)] := by
  intro env0
  jvm_prove

/-- 25b/41: `ResultKt.runCatching(block)` catches a `Throwable` thrown by `block()` and wraps it in `Result$Failure`. -/
theorem stdlib_resultKt_runCatching_catch_equiv (fid : Nat) (msg : String) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "java/lang/Throwable" [("detailMessage", .str msg)]] }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_runCatching_handlers
        (stdlibFn0ThrowHook (.heapRef 0)) 40
        ResultKt_runCatching_prog (stdlibInitState [(0, .ext (.fn0 fid))] h0) =
        some (.returned (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "exception" = some (.heapRef 0) ∧
      endSt.heap.invoked = [(fid, none)] := by
  intro h0
  jvm_prove

/-- 26a/41: `ResultKt.runCatching(receiver, block)` returns `block(receiver)` on normal execution. -/
theorem stdlib_resultKt_runCatching_1_success_equiv
    (fid : Nat) (recv : JvmVal StdlibExt) (f : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => f arg }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_runCatching_1_handlers (fun _ _ => none) 30
        ResultKt_runCatching_1_prog (stdlibInitState [(0, recv), (1, .ext (.fn1 fid))] {} env0) =
        some (.returned (f recv), endSt) ∧
      endSt.heap.invoked = [(fid, some recv)] := by
  intro env0
  jvm_prove

/-- 26b/41: `ResultKt.runCatching(receiver, block)` catches a `Throwable` thrown by `block(receiver)` into `Result$Failure`. -/
theorem stdlib_resultKt_runCatching_1_catch_equiv
    (fid : Nat) (recv : JvmVal StdlibExt) (msg : String) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "java/lang/Throwable" [("detailMessage", .str msg)]] }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_runCatching_1_handlers
        (stdlibFn1ThrowHook (.heapRef 0)) 40
        ResultKt_runCatching_1_prog (stdlibInitState [(0, recv), (1, .ext (.fn1 fid))] h0) =
        some (.returned (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "exception" = some (.heapRef 0) ∧
      endSt.heap.invoked = [(fid, some recv)] := by
  intro h0
  jvm_prove

/-- 27a/41: `ResultKt.getOrThrow` returns the encapsulated value on a success `Result`. -/
theorem stdlib_resultKt_getOrThrow_success_equiv (v : Option StdlibObj) :
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks [] stdlibThrowOnFailureHook 20 ResultKt_getOrThrow_prog
        (stdlibInitState [(0, stdlibOptVal v)]) = some (.returned (stdlibOptVal v), endSt) := by
  cases v <;> jvm_prove

/-- 27b/41: `ResultKt.getOrThrow` throws the encapsulated exception on a failure `Result`. -/
theorem stdlib_resultKt_getOrThrow_failure_equiv (msg : String) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks [] stdlibThrowOnFailureHook 20 ResultKt_getOrThrow_prog
        (stdlibInitState [(0, .heapRef 1)] h0) = some (.thrown (.heapRef 0), endSt) := by
  intro h0
  jvm_prove

/-- 28a/41: `ResultKt.getOrElse` returns the encapsulated value without invoking `onFailure` on success. -/
theorem stdlib_resultKt_getOrElse_success_equiv
    (v : Option StdlibObj) (fid : Nat) (f : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => f arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_getOrElse_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] {} env0) =
        some (stdlibOptVal v, endSt) ∧
      endSt.heap.invoked = [] := by
  intro env0
  cases v <;> jvm_prove

/-- 28b/41: `ResultKt.getOrElse` invokes `onFailure(exception)` and returns its result on failure. -/
theorem stdlib_resultKt_getOrElse_failure_equiv
    (msg : String) (fid : Nat) (f : JvmVal StdlibExt → JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => f arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_getOrElse_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0 env0) =
        some (f (.heapRef 0), endSt) ∧
      endSt.heap.invoked = [(fid, some (.heapRef 0))] := by
  intro h0 env0
  jvm_prove

/-- 29a/41: `ResultKt.getOrDefault` returns the encapsulated value on a success `Result`. -/
theorem stdlib_resultKt_getOrDefault_success_equiv (v : Option StdlibObj) (dflt : JvmVal StdlibExt) :
    ∃ endSt,
      runJvmRes stdlibHooks 20 ResultKt_getOrDefault_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, dflt)]) = some (stdlibOptVal v, endSt) := by
  cases v <;> jvm_prove

/-- 29b/41: `ResultKt.getOrDefault` returns `defaultValue` on a failure `Result`. -/
theorem stdlib_resultKt_getOrDefault_failure_equiv (msg : String) (dflt : JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    ∃ endSt,
      runJvmRes stdlibHooks 20 ResultKt_getOrDefault_prog
        (stdlibInitState [(0, .heapRef 1), (1, dflt)] h0) = some (dflt, endSt) := by
  intro h0
  jvm_prove

/-- 30a/41: `ResultKt.fold` invokes `onSuccess(value)` on a success `Result`. -/
theorem stdlib_resultKt_fold_success_equiv
    (v : Option StdlibObj) (onSucc onFail : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun id arg => if id == 1 then onSucc arg else onFail arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_fold_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 1)), (2, .ext (.fn1 2))] {} env0) =
        some (onSucc (stdlibOptVal v), endSt) ∧
      endSt.heap.invoked = [(1, some (stdlibOptVal v))] := by
  intro env0
  cases v <;> jvm_prove

/-- 30b/41: `ResultKt.fold` invokes `onFailure(exception)` on a failure `Result`. -/
theorem stdlib_resultKt_fold_failure_equiv
    (msg : String) (onSucc onFail : JvmVal StdlibExt → JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun id arg => if id == 1 then onSucc arg else onFail arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_fold_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 1)), (2, .ext (.fn1 2))] h0 env0) =
        some (onFail (.heapRef 0), endSt) ∧
      endSt.heap.invoked = [(2, some (.heapRef 0))] := by
  intro h0 env0
  jvm_prove

/-- 31a/41: `ResultKt.map` applies `transform(value)` on a success `Result`. -/
theorem stdlib_resultKt_map_success_equiv
    (v : Option StdlibObj) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_map_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] {} env0) =
        some (transform (stdlibOptVal v), endSt) ∧
      endSt.heap.invoked = [(fid, some (stdlibOptVal v))] := by
  intro env0
  cases v <;> jvm_prove

/-- 31b/41: `ResultKt.map` propagates a failure `Result` unchanged without invoking `transform`. -/
theorem stdlib_resultKt_map_failure_equiv
    (msg : String) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_map_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0 env0) =
        some (.heapRef 1, endSt) ∧
      endSt.heap.invoked = [] := by
  intro h0 env0
  jvm_prove

/-- 32a/41: `ResultKt.mapCatching` returns `transform(value)` on a success `Result` when `transform` succeeds. -/
theorem stdlib_resultKt_mapCatching_success_equiv
    (v : Option StdlibObj) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_mapCatching_handlers (fun _ _ => none) 50
        ResultKt_mapCatching_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] {} env0) =
        some (.returned (transform (stdlibOptVal v)), endSt) ∧
      endSt.heap.invoked = [(fid, some (stdlibOptVal v))] := by
  intro env0
  cases v <;> jvm_prove

/-- 32b/41: `ResultKt.mapCatching` catches a `Throwable` thrown by `transform` into `Result$Failure`. -/
theorem stdlib_resultKt_mapCatching_catch_equiv
    (v : Option StdlibObj) (fid : Nat) (msg : String) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "java/lang/Throwable" [("detailMessage", .str msg)]] }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_mapCatching_handlers
        (stdlibFn1ThrowHook (.heapRef 0)) 60
        ResultKt_mapCatching_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] h0) =
        some (.returned (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "exception" = some (.heapRef 0) ∧
      endSt.heap.invoked = [(fid, some (stdlibOptVal v))] := by
  intro h0
  cases v <;> jvm_prove

/-- 32c/41: `ResultKt.mapCatching` propagates an existing failure `Result` without invoking `transform`. -/
theorem stdlib_resultKt_mapCatching_failure_equiv
    (msg : String) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_mapCatching_handlers (fun _ _ => none) 40
        ResultKt_mapCatching_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0 env0) =
        some (.returned (.heapRef 1), endSt) ∧
      endSt.heap.invoked = [] := by
  intro h0 env0
  jvm_prove

/-- 33a/41: `ResultKt.recover` returns the original value unchanged without invoking `transform` on success. -/
theorem stdlib_resultKt_recover_success_equiv
    (v : Option StdlibObj) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_recover_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] {} env0) =
        some (stdlibOptVal v, endSt) ∧
      endSt.heap.invoked = [] := by
  intro env0
  cases v <;> jvm_prove

/-- 33b/41: `ResultKt.recover` applies `transform(exception)` on a failure `Result`. -/
theorem stdlib_resultKt_recover_failure_equiv
    (msg : String) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_recover_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0 env0) =
        some (transform (.heapRef 0), endSt) ∧
      endSt.heap.invoked = [(fid, some (.heapRef 0))] := by
  intro h0 env0
  jvm_prove

/-- 34a/41: `ResultKt.recoverCatching` returns a success `Result` unchanged without invoking `transform`. -/
theorem stdlib_resultKt_recoverCatching_success_equiv
    (v : Option StdlibObj) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_recoverCatching_handlers (fun _ _ => none) 40
        ResultKt_recoverCatching_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] {} env0) =
        some (.returned (stdlibOptVal v), endSt) ∧
      endSt.heap.invoked = [] := by
  intro env0
  cases v <;> jvm_prove

/-- 34b/41: `ResultKt.recoverCatching` returns `transform(exception)` when recovering from failure succeeds. -/
theorem stdlib_resultKt_recoverCatching_failure_ok_equiv
    (msg : String) (fid : Nat) (transform : JvmVal StdlibExt → JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => transform arg }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_recoverCatching_handlers (fun _ _ => none) 50
        ResultKt_recoverCatching_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0 env0) =
        some (.returned (transform (.heapRef 0)), endSt) ∧
      endSt.heap.invoked = [(fid, some (.heapRef 0))] := by
  intro h0 env0
  jvm_prove

/-- 34c/41: `ResultKt.recoverCatching` catches a `Throwable` thrown by `transform` into a new `Result$Failure`. -/
theorem stdlib_resultKt_recoverCatching_failure_catch_equiv
    (msg1 msg2 : String) (fid : Nat) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg1)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)],
          .instance "java/lang/Throwable" [("detailMessage", .str msg2)]
        ] }
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks ResultKt_recoverCatching_handlers
        (stdlibFn1ThrowHook (.heapRef 2)) 60
        ResultKt_recoverCatching_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0) =
        some (.returned (.heapRef 3), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "exception" = some (.heapRef 2) ∧
      endSt.heap.invoked = [(fid, some (.heapRef 0))] := by
  intro h0
  jvm_prove

/-- 35a/41: `ResultKt.onFailure` returns the original success `Result` without invoking `action`. -/
theorem stdlib_resultKt_onFailure_success_equiv
    (v : Option StdlibObj) (fid : Nat) (action : JvmVal StdlibExt → JvmVal StdlibExt) :
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => action arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_onFailure_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] {} env0) =
        some (stdlibOptVal v, endSt) ∧
      endSt.heap.invoked = [] := by
  intro env0
  cases v <;> jvm_prove

/-- 35b/41: `ResultKt.onFailure` invokes `action(exception)` for its side effect and returns the original failure `Result`. -/
theorem stdlib_resultKt_onFailure_failure_equiv
    (msg : String) (fid : Nat) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun _ _ => .unit }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_onFailure_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0 env0) =
        some (.heapRef 1, endSt) ∧
      endSt.heap.invoked = [(fid, some (.heapRef 0))] := by
  intro h0 env0
  jvm_prove

/-- 36a/41: `ResultKt.onSuccess` invokes `action(value)` for its side effect and returns the original success `Result`. -/
theorem stdlib_resultKt_onSuccess_success_equiv
    (v : Option StdlibObj) (fid : Nat) :
    let env0 : StdlibEnv := { fn1Eval := fun _ _ => .unit }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_onSuccess_prog
        (stdlibInitState [(0, stdlibOptVal v), (1, .ext (.fn1 fid))] {} env0) =
        some (stdlibOptVal v, endSt) ∧
      endSt.heap.invoked = [(fid, some (stdlibOptVal v))] := by
  intro env0
  cases v <;> jvm_prove

/-- 36b/41: `ResultKt.onSuccess` returns the original failure `Result` without invoking `action`. -/
theorem stdlib_resultKt_onSuccess_failure_equiv
    (msg : String) (fid : Nat) (action : JvmVal StdlibExt → JvmVal StdlibExt) :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[
          .instance "java/lang/Throwable" [("detailMessage", .str msg)],
          .instance "kotlin/Result$Failure" [("exception", .heapRef 0)]
        ] }
    let env0 : StdlibEnv := { fn1Eval := fun _ arg => action arg }
    ∃ endSt,
      runJvmRes stdlibHooks 30 ResultKt_onSuccess_prog
        (stdlibInitState [(0, .heapRef 1), (1, .ext (.fn1 fid))] h0 env0) =
        some (.heapRef 1, endSt) ∧
      endSt.heap.invoked = [] := by
  intro h0 env0
  jvm_prove

/-! ### Part 4: `kotlin/coroutines/intrinsics/IntrinsicsKt` & `IntrinsicsKt__IntrinsicsKt` (5 methods) -/

/-- 37/41: `IntrinsicsKt.<init>()` delegates to `IntrinsicsKt__IntrinsicsKt.<init>()` and returns `Unit`. -/
theorem stdlib_intrinsicsKt_init_equiv :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/IntrinsicsKt" []] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 IntrinsicsKt_init_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 38/41: `IntrinsicsKt__IntrinsicsKt.suspendCoroutineUninterceptedOrReturn` allocates and throws
`kotlin/NotImplementedError` with the intrinsic message. -/
theorem stdlib_intrinsicsKt_suspendCoroutineUninterceptedOrReturn_equiv
    (block : JvmVal StdlibExt) (cont : JvmVal StdlibExt) :
    ∃ endSt,
      runJvmResWithHandlers stdlibHooks [] (fun _ _ => none) 15
        IntrinsicsKt__IntrinsicsKt_suspendCoroutineUninterceptedOrReturn_prog
        (stdlibInitState [(0, block), (1, cont)]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str "Implementation of suspendCoroutineUninterceptedOrReturn is intrinsic") := by
  jvm_prove

/-- 39/41: `IntrinsicsKt__IntrinsicsKt.getCOROUTINE_SUSPENDED()` returns `CoroutineSingletons.COROUTINE_SUSPENDED`. -/
theorem stdlib_intrinsicsKt_getCOROUTINE_SUSPENDED_equiv :
    ∃ endSt,
      runJvmRes stdlibHooks 10 IntrinsicsKt__IntrinsicsKt_getCOROUTINE_SUSPENDED_prog
        (stdlibInitState []) = some (.ext .coroutineSuspended, endSt) := by
  jvm_prove

/-- 40/41: `IntrinsicsKt__IntrinsicsKt.getCOROUTINE_SUSPENDED$annotations()` is a no-op returning `Unit`. -/
theorem stdlib_intrinsicsKt_getCOROUTINE_SUSPENDED_annotations_equiv :
    ∃ endSt,
      runJvmRes stdlibHooks 5 IntrinsicsKt__IntrinsicsKt_getCOROUTINE_SUSPENDED_annotations_prog
        (stdlibInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 41/41: `IntrinsicsKt__IntrinsicsKt.<init>()` delegates to `IntrinsicsKt__IntrinsicsJvmKt.<init>()` and returns `Unit`. -/
theorem stdlib_intrinsicsKt_impl_init_equiv :
    let h0 : JvmHeap StdlibExt :=
      { objects := #[.instance "kotlin/coroutines/intrinsics/IntrinsicsKt__IntrinsicsKt" []] }
    ∃ endSt,
      runJvmRes stdlibHooks 10 IntrinsicsKt__IntrinsicsKt_init_prog
        (stdlibInitState [(0, .heapRef 0)] h0) = some (.unit, endSt) := by
  intro h0
  jvm_prove

end ExternalDeps.KotlinJvmVerification
