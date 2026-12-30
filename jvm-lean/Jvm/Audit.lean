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

import Lean

namespace Jvm

open Lean in
/-- Whether `a` is an axiom added by `bv_check` or `bv_decide` to trust the compiled LRAT checker. -/
def isJvmBvCheckAxiom (env : Environment) (a : Name) : Bool :=
  let named := match a with
    | .str (.str (.str _ "_native") "bv_decide") _ => true
    | _ => false
  named && match env.find? a with
    | some (.axiomInfo info) =>
      info.type.isAppOfArity ``Eq 3 &&
        (info.type.getArg! 1).isAppOfArity `Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 &&
        (info.type.getArg! 2).isConstOf ``Bool.true
    | _ => false

open Lean Meta in
private unsafe def evalBoolUnsafe (e : Expr) : MetaM Bool :=
  evalExpr Bool (mkConst ``Bool) e

open Lean Meta in
@[implemented_by evalBoolUnsafe]
private opaque evalBool (e : Expr) : MetaM Bool

open Lean Meta in
/--
`isJvmBvCheckAxiom`, and the axiom's certificate actually checks: re-runs the compiled LRAT checker on the
`verifyBVExpr e cert` it asserts. An axiom of that name and shape added by other means (say a metaprogram) with a
false certificate is rejected rather than trusted.
-/
def isVerifiedJvmBvCheckAxiom (a : Name) : MetaM Bool := do
  let env ← getEnv
  unless isJvmBvCheckAxiom env a do return false
  let some (.axiomInfo info) := env.find? a | return false
  evalBool (info.type.getArg! 1)

open Lean in
/-- The axioms of `n` outside `propext`, `Classical.choice`, `Quot.sound` and verified `bv_check` axioms. -/
def nonStandardAxioms (n : Name) : MetaM (Array Name) := do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let axioms ← Lean.collectAxioms n
  axioms.filterM fun a => return !allowed.contains a && !(← isVerifiedJvmBvCheckAxiom a)

open Lean in
private inductive JvmExecKind where
  | standard (progArgIdx fuelArgIdx stateArgIdx : Nat) (handlersArgIdx? : Option Nat := none)
  | fast (fuelArgIdx progArgIdx pcArgIdx instrsArgIdx : Nat) (handlersArgIdx? : Option Nat := none)
  | mt (schedArgIdx stateArgIdx : Nat) (isBursts : Bool)
  deriving DecidableEq

private inductive ExecOutcomeMode where
  | plain
  | withHandlers
  | mtStepped (scheduledTids : Array Nat)
  deriving DecidableEq

open Lean in
/-- Resolve `fn` (following thin local alias definitions) to a canonical `Jvm.runJvm*` or
`Jvm.Concurrency.runMt*` executor. Rejects suffix spoofing (e.g., `fake_runJvm`). -/
private def resolveJvmExecKind (env : Environment) (fn : Name) (depth : Nat := 4) : Option JvmExecKind :=
  match fn with
  | `Jvm.runJvm | `Jvm.runJvmRes =>
    some (.standard (progArgIdx := 4) (fuelArgIdx := 3) (stateArgIdx := 5) (handlersArgIdx? := none))
  | `Jvm.runJvmWithHandlers | `Jvm.runJvmResWithHandlers =>
    some (.standard (progArgIdx := 6) (fuelArgIdx := 5) (stateArgIdx := 7) (handlersArgIdx? := some 3))
  | `Jvm.runJvmFast | `Jvm.runJvmResFast | `Jvm.runJvmValFast =>
    some (.fast (fuelArgIdx := 3) (progArgIdx := 4) (pcArgIdx := 5) (instrsArgIdx := 6) (handlersArgIdx? := none))
  | `Jvm.runJvmResWithHandlersFast =>
    some (.fast (fuelArgIdx := 5) (progArgIdx := 6) (pcArgIdx := 7) (instrsArgIdx := 8) (handlersArgIdx? := some 3))
  | `Jvm.Concurrency.runMtSchedule =>
    some (.mt (schedArgIdx := 5) (stateArgIdx := 6) (isBursts := false))
  | `Jvm.Concurrency.runMtBursts =>
    some (.mt (schedArgIdx := 5) (stateArgIdx := 6) (isBursts := true))
  | _ =>
    match depth with
    | 0 => none
    | d + 1 =>
      match env.find? fn with
      | some (.defnInfo info) => Id.run do
        let mut body := info.value
        let mut lamCount := 0
        while body.isLambda do
          body := body.bindingBody!
          lamCount := lamCount + 1
        let headArgs := body.getAppArgs
        match body.getAppFn.constName? with
        | some inner =>
          -- Map canonical argument positions back through partial application / lambda wrapper.
          let mapArg (canonIdx : Nat) : Option Nat :=
            if canonIdx < headArgs.size then
              match headArgs[canonIdx]! with
              | .bvar bi => some (lamCount - 1 - bi)
              | _ => none
            else
              some (lamCount + (canonIdx - headArgs.size))
          let mapOptArg : Option Nat → Option (Option Nat)
            | none => some none
            | some idx => (mapArg idx).map some
          match resolveJvmExecKind env inner d with
          | some (.standard pIdx fIdx sIdx hIdx?) =>
            match mapArg pIdx, mapArg fIdx, mapArg sIdx, mapOptArg hIdx? with
            | some p', some f', some s', some h' => return some (.standard p' f' s' h')
            | _, _, _, _ => return none
          | some (.fast fIdx pIdx pcIdx iIdx hIdx?) =>
            match mapArg fIdx, mapArg pIdx, mapArg pcIdx, mapArg iIdx, mapOptArg hIdx? with
            | some f', some p', some pc', some i', some h' => return some (.fast f' p' pc' i' h')
            | _, _, _, _, _ => return none
          | some (.mt scIdx stIdx isB) =>
            match mapArg scIdx, mapArg stIdx with
            | some sc', some st' => return some (.mt sc' st' isB)
            | _, _ => return none
          | none => return none
        | none => return none
      | _ => none

open Lean in
/-- What a theorem statement concludes: `ty` with every leading `∀`/`→` binder stripped. -/
def theoremConclusion (ty : Expr) : Expr := Id.run do
  let mut cur := ty
  while cur.isForall do
    cur := cur.bindingBody!
  return cur

open Lean in
/-- The types of a theorem statement's leading binders: its parameters and hypotheses. -/
def theoremBinderTypes (ty : Expr) : Array Expr := Id.run do
  let mut cur := ty
  let mut out := #[]
  while cur.isForall do
    out := out.push cur.bindingDomain!
    cur := cur.bindingBody!
  return out

open Lean in
private partial def extractGroundNat? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | e' =>
    if e'.isAppOfArity ``OfNat.ofNat 3 then
      match (e'.getArg! 1).consumeMData with
      | .lit (.natVal n) => some n
      | _ => none
    else if e'.isAppOfArity ``Nat.succ 1 then
      (extractGroundNat? (e'.getArg! 0)).map (· + 1)
    else none

open Lean in
private def isZeroNatExpr (e : Expr) : Bool :=
  extractGroundNat? e == some 0

open Lean in
private def extractGroundBool? (e : Expr) : Option Bool :=
  let e' := e.consumeMData
  if e'.isConstOf ``Bool.true then some true
  else if e'.isConstOf ``Bool.false then some false
  else none

open Lean in
private def isOptionNoneExpr (e : Expr) : Bool :=
  e.consumeMData.getAppFn.consumeMData.isConstOf ``Option.none

open Lean in
private def isOptionSomeExpr (e : Expr) : Bool :=
  e.consumeMData.getAppFn.consumeMData.isConstOf ``Option.some

open Lean in
/-- Whether `ty` mentions a canonical `Jvm.runJvm*` application with `progName` in its arguments. -/
def executesProg (env : Environment) (ty : Expr) (progName : Name) : Bool :=
  (ty.find? fun e =>
    e.isApp &&
    (match e.getAppFn.constName? with
    | some fn => (resolveJvmExecKind env fn).isSome
    | none => false) &&
    e.getAppArgs.any (fun arg => (arg.find? (·.isConstOf progName)).isSome)).isSome

open Lean in
private def isJvmStepperConst (c : Name) : Bool :=
  c == `Jvm.stepInstr ||
  c == `Jvm.dispatchException ||
  c == `Jvm.handlerMatches ||
  c == `Jvm.stepFastUntil ||
  c == `Jvm.stepFastN ||
  c == `Jvm.stepFastWithHandlersUntil ||
  c == `Jvm.stepFastWithHandlersN ||
  c == `Jvm.stepListAt ||
  c == `Jvm.stepListAtClean ||
  c == `Jvm.stepBlock ||
  c == `Jvm.afterBlock ||
  c == `Jvm.stepBlockChunk ||
  c == `Jvm.stepBlockChunkWith ||
  c == `Jvm.afterBlockChunk ||
  c == `Jvm.stepResBlockChunk ||
  c == `Jvm.stepResBlockChunkWith ||
  c == `Jvm.afterResBlockChunk ||
  c == `Jvm.Concurrency.stepMtThread ||
  c == `Jvm.Concurrency.dispatchMtException

open Lean in
private def isJvmExecOrStepper (env : Environment) (c : Name) : Bool :=
  (resolveJvmExecKind env c).isSome || isJvmStepperConst c

open Lean in
private def mentionsAnyJvmExecOrStepper (env : Environment) (ty : Expr) : Bool :=
  (ty.find? fun e =>
    match e.constName? with
    | some c => isJvmExecOrStepper env c
    | none => false).isSome

open Lean in
private def isStdLibRoot (n : Name) : Bool :=
  match n.getRoot with
  | `Init | `Std | `Lean | `Batteries | `Mathlib | `Aesop | `Qq | `ProofWidgets => true
  | _ => false

open Lean in
private def isStdLibConst (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => false
  | some modIdx =>
    match env.header.moduleNames[modIdx.toNat]? with
    | none => false
    | some modName => isStdLibRoot modName

open Lean in
/-- Worklist traversal over user-defined constants (both `.defnInfo` and `.inductInfo` constructors)
checking whether `pred` is reachable from `roots`. Fails closed (`true`) if `budget` is exhausted. -/
private def constGraphMentions (env : Environment) (roots : Array Name)
    (pred : Name → Bool) (budget : Nat := 4096) : Bool :=
  let rec go (fuel : Nat) (work : List Name) (visited : NameSet) : Bool :=
    match work with
    | [] => false
    | c :: rest =>
      if pred c then true
      else if visited.contains c || isStdLibConst env c then go fuel rest visited
      else
        match fuel with
        | 0 => true
        | fuel' + 1 =>
          let visited' := visited.insert c
          let nextConsts : Array Name :=
            match env.find? c with
            | some (.defnInfo info) => info.value.getUsedConstants ++ info.type.getUsedConstants
            | some (.inductInfo info) =>
              let ctorConsts := info.ctors.foldl (init := #[]) fun acc ctor =>
                match env.find? ctor with
                | some (.ctorInfo ci) => acc ++ ci.type.getUsedConstants
                | _ => acc
              info.type.getUsedConstants ++ ctorConsts
            | some (.thmInfo info) => info.type.getUsedConstants
            | _ => #[]
          go fuel' (nextConsts.toList ++ rest) visited'
  go budget roots.toList {}

open Lean in
private def defnMentionsProgOrExec (env : Environment) (c progName : Name) : Bool :=
  constGraphMentions env #[c] (fun sub => sub == progName || isJvmExecOrStepper env sub)

open Lean in
private def exprGraphMentionsExec (env : Environment) (e : Expr) : Bool :=
  constGraphMentions env e.getUsedConstants (isJvmExecOrStepper env)

open Lean in
private def exprGraphMentionsProg (env : Environment) (e : Expr) (progName : Name) : Bool :=
  constGraphMentions env e.getUsedConstants (· == progName)

open Lean in
private def mentionsProgConst (e : Expr) (progName : Name) : Bool :=
  (e.find? (·.isConstOf progName)).isSome

open Lean Meta in
private partial def extractGroundStrM (env : Environment) (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  match e with
  | .lit (.strVal s) => return some s
  | _ =>
    if e.isAppOfArity ``HAppend.hAppend 6 then
      match ← extractGroundStrM env (e.getArg! 4), ← extractGroundStrM env (e.getArg! 5) with
      | some a, some b => return some (a ++ b)
      | _, _ => return none
    else if e.isAppOfArity ``String.append 2 then
      match ← extractGroundStrM env (e.getArg! 0), ← extractGroundStrM env (e.getArg! 1) with
      | some a, some b => return some (a ++ b)
      | _, _ => return none
    else
      let eW ← whnf e
      match eW with
      | .lit (.strVal s) => return some s
      | _ => return none

open Lean Meta in
private partial def collectResolverTableM (env : Environment) (e : Expr) :
    MetaM (Option (FVarId × Array String)) := do
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    match ← collectResolverTableM env (e.getArg! 0), ← collectResolverTableM env (e.getArg! 1) with
    | some (rp1, ks1), some (rp2, ks2) =>
      if rp1 == rp2 && ks2.all (fun k => !ks1.contains k) then
        return some (rp1, ks1 ++ ks2)
      else return none
    | _, _ => return none
  else if e.isAppOfArity ``Eq 3 then
    let lhs := (e.getArg! 1).consumeMData
    let rhs := (e.getArg! 2).consumeMData
    match lhs with
    | .app (.fvar rpId) keyExpr =>
      if rhs.isAppOfArity ``Option.some 2 && !rhs.containsFVar rpId then
        match ← extractGroundStrM env keyExpr with
        | some k => return some (rpId, #[k])
        | none => return none
      else return none
    | _ => return none
  else return none

open Lean Meta in
/-- Recognizes a benign, unconditionally satisfiable callee-resolver binding hypothesis for a free
variable `rpId`: either `∀ tag p, lookup tag = some p → rp tag = some p` or a conjunction of
distinct string-key bindings `rp k_i = some prog_i`. -/
private def resolverBindingFVarM (env : Environment) (e : Expr) : MetaM (Option FVarId) := do
  let e := e.consumeMData
  match e with
  | .forallE _ _ (.forallE _ _ (.forallE _ hyp concl _) _) _ =>
    let h := hyp.consumeMData
    let c := concl.consumeMData
    if h.isAppOfArity ``Eq 3 && c.isAppOfArity ``Eq 3 then
      let hLhs := (h.getArg! 1).consumeMData
      let hRhs := (h.getArg! 2).consumeMData
      let cLhs := (c.getArg! 1).consumeMData
      let cRhs := (c.getArg! 2).consumeMData
      let hRhsOk := hRhs.isAppOfArity ``Option.some 2 && (hRhs.getArg! 1).consumeMData == .bvar 0
      let cRhsOk := cRhs.isAppOfArity ``Option.some 2 && (cRhs.getArg! 1).consumeMData == .bvar 1
      match cLhs with
      | .app (.fvar rpId) cArg =>
        if hRhsOk && cRhsOk && cArg.consumeMData == .bvar 2 &&
            !hLhs.containsFVar rpId && !hLhs.hasLooseBVar 0 then
          return some rpId
        else return none
      | _ => return none
    else return none
  | _ =>
    match ← collectResolverTableM env e with
    | some (rpId, _) => return some rpId
    | none => return none

open Lean Meta in
private partial def expandHypForProgCheck (env : Environment) (e : Expr) (progName : Name)
    (depth : Nat := 32) : MetaM Expr := do
  let e ← Core.betaReduce e.consumeMData
  if depth == 0 then return e
  Meta.transform e (pre := fun sub => do
    let sub ← Core.betaReduce sub.consumeMData
    if sub.isApp then
      match sub.getAppFn.constName? with
      | some c =>
        if c != progName && !isJvmExecOrStepper env c then
          let argsHaveProg := sub.getAppArgs.any fun a => (a.find? (·.isConstOf progName)).isSome
          if argsHaveProg || defnMentionsProgOrExec env c progName then
            match env.find? c with
            | some (.defnInfo info) =>
              if info.levelParams.length == sub.getAppFn.constLevels!.length then
                let unfolded := info.value.instantiateLevelParams info.levelParams sub.getAppFn.constLevels!
                let applied ← Core.betaReduce (mkAppN unfolded sub.getAppArgs)
                let rec' ← expandHypForProgCheck env applied progName (depth - 1)
                return .done rec'
            | _ => pure ()
      | none => pure ()
    else if let .const c ls := sub then
      if c != progName && !isJvmExecOrStepper env c && defnMentionsProgOrExec env c progName then
        match env.find? c with
        | some (.defnInfo info) =>
          if info.levelParams.length == ls.length then
            let unfolded := info.value.instantiateLevelParams info.levelParams ls
            let rec' ← expandHypForProgCheck env unfolded progName (depth - 1)
            return .done rec'
        | _ => pure ()
    return .continue sub)

open Lean Meta in
/-- Whether hypothesis `dom` assumes any JVM execution/stepper result (preventing equivalent-program
copying and `stepListAt`/`stepInstr` assumption begging, even behind wrapper defs, structures, or
beta-redexes) or mentions `progName` outside a benign callee-resolver binding hypothesis. -/
def assumesProgM (dom : Expr) (progName : Name) : MetaM Bool := do
  let env ← getEnv
  if mentionsAnyJvmExecOrStepper env dom || exprGraphMentionsExec env dom then
    return true
  let hasProg := mentionsProgConst dom progName || exprGraphMentionsProg env dom progName
  let expanded ← expandHypForProgCheck env dom progName 32
  if mentionsAnyJvmExecOrStepper env expanded || exprGraphMentionsExec env expanded then
    return true
  if hasProg || mentionsProgConst expanded progName then
    if (← resolverBindingFVarM env expanded).isSome then
      return false
    return true
  return false

open Lean in
def referencesJvmExec (env : Environment) (consts : Array Name) : Bool :=
  consts.any fun c => (resolveJvmExecKind env c).isSome

open Lean Meta in
/-- Strip metadata, `id`/`Function.id`, beta-redexes, and local `let` fvars without ever unfolding
`Jvm.runJvm*` or `progName`. -/
private partial def stripTrivialWrappers (e : Expr) (depth : Nat := 16) : MetaM Expr := do
  if depth == 0 then return e.consumeMData
  let e := e.consumeMData.headBeta
  match e with
  | .fvar fv =>
    match ← fv.getValue? with
    | some val => stripTrivialWrappers val (depth - 1)
    | none => return e
  | .letE _ _ val body _ =>
    stripTrivialWrappers (body.instantiate1 val) (depth - 1)
  | _ =>
    if e.isAppOf ``id && e.getAppNumArgs ≥ 2 then
      let args := e.getAppArgs
      let inner := mkAppN args[1]! (args.extract 2 args.size)
      stripTrivialWrappers inner (depth - 1)
    else if e.isAppOf ``Function.const && e.getAppNumArgs ≥ 4 then
      let args := e.getAppArgs
      let inner := mkAppN args[2]! (args.extract 4 args.size)
      stripTrivialWrappers inner (depth - 1)
    else
      return e

open Lean Meta in
private def whnfSafeNoExec (env : Environment) (e : Expr) : MetaM Expr := do
  let e' ← stripTrivialWrappers e
  if referencesJvmExec env e'.getUsedConstants then
    return e'
  else
    whnf e'

open Lean Meta in
private def extractGroundNatM (env : Environment) (e : Expr) : MetaM (Option Nat) := do
  if let some n := extractGroundNat? e then return some n
  let e' ← whnfSafeNoExec env e
  return extractGroundNat? e'

open Lean Meta in
private def isZeroNatM (env : Environment) (e : Expr) : MetaM Bool := do
  return (← extractGroundNatM env e) == some 0

open Lean Meta in
private def isNatSuccShiftOf (env : Environment) (a b : Expr) : Nat → MetaM Bool
  | 0 => return false
  | fuel + 1 => do
  let bW ← whnfSafeNoExec env b
  if bW.isAppOfArity ``Nat.succ 1 then
    let inner ← whnfSafeNoExec env (bW.getArg! 0)
    if inner == a then return true
    isNatSuccShiftOf env a inner fuel
  else if bW.isAppOfArity ``Nat.add 2 then
    let l ← whnfSafeNoExec env (bW.getArg! 0)
    let r ← whnfSafeNoExec env (bW.getArg! 1)
    if l == a then
      match ← extractGroundNatM env r with
      | some k => return k > 0
      | none => return false
    else if r == a then
      match ← extractGroundNatM env l with
      | some k => return k > 0
      | none => return false
    else return false
  else if bW.isAppOfArity ``HAdd.hAdd 6 then
    let ty ← whnfSafeNoExec env (bW.getArg! 0)
    if ty.isConstOf ``Nat then
      let l ← whnfSafeNoExec env (bW.getArg! 4)
      let r ← whnfSafeNoExec env (bW.getArg! 5)
      if l == a then
        match ← extractGroundNatM env r with
        | some k => return k > 0
        | none => return false
      else if r == a then
        match ← extractGroundNatM env l with
        | some k => return k > 0
        | none => return false
      else return false
    else return false
  else return false

open Lean Meta in
private def isVacuousEqM (env : Environment) (lhs0 rhs0 : Expr) : Nat → MetaM Bool
  | 0 => return false
  | depth + 1 => do
  let lhs ← whnfSafeNoExec env lhs0
  let rhs ← whnfSafeNoExec env rhs0
  if (← isNatSuccShiftOf env lhs rhs 16) || (← isNatSuccShiftOf env rhs lhs 16) then
    return true
  match extractGroundNat? lhs, extractGroundNat? rhs with
  | some a, some b => return a != b
  | _, _ =>
    match extractGroundBool? lhs, extractGroundBool? rhs with
    | some a, some b => return a != b
    | _, _ =>
      match lhs, rhs with
      | .lit (.strVal a), .lit (.strVal b) => return a != b
      | _, _ =>
        match lhs.getAppFn.constName?, rhs.getAppFn.constName? with
        | some c1, some c2 =>
          match env.find? c1, env.find? c2 with
          | some (.ctorInfo ci1), some (.ctorInfo _) =>
            if c1 != c2 then return true
            else
              let args1 := lhs.getAppArgs
              let args2 := rhs.getAppArgs
              if args1.size == args2.size then
                for i in [ci1.numParams : args1.size] do
                  if ← isVacuousEqM env args1[i]! args2[i]! depth then
                    return true
                return false
              else return false
          | _, _ => return false
        | _, _ => return false

open Lean Meta in
private def isStrictOrderTy (ty : Expr) : Bool :=
  ty.isConstOf ``Nat || ty.isConstOf ``Int ||
  ty.isConstOf ``UInt8 || ty.isConstOf ``UInt16 || ty.isConstOf ``UInt32 || ty.isConstOf ``UInt64 ||
  ty.isAppOf ``BitVec

open Lean Meta in
mutual
private def isTriviallyTrueOrInhabitedM (env : Environment) (e0 : Expr) (depth : Nat)
    (visitedTypes : Array Expr := #[]) (onFuelExhausted : Bool := true) : MetaM Bool :=
  match depth with
  | 0 => return false
  | depth + 1 => do
  let e ← whnfSafeNoExec env e0
  if e.isConstOf ``True || e.isConstOf ``Unit || e.isConstOf ``PUnit then
    return true
  else if e.isAppOfArity ``And 2 then
    return (← isTriviallyTrueOrInhabitedM env (e.getArg! 0) depth visitedTypes onFuelExhausted) &&
      (← isTriviallyTrueOrInhabitedM env (e.getArg! 1) depth visitedTypes onFuelExhausted)
  else if e.isAppOfArity ``Or 2 then
    if ← isTriviallyTrueOrInhabitedM env (e.getArg! 0) depth visitedTypes onFuelExhausted then return true
    isTriviallyTrueOrInhabitedM env (e.getArg! 1) depth visitedTypes onFuelExhausted
  else if e.isAppOfArity ``Not 1 then
    isVacuousPropM env (e.getArg! 0) depth visitedTypes onFuelExhausted
  else if let .forallE _ lhs body _ := e then
    if !body.hasLooseBVar 0 then
      if ← isVacuousPropM env lhs depth visitedTypes onFuelExhausted then return true
      isTriviallyTrueOrInhabitedM env body depth visitedTypes onFuelExhausted
    else return false
  else if e.isAppOfArity ``Exists 2 || e.isAppOfArity ``Subtype 2 then
    lambdaBoundedTelescope (e.getArg! 1) 1 fun xs body => do
      if xs.size == 1 && !body.containsFVar xs[0]!.fvarId! then
        return (← isTriviallyTrueOrInhabitedM env (← inferType xs[0]!) depth visitedTypes onFuelExhausted) &&
          (← isTriviallyTrueOrInhabitedM env body depth visitedTypes onFuelExhausted)
      else return false
  else if e.isAppOfArity ``Eq 3 then
    let lhs ← whnfSafeNoExec env (e.getArg! 1)
    let rhs ← whnfSafeNoExec env (e.getArg! 2)
    return lhs == rhs
  else if e.isAppOfArity ``Ne 3 then
    isVacuousEqM env (e.getArg! 1) (e.getArg! 2) depth
  else if e.isAppOfArity ``LT.lt 4 then
    match ← extractGroundNatM env (e.getArg! 2), ← extractGroundNatM env (e.getArg! 3) with
    | some a, some b => return a < b
    | _, _ => return false
  else if e.isAppOfArity ``LE.le 4 then
    let lhs ← whnfSafeNoExec env (e.getArg! 2)
    let rhs ← whnfSafeNoExec env (e.getArg! 3)
    if lhs == rhs then return true
    match ← extractGroundNatM env lhs, ← extractGroundNatM env rhs with
    | some a, some b => return a ≤ b
    | _, _ => return false
  else if e.isAppOfArity ``Nat.lt 2 then
    match ← extractGroundNatM env (e.getArg! 0), ← extractGroundNatM env (e.getArg! 1) with
    | some a, some b => return a < b
    | _, _ => return false
  else if e.isAppOfArity ``Nat.le 2 then
    let lhs ← whnfSafeNoExec env (e.getArg! 0)
    let rhs ← whnfSafeNoExec env (e.getArg! 1)
    if lhs == rhs then return true
    match ← extractGroundNatM env lhs, ← extractGroundNatM env rhs with
    | some a, some b => return a ≤ b
    | _, _ => return false
  else
    try
      if !(← isProp e) then
        let u ← getLevel e
        if (← synthInstance? (mkApp (mkConst ``Inhabited [u]) e)).isSome then return true
        if (← synthInstance? (mkApp (mkConst ``Nonempty [u]) e)).isSome then return true
      return false
    catch _ =>
      return false

private def isVacuousPropM (env : Environment) (dom : Expr) (depth : Nat)
    (visitedTypes : Array Expr := #[]) (onFuelExhausted : Bool := true) : MetaM Bool :=
  match depth with
  | 0 => return onFuelExhausted
  | depth + 1 => do
  let d0 ← stripTrivialWrappers dom
  let d ← if d0.isConstOf ``False || d0.isConstOf ``Empty || d0.isConstOf ``PEmpty ||
      d0.isAppOfArity ``Not 1 || d0.isAppOfArity ``Ne 3 || d0.isAppOfArity ``Eq 3 ||
      d0.isAppOfArity ``And 2 || d0.isAppOfArity ``Or 2 ||
      d0.isAppOfArity ``Exists 2 || d0.isAppOfArity ``Subtype 2 ||
      d0.isAppOfArity ``LT.lt 4 || d0.isAppOfArity ``LE.le 4 ||
      d0.isAppOfArity ``Nat.lt 2 || d0.isAppOfArity ``Nat.le 2 then
    pure d0
  else
    whnfSafeNoExec env d0
  if d.isConstOf ``False || d.isConstOf ``Empty || d.isConstOf ``PEmpty then
    return true
  else if d.isAppOfArity ``Ne 3 then
    let lhs ← whnfSafeNoExec env (d.getArg! 1)
    let rhs ← whnfSafeNoExec env (d.getArg! 2)
    return lhs == rhs
  else if d.isAppOfArity ``Not 1 then
    isTriviallyTrueOrInhabitedM env (d.getArg! 0) depth visitedTypes onFuelExhausted
  else if let .forallE _ lhs body _ := d then
    if !body.hasLooseBVar 0 then
      return (← isTriviallyTrueOrInhabitedM env lhs depth visitedTypes onFuelExhausted) &&
        (← isVacuousPropM env body depth visitedTypes onFuelExhausted)
    else if body == .bvar 0 then
      return (← whnfSafeNoExec env lhs).isSort
    else return false
  else if d.isAppOfArity ``Eq 3 then
    isVacuousEqM env (d.getArg! 1) (d.getArg! 2) depth
  else if d.isAppOfArity ``LT.lt 4 then
    let ty ← whnfSafeNoExec env (d.getArg! 0)
    let lhs ← whnfSafeNoExec env (d.getArg! 2)
    let rhs ← whnfSafeNoExec env (d.getArg! 3)
    if isStrictOrderTy ty && lhs == rhs then return true
    if ty.isConstOf ``Nat && (← isZeroNatM env rhs) then return true
    match ← extractGroundNatM env lhs, ← extractGroundNatM env rhs with
    | some a, some b => return !(a < b)
    | _, _ => return false
  else if d.isAppOfArity ``LE.le 4 then
    match ← extractGroundNatM env (d.getArg! 2), ← extractGroundNatM env (d.getArg! 3) with
    | some a, some b => return !(a ≤ b)
    | _, _ => return false
  else if d.isAppOfArity ``Nat.lt 2 then
    let lhs ← whnfSafeNoExec env (d.getArg! 0)
    let rhs ← whnfSafeNoExec env (d.getArg! 1)
    if lhs == rhs then return true
    if ← isZeroNatM env rhs then return true
    match ← extractGroundNatM env lhs, ← extractGroundNatM env rhs with
    | some a, some b => return !(a < b)
    | _, _ => return false
  else if d.isAppOfArity ``Nat.le 2 then
    match ← extractGroundNatM env (d.getArg! 0), ← extractGroundNatM env (d.getArg! 1) with
    | some a, some b => return !(a ≤ b)
    | _, _ => return false
  else if d.isAppOfArity ``And 2 then
    let p := d.getArg! 0
    let q := d.getArg! 1
    if ← isVacuousPropM env p depth visitedTypes onFuelExhausted then return true
    if ← isVacuousPropM env q depth visitedTypes onFuelExhausted then return true
    return (q.isAppOfArity ``Not 1 && q.getArg! 0 == p) ||
      (p.isAppOfArity ``Not 1 && p.getArg! 0 == q)
  else if d.isAppOfArity ``Or 2 then
    return (← isVacuousPropM env (d.getArg! 0) depth visitedTypes onFuelExhausted) &&
      (← isVacuousPropM env (d.getArg! 1) depth visitedTypes onFuelExhausted)
  else if d.isAppOfArity ``Exists 2 || d.isAppOfArity ``Subtype 2 then
    lambdaBoundedTelescope (d.getArg! 1) 1 fun xs body => do
      if xs.size == 1 then
        if ← isVacuousPropM env (← inferType xs[0]!) depth visitedTypes onFuelExhausted then return true
        isVacuousPropM env body depth visitedTypes onFuelExhausted
      else return false
  else
    match d.getAppFn.constName? with
    | some indName =>
      if visitedTypes.any (· == d) then return onFuelExhausted
      match env.find? indName with
      | some (.inductInfo info) =>
        if info.ctors.isEmpty then return true
        else
          let visited' := visitedTypes.push d
          let fnLevels := d.getAppFn.constLevels!
          let dArgs := d.getAppArgs
          info.ctors.allM fun ctorName => do
            match env.find? ctorName with
            | some (.ctorInfo ci) =>
              if ci.levelParams.length == fnLevels.length && dArgs.size ≥ ci.numParams then
                let mut ctorTy := ci.type.instantiateLevelParams ci.levelParams fnLevels
                let mut paramsOk := true
                for i in List.range ci.numParams do
                  match ctorTy with
                  | .forallE _ _ b _ => ctorTy := b.instantiate1 dArgs[i]!
                  | _ => paramsOk := false
                if paramsOk then
                  forallTelescope ctorTy fun fvs ctorRet => do
                    if ← fvs.anyM (fun fv => do
                        isVacuousPropM env (← inferType fv) depth visited' onFuelExhausted) then
                      return true
                    let ctorRetW ← whnfSafeNoExec env ctorRet
                    let retArgs := ctorRetW.getAppArgs
                    let numIdx := min (dArgs.size - ci.numParams) (retArgs.size - ci.numParams)
                    for j in List.range numIdx do
                      let idxPos := ci.numParams + j
                      if ← isVacuousEqM env retArgs[idxPos]! dArgs[idxPos]! depth then
                        return true
                    return false
                else return false
              else return false
            | _ => return false
      | _ => return false
    | none => return false
end

open Lean Meta in
private partial def flattenHypConjunctsM (env : Environment) (e : Expr) (acc : Array Expr)
    (depth : Nat := 16) : MetaM (Array Expr) := do
  if depth == 0 then return acc.push e
  let e0 ← stripTrivialWrappers e
  let e' ← if e0.isAppOfArity ``And 2 then pure e0 else whnfSafeNoExec env e0
  if e'.isAppOfArity ``And 2 then
    let acc1 ← flattenHypConjunctsM env (e'.getArg! 0) acc (depth - 1)
    flattenHypConjunctsM env (e'.getArg! 1) acc1 (depth - 1)
  else
    return acc.push e'

open Lean Meta in
/-- Lightweight multi-hypothesis contradiction check: detects direct `P`/`¬P` clashes,
transitive `Eq` classes containing provably distinct values (e.g. `n = 0`, `n = 1`),
`Eq` vs `Ne` clashes, and strict/non-strict order contradictions (`a < b` vs `b ≤ a` / `a = b`). -/
private def hasContradictoryHypsM (env : Environment) (fvars : Array Expr) : MetaM Bool := do
  let mut atoms : Array Expr := #[]
  for fv in fvars do
    let dom ← inferType fv
    atoms ← flattenHypConjunctsM env dom atoms
  let mut eqPairs : Array (Expr × Expr) := #[]
  let mut nePairs : Array (Expr × Expr) := #[]
  let mut ltPairs : Array (Expr × Expr) := #[]
  let mut lePairs : Array (Expr × Expr) := #[]
  let mut negs : Array Expr := #[]
  for a in atoms do
    if a.isAppOfArity ``Eq 3 then
      let l ← whnfSafeNoExec env (a.getArg! 1)
      let r ← whnfSafeNoExec env (a.getArg! 2)
      eqPairs := eqPairs.push (l, r)
    else if a.isAppOfArity ``Ne 3 then
      let l ← whnfSafeNoExec env (a.getArg! 1)
      let r ← whnfSafeNoExec env (a.getArg! 2)
      nePairs := nePairs.push (l, r)
    else if a.isAppOfArity ``Not 1 then
      let inner ← whnfSafeNoExec env (a.getArg! 0)
      negs := negs.push inner
      if inner.isAppOfArity ``Eq 3 then
        let l ← whnfSafeNoExec env (inner.getArg! 1)
        let r ← whnfSafeNoExec env (inner.getArg! 2)
        nePairs := nePairs.push (l, r)
    else if let .forallE _ lhs body _ := a then
      if !body.hasLooseBVar 0 && body.isConstOf ``False then
        let inner ← whnfSafeNoExec env lhs
        negs := negs.push inner
        if inner.isAppOfArity ``Eq 3 then
          let l ← whnfSafeNoExec env (inner.getArg! 1)
          let r ← whnfSafeNoExec env (inner.getArg! 2)
          nePairs := nePairs.push (l, r)
    else if a.isAppOfArity ``LT.lt 4 then
      let ty ← whnfSafeNoExec env (a.getArg! 0)
      if isStrictOrderTy ty then
        let l ← whnfSafeNoExec env (a.getArg! 2)
        let r ← whnfSafeNoExec env (a.getArg! 3)
        ltPairs := ltPairs.push (l, r)
    else if a.isAppOfArity ``Nat.lt 2 then
      let l ← whnfSafeNoExec env (a.getArg! 0)
      let r ← whnfSafeNoExec env (a.getArg! 1)
      ltPairs := ltPairs.push (l, r)
    else if a.isAppOfArity ``LE.le 4 then
      let ty ← whnfSafeNoExec env (a.getArg! 0)
      if isStrictOrderTy ty then
        let l ← whnfSafeNoExec env (a.getArg! 2)
        let r ← whnfSafeNoExec env (a.getArg! 3)
        lePairs := lePairs.push (l, r)
    else if a.isAppOfArity ``Nat.le 2 then
      let l ← whnfSafeNoExec env (a.getArg! 0)
      let r ← whnfSafeNoExec env (a.getArg! 1)
      lePairs := lePairs.push (l, r)
  for a in atoms do
    if negs.any (· == a) then return true
  let mut terms : Array Expr := #[]
  let addTerm (ts : Array Expr) (e : Expr) : Array Expr × Nat :=
    match ts.findIdx? (· == e) with
    | some idx => (ts, idx)
    | none => (ts.push e, ts.size)
  let mut eqIdxPairs : Array (Nat × Nat) := #[]
  for (l, r) in eqPairs do
    let (t1, li) := addTerm terms l
    let (t2, ri) := addTerm t1 r
    terms := t2
    eqIdxPairs := eqIdxPairs.push (li, ri)
  let mut parent : Array Nat := Array.range terms.size
  let findRoot (p : Array Nat) (x0 : Nat) : Nat := Id.run do
    let mut x := x0
    for _ in List.range p.size do
      if h : x < p.size then
        let px := p[x]
        if px == x then return x
        x := px
      else return x
    return x
  for (li, ri) in eqIdxPairs do
    let rl := findRoot parent li
    let rr := findRoot parent ri
    if rl != rr then
      parent := parent.set! rl rr
  for i in List.range terms.size do
    for j in [i + 1 : terms.size] do
      if findRoot parent i == findRoot parent j then
        if ← isVacuousEqM env terms[i]! terms[j]! 16 then
          return true
  let sameClass (a b : Expr) : Bool :=
    if a == b then true
    else
      match terms.findIdx? (· == a), terms.findIdx? (· == b) with
      | some ia, some ib => findRoot parent ia == findRoot parent ib
      | _, _ => false
  for (l, r) in nePairs do
    if sameClass l r then return true
  for (l, r) in ltPairs do
    if sameClass l r then return true
    for (l2, r2) in ltPairs do
      if sameClass l r2 && sameClass r l2 then return true
    for (l2, r2) in lePairs do
      if sameClass l r2 && sameClass r l2 then return true
  return false

open Lean Meta in
private def isExactProgConstM (arg : Expr) (progName : Name) : MetaM Bool := do
  let arg' ← stripTrivialWrappers arg
  return arg'.consumeMData.isConstOf progName

open Lean Meta in
/-- Checks that the initial `JvmState` argument to `Jvm.runJvm`/`Jvm.runJvmRes` has `pc = 0`. -/
private def stateStartsAtPcZeroM (env : Environment) (stExpr : Expr) : MetaM Bool := do
  let st' ← stripTrivialWrappers stExpr
  if st'.isAppOf `Jvm.initJvmState then
    return true
  if st'.isAppOf `Jvm.JvmState.mk && st'.getAppNumArgs ≥ 3 then
    if ← isZeroNatM env (st'.getArg! 2) then return true
  let pcProj := mkProj `Jvm.JvmState 0 st'
  isZeroNatM env pcProj

open Lean in
/-- If `progName` (ending in `_prog`) has a companion lifted `<base>_handlers` definition in `env`,
returns `some <base>_handlers`. -/
def expectedHandlersConst? (env : Environment) (progName : Name) : Option Name :=
  match progName with
  | .str pre s =>
    if s.endsWith "_prog" then
      let hName := .str pre ((s.dropEnd 5).toString ++ "_handlers")
      if env.contains hName then some hName else none
    else none
  | _ => none

open Lean Meta in
private def handlersArgMatchesM (env : Environment) (progName : Name) (args : Array Expr)
    (handlersArgIdx? : Option Nat) : MetaM Bool := do
  match expectedHandlersConst? env progName, handlersArgIdx? with
  | some expectedH, some hIdx =>
    if h : hIdx < args.size then
      isExactProgConstM args[hIdx] expectedH
    else
      return false
  | some _, none => return false
  | none, none => return true
  | none, some hIdx =>
    if h : hIdx < args.size then
      let hW ← whnfSafeNoExec env args[hIdx]
      return hW.isAppOfArity ``List.nil 1
    else
      return false

open Lean in
private def extractListElements (e : Expr) : Option (Array Expr) :=
  let rec go (cur : Expr) (acc : Array Expr) (fuel : Nat) : Option (Array Expr) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      let cur := cur.consumeMData
      if cur.isAppOfArity ``List.nil 1 then
        some acc
      else if cur.isAppOfArity ``List.cons 3 then
        go (cur.getArg! 2) (acc.push (cur.getArg! 1)) f
      else
        none
  go e #[] 100000

open Lean in
private def extractStrLit? (e : Expr) : Option String :=
  match e.consumeMData with
  | .lit (.strVal s) => some s
  | _ => none

open Lean in
/-- Whether `progName` (short Lean name `s`) is listed in the sibling `synchronizedMethods`
definition emitted by `script/jvm-bytecode2lean.py` in the same lifted bytecode module. -/
private def isLiftedSynchronizedMethod (env : Environment) (progName : Name) : Bool :=
  match progName with
  | .str pre shortName =>
    let syncName := Name.str pre "synchronizedMethods"
    if env.getModuleIdxFor? syncName != env.getModuleIdxFor? progName then false
    else
      match env.find? syncName with
      | some (.defnInfo info) =>
        match extractListElements info.value with
        | some elems => elems.any (fun el => extractStrLit? el == some shortName)
        | none => false
      | _ => false
  | _ => false

open Lean Meta in
/-- Checks that an `MtJvmState` argument uses the exact lifted `bytecodeNs.volatileFields` and
`bytecodeNs.finalFields` constants from the same bytecode module as `progName` (never allowing
forged or extended `volatileFields` / `finalFields` lists), and does NOT pre-seed synchronization
or race-history state (`monitors`, `monitorReleaseClocks`, `volatileReleaseClocks`, `fieldHistory`,
`staticVolatileReleaseClocks`, `staticFieldHistory` must all be `[]`). -/
private def mtStateMetadataMatchesM (env : Environment) (stExpr : Expr) (progName : Name) : MetaM Bool := do
  let .str pre _ := progName | return false
  let volConst := Name.str pre "volatileFields"
  let finConst := Name.str pre "finalFields"
  if !env.contains volConst || !env.contains finConst then return false
  if env.getModuleIdxFor? volConst != env.getModuleIdxFor? progName then return false
  if env.getModuleIdxFor? finConst != env.getModuleIdxFor? progName then return false
  let stW := (← whnfSafeNoExec env stExpr).consumeMData
  let isMk := stW.isAppOf `Jvm.Concurrency.MtJvmState.mk && stW.getAppNumArgs ≥ 15
  let projField (projIdx argIdx : Nat) : Expr :=
    if isMk then stW.getAppArgs[argIdx]! else .proj `Jvm.Concurrency.MtJvmState projIdx stW
  -- `MtJvmState.mk (Ext) (Heap) threads(0/2) jvmHeap(1/3) heap(2/4) monitors(3/5)
  --   monitorReleaseClocks(4/6) volatileReleaseClocks(5/7) fieldHistory(6/8)
  --   volatileFields(7/9) finalFields(8/10) frozenObjs(9/11) frozenClasses(10/12)
  --   staticVolatileReleaseClocks(11/13) staticFieldHistory(12/14)`
  let volRaw := projField 7 9
  let finRaw := projField 8 10
  let volRed := (← Meta.reduceProj? volRaw).getD volRaw
  let finRed := (← Meta.reduceProj? finRaw).getD finRaw
  if !(← isExactProgConstM volRed volConst) || !(← isExactProgConstM finRed finConst) then
    return false
  for (pIdx, aIdx) in [(3, 5), (4, 6), (5, 7), (6, 8), (11, 13), (12, 14)] do
    let raw := projField pIdx aIdx
    let red := (← Meta.reduceProj? raw).getD raw
    let w ← whnfSafeNoExec env red
    if !w.isAppOfArity ``List.nil 1 then return false
  return true

open Lean Meta in
/-- Extracts a ground `ThreadId` (`Nat`) from a `ThreadState` expression and verifies that its
initial vector `clock` is either `[]` or `[(tid, _)]` (containing only its own `tid`, never
pre-seeded timestamps for other threads that would silently satisfy `vcHappensBefore`). -/
private def mtThreadIdAndCleanClockM (env : Environment) (thExpr : Expr) : MetaM (Option Nat) := do
  let thW := (← whnfSafeNoExec env thExpr).consumeMData
  let isMk := thW.isAppOf `Jvm.Concurrency.ThreadState.mk && thW.getAppNumArgs ≥ 9
  let idExpr := if isMk then thW.getAppArgs[1]! else .proj `Jvm.Concurrency.ThreadState 0 thW
  let clkRaw := if isMk then thW.getAppArgs[7]! else .proj `Jvm.Concurrency.ThreadState 6 thW
  let some tid ← extractGroundNatM env idExpr | return none
  let clkRed := (← Meta.reduceProj? clkRaw).getD clkRaw
  let clkW ← whnfSafeNoExec env clkRed
  if clkW.isAppOfArity ``List.nil 1 then
    return some tid
  else if clkW.isAppOfArity ``List.cons 3 then
    let tailW ← whnfSafeNoExec env (clkW.getArg! 2)
    if !tailW.isAppOfArity ``List.nil 1 then return none
    let pairW ← whnfSafeNoExec env (clkW.getArg! 1)
    let entryTidExpr :=
      if pairW.isAppOfArity ``Prod.mk 4 then pairW.getArg! 2
      else .proj ``Prod 0 pairW
    if (← extractGroundNatM env entryTidExpr) == some tid then
      return some tid
    else
      return none
  else
    return none

open Lean Meta in
/-- Checks whether an `MtJvmState` thread entry starts at `pc = 0`, `.running`, with a clean initial
clock (`[]` or `[(tid, _)]`), exact `progName`, and exact companion `_handlers` (either directly or
wrapped via `Jvm.Concurrency.wrapSynchronizedInstanceMethod` when `progName` is actually in
`bytecodeNs.synchronizedMethods`), returning its ground `ThreadId`. -/
private def mtThreadMatchesProgM (env : Environment) (thExpr : Expr) (progName : Name) : MetaM (Option Nat) := do
  let some tid ← mtThreadIdAndCleanClockM env thExpr | return none
  let thW := (← whnfSafeNoExec env thExpr).consumeMData
  let (pcExpr, progRaw, hRaw, stExpr) : Expr × Expr × Expr × Expr :=
    if thW.isAppOf `Jvm.Concurrency.ThreadState.mk && thW.getAppNumArgs ≥ 9 then
      let args := thW.getAppArgs
      -- `ThreadState.mk (Ext) id pc stack locals prog handlers clock status ...`
      (args[2]!, args[5]!, args[6]!, args[8]!)
    else
      (.proj `Jvm.Concurrency.ThreadState 1 thW,
       .proj `Jvm.Concurrency.ThreadState 4 thW,
       .proj `Jvm.Concurrency.ThreadState 5 thW,
       .proj `Jvm.Concurrency.ThreadState 7 thW)
  let pcOk ← isZeroNatM env pcExpr
  if !pcOk then return none
  let stW := (← whnfSafeNoExec env stExpr).consumeMData
  if !stW.getAppFn.consumeMData.isConstOf `Jvm.Concurrency.ThreadStatus.running then return none
  let progReduced := (← Meta.reduceProj? progRaw).getD progRaw
  let hReduced := (← Meta.reduceProj? hRaw).getD hRaw
  let progArg ← stripTrivialWrappers progReduced
  let hArg ← stripTrivialWrappers hReduced
  let hMatches (hExpr : Expr) : MetaM Bool := do
    match expectedHandlersConst? env progName with
    | some expectedH => isExactProgConstM hExpr expectedH
    | none =>
      let hW ← whnfSafeNoExec env hExpr
      return hW.isAppOfArity ``List.nil 1
  -- Case 1: direct `(prog := progName, handlers := expectedH / [])`.
  if ← isExactProgConstM progArg progName then
    if ← hMatches hArg then return some tid
  -- Case 2: `ACC_SYNCHRONIZED` wrapper `wrapSynchronizedInstanceMethod progName expectedH`,
  -- permitted ONLY when `progName` is genuinely `ACC_SYNCHRONIZED` in `bytecodeNs.synchronizedMethods`.
  if isLiftedSynchronizedMethod env progName then
    let unwrapSyncPair (e : Expr) (wantFst : Bool) : MetaM (Option (Expr × Expr)) := do
      let e' ← stripTrivialWrappers e
      let projIdx := if wantFst then 0 else 1
      let inner? : Option Expr :=
        match e'.consumeMData with
        | .proj ``Prod idx s => if idx == projIdx then some s else none
        | _ =>
          if wantFst && e'.isAppOfArity ``Prod.fst 3 then some (e'.getArg! 2)
          else if !wantFst && e'.isAppOfArity ``Prod.snd 3 then some (e'.getArg! 2)
          else none
      match inner? with
      | some s =>
        let s' ← stripTrivialWrappers s
        if s'.isAppOfArity `Jvm.Concurrency.wrapSynchronizedInstanceMethod 2 then
          return some (s'.getArg! 0, s'.getArg! 1)
        else return none
      | none => return none
    if let some (wp, wh) ← unwrapSyncPair progArg true then
      if let some (wp2, wh2) ← unwrapSyncPair hArg false then
        if (← isExactProgConstM wp progName) && (← isExactProgConstM wp2 progName) &&
           (← hMatches wh) && (← hMatches wh2) then
          return some tid
  return none

open Lean Meta in
/-- Checks whether an SC-DRF multithreaded schedule (or burst list) actually schedules thread `tid`
for at least `minSteps` instructions. -/
private def mtScheduleStepsForTidM (env : Environment) (schedExpr : Expr) (isBursts : Bool)
    (tid : Nat) (minSteps : Nat) : MetaM Bool := do
  let sW ← whnfSafeNoExec env schedExpr
  if sW.isAppOfArity ``List.nil 1 then return false
  if !isBursts then
    let rec countElems (cur : Expr) (acc : Nat) (fuel : Nat) : MetaM Bool := do
      if minSteps ≤ acc then return true
      match fuel with
      | 0 => return false
      | f + 1 =>
        let cW ← whnfSafeNoExec env cur
        if cW.isAppOfArity ``List.cons 3 then
          let add := if (← extractGroundNatM env (cW.getArg! 1)) == some tid then 1 else 0
          countElems (cW.getArg! 2) (acc + add) f
        else
          return minSteps ≤ acc
    countElems sW 0 1024
  else
    let rec checkBursts (cur : Expr) (acc : Nat) (fuel : Nat) : MetaM Bool := do
      if minSteps ≤ acc then return true
      match fuel with
      | 0 => return false
      | f + 1 =>
        let cW ← whnfSafeNoExec env cur
        if cW.isAppOfArity ``List.cons 3 then
          let pairW ← whnfSafeNoExec env (cW.getArg! 1)
          let (tExpr, nExpr) :=
            if pairW.isAppOfArity ``Prod.mk 4 then (pairW.getArg! 2, pairW.getArg! 3)
            else (.proj ``Prod 0 pairW, .proj ``Prod 1 pairW)
          let add ←
            if (← extractGroundNatM env tExpr) == some tid then
              pure ((← extractGroundNatM env nExpr).getD 0)
            else
              pure 0
          checkBursts (cW.getArg! 2) (acc + add) f
        else
          return minSteps ≤ acc
    checkBursts sW 0 256

open Lean Meta in
/-- Checks whether `e` is a direct PC-0 execution of `progName` (with exact companion `_handlers`
when present). Returns the `ExecOutcomeMode` (`.plain`, `.withHandlers`, or `.mtStepped`) on match. -/
private def directExecHandlersModeM (env : Environment) (e : Expr) (progName : Name)
    (minFuel : Nat := 1) (allowFast : Bool := true) : MetaM (Option ExecOutcomeMode) := do
  let e' ← stripTrivialWrappers e
  if !e'.isApp then return none
  let fuelOk (fuelExpr : Expr) : MetaM Bool := do
    if minFuel ≤ 1 then
      return !(← isZeroNatM env fuelExpr)
    else
      match ← extractGroundNatM env fuelExpr with
      | some k => return minFuel ≤ k
      | none => return false
  match e'.getAppFn.constName? >>= (resolveJvmExecKind env ·) with
  | none => return none
  | some (.standard progIdx fuelIdx stateIdx hIdx?) =>
    let args := e'.getAppArgs
    if !(progIdx < args.size && fuelIdx < args.size && stateIdx < args.size) then return none
    if !(← isExactProgConstM args[progIdx]! progName) then return none
    if !(← handlersArgMatchesM env progName args hIdx?) then return none
    if !(← fuelOk args[fuelIdx]!) then return none
    if !(← stateStartsAtPcZeroM env args[stateIdx]!) then return none
    return some (if hIdx?.isSome then .withHandlers else .plain)
  | some (.fast fuelIdx progIdx pcIdx instrsIdx hIdx?) =>
    if !allowFast then return none
    let args := e'.getAppArgs
    if !(fuelIdx < args.size && progIdx < args.size && pcIdx < args.size && instrsIdx < args.size) then
      return none
    if !(← handlersArgMatchesM env progName args hIdx?) then return none
    if !(← fuelOk args[fuelIdx]!) then return none
    if !(← isZeroNatM env args[pcIdx]!) then return none
    if !(← isExactProgConstM args[progIdx]! progName) then return none
    if !(← isExactProgConstM args[instrsIdx]! progName) then return none
    return some (if hIdx?.isSome then .withHandlers else .plain)
  | some (.mt schedIdx stateIdx isBursts) =>
    let args := e'.getAppArgs
    if !(schedIdx < args.size && stateIdx < args.size) then return none
    if !(← mtStateMetadataMatchesM env args[stateIdx]! progName) then return none
    let rec inspectThreads (cur : Expr) (seenTids matchedTids : Array Nat) (fuel : Nat) :
        MetaM (Option (Array Nat)) := do
      match fuel with
      | 0 => return none
      | f + 1 =>
        let cW ← whnfSafeNoExec env cur
        if cW.isAppOfArity ``List.nil 1 then
          return some matchedTids
        else if cW.isAppOfArity ``List.cons 3 then
          let thExpr := cW.getArg! 1
          let some tid ← mtThreadIdAndCleanClockM env thExpr | return none
          if seenTids.contains tid then return none
          let matched' :=
            if (← mtThreadMatchesProgM env thExpr progName) == some tid then
              matchedTids.push tid
            else
              matchedTids
          inspectThreads (cW.getArg! 2) (seenTids.push tid) matched' f
        else
          return none
    let threadsRaw := .proj `Jvm.Concurrency.MtJvmState 0 args[stateIdx]!
    let threadsExpr := (← Meta.reduceProj? threadsRaw).getD threadsRaw
    let some matchedTids ← inspectThreads threadsExpr #[] #[] 64 | return none
    let mut scheduledTids : Array Nat := #[]
    for tid in matchedTids do
      if ← mtScheduleStepsForTidM env args[schedIdx]! isBursts tid (Nat.max 1 minFuel) then
        scheduledTids := scheduledTids.push tid
    if scheduledTids.isEmpty then return none
    return some (.mtStepped scheduledTids)

open Lean Meta in
private def isDirectExecOfM (env : Environment) (e : Expr) (progName : Name)
    (minFuel : Nat := 1) (allowFast : Bool := true) : MetaM Bool := do
  return (← directExecHandlersModeM env e progName minFuel allowFast).isSome

open Lean in
private def isGroundCtorApp (env : Environment) (e : Expr) : Bool :=
  match e.consumeMData.getAppFn.constName? with
  | some fn =>
    match env.find? fn with
    | some (.ctorInfo _) => true
    | _ => false
  | none => false

open Lean in
private def instrSuccs (pc : Nat) (instr : Expr) : Bool × Array Nat :=
  let instr := instr.consumeMData
  let fn := instr.getAppFn.constName?
  let args := instr.getAppArgs
  match fn with
  | some `Jvm.JvmInstr.athrow => (true, #[])
  | some `Jvm.JvmInstr.ireturn | some `Jvm.JvmInstr.lreturn | some `Jvm.JvmInstr.freturn
  | some `Jvm.JvmInstr.dreturn | some `Jvm.JvmInstr.areturn | some `Jvm.JvmInstr.vreturn =>
    (false, #[])
  | some `Jvm.JvmInstr.goto =>
    match args[0]? >>= extractGroundNat? with
    | some t => (false, #[t])
    | none => (false, #[])
  | some `Jvm.JvmInstr.ifeq | some `Jvm.JvmInstr.ifne | some `Jvm.JvmInstr.iflt
  | some `Jvm.JvmInstr.ifge | some `Jvm.JvmInstr.ifgt | some `Jvm.JvmInstr.ifle
  | some `Jvm.JvmInstr.if_icmpeq | some `Jvm.JvmInstr.if_icmpne | some `Jvm.JvmInstr.if_icmplt
  | some `Jvm.JvmInstr.if_icmpge | some `Jvm.JvmInstr.if_icmpgt | some `Jvm.JvmInstr.if_icmple
  | some `Jvm.JvmInstr.if_acmpeq | some `Jvm.JvmInstr.if_acmpne
  | some `Jvm.JvmInstr.ifnull | some `Jvm.JvmInstr.ifnonnull =>
    match args[0]? >>= extractGroundNat? with
    | some t => (false, #[pc + 1, t])
    | none => (false, #[pc + 1])
  | some `Jvm.JvmInstr.tableswitch =>
    let dArr : Array Nat := match args[2]? >>= extractGroundNat? with | some d => #[d] | none => #[]
    let tArr : Array Nat := match args[1]? >>= extractListElements with
      | some ts => ts.filterMap extractGroundNat?
      | none => #[]
    (false, dArr ++ tArr)
  | some `Jvm.JvmInstr.lookupswitch =>
    let dArr : Array Nat := match args[1]? >>= extractGroundNat? with | some d => #[d] | none => #[]
    let tArr : Array Nat := match args[0]? >>= extractListElements with
      | some ps => ps.filterMap fun p =>
        let p := p.consumeMData
        if p.isAppOfArity ``Prod.mk 4 then extractGroundNat? (p.getArg! 3) else none
      | none => #[]
    (false, dArr ++ tArr)
  | _ => (false, #[pc + 1])

open Lean in
/-- If `progName` is an always-throwing lifted program (`athrow` present, no `*return`), returns
    `some minSteps` where `minSteps ≥ 1` is the exact shortest CFG path length (in steps, including
    executing `.athrow`) from PC 0 to any `.athrow` instruction. Prevents trivial `fuel = 1` trap proofs. -/
private def minStepsToAthrow? (env : Environment) (progName : Name) : Option Nat :=
  match env.find? progName with
  | some (.defnInfo info) =>
    let used := info.value.getUsedConstants
    let hasThrow := used.any (· == `Jvm.JvmInstr.athrow)
    let hasReturn := used.any fun c =>
      c == `Jvm.JvmInstr.ireturn || c == `Jvm.JvmInstr.lreturn || c == `Jvm.JvmInstr.freturn ||
      c == `Jvm.JvmInstr.dreturn || c == `Jvm.JvmInstr.areturn || c == `Jvm.JvmInstr.vreturn
    if !(hasThrow && !hasReturn) then none
    else
      match extractListElements info.value with
      | none => none
      | some instrs =>
        if instrs.isEmpty then none
        else
          let rec bfs (frontier : List (Nat × Nat)) (visited : Array Bool) (fuel : Nat) : Option Nat :=
            match fuel, frontier with
            | 0, _ | _, [] => none
            | f + 1, (pc, dist) :: rest =>
              if h : pc < instrs.size then
                let (isThrow, succs) := instrSuccs pc instrs[pc]
                if isThrow then some (dist + 1)
                else
                  let (nextF, vis') := succs.foldl (init := (rest, visited)) fun (q, v) nxt =>
                    if hn : nxt < v.size then
                      if v[nxt] then (q, v)
                      else (q ++ [(nxt, dist + 1)], v.set nxt true)
                    else (q, v)
                  bfs nextF vis' f
              else bfs rest visited f
          let vis0 := (Array.replicate instrs.size false).set! 0 true
          bfs [(0, 0)] vis0 (instrs.size + 1)
  | _ => none

open Lean in
private def isPotentiallyTrappingInstr (instr : Expr) : Bool :=
  match instr.consumeMData.getAppFn.constName? with
  | some `Jvm.JvmInstr.athrow
  | some `Jvm.JvmInstr.idiv | some `Jvm.JvmInstr.ldiv
  | some `Jvm.JvmInstr.irem | some `Jvm.JvmInstr.lrem
  | some `Jvm.JvmInstr.aaload | some `Jvm.JvmInstr.iaload | some `Jvm.JvmInstr.laload
  | some `Jvm.JvmInstr.baload | some `Jvm.JvmInstr.caload | some `Jvm.JvmInstr.saload
  | some `Jvm.JvmInstr.faload | some `Jvm.JvmInstr.daload
  | some `Jvm.JvmInstr.aastore | some `Jvm.JvmInstr.iastore | some `Jvm.JvmInstr.lastore
  | some `Jvm.JvmInstr.bastore | some `Jvm.JvmInstr.castore | some `Jvm.JvmInstr.sastore
  | some `Jvm.JvmInstr.fastore | some `Jvm.JvmInstr.dastore
  | some `Jvm.JvmInstr.arraylength
  | some `Jvm.JvmInstr.getfield | some `Jvm.JvmInstr.putfield
  | some `Jvm.JvmInstr.getstatic | some `Jvm.JvmInstr.putstatic
  | some `Jvm.JvmInstr.checkcast | some `Jvm.JvmInstr.instanceof
  | some `Jvm.JvmInstr.newClass | some `Jvm.JvmInstr.newarray | some `Jvm.JvmInstr.anewarray
  | some `Jvm.JvmInstr.invokestatic | some `Jvm.JvmInstr.invokevirtual
  | some `Jvm.JvmInstr.invokeinterface | some `Jvm.JvmInstr.invokespecial
  | some `Jvm.JvmInstr.invokedynamic => true
  | _ => false

open Lean in
/-- Shortest CFG distance (in steps, including the trapping instruction) from PC 0 to any
potentially trapping instruction in `progName`. Used to reject trivial `fuel = 1` trap arms in
multi-arm match conclusions. -/
private def minStepsToAnyTrap? (env : Environment) (progName : Name) : Option Nat :=
  match env.find? progName with
  | some (.defnInfo info) =>
    match extractListElements info.value with
    | none => none
    | some instrs =>
      if instrs.isEmpty then none
      else
        let rec bfs (frontier : List (Nat × Nat)) (visited : Array Bool) (fuel : Nat) : Option Nat :=
          match fuel, frontier with
          | 0, _ | _, [] => none
          | f + 1, (pc, dist) :: rest =>
            if h : pc < instrs.size then
              if isPotentiallyTrappingInstr instrs[pc] then some (dist + 1)
              else
                let (_, succs) := instrSuccs pc instrs[pc]
                let (nextF, vis') := succs.foldl (init := (rest, visited)) fun (q, v) nxt =>
                  if hn : nxt < v.size then
                    if v[nxt] then (q, v)
                    else (q ++ [(nxt, dist + 1)], v.set nxt true)
                  else (q, v)
                bfs nextF vis' f
            else bfs rest visited f
        let vis0 := (Array.replicate instrs.size false).set! 0 true
        bfs [(0, 0)] vis0 (instrs.size + 1)
  | _ => none

open Lean Meta in
private def reduceForArgUseM (env : Environment) (e : Expr) : Nat → MetaM Expr
  | 0 => return e
  | d + 1 => do
    let eW ← whnfSafeNoExec env e
    match eW.getAppFn.constName? with
    | some fn =>
      match env.find? fn with
      | some (.ctorInfo _) =>
        let args := eW.getAppArgs
        let args' ← args.mapM (fun a => reduceForArgUseM env a d)
        return mkAppN eW.getAppFn args'
      | _ => return eW
    | none => return eW

open Lean Meta in
private def fnUsesItsArgM (env : Environment) (fn : Expr) : MetaM Bool := do
  let fn' ← stripTrivialWrappers fn
  if fn'.isAppOf ``Function.const then
    return false
  let fnTy ← whnfSafeNoExec env (← inferType fn')
  match fnTy with
  | .forallE n dom _ bi =>
    withLocalDecl n bi dom fun fv => do
      let app := mkApp fn' fv
      if referencesJvmExec env app.getUsedConstants then
        return false
      let reduced ← reduceForArgUseM env app 8
      return reduced.containsFVar fv.fvarId!
  | _ => return false

open Lean Meta in
private def isNonConstOptionMapExecOfM (env : Environment) (e : Expr) (progName : Name) : MetaM Bool := do
  let e' ← stripTrivialWrappers e
  if e'.isAppOfArity ``Option.map 4 then
    let fn := e'.getArg! 2
    let inner := e'.getArg! 3
    if !(← fnUsesItsArgM env fn) then return false
    return (← directExecHandlersModeM env inner progName) == some .plain
  else
    return false

open Lean Meta in
private def withAltBodyAndVars {α : Type} (alt : Expr) (numParams : Nat)
    (k : Array Expr → Expr → MetaM α) : MetaM (Option α) := do
  if numParams == 0 then
    match alt.consumeMData with
    | .lam n dom body bi =>
      if dom.isConstOf ``Unit || dom.isConstOf ``PUnit then
        withLocalDecl n bi dom fun fv => return some (← k #[] (body.instantiate1 fv))
      else
        return some (← k #[] alt)
    | _ => return some (← k #[] alt)
  else
    lambdaBoundedTelescope alt numParams fun xs body => do
      if xs.size == numParams then
        return some (← k xs body)
      else
        return none

open Lean Meta in
private def withAltBody {α : Type} (alt : Expr) (numParams : Nat) (k : Expr → MetaM α) : MetaM (Option α) :=
  withAltBodyAndVars alt numParams fun _ body => k body

open Lean in
private def progEntryLocalSlot? (env : Environment) (progName : Name) : Option Nat :=
  match env.find? progName with
  | some (.defnInfo info) =>
    match extractListElements info.value with
    | some instrs =>
      if h : 0 < instrs.size then
        let instr := instrs[0].consumeMData
        match instr.getAppFn.constName? with
        | some `Jvm.JvmInstr.aload | some `Jvm.JvmInstr.iload | some `Jvm.JvmInstr.lload
        | some `Jvm.JvmInstr.fload | some `Jvm.JvmInstr.dload =>
          instr.getAppArgs[0]? >>= extractGroundNat?
        | _ => none
      else none
    | none => none
  | _ => none

open Lean Meta in
/-- Extracts a ground `Nat` `k` when `cond` compares `iVar` to `k` (`iVar = k`, `k = iVar`,
`(iVar == k) = true`, `(k == iVar) = true`, or `Nat.beq`). -/
private def extractSlotEqCondM (env : Environment) (iVar : Expr) (cond : Expr) : MetaM (Option Nat) := do
  let c := (← whnfSafeNoExec env cond).consumeMData
  if c.isAppOfArity ``Eq 3 then
    let lhs := c.getArg! 1
    let rhs := c.getArg! 2
    if lhs == iVar then return ← extractGroundNatM env rhs
    if rhs == iVar then return ← extractGroundNatM env lhs
    if rhs.consumeMData.isConstOf ``Bool.true then
      let lhsW := (← whnfSafeNoExec env lhs).consumeMData
      if lhsW.isAppOfArity ``BEq.beq 4 || lhsW.isAppOfArity ``Nat.beq 2 then
        let args := lhsW.getAppArgs
        let a := args[args.size - 2]!
        let b := args[args.size - 1]!
        if a == iVar then return ← extractGroundNatM env b
        if b == iVar then return ← extractGroundNatM env a
  return none

open Lean Meta in
/-- Returns `false` if a state's `locals` body leaves `entrySlot` unbound (constant default or
`ite`/`dite` chain that only binds slots other than `entrySlot`). -/
private partial def localsBodyBindsSlotM (env : Environment) (iVar : Expr) (body : Expr)
    (entrySlot : Nat) (fuel : Nat) : MetaM Bool := do
  if fuel == 0 then return true
  let b := (← whnfSafeNoExec env body).consumeMData
  if !b.containsFVar iVar.fvarId! then
    return false
  if b.isAppOfArity ``ite 5 then
    if let some k ← extractSlotEqCondM env iVar (b.getArg! 1) then
      if k == entrySlot then return true
      return ← localsBodyBindsSlotM env iVar (b.getArg! 4) entrySlot (fuel - 1)
  if b.isAppOfArity ``dite 5 then
    if let some k ← extractSlotEqCondM env iVar (b.getArg! 1) then
      if k == entrySlot then return true
      match (b.getArg! 4).consumeMData with
      | .lam _ _ eb _ =>
        if !eb.hasLooseBVar 0 then
          return ← localsBodyBindsSlotM env iVar eb entrySlot (fuel - 1)
      | _ => pure ()
  return true

open Lean Meta in
private def isEntryLocalUnboundM (env : Environment) (stExpr : Expr) (entrySlot : Nat) : MetaM Bool := do
  -- Project field 2 (`locals`) and reduce through `def` wrappers (`private def emptySt := ...`).
  let locsW := (← whnfSafeNoExec env (.proj `Jvm.JvmState 2 stExpr)).consumeMData
  match locsW with
  | .lam n ty body bi =>
    withLocalDecl n bi ty fun iVar => do
      return !(← localsBodyBindsSlotM env iVar (body.instantiate1 iVar) entrySlot 64)
  | _ =>
    let st' ← stripTrivialWrappers stExpr
    if st'.isAppOf `Jvm.initJvmState then
      let args := st'.getAppArgs
      if let some slotsArg := args[2]? then
        let slotsW := (← whnfSafeNoExec env slotsArg).consumeMData
        if slotsW.isAppOfArity ``List.nil 1 then return true
    return false

open Lean Meta in
private def isNonTrivialTrapExecOfM (env : Environment) (e : Expr) (progName : Name)
    (minFuel : Nat) : MetaM Bool := do
  if !(← isDirectExecOfM env e progName minFuel (allowFast := false)) then return false
  let e' ← stripTrivialWrappers e
  match e'.getAppFn.constName? >>= (resolveJvmExecKind env ·) with
  | some (.standard _ _ stateIdx _) =>
    let args := e'.getAppArgs
    if h : stateIdx < args.size then
      if let some entrySlot := progEntryLocalSlot? env progName then
        if ← isEntryLocalUnboundM env args[stateIdx] entrySlot then
          return false
      return true
    else return false
  | _ => return false

open Lean in
private def exprMentionsDiscrOrLocal (e : Expr) (extraDepth numAlts numDiscrs : Nat) : Bool :=
  let rec go (d : Nat) : Expr → Bool
    | .bvar bi =>
      if bi < d then false
      else
        let rel := bi - d
        rel < extraDepth || (rel ≥ extraDepth + numAlts && rel < extraDepth + numAlts + numDiscrs)
    | .app f a => go d f || go d a
    | .lam _ t b _ => go d t || go (d + 1) b
    | .forallE _ t b _ => go d t || go (d + 1) b
    | .letE _ t v b _ => go d t || go d v || go (d + 1) b
    | .mdata _ b => go d b
    | .proj _ _ s => go d s
    | _ => false
  go 0 e

open Lean in
/-- Identifies `(majorIdx, minorStart, numMinors)` for kernel eliminators (`rec`, `casesOn`, `recOn`,
`ite`, `dite`, `cond`, and compiler-generated `_sparseCasesOn_*`). -/
private def matcherElimLayout? (env : Environment) (c : Name) (numArgs : Nat) : Option (Nat × Nat × Nat) :=
  match c with
  | ``ite | ``dite =>
    if numArgs == 5 then some (1, 3, 2) else none
  | ``cond =>
    if numArgs == 4 then some (1, 2, 2) else none
  | _ =>
    match env.find? c with
    | some (.recInfo rv) =>
      if numArgs ≥ rv.getMajorIdx + 1 && rv.numMinors > 0 then
        some (rv.getMajorIdx, rv.getFirstMinorIdx, rv.numMinors)
      else none
    | _ =>
      match c with
      | .str indName "casesOn" =>
        match env.find? indName with
        | some (.inductInfo iv) =>
          let majorIdx := iv.numParams + 1 + iv.numIndices
          let numMinors := iv.ctors.length
          if numArgs ≥ majorIdx + 1 + numMinors && numMinors > 0 then
            some (majorIdx, majorIdx + 1, numMinors)
          else none
        | _ => none
      | .str indName "recOn" =>
        match env.find? indName with
        | some (.inductInfo iv) =>
          let majorIdx := iv.numParams + 1 + iv.numIndices
          let numMinors := iv.ctors.length
          if numArgs ≥ majorIdx + 1 + numMinors && numMinors > 0 then
            some (majorIdx, majorIdx + 1, numMinors)
          else none
        | _ => none
      | .str _ s =>
        if s.startsWith "_sparseCasesOn_" then
          match env.find? c with
          | some (.defnInfo di) => Id.run do
            -- `_sparseCasesOn_*` has signature `∀ params motive major minor₁ ... minor_k, motive ...`
            let mut binders : Array Expr := #[]
            let mut cur := di.type
            while cur.isForall do
              binders := binders.push cur.bindingDomain!
              cur := cur.bindingBody!
            let total := binders.size
            match cur.getAppFn.consumeMData with
            | .bvar mIdx =>
              if mIdx < total then
                let motivePos := total - 1 - mIdx
                let majorIdx := motivePos + 1
                let minorStart := majorIdx + 1
                let numMinors := total - minorStart
                if numArgs ≥ total && numMinors > 0 then return some (majorIdx, minorStart, numMinors)
                else return none
              else return none
            | _ => return none
          | _ => none
        else none
      | _ => none

open Lean in
/-- Validates that a matcher's kernel body is a genuine elimination tree branching on
discriminant/pattern-bound variables and reaching every alternative `alt_0 .. alt_{numAlts-1}`. -/
private def validateMatcherBody (env : Environment) (numAlts numDiscrs : Nat) (body0 : Expr) : Bool :=
  let rec go (fuel extraDepth : Nat) (e : Expr) (reached : Array Bool) : Option (Array Bool) :=
    match fuel with
    | 0 => none
    | f + 1 =>
      let e := e.consumeMData
      match e with
      | .letE _ _ val body _ =>
        go f extraDepth (body.instantiate1 val) reached
      | _ =>
        let fn := e.getAppFn.consumeMData
        let args := e.getAppArgs
        match fn with
        | .bvar bi =>
          if bi ≥ extraDepth && bi - extraDepth < numAlts then
            let altIdx := numAlts - 1 - (bi - extraDepth)
            some (reached.set! altIdx true)
          else none
        | .const c _ =>
          match matcherElimLayout? env c args.size with
          | some (majorIdx, minorStart, numMinors) =>
            if majorIdx < args.size && minorStart + numMinors ≤ args.size &&
                exprMentionsDiscrOrLocal args[majorIdx]! extraDepth numAlts numDiscrs then
              let rec checkMinors (i : Nat) (r : Array Bool) : Option (Array Bool) :=
                if i ≥ numMinors then some r
                else
                  let (minor, extra) := Id.run do
                    let mut m := args[minorStart + i]!.consumeMData
                    let mut ex := 0
                    while m.isLambda do
                      m := m.bindingBody!.consumeMData
                      ex := ex + 1
                    return (m, ex)
                  match go f (extraDepth + extra) minor r with
                  | some r' => checkMinors (i + 1) r'
                  | none => none
              checkMinors 0 reached
            else none
          | none =>
            -- Allow `False.elim` / `absurd` / `*.noConfusion` dead-branch eliminators on pattern vars.
            let isAbsurd := c == ``False.elim || c == ``absurd ||
              (match c with | .str _ "noConfusion" => true | _ => false)
            if isAbsurd && args.any (fun a => exprMentionsDiscrOrLocal a extraDepth numAlts numDiscrs) then
              some reached
            else none
        | _ => none
  match go 128 0 body0 (Array.replicate numAlts false) with
  | some reached => reached.all id
  | none => false

open Lean in
/-- Kernel-type-and-body-verified fallback for `Lean.Meta.Match.Extension.getMatcherInfo?`.
Used when environments are loaded with `loadExts := false` (e.g., standalone `Lean.Replay` auditing),
so matcher structure is verified directly against the kernel-replayed `ConstantInfo.type` and
`ConstantInfo.value` without trusting `.olean` environment extensions or allowing forged `match_*` defs. -/
private def getMatcherInfoKernel? (env : Environment) (declName : Name) : Option Lean.Meta.MatcherInfo := do
  if let some info := Lean.Meta.Match.Extension.getMatcherInfo? env declName then
    return info
  let .str _ s := declName.eraseMacroScopes | none
  guard <| s.startsWith "match_"
  let some (.defnInfo ci) := env.find? declName | none
  let mut binders : Array Expr := #[]
  let mut cur := ci.type
  while cur.isForall do
    binders := binders.push cur.bindingDomain!
    cur := cur.bindingBody!
  let total := binders.size
  let fn := cur.getAppFn.consumeMData
  let .bvar mIdx := fn | none
  guard (mIdx < total)
  let motivePos := total - 1 - mIdx
  let discrArgs := cur.getAppArgs
  let numDiscrs := discrArgs.size
  guard (numDiscrs > 0 && motivePos + 1 + numDiscrs ≤ total)
  for j in List.range numDiscrs do
    match discrArgs[j]!.consumeMData with
    | .bvar bi =>
      guard (bi < total && total - 1 - bi == motivePos + 1 + j)
    | _ => none
  let firstAltPos := motivePos + 1 + numDiscrs
  let numAlts := total - firstAltPos
  guard (numAlts > 0)
  let mut altInfos : Array Lean.Meta.Match.AltParamInfo := #[]
  for k in List.range numAlts do
    let mut altTy := binders[firstAltPos + k]!
    let mut r := 0
    while altTy.isForall do
      r := r + 1
      altTy := altTy.bindingBody!
    -- Every alternative's return type must apply `motive`.
    let expectedMotiveBVar := (firstAltPos + k + r) - motivePos - 1
    guard (altTy.getAppFn.consumeMData == .bvar expectedMotiveBVar)
    altInfos := altInfos.push { numFields := r, numOverlaps := 0, hasUnitThunk := false }
  -- Strip `total` leading lambdas from `ci.value` and validate the kernel elimination body.
  let mut body := ci.value.consumeMData
  for _ in List.range total do
    match body with
    | .lam _ _ b _ => body := b.consumeMData
    | _ => none
  guard (validateMatcherBody env numAlts numDiscrs body)
  return {
    numParams := motivePos
    numDiscrs := numDiscrs
    altInfos := altInfos
    uElimPos? := none
    discrInfos := Array.replicate numDiscrs {}
    overlaps := {}
  }

open Lean Meta in
private def isBareExistentialFVar (e : Expr) (exFVars : Array FVarId) : Bool :=
  match e.consumeMData with
  | .fvar fv => exFVars.contains fv
  | _ => false

open Lean Meta in
/-- Checks whether an inner outcome expression (either `JvmExecOutcome Ext` or
`JvmExecOutcome Ext × JvmState Ext Heap`) is definitely a `.returned` or `.thrown` outcome along
every branch. Returns `(allOutcome, anyReturned)`. -/
private partial def classifyOutcomeExprM (env : Environment) (e : Expr)
    (exFVars : Array FVarId := #[]) (depth : Nat := 6) : MetaM (Bool × Bool) := do
  let e0 ← stripTrivialWrappers e
  let eW ←
    if e0.isAppOfArity ``ite 5 || e0.isAppOfArity ``dite 5 || e0.isAppOfArity ``cond 4 ||
       e0.isAppOfArity ``Prod.mk 4 then
      pure e0
    else
      whnfSafeNoExec env e0
  if isBareExistentialFVar eW exFVars then return (false, false)
  let fn := eW.getAppFn.consumeMData
  if fn.isConstOf `Jvm.JvmExecOutcome.returned then
    return (true, true)
  if fn.isConstOf `Jvm.JvmExecOutcome.thrown then
    return (true, false)
  if eW.isAppOfArity ``Prod.mk 4 then
    return ← classifyOutcomeExprM env (eW.getArg! 2) exFVars depth
  match depth with
  | 0 => return (false, false)
  | d + 1 =>
    if eW.isAppOfArity ``ite 5 then
      let (a1, r1) ← classifyOutcomeExprM env (eW.getArg! 3) exFVars d
      let (a2, r2) ← classifyOutcomeExprM env (eW.getArg! 4) exFVars d
      return (a1 && a2, r1 || r2)
    else if eW.isAppOfArity ``dite 5 then
      let (a1, r1) ← lambdaBoundedTelescope (eW.getArg! 3) 1 fun _ b => classifyOutcomeExprM env b exFVars d
      let (a2, r2) ← lambdaBoundedTelescope (eW.getArg! 4) 1 fun _ b => classifyOutcomeExprM env b exFVars d
      return (a1 && a2, r1 || r2)
    else if eW.isAppOfArity ``cond 4 then
      let (a1, r1) ← classifyOutcomeExprM env (eW.getArg! 2) exFVars d
      let (a2, r2) ← classifyOutcomeExprM env (eW.getArg! 3) exFVars d
      return (a1 && a2, r1 || r2)
    else
      match eW.getAppFn.constName? >>= (getMatcherInfoKernel? env ·) with
      | some info =>
        let args := eW.getAppArgs
        let numAlts := info.altNumParams.size
        let firstAlt := info.getFirstAltPos
        if numAlts == 0 || firstAlt + numAlts > args.size then return (false, false)
        let mut allOk := true
        let mut anyRet := false
        for i in List.range numAlts do
          let res? ← withAltBody args[firstAlt + i]! info.altNumParams[i]! fun body =>
            classifyOutcomeExprM env body exFVars d
          match res? with
          | some (a, r) => allOk := allOk && a; anyRet := anyRet || r
          | none => allOk := false
        return (allOk, anyRet)
      | none => return (false, false)

open Lean Meta in
/-- Positive structural check for `*WithHandlers` results: every branch is `Option.some` of a
concrete `.returned` or `.thrown` outcome. Returns `(allSomeOutcome, anyReturned)`. -/
private partial def isDefinitelySomeOutcomeM (env : Environment) (e : Expr)
    (exFVars : Array FVarId := #[]) (depth : Nat := 6) : MetaM (Bool × Bool) := do
  let e0 ← stripTrivialWrappers e
  let eW ←
    if e0.isAppOfArity ``ite 5 || e0.isAppOfArity ``dite 5 || e0.isAppOfArity ``cond 4 ||
       e0.isAppOfArity ``Option.some 2 then
      pure e0
    else
      whnfSafeNoExec env e0
  if isBareExistentialFVar eW exFVars then return (false, false)
  if eW.isAppOfArity ``Option.some 2 then
    return ← classifyOutcomeExprM env (eW.getArg! 1) exFVars depth
  if isOptionNoneExpr eW then return (false, false)
  match depth with
  | 0 => return (false, false)
  | d + 1 =>
    if eW.isAppOfArity ``ite 5 then
      let (a1, r1) ← isDefinitelySomeOutcomeM env (eW.getArg! 3) exFVars d
      let (a2, r2) ← isDefinitelySomeOutcomeM env (eW.getArg! 4) exFVars d
      return (a1 && a2, r1 || r2)
    else if eW.isAppOfArity ``dite 5 then
      let (a1, r1) ← lambdaBoundedTelescope (eW.getArg! 3) 1 fun _ b => isDefinitelySomeOutcomeM env b exFVars d
      let (a2, r2) ← lambdaBoundedTelescope (eW.getArg! 4) 1 fun _ b => isDefinitelySomeOutcomeM env b exFVars d
      return (a1 && a2, r1 || r2)
    else if eW.isAppOfArity ``cond 4 then
      let (a1, r1) ← isDefinitelySomeOutcomeM env (eW.getArg! 2) exFVars d
      let (a2, r2) ← isDefinitelySomeOutcomeM env (eW.getArg! 3) exFVars d
      return (a1 && a2, r1 || r2)
    else
      match eW.getAppFn.constName? >>= (getMatcherInfoKernel? env ·) with
      | some info =>
        let args := eW.getAppArgs
        let numAlts := info.altNumParams.size
        let firstAlt := info.getFirstAltPos
        if numAlts == 0 || firstAlt + numAlts > args.size then return (false, false)
        let mut allOk := true
        let mut anyRet := false
        for i in List.range numAlts do
          let res? ← withAltBody args[firstAlt + i]! info.altNumParams[i]! fun body =>
            isDefinitelySomeOutcomeM env body exFVars d
          match res? with
          | some (a, r) => allOk := allOk && a; anyRet := anyRet || r
          | none => allOk := false
        return (allOk, anyRet)
      | none => return (false, false)

open Lean Meta in
/-- Positive structural check that an `Option` expression is definitely `Option.some _` along every branch.
Rejects `none`, stuck `if b then none else none`, vacuous `r <|> none`, and bare existential `fvar`s. -/
private partial def isDefinitelySomeM (env : Environment) (e : Expr)
    (exFVars : Array FVarId := #[]) (depth : Nat := 6) : MetaM Bool := do
  let eW ← whnfSafeNoExec env e
  if isBareExistentialFVar eW exFVars then return false
  if isOptionSomeExpr eW then return true
  if isOptionNoneExpr eW then return false
  match depth with
  | 0 => return false
  | d + 1 =>
    if eW.isAppOfArity ``Option.map 4 then
      isDefinitelySomeM env (eW.getArg! 3) exFVars d
    else if eW.isAppOfArity ``ite 5 then
      return (← isDefinitelySomeM env (eW.getArg! 3) exFVars d) &&
        (← isDefinitelySomeM env (eW.getArg! 4) exFVars d)
    else if eW.isAppOfArity ``dite 5 then
      let okT ← lambdaBoundedTelescope (eW.getArg! 3) 1 fun _ b => isDefinitelySomeM env b exFVars d
      let okE ← lambdaBoundedTelescope (eW.getArg! 4) 1 fun _ b => isDefinitelySomeM env b exFVars d
      return okT && okE
    else if eW.isAppOfArity ``cond 4 then
      return (← isDefinitelySomeM env (eW.getArg! 2) exFVars d) &&
        (← isDefinitelySomeM env (eW.getArg! 3) exFVars d)
    else
      match eW.getAppFn.constName? >>= (getMatcherInfoKernel? env ·) with
      | some info =>
        let args := eW.getAppArgs
        let numAlts := info.altNumParams.size
        let firstAlt := info.getFirstAltPos
        if numAlts == 0 || firstAlt + numAlts > args.size then return false
        let mut allSome := true
        for i in List.range numAlts do
          let ok? ← withAltBody args[firstAlt + i]! info.altNumParams[i]! fun body =>
            isDefinitelySomeM env body exFVars d
          allSome := allSome && ok?.getD false
        return allSome
      | none => return false

open Lean Meta in
/-- Positive structural check that an `MtStepOutcome` expression is definitely `.stepped _`
along every branch, returning the inner `MtJvmState` expressions for every branch (rejecting
`.blocked`, `.dataRace`, `.illegalMonitorState`, `.trapped`, and bare existential `fvar`s). -/
private partial def extractMtSteppedStatesM (env : Environment) (e : Expr)
    (exFVars : Array FVarId := #[]) (depth : Nat := 6) : MetaM (Option (Array Expr)) := do
  let eW ← whnfSafeNoExec env e
  if isBareExistentialFVar eW exFVars then return none
  if eW.getAppFn.consumeMData.isConstOf `Jvm.Concurrency.MtStepOutcome.stepped && eW.getAppNumArgs ≥ 3 then
    return some #[eW.getArg! 2]
  match depth with
  | 0 => return none
  | d + 1 =>
    if eW.isAppOfArity ``ite 5 then
      match ← extractMtSteppedStatesM env (eW.getArg! 3) exFVars d,
            ← extractMtSteppedStatesM env (eW.getArg! 4) exFVars d with
      | some a, some b => return some (a ++ b)
      | _, _ => return none
    else if eW.isAppOfArity ``dite 5 then
      let a? ← lambdaBoundedTelescope (eW.getArg! 3) 1 fun _ b => extractMtSteppedStatesM env b exFVars d
      let b? ← lambdaBoundedTelescope (eW.getArg! 4) 1 fun _ b => extractMtSteppedStatesM env b exFVars d
      match a?, b? with
      | some a, some b => return some (a ++ b)
      | _, _ => return none
    else if eW.isAppOfArity ``cond 4 then
      match ← extractMtSteppedStatesM env (eW.getArg! 2) exFVars d,
            ← extractMtSteppedStatesM env (eW.getArg! 3) exFVars d with
      | some a, some b => return some (a ++ b)
      | _, _ => return none
    else
      return none

open Lean Meta in
/-- Positive structural check that a `ThreadStatus` expression is concretely `.returned _` or
`.thrown _` along every branch (rejecting `.running` and bare existential `fvar`s).
Returns `(allTerminal, anyReturned)`, mirroring `classifyOutcomeExprM`. -/
private partial def classifyThreadStatusM (env : Environment) (e : Expr)
    (exFVars : Array FVarId := #[]) (depth : Nat := 6) : MetaM (Bool × Bool) := do
  let eW ← whnfSafeNoExec env e
  if isBareExistentialFVar eW exFVars then return (false, false)
  let fn := eW.getAppFn.consumeMData
  if fn.isConstOf `Jvm.Concurrency.ThreadStatus.returned then
    return (true, true)
  if fn.isConstOf `Jvm.Concurrency.ThreadStatus.thrown then
    return (true, false)
  match depth with
  | 0 => return (false, false)
  | d + 1 =>
    if eW.isAppOfArity ``ite 5 then
      let (a1, r1) ← classifyThreadStatusM env (eW.getArg! 3) exFVars d
      let (a2, r2) ← classifyThreadStatusM env (eW.getArg! 4) exFVars d
      return (a1 && a2, r1 || r2)
    else if eW.isAppOfArity ``dite 5 then
      let (a1, r1) ← lambdaBoundedTelescope (eW.getArg! 3) 1 fun _ b => classifyThreadStatusM env b exFVars d
      let (a2, r2) ← lambdaBoundedTelescope (eW.getArg! 4) 1 fun _ b => classifyThreadStatusM env b exFVars d
      return (a1 && a2, r1 || r2)
    else if eW.isAppOfArity ``cond 4 then
      let (a1, r1) ← classifyThreadStatusM env (eW.getArg! 2) exFVars d
      let (a2, r2) ← classifyThreadStatusM env (eW.getArg! 3) exFVars d
      return (a1 && a2, r1 || r2)
    else
      return (false, false)

open Lean Meta in
private def isThreadStatusProjFn (fn : Expr) : MetaM Bool := do
  let fn' ← stripTrivialWrappers fn
  if fn'.getAppFn.consumeMData.isConstOf `Jvm.Concurrency.ThreadState.status then
    return true
  match fn'.consumeMData with
  | .lam _ _ body _ =>
    let b := body.consumeMData
    match b with
    | .proj `Jvm.Concurrency.ThreadState 7 (.bvar 0) => return true
    | _ =>
      if b.getAppFn.consumeMData.isConstOf `Jvm.Concurrency.ThreadState.status &&
          b.getAppNumArgs ≥ 2 && (b.getArg! (b.getAppNumArgs - 1)).consumeMData == .bvar 0 then
        return true
      return false
  | _ => return false

open Lean Meta in
private def sameStateExprM (a b : Expr) : MetaM Bool := do
  let a' ← stripTrivialWrappers a
  let b' ← stripTrivialWrappers b
  return a' == b'

open Lean Meta in
private def extractFindThreadCallM (env : Environment) (e : Expr) (sEndExpr : Expr)
    (scheduledTids : Array Nat) : MetaM (Option Nat) := do
  let e' ← stripTrivialWrappers e
  if e'.getAppFn.consumeMData.isConstOf `Jvm.Concurrency.MtJvmState.findThread? && e'.getAppNumArgs ≥ 4 then
    let args := e'.getAppArgs
    if ← sameStateExprM args[2]! sEndExpr then
      if let some tid ← extractGroundNatM env args[3]! then
        if scheduledTids.contains tid then return some tid
  return none

open Lean Meta in
/-- Checks whether `sEndExpr` (either concretely or via postcondition conjuncts in `siblingConjuncts`)
proves that at least one scheduled thread `tid ∈ scheduledTids` assigned `progName` reached a
terminal state (`.returned _` or `.thrown _`), returning `(hasTerminal, hasReturned)`.
A thread contributes to `hasReturned` only when its status is terminal along every branch AND
reaches `.returned _` (`allTerminal && anyReturned`). -/
private def mtStateTerminalStatusM (env : Environment) (siblingConjuncts : Array Expr)
    (sEndExpr : Expr) (scheduledTids : Array Nat) (exFVars : Array FVarId) : MetaM (Bool × Bool) := do
  let mut foundTerm := false
  let mut foundRet := false
  -- Case 0: concrete `MtJvmState.mk` whose thread list directly contains a terminal scheduled thread.
  let sW ← whnfSafeNoExec env sEndExpr
  if sW.isAppOf `Jvm.Concurrency.MtJvmState.mk && sW.getAppNumArgs ≥ 3 then
    let rec checkConcreteThreads (cur : Expr) (ft fr : Bool) (fuel : Nat) : MetaM (Bool × Bool) := do
      if ft && fr then return (true, true)
      match fuel with
      | 0 => return (ft, fr)
      | f + 1 =>
        let cW ← whnfSafeNoExec env cur
        if cW.isAppOfArity ``List.cons 3 then
          let thW := (← whnfSafeNoExec env (cW.getArg! 1)).consumeMData
          let (idExpr, stExpr) :=
            if thW.isAppOf `Jvm.Concurrency.ThreadState.mk && thW.getAppNumArgs ≥ 9 then
              (thW.getArg! 1, thW.getArg! 8)
            else
              (.proj `Jvm.Concurrency.ThreadState 0 thW, .proj `Jvm.Concurrency.ThreadState 7 thW)
          let mut ft' := ft
          let mut fr' := fr
          if let some tid ← extractGroundNatM env idExpr then
            if scheduledTids.contains tid then
              let (t, r) ← classifyThreadStatusM env stExpr exFVars
              ft' := ft' || t
              fr' := fr' || (t && r)
          checkConcreteThreads (cW.getArg! 2) ft' fr' f
        else return (ft, fr)
    let (ft0, fr0) ← checkConcreteThreads (sW.getArg! 2) false false 64
    foundTerm := foundTerm || ft0
    foundRet := foundRet || fr0
    if foundTerm && foundRet then return (true, true)
  -- Collect any `sEnd.findThread? tid = some tFv` bindings for 2-step postconditions.
  let mut boundThreadFVars : Array FVarId := #[]
  for conj in siblingConjuncts do
    let c := conj.consumeMData
    if c.isAppOfArity ``Eq 3 then
      let lhs ← stripTrivialWrappers (c.getArg! 1)
      let rhs ← stripTrivialWrappers (c.getArg! 2)
      let checkBind (callSide valSide : Expr) : MetaM (Option FVarId) := do
        if (← extractFindThreadCallM env callSide sEndExpr scheduledTids).isSome then
          let vW ← whnfSafeNoExec env valSide
          if vW.isAppOfArity ``Option.some 2 then
            match (← stripTrivialWrappers (vW.getArg! 1)).consumeMData with
            | .fvar fv => return some fv
            | _ => return none
        return none
      if let some fv ← checkBind lhs rhs then boundThreadFVars := boundThreadFVars.push fv
      if let some fv ← checkBind rhs lhs then boundThreadFVars := boundThreadFVars.push fv
  -- Scan sibling conjuncts for explicit terminal-status assertions on scheduled threads of `sEndExpr`.
  let checkConj (conj : Expr) (curEx : Array FVarId) : MetaM (Bool × Bool) := do
    let rec go (e : Expr) (ex : Array FVarId) (fuel : Nat) : MetaM (Bool × Bool) := do
      match fuel with
      | 0 => return (false, false)
      | f + 1 =>
        let e := e.consumeMData
        if e.isAppOfArity ``Exists 2 then
          lambdaBoundedTelescope (e.getArg! 1) 1 fun xs body => do
            if xs.size == 1 then go body (ex.push xs[0]!.fvarId!) f else return (false, false)
        else if e.isAppOfArity ``And 2 then
          let (t1, r1) ← go (e.getArg! 0) ex f
          if t1 && r1 then return (true, true)
          let (t2, r2) ← go (e.getArg! 1) ex f
          return (t1 || t2, r1 || r2)
        else if e.isAppOfArity ``Eq 3 then
          let lhs ← stripTrivialWrappers (e.getArg! 1)
          let rhs ← stripTrivialWrappers (e.getArg! 2)
          let checkPair (callSide valSide : Expr) : MetaM (Bool × Bool) := do
            -- Pattern A: `(sEnd.findThread? tid).map (fun t => t.status) = some (.returned _ / .thrown _)`
            if callSide.isAppOfArity ``Option.map 4 then
              let fn := callSide.getArg! 2
              let inner := callSide.getArg! 3
              if (← isThreadStatusProjFn fn) &&
                 (← extractFindThreadCallM env inner sEndExpr scheduledTids).isSome then
                let vW ← whnfSafeNoExec env valSide
                if vW.isAppOfArity ``Option.some 2 then
                  let (t, r) ← classifyThreadStatusM env (vW.getArg! 1) ex
                  return (t, t && r)
            -- Pattern B: `sEnd.findThread? tid = some { ..., status := .returned _ / .thrown _ }`
            if (← extractFindThreadCallM env callSide sEndExpr scheduledTids).isSome then
              let vW ← whnfSafeNoExec env valSide
              if vW.isAppOfArity ``Option.some 2 then
                let thW := (← whnfSafeNoExec env (vW.getArg! 1)).consumeMData
                if !isBareExistentialFVar thW ex then
                  let stExpr :=
                    if thW.isAppOf `Jvm.Concurrency.ThreadState.mk && thW.getAppNumArgs ≥ 9 then
                      thW.getArg! 8
                    else
                      .proj `Jvm.Concurrency.ThreadState 7 thW
                  let (t, r) ← classifyThreadStatusM env stExpr ex
                  if t then return (true, r)
            -- Pattern C: `tFv.status = .returned _ / .thrown _` for `tFv` bound by `sEnd.findThread? tid = some tFv`
            let statusRecv? : Option Expr :=
              match callSide.consumeMData with
              | .proj `Jvm.Concurrency.ThreadState 7 r => some r
              | _ =>
                if callSide.getAppFn.consumeMData.isConstOf `Jvm.Concurrency.ThreadState.status &&
                    callSide.getAppNumArgs ≥ 2 then
                  some (callSide.getArg! (callSide.getAppNumArgs - 1))
                else none
            if let some recv := statusRecv? then
              match (← stripTrivialWrappers recv).consumeMData with
              | .fvar fv =>
                if boundThreadFVars.contains fv then
                  let (t, r) ← classifyThreadStatusM env valSide ex
                  if t then return (true, r)
              | _ => pure ()
            return (false, false)
          let (t1, r1) ← checkPair lhs rhs
          if t1 && r1 then return (true, true)
          let (t2, r2) ← checkPair rhs lhs
          return (t1 || t2, r1 || r2)
        else return (false, false)
    go conj curEx 16
  for conj in siblingConjuncts do
    let (tc, rc) ← checkConj conj exFVars
    foundTerm := foundTerm || tc
    foundRet := foundRet || rc
    if foundTerm && foundRet then return (true, true)
  return (foundTerm, foundRet)

open Lean in
private partial def collectConjuncts (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    collectConjuncts (e.getArg! 1) (collectConjuncts (e.getArg! 0) acc)
  else
    acc.push e

open Lean Meta in
/-- Checks whether a conclusion expression proves a direct trapping (`= none`) or throwing
(`*WithHandlers = some (.thrown _, _)` or `.mt` `.stepped sEnd` reaching `.thrown _`) equation for
`progName`, or `False` (for unreachable secondary arms of `match`/`if`). -/
private partial def conclusionProvesTrapOfM (env : Environment) (e : Expr) (progName : Name)
    (minFuel : Nat) (exFVars : Array FVarId := #[]) (siblingConjuncts : Array Expr := #[])
    (mtMinFuel? : Option Nat := none) : MetaM Bool := do
  let e := e.consumeMData
  match e with
  | .letE n t v body _ =>
    withLetDecl n t v fun fv =>
      conclusionProvesTrapOfM env (body.instantiate1 fv) progName minFuel exFVars siblingConjuncts mtMinFuel?
  | _ =>
    if e.isConstOf ``False then return true
    else if e.isAppOfArity ``Exists 2 then
      lambdaBoundedTelescope (e.getArg! 1) 1 fun xs body => do
        if xs.size == 1 then
          conclusionProvesTrapOfM env body progName minFuel (exFVars.push xs[0]!.fvarId!)
            siblingConjuncts mtMinFuel?
        else return false
    else if e.isAppOf ``Prod.casesOn && e.getAppNumArgs ≥ 5 then
      lambdaBoundedTelescope (e.getArg! 4) 2 fun xs body => do
        if xs.size == 2 then
          conclusionProvesTrapOfM env body progName minFuel exFVars siblingConjuncts mtMinFuel?
        else return false
    else if e.isAppOf ``Prod.rec && e.getAppNumArgs ≥ 5 then
      lambdaBoundedTelescope (e.getArg! 3) 2 fun xs body => do
        if xs.size == 2 then
          conclusionProvesTrapOfM env body progName minFuel exFVars siblingConjuncts mtMinFuel?
        else return false
    else if e.isAppOfArity ``And 2 then
      let cs := collectConjuncts e
      let allConjuncts := siblingConjuncts ++ cs
      for c in cs do
        if ← conclusionProvesTrapOfM env c progName minFuel exFVars allConjuncts mtMinFuel? then
          return true
      return false
    else if e.isAppOfArity ``Eq 3 then
      let lhs ← stripTrivialWrappers (e.getArg! 1)
      let rhs ← stripTrivialWrappers (e.getArg! 2)
      let checkSide (execSide resSide : Expr) : MetaM Bool := do
        if ← isNonTrivialTrapExecOfM env execSide progName minFuel then
          let resW ← whnfSafeNoExec env resSide
          if isOptionNoneExpr resW then return true
          if (← directExecHandlersModeM env execSide progName minFuel (allowFast := false)) == some .withHandlers then
            let (allOut, _) ← isDefinitelySomeOutcomeM env resW exFVars
            return allOut
          return false
        else
          let mtFuel := mtMinFuel?.getD minFuel
          match ← directExecHandlersModeM env execSide progName mtFuel (allowFast := false) with
          | some (.mtStepped scheduledTids) =>
            let resW ← whnfSafeNoExec env resSide
            if resW == execSide then return false
            match ← extractMtSteppedStatesM env resW exFVars with
            | none => return false
            | some states =>
              if states.isEmpty then return false
              states.allM fun st => do
                let (hasTerm, _) ← mtStateTerminalStatusM env siblingConjuncts st scheduledTids exFVars
                return hasTerm
          | _ => return false
      if ← checkSide lhs rhs then return true
      checkSide rhs lhs
    else
      match e.getAppFn.constName? >>= (getMatcherInfoKernel? env ·) with
      | some info =>
        let args := e.getAppArgs
        let numAlts := info.altNumParams.size
        let firstAlt := info.getFirstAltPos
        if numAlts == 1 && firstAlt + 1 ≤ args.size then
          return (← withAltBody args[firstAlt]! info.altNumParams[0]! fun body =>
            conclusionProvesTrapOfM env body progName minFuel exFVars siblingConjuncts mtMinFuel?).getD false
        else
          return false
      | none => return false

open Lean Meta in
/-- Checks whether a conclusion expression proves a non-trivial, non-`none` execution equation for `progName`.
Rejects `True`, `Or`, reflexive `Eq x x` (including `id`-wrapped), `= none` (including `if b then none else none`),
`fuel = 0` (including `0 + 0`), non-zero initial `pc`, single/multi-binder `∃ r, exec = r` (including `r <|> none`),
subexpression `prog` spoofing, bogus `instrs` in `*Fast` calls, unscheduled or non-terminating `.mt` threads,
forged `MtJvmState.volatileFields`/`finalFields`, unauthorized `wrapSynchronizedInstanceMethod`, and multi-arm
`match`/`if` with ground constructor discriminants, compound-discriminant trap arms, or `True` arms. -/
private partial def conclusionProvesExecOfM (env : Environment) (e : Expr) (progName : Name)
    (exFVars : Array FVarId := #[]) (unconstrainedUnivFVars : Array FVarId := #[])
    (siblingConjuncts : Array Expr := #[]) : MetaM Bool := do
  let e := e.consumeMData
  match e with
  | .letE n t v body _ =>
    withLetDecl n t v fun fv =>
      conclusionProvesExecOfM env (body.instantiate1 fv) progName exFVars unconstrainedUnivFVars siblingConjuncts
  | _ =>
    if e.isConstOf ``True then return false
    else if e.isAppOfArity ``Or 2 then return false
    else if e.isAppOfArity ``Exists 2 then
      lambdaBoundedTelescope (e.getArg! 1) 1 fun xs body => do
        if xs.size == 1 then
          conclusionProvesExecOfM env body progName (exFVars.push xs[0]!.fvarId!)
            unconstrainedUnivFVars siblingConjuncts
        else
          return false
    else if e.isAppOf ``Prod.casesOn && e.getAppNumArgs ≥ 5 then
      lambdaBoundedTelescope (e.getArg! 4) 2 fun xs body => do
        if xs.size == 2 then
          conclusionProvesExecOfM env body progName exFVars unconstrainedUnivFVars siblingConjuncts
        else return false
    else if e.isAppOf ``Prod.rec && e.getAppNumArgs ≥ 5 then
      lambdaBoundedTelescope (e.getArg! 3) 2 fun xs body => do
        if xs.size == 2 then
          conclusionProvesExecOfM env body progName exFVars unconstrainedUnivFVars siblingConjuncts
        else return false
    else if e.isAppOfArity ``And 2 then
      let cs := collectConjuncts e
      let allConjuncts := siblingConjuncts ++ cs
      for c in cs do
        if ← conclusionProvesExecOfM env c progName exFVars unconstrainedUnivFVars allConjuncts then
          return true
      return false
    else if e.isAppOfArity ``Eq 3 then
      let lhs ← stripTrivialWrappers (e.getArg! 1)
      let rhs ← stripTrivialWrappers (e.getArg! 2)
      if lhs == rhs then return false
      else if let some mode ← directExecHandlersModeM env lhs progName then
        let rhsW ← whnfSafeNoExec env rhs
        if rhsW == lhs then return false
        match mode with
        | .withHandlers =>
          let (allOut, anyRet) ← isDefinitelySomeOutcomeM env rhsW exFVars
          return allOut && anyRet
        | .plain =>
          isDefinitelySomeM env rhsW exFVars
        | .mtStepped scheduledTids =>
          match ← extractMtSteppedStatesM env rhsW exFVars with
          | none => return false
          | some states =>
            if states.isEmpty then return false
            let mut allTerm := true
            let mut anyRet := false
            for st in states do
              let (t, r) ← mtStateTerminalStatusM env siblingConjuncts st scheduledTids exFVars
              allTerm := allTerm && t
              anyRet := anyRet || r
            return allTerm && anyRet
      else if let some mode ← directExecHandlersModeM env rhs progName then
        let lhsW ← whnfSafeNoExec env lhs
        if lhsW == rhs then return false
        match mode with
        | .withHandlers =>
          let (allOut, anyRet) ← isDefinitelySomeOutcomeM env lhsW exFVars
          return allOut && anyRet
        | .plain =>
          isDefinitelySomeM env lhsW exFVars
        | .mtStepped scheduledTids =>
          match ← extractMtSteppedStatesM env lhsW exFVars with
          | none => return false
          | some states =>
            if states.isEmpty then return false
            let mut allTerm := true
            let mut anyRet := false
            for st in states do
              let (t, r) ← mtStateTerminalStatusM env siblingConjuncts st scheduledTids exFVars
              allTerm := allTerm && t
              anyRet := anyRet || r
            return allTerm && anyRet
      else if ← isNonConstOptionMapExecOfM env lhs progName then
        isDefinitelySomeM env rhs exFVars
      else if ← isNonConstOptionMapExecOfM env rhs progName then
        isDefinitelySomeM env lhs exFVars
      else
        return false
    else
      match e.getAppFn.constName? >>= (getMatcherInfoKernel? env ·) with
      | some info =>
        let args := e.getAppArgs
        let numAlts := info.altNumParams.size
        let firstAlt := info.getFirstAltPos
        let firstDiscr := info.getFirstDiscrPos
        if numAlts == 0 || firstAlt + numAlts > args.size then return false
        else if numAlts == 1 then
          return (← withAltBodyAndVars args[firstAlt]! info.altNumParams[0]! fun xs body => do
            if ← xs.anyM (fun x => do isVacuousPropM env (← inferType x) 64) then
              return false
            conclusionProvesExecOfM env body progName exFVars unconstrainedUnivFVars siblingConjuncts).getD false
        else
          let mut discrsNonGround := true
          let mut discrsAllUnconstrainedFVars := true
          for i in List.range info.numDiscrs do
            let pos := firstDiscr + i
            if pos ≥ args.size then
              discrsNonGround := false
              discrsAllUnconstrainedFVars := false
            else
              let rawDiscr := args[pos]!.consumeMData
              match rawDiscr with
              | .fvar fid =>
                if !unconstrainedUnivFVars.contains fid then
                  discrsAllUnconstrainedFVars := false
              | _ =>
                discrsAllUnconstrainedFVars := false
              let dW ← whnfSafeNoExec env rawDiscr
              if isGroundCtorApp env dW then
                discrsNonGround := false
          if !discrsNonGround then return false
          let mut allValid := true
          let mut anyExec := false
          let mut usedTrapArm := false
          let trapMinFuel? := minStepsToAnyTrap? env progName
          for i in List.range numAlts do
            let res? ← withAltBodyAndVars args[firstAlt + i]! info.altNumParams[i]! fun xs body => do
              if ← xs.anyM (fun x => do isVacuousPropM env (← inferType x) 64 #[] false) then
                return (false, true, false)
              let provesExec ← conclusionProvesExecOfM env body progName exFVars unconstrainedUnivFVars siblingConjuncts
              let provesTrap ← match trapMinFuel? with
                | some minSteps => conclusionProvesTrapOfM env body progName minSteps
                | none => pure (body.consumeMData.isConstOf ``False)
              let isTrapOnly := !provesExec && provesTrap && !body.consumeMData.isConstOf ``False
              return (provesExec, provesExec || provesTrap, isTrapOnly)
            match res? with
            | some (pe, ok, trapOnly) =>
              anyExec := anyExec || pe
              allValid := allValid && ok
              usedTrapArm := usedTrapArm || trapOnly
            | none =>
              allValid := false
          if usedTrapArm && !discrsAllUnconstrainedFVars then return false
          return allValid && anyExec
      | none => return false

open Lean Meta in
/--
Whether theorem statement `ty` establishes a non-vacuous, non-trivial, PC-0 terminating (`≠ none`) execution
of `progName` under canonical `Jvm.runJvm*` semantics, with no hypothesis already assuming execution of it.
-/
def provesExecutionOfM (ty : Expr) (progName : Name) : MetaM Bool := do
  let env ← getEnv
  forallTelescope ty fun fvars concl => do
    let mut constrainedFVars : Array FVarId := #[]
    let mut resolverBindings : Array (FVarId × FVarId) := #[]
    for fv in fvars do
      let dom ← inferType fv
      if ← isVacuousPropM env dom 64 then return false
      if ← assumesProgM dom progName then return false
      let expanded ← expandHypForProgCheck env dom progName 32
      if mentionsProgConst dom progName || exprGraphMentionsProg env dom progName ||
          mentionsProgConst expanded progName then
        match ← resolverBindingFVarM env expanded with
        | some rpId => resolverBindings := resolverBindings.push (fv.fvarId!, rpId)
        | none => return false
      for other in fvars do
        if other.fvarId! != fv.fvarId! && dom.containsFVar other.fvarId! then
          constrainedFVars := constrainedFVars.push other.fvarId!
    for (hypId, rpId) in resolverBindings do
      for other in fvars do
        if other.fvarId! != hypId then
          let otherDom ← inferType other
          if otherDom.containsFVar rpId then return false
    if ← hasContradictoryHypsM env fvars then return false
    let unconstrainedUnivFVars : Array FVarId :=
      fvars.filterMap fun fv =>
        if constrainedFVars.contains fv.fvarId! then none else some fv.fvarId!
    if ← conclusionProvesExecOfM env concl progName #[] unconstrainedUnivFVars then
      return true
    if let some minSteps := minStepsToAthrow? env progName then
      conclusionProvesTrapOfM env concl progName (minSteps + 1) (mtMinFuel? := some minSteps)
    else
      return false

open Lean Meta in
private def auditCountDescArgs (desc : String) : Nat :=
  let rec go : List Char → Bool → Nat → Nat
    | [], _, acc => acc
    | ')' :: _, _, acc => acc
    | ';' :: rest, true, acc => go rest false (acc + 1)
    | _ :: rest, true, acc => go rest true acc
    | 'L' :: rest, false, acc => go rest true acc
    | '[' :: rest, false, acc => go rest false acc
    | _ :: rest, false, acc => go rest false (acc + 1)
  match desc.toList with
  | '(' :: rest => go rest false 0
  | _ => 0

open Lean Meta in
private def auditParseSamArity (desc : String) : Option Nat :=
  let rec afterRparen : List Char → List Char
    | [] => []
    | ')' :: rest => rest
    | _ :: rest => afterRparen rest
  match String.ofList (afterRparen desc.toList) with
  | "Lkotlin/jvm/functions/Function0;" => some 0
  | "Lkotlin/jvm/functions/Function1;" => some 1
  | "Lkotlin/jvm/functions/Function2;" => some 2
  | "Lkotlin/jvm/functions/Function3;" => some 3
  | "Lkotlin/jvm/functions/Function4;" => some 4
  | "Lkotlin/jvm/functions/Function5;" => some 5
  | "Lkotlin/jvm/functions/Function6;" => some 6
  | _ => none

open Lean Meta in
private partial def collectProgCallSites (e : Expr) (acc : Array (String × String × String × Bool)) :
    Array (String × String × String × Bool) :=
  let e := e.consumeMData
  let fn := e.getAppFn.consumeMData
  let args := e.getAppArgs
  let acc :=
    match fn.constName?, args.size with
    | some (.str _ "invokestatic"), 3
    | some (.str _ "invokevirtual"), 3
    | some (.str _ "invokeinterface"), 3
    | some (.str _ "invokespecial"), 3 =>
      match extractStrLit? args[0]!, extractStrLit? args[1]!, extractStrLit? args[2]! with
      | some cls, some method, some desc => acc.push (cls, method, desc, false)
      | _, _, _ => acc
    | some (.str _ "invokedynamic"), 3 =>
      match extractStrLit? args[0]!, extractStrLit? args[2]! with
      | some bsmKind, some desc =>
        let acc := acc.push ("<invokedynamic>", bsmKind, desc, false)
        if bsmKind == "LambdaMetafactory" then
          acc.push ("<invokedynamic-packed>", bsmKind, desc, true)
        else acc
      | _, _ => acc
    | _, _ => acc
  match e with
  | .app f a => collectProgCallSites a (collectProgCallSites f acc)
  | .lam _ _ b _ => collectProgCallSites b acc
  | .letE _ _ v b _ => collectProgCallSites b (collectProgCallSites v acc)
  | _ => acc

open Lean Meta in
private unsafe def evalArityFnUnsafe (arityName : Name) : MetaM (String → String → String → Option Nat) :=
  let ty := mkForall `cls .default (mkConst ``String)
    (mkForall `method .default (mkConst ``String)
      (mkForall `desc .default (mkConst ``String)
        (mkApp (mkConst ``Option [0]) (mkConst ``Nat))))
  evalExpr (String → String → String → Option Nat) ty (mkConst arityName)

open Lean Meta in
@[implemented_by evalArityFnUnsafe]
private opaque evalArityFn (arityName : Name) : MetaM (String → String → String → Option Nat)

open Lean Meta in
/-- Checks every lifted `*_prog` call site under `bytecodePrefix` against a caller-supplied `arityFn`. -/
def auditLiftedDescArityWithM (bytecodePrefix : Name) (arityFn : String → String → String → Option Nat) :
    MetaM Unit := do
  let env ← getEnv
  let arityName := Name.str bytecodePrefix "liftedDescArity"
  unless env.contains arityName do return
  let mut sites : Std.HashSet (String × String × String × Bool) := {}
  for (n, ci) in env.constants.toList do
    unless bytecodePrefix.isPrefixOf n do continue
    let .defnInfo info := ci | continue
    if n.isInternal || !n.toString.endsWith "_prog" then continue
    for site in collectProgCallSites info.value #[] do
      sites := sites.insert site
  for (cls, method, desc, isPacked) in sites do
    let expected? : Option Nat :=
      if isPacked then (auditParseSamArity desc).map fun a => auditCountDescArgs desc * 16 + a
      else some (auditCountDescArgs desc)
    let mismatch? : Option String :=
      match arityFn cls method desc, expected? with
      | some got, some exp =>
        if got != exp then some s!"expected {exp}, got {got}" else none
      | some got, none =>
        some s!"expected none, got some {got}"
      | none, _ => none
    if let some err := mismatch? then
      throwError m!"{arityName} soundness mismatch for ({cls}, {method}, {desc}): {err}"

open Lean Meta in
/-- `MetaM` entry point checking that every lifted `*_prog` call site under `bytecodePrefix` agrees
with `liftedDescArity` (when present) on `countDescArgs` / SAM arity. -/
def auditLiftedDescArityM (bytecodePrefix : Name) : MetaM Unit := do
  let env ← getEnv
  let arityName := Name.str bytecodePrefix "liftedDescArity"
  unless env.contains arityName do return
  let arityFn ← evalArityFn arityName
  auditLiftedDescArityWithM bytecodePrefix arityFn

open Lean Elab Command in
/-- Verifies that every call site in every lifted `*_prog` under `bytecodePrefix` agrees with
`liftedDescArity` (when present) on `countDescArgs` / SAM arity. Evaluates `liftedDescArity` in
the Lean VM so even >80-byte descriptors and large tables are audited in O(1) without kernel
string expansion or recursion-depth issues. -/
private def auditLiftedDescArity (bytecodePrefix : Name) : CommandElabM Unit :=
  liftTermElabM (auditLiftedDescArityM bytecodePrefix)

open Lean Elab Command in
/-- Audits all JVM equivalence theorems in `verifNs` and ensures every `_prog` in `bytecodeNs` is covered. -/
elab "#audit_jvm_equiv_axioms" verifNs:ident bytecodeNs:ident : command => do
  let env ← getEnv
  let verifPrefix := verifNs.getId
  let bytecodePrefix := bytecodeNs.getId
  let bytecodeMod : Name := match bytecodePrefix with
    | .str _ s => Name.mkSimple s
    | _ => bytecodePrefix
  let some bytecodeModIdx := env.getModuleIdx? bytecodeMod |
    throwError m!"expected lifted bytecode module `{bytecodeMod}` to be imported in environment"
  let arityName := Name.str bytecodePrefix "liftedDescArity"
  unless env.getModuleIdxFor? arityName == some bytecodeModIdx do
    throwError m!"expected `{arityName}` to originate from lifted bytecode module `{bytecodeMod}`"
  auditLiftedDescArity bytecodePrefix
  let mut count := 0
  let mut provenProgs : NameSet := {}
  let mut bytecodeProgs := 0
  for (n, ci) in env.constants.toList do
    unless verifPrefix.isPrefixOf n do continue
    if n.isInternal then continue
    if ci matches .axiomInfo _ then
      logError m!"verification namespace {verifPrefix} must not declare custom axiom {n}"
      continue
    unless ci matches .thmInfo _ do continue
    count := count + 1
    let used := ci.type.getUsedConstants
    if referencesJvmExec env used then
      for c in used do
        if bytecodePrefix.isPrefixOf c && env.getModuleIdxFor? c == some bytecodeModIdx then
          if ← liftTermElabM <| provesExecutionOfM ci.type c then
            provenProgs := provenProgs.insert c
    let bad ← liftTermElabM <| nonStandardAxioms n
    unless bad.isEmpty do
      logError m!"JVM equivalence theorem {n} depends on non-standard axioms: {bad.toList}"
  if count == 0 then
    logError "no JVM equivalence theorems found"
  for (n, ci) in env.constants.toList do
    unless bytecodePrefix.isPrefixOf n do continue
    unless ci matches .defnInfo _ do continue
    if n.isInternal then continue
    if n.toString.endsWith "_prog" then
      if env.getModuleIdxFor? n != some bytecodeModIdx then
        logError m!"lifted JVM program {n} must originate from bytecode module `{bytecodeMod}`"
        continue
      if let some hName := expectedHandlersConst? env n then
        if env.getModuleIdxFor? hName != some bytecodeModIdx then
          logError m!"lifted JVM exception handlers {hName} must originate from bytecode module `{bytecodeMod}`"
          continue
      bytecodeProgs := bytecodeProgs + 1
      unless provenProgs.contains n do
        logError m!"lifted JVM program {n} has no non-trivial JVM execution equivalence theorem in {verifPrefix}"
  if bytecodeProgs == 0 then
    logError m!"no lifted *_prog definitions found in {bytecodePrefix}"

open Lean Elab Command in
/-- Shared checker for axiom hygiene across module master theorems and mutation proofs. -/
def checkMasterTheoremAxioms (isMaster : Name → Bool) : CommandElabM Unit := do
  let env ← getEnv
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[modIdx.toNat]!
    unless isMaster mod || mod.toString.endsWith "Mutations" do continue
    unless ci matches .thmInfo _ do continue
    if n.isInternal then continue
    count := count + 1
    let bad ← liftTermElabM <| nonStandardAxioms n
    unless bad.isEmpty do
      logError m!"master theorem {n} depends on non-standard axioms: {bad.toList}"
  if count == 0 then
    logError "no master theorems found"

open Lean Elab Command in
/-- Shared checker for `X` / `X_Impl` master theorem naming conventions. -/
def checkMasterTheoremNames (isMaster isProof : Name → Bool) : CommandElabM Unit := do
  let env ← getEnv
  let moduleOf (n : Name) : Option Name := (env.getModuleIdxFor? n).map (env.header.moduleNames[·.toNat]!)
  let mut masters : NameSet := {}
  for (n, ci) in env.constants.toList do
    let some mod := moduleOf n | continue
    unless isMaster mod do continue
    let .thmInfo info := ci | continue
    if n.isInternal then continue
    masters := masters.insert n
    let .str _ last := n | continue
    for suffix in ["_Impl", "_spec", "_thm"] do
      if last.endsWith suffix then
        logError m!"master theorem {n} ends in `{suffix}`: name it for what it states"
    let impl := n.appendAfter "_Impl"
    let mut body := info.value
    while body.isLambda do body := body.bindingBody!
    unless body.getAppFn.isConstOf impl && body.getAppArgs.all (·.isBVar) do
      logError m!"master theorem {n} must be `{impl}` applied to its parameters"
  for (n, ci) in env.constants.toList do
    unless ci matches .thmInfo _ do continue
    let .str pre last := n | continue
    unless last.endsWith "_Impl" do continue
    let some mod := moduleOf n | continue
    unless isProof mod do continue
    unless masters.contains (.str pre (last.dropEnd 5).toString) do
      logError m!"{n} is not the proof of a master theorem `{(last.dropEnd 5).toString}`"

end Jvm
