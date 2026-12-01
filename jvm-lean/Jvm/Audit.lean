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
  | standard (progArgIdx fuelArgIdx : Nat)
  | fast (fuelArgIdx progArgIdx pcArgIdx instrsArgIdx : Nat)
  deriving DecidableEq

open Lean in
/-- Resolve `fn` (following thin local alias definitions) to a canonical `Jvm.runJvm*` executor.
Rejects suffix spoofing (e.g., `fake_runJvm`). -/
private def resolveJvmExecKind (env : Environment) (fn : Name) (depth : Nat := 4) : Option JvmExecKind :=
  match fn with
  | `Jvm.runJvm | `Jvm.runJvmRes => some (.standard (progArgIdx := 4) (fuelArgIdx := 3))
  | `Jvm.runJvmFast | `Jvm.runJvmResFast | `Jvm.runJvmValFast =>
    some (.fast (fuelArgIdx := 3) (progArgIdx := 4) (pcArgIdx := 5) (instrsArgIdx := 6))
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
          match resolveJvmExecKind env inner d with
          | some (.standard pIdx fIdx) =>
            match mapArg pIdx, mapArg fIdx with
            | some p', some f' => return some (.standard p' f')
            | _, _ => return none
          | some (.fast fIdx pIdx pcIdx iIdx) =>
            match mapArg fIdx, mapArg pIdx, mapArg pcIdx, mapArg iIdx with
            | some f', some p', some pc', some i' => return some (.fast f' p' pc' i')
            | _, _, _, _ => return none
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
private def isZeroNatExpr (e : Expr) : Bool :=
  match e with
  | .lit (.natVal 0) => true
  | .const ``Nat.zero _ => true
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getArg! 1 with
      | .lit (.natVal 0) => true
      | _ => false
    else false

open Lean in
private def extractGroundNat? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .const ``Nat.zero _ => some 0
  | _ =>
    if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getArg! 1 with
      | .lit (.natVal n) => some n
      | _ => none
    else none

open Lean in
private def extractGroundBool? (e : Expr) : Option Bool :=
  if e.isConstOf ``Bool.true then some true
  else if e.isConstOf ``Bool.false then some false
  else none

open Lean in
private partial def isVacuousProp (dom : Expr) : Bool :=
  if dom.isConstOf ``False || dom.isConstOf ``Empty || dom.isConstOf ``PEmpty then true
  else if dom.isAppOfArity ``Not 1 && (dom.getArg! 0).isConstOf ``True then true
  else if dom.isAppOfArity ``Eq 3 then
    let lhs := dom.getArg! 1
    let rhs := dom.getArg! 2
    match extractGroundNat? lhs, extractGroundNat? rhs with
    | some a, some b => a != b
    | _, _ =>
      match extractGroundBool? lhs, extractGroundBool? rhs with
      | some a, some b => a != b
      | _, _ =>
        match lhs, rhs with
        | .lit (.strVal a), .lit (.strVal b) => a != b
        | _, _ => false
  else if dom.isAppOfArity ``And 2 then
    let p := dom.getArg! 0
    let q := dom.getArg! 1
    isVacuousProp p || isVacuousProp q ||
      (q.isAppOfArity ``Not 1 && q.getArg! 0 == p) ||
      (p.isAppOfArity ``Not 1 && p.getArg! 0 == q)
  else false

open Lean in
private def hasVacuousBinder (ty : Expr) : Bool :=
  (theoremBinderTypes ty).any isVacuousProp

open Lean in
private def isOptionNoneExpr (e : Expr) : Bool :=
  e.getAppFn.isConstOf ``Option.none

open Lean in
private def isBareBoundVar (e : Expr) (boundVars : Nat) : Bool :=
  match e with
  | .bvar idx => idx < boundVars
  | _ => false

open Lean in
private def isDirectExecOf (env : Environment) (e : Expr) (progName : Name) : Bool :=
  if !e.isApp then false
  else
    match e.getAppFn.constName? >>= (resolveJvmExecKind env ·) with
    | none => false
    | some (.standard progIdx fuelIdx) =>
      let args := e.getAppArgs
      progIdx < args.size && fuelIdx < args.size &&
        !isZeroNatExpr args[fuelIdx]! &&
        (args[progIdx]!.find? (·.isConstOf progName)).isSome
    | some (.fast fuelIdx progIdx pcIdx instrsIdx) =>
      let args := e.getAppArgs
      fuelIdx < args.size && progIdx < args.size && pcIdx < args.size && instrsIdx < args.size &&
        !isZeroNatExpr args[fuelIdx]! &&
        isZeroNatExpr args[pcIdx]! &&
        (args[progIdx]!.find? (·.isConstOf progName)).isSome &&
        (args[instrsIdx]!.find? (·.isConstOf progName)).isSome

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
private def stripLeadingLambdas (e : Expr) (n : Nat) : Option (Expr × Nat) :=
  match n with
  | 0 =>
    match e with
    | .lam _ dom body _ =>
      if dom.isConstOf ``Unit || dom.isConstOf ``PUnit then some (body, 1)
      else some (e, 0)
    | _ => some (e, 0)
  | k + 1 =>
    match e with
    | .lam _ _ body _ =>
      match stripLeadingLambdas body k with
      | some (b, m) => some (b, m + 1)
      | none => none
    | _ => none

open Lean in
private def isGroundCtorApp (env : Environment) (e : Expr) : Bool :=
  match e.getAppFn.constName? with
  | some fn =>
    match env.find? fn with
    | some (.ctorInfo _) => true
    | _ => false
  | none => false

open Lean in
/-- Whether `progName`'s lifted instruction list contains `athrow` and no return instruction, so normal
    termination is mathematically impossible on the JVM (e.g. Kotlin read-only `Iterator.remove`). -/
private def isAlwaysThrowingProg (env : Environment) (progName : Name) : Bool :=
  match env.find? progName with
  | some (.defnInfo info) =>
    let used := info.value.getUsedConstants
    let hasThrow := used.any (· == `Jvm.JvmInstr.athrow)
    let hasReturn := used.any fun c =>
      c == `Jvm.JvmInstr.ireturn || c == `Jvm.JvmInstr.lreturn || c == `Jvm.JvmInstr.freturn ||
      c == `Jvm.JvmInstr.dreturn || c == `Jvm.JvmInstr.areturn || c == `Jvm.JvmInstr.vreturn
    hasThrow && !hasReturn
  | _ => false

open Lean in
/-- Checks whether a conclusion expression proves a direct trapping (`= none`) equation for `progName`,
or `False` (for unreachable secondary arms of `match`/`if`). -/
private partial def conclusionProvesTrapOf (env : Environment) (e : Expr) (progName : Name) : Bool :=
  match e with
  | .letE _ _ _ body _ => conclusionProvesTrapOf env body progName
  | _ =>
    if e.isConstOf ``False then true
    else if e.isAppOf ``Prod.casesOn && e.getAppNumArgs ≥ 5 then
      match e.getArg! 4 with
      | .lam _ _ (.lam _ _ body _) _ => conclusionProvesTrapOf env body progName
      | _ => false
    else if e.isAppOf ``Prod.rec && e.getAppNumArgs ≥ 5 then
      match e.getArg! 3 with
      | .lam _ _ (.lam _ _ body _) _ => conclusionProvesTrapOf env body progName
      | _ => false
    else if e.isAppOfArity ``And 2 then
      conclusionProvesTrapOf env (e.getArg! 0) progName ||
        conclusionProvesTrapOf env (e.getArg! 1) progName
    else if e.isAppOfArity ``Eq 3 then
      let lhs := e.getArg! 1
      let rhs := e.getArg! 2
      (isDirectExecOf env lhs progName && isOptionNoneExpr rhs) ||
        (isDirectExecOf env rhs progName && isOptionNoneExpr lhs)
    else
      match e.getAppFn.constName? >>= (Lean.Meta.Match.Extension.getMatcherInfo? env ·) with
      | some info =>
        let args := e.getAppArgs
        let numAlts := info.altNumParams.size
        let firstAlt := info.getFirstAltPos
        if numAlts == 1 && firstAlt + 1 ≤ args.size then
          match stripLeadingLambdas args[firstAlt]! info.altNumParams[0]! with
          | some (body, _) => conclusionProvesTrapOf env body progName
          | none => false
        else false
      | none => false

open Lean in
private def fnUsesItsArg (env : Environment) (fn : Expr) (depth : Nat := 2) : Bool :=
  match fn with
  | .lam _ _ body _ => body.hasLooseBVar 0
  | .const fnName _ =>
    match depth with
    | 0 => true
    | d + 1 =>
      match env.find? fnName with
      | some (.defnInfo info) => fnUsesItsArg env info.value d
      | _ => true
  | _ => true

open Lean in
private def isNonConstOptionMapExecOf (env : Environment) (e : Expr) (progName : Name) : Bool :=
  if e.isAppOfArity ``Option.map 4 then
    let fn := e.getArg! 2
    let inner := e.getArg! 3
    fnUsesItsArg env fn && isDirectExecOf env inner progName
  else false

open Lean in
/-- Checks whether a conclusion expression proves a non-trivial, non-`none` execution equation for `progName`.
Rejects `True`, `Or`, reflexive `Eq x x`, `= none`, `fuel = 0`, single/multi-binder `∃ r, exec = r`,
bogus `instrs` in `*Fast` calls, and multi-arm `match`/`if` with ground constructor discriminants or `True` arms. -/
private partial def conclusionProvesExecOf (env : Environment) (e : Expr) (progName : Name)
    (boundVars : Nat := 0) : Bool :=
  match e with
  | .letE _ _ _ body _ => conclusionProvesExecOf env body progName (boundVars + 1)
  | _ =>
    if e.isConstOf ``True then false
    else if e.isAppOfArity ``Or 2 then false
    else if e.isAppOfArity ``Exists 2 then
      match e.getArg! 1 with
      | .lam _ _ body _ => conclusionProvesExecOf env body progName (boundVars + 1)
      | _ => false
    else if e.isAppOf ``Prod.casesOn && e.getAppNumArgs ≥ 5 then
      match e.getArg! 4 with
      | .lam _ _ (.lam _ _ body _) _ => conclusionProvesExecOf env body progName (boundVars + 2)
      | _ => false
    else if e.isAppOf ``Prod.rec && e.getAppNumArgs ≥ 5 then
      match e.getArg! 3 with
      | .lam _ _ (.lam _ _ body _) _ => conclusionProvesExecOf env body progName (boundVars + 2)
      | _ => false
    else if e.isAppOfArity ``And 2 then
      conclusionProvesExecOf env (e.getArg! 0) progName boundVars ||
        conclusionProvesExecOf env (e.getArg! 1) progName boundVars
    else if e.isAppOfArity ``Eq 3 then
      let lhs := e.getArg! 1
      let rhs := e.getArg! 2
      if lhs == rhs then false
      else if isDirectExecOf env lhs progName then
        !isOptionNoneExpr rhs && !isBareBoundVar rhs boundVars
      else if isDirectExecOf env rhs progName then
        !isOptionNoneExpr lhs && !isBareBoundVar lhs boundVars
      else if isNonConstOptionMapExecOf env lhs progName then
        rhs.getAppFn.isConstOf ``Option.some
      else if isNonConstOptionMapExecOf env rhs progName then
        lhs.getAppFn.isConstOf ``Option.some
      else false
    else
      match e.getAppFn.constName? >>= (Lean.Meta.Match.Extension.getMatcherInfo? env ·) with
      | some info =>
        let args := e.getAppArgs
        let numAlts := info.altNumParams.size
        let firstAlt := info.getFirstAltPos
        let firstDiscr := info.getFirstDiscrPos
        if numAlts == 0 || firstAlt + numAlts > args.size then false
        else if numAlts == 1 then
          match stripLeadingLambdas args[firstAlt]! info.altNumParams[0]! with
          | some (body, added) => conclusionProvesExecOf env body progName (boundVars + added)
          | none => false
        else
          let discrsNonGround :=
            (List.range info.numDiscrs).all fun i =>
              let pos := firstDiscr + i
              pos < args.size && !isGroundCtorApp env args[pos]!
          if !discrsNonGround then false
          else
            let altResults := (List.range numAlts).map fun i =>
              match stripLeadingLambdas args[firstAlt + i]! info.altNumParams[i]! with
              | some (body, added) =>
                let provesExec := conclusionProvesExecOf env body progName (boundVars + added)
                let provesTrap := conclusionProvesTrapOf env body progName
                (provesExec, provesExec || provesTrap)
              | none => (false, false)
            altResults.all Prod.snd && altResults.any Prod.fst
      | none => false

open Lean in
def referencesJvmExec (env : Environment) (consts : Array Name) : Bool :=
  consts.any fun c => (resolveJvmExecKind env c).isSome

open Lean in
/--
Whether theorem statement `ty` establishes a non-vacuous, non-trivial, terminating (`≠ none`) execution
of `progName` under canonical `Jvm.runJvm*` semantics, with no hypothesis already assuming execution of it.
-/
def provesExecutionOf (env : Environment) (ty : Expr) (progName : Name) : Bool :=
  !hasVacuousBinder ty &&
    (conclusionProvesExecOf env (theoremConclusion ty) progName 0 ||
      (isAlwaysThrowingProg env progName &&
        conclusionProvesTrapOf env (theoremConclusion ty) progName)) &&
    !(theoremBinderTypes ty).any (executesProg env · progName)

open Lean Elab Command in
/-- Audits all JVM equivalence theorems in `verifNs` and ensures every `_prog` in `bytecodeNs` is covered. -/
elab "#audit_jvm_equiv_axioms" verifNs:ident bytecodeNs:ident : command => do
  let env ← getEnv
  let verifPrefix := verifNs.getId
  let bytecodePrefix := bytecodeNs.getId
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
        if bytecodePrefix.isPrefixOf c && provesExecutionOf env ci.type c then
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
