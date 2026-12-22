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
import Jvm.Proofs

namespace Jvm.Tactics

open Lean Elab Tactic Meta

def withOpaque {α : Type} (opaques : NameSet) (k : MetaM α) : MetaM α := do
  let orig ← getTransparency
  withConfig (fun cfg => { cfg with transparency := orig }) do
    Lean.Meta.withCanUnfoldPred (fun cfg c => do
      if opaques.contains c.name then return false
      else Lean.Meta.canUnfoldDefault cfg c) k

def natLit? (e : Expr) : Option Nat :=
  e.rawNatLit? <|> e.nat?

partial def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasLooseBVars then return none
  let e ← whnf e
  if let some n := natLit? e then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOfArity ``Nat.succ 1 then
    return (← evalNatLit? e.appArg!).map (· + 1)
  return none

partial def normJvmNatWith (opaques : NameSet) (e : Expr) : MetaM Expr := do
  if let some n := natLit? e then
    return Lean.mkNatLit n
  let e ← withOpaque opaques (whnf e)
  if let some n := natLit? e then
    return Lean.mkNatLit n
  if e.isAppOfArity ``Nat.succ 1 then
    let a ← normJvmNatWith opaques (e.getArg! 0)
    if let some n := natLit? a then
      return Lean.mkNatLit (n + 1)
    return mkApp (mkConst ``Nat.succ) a
  else if e.isAppOfArity ``Nat.add 2 then
    let a ← normJvmNatWith opaques (e.getArg! 0)
    let b ← normJvmNatWith opaques (e.getArg! 1)
    if let (some na, some nb) := (natLit? a, natLit? b) then
      return Lean.mkNatLit (na + nb)
    return mkApp2 (mkConst ``Nat.add) a b
  else return e

def whnfUnfoldInitJvmState (initConsts : List Name := [``Jvm.initJvmState]) (s' : Expr) : MetaM Expr := do
  if initConsts.any s'.isAppOf || s'.isAppOf ``Jvm.initJvmState then
    let u1 ← match ← unfoldDefinition? s' with | some u => pure u | none => pure s'
    let u2 ← if u1.isAppOf ``Jvm.initJvmState then
        match ← unfoldDefinition? u1 with | some u => pure u | none => pure u1
      else pure u1
    whnfCore u2
  else
    whnfCore s'

def foldInitLocals (init slots : Expr) : Expr := Id.run do
  let mut acc := init
  let mut cur := slots
  while cur.isAppOfArity ``List.cons 3 do
    let hd := cur.getArg! 1
    let tl := cur.getArg! 2
    if hd.isAppOfArity ``Prod.mk 4 then
      let valTy := hd.getArg! 1
      let extTy := if valTy.isAppOf ``Jvm.JvmVal then valTy.appArg! else valTy
      acc := mkApp4 (mkConst ``Jvm.setLocal) extTy acc (hd.getArg! 2) (hd.getArg! 3)
      cur := tl
    else
      break
  return acc

partial def reduceJvmStateProj (initConsts : List Name := [``Jvm.initJvmState])
    (extraProj : Expr → MetaM (Option Expr) := fun _ => pure none) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .proj ``Jvm.JvmState i s := e then
    let s' ← reduceJvmStateProj initConsts extraProj s
    if s'.isAppOfArity ``Jvm.JvmState.mk 7 then
      return ← reduceJvmStateProj initConsts extraProj (s'.getArg! (2 + i))
    let sw ← whnfUnfoldInitJvmState initConsts s'
    if sw.isAppOfArity ``Jvm.JvmState.mk 7 then
      return ← reduceJvmStateProj initConsts extraProj (sw.getArg! (2 + i))
    return .proj ``Jvm.JvmState i s'
  if let some r ← extraProj e then
    return r
  if let some n := e.getAppFn.constName? then
    if e.getAppNumArgs == 3 &&
       (n == ``Jvm.JvmState.pc || n == ``Jvm.JvmState.stack ||
        n == ``Jvm.JvmState.locals || n == ``Jvm.JvmState.jvmHeap || n == ``Jvm.JvmState.heap) then
      let args := e.getAppArgs
      let i := if n == ``Jvm.JvmState.pc then 0
        else if n == ``Jvm.JvmState.stack then 1
        else if n == ``Jvm.JvmState.locals then 2
        else if n == ``Jvm.JvmState.jvmHeap then 3
        else 4
      let s' ← reduceJvmStateProj initConsts extraProj args[2]!
      if s'.isAppOfArity ``Jvm.JvmState.mk 7 then
        return ← reduceJvmStateProj initConsts extraProj (s'.getArg! (2 + i))
      let sw ← whnfUnfoldInitJvmState initConsts s'
      if sw.isAppOfArity ``Jvm.JvmState.mk 7 then
        return ← reduceJvmStateProj initConsts extraProj (sw.getArg! (2 + i))
      return mkAppN e.getAppFn #[args[0]!, args[1]!, s']
    if n == ``Jvm.setLocal && e.getAppNumArgs == 4 then
      let args := e.getAppArgs
      return mkApp4 e.getAppFn args[0]! (← reduceJvmStateProj initConsts extraProj args[1]!) args[2]! args[3]!
  return e

partial def normJvmBlkExpr (initConsts : List Name := [``Jvm.initJvmState])
    (extraProj : Expr → MetaM (Option Expr) := fun _ => pure none) (e : Expr) : MetaM Expr := do
  let e ← whnf e
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName? with
  | some n =>
    if n == ``Sum.inl || n == ``Sum.inr || n == ``Prod.mk ||
       n == ``Option.some || n == ``List.cons then
      let args' ← args.mapM (normJvmBlkExpr initConsts extraProj)
      return mkAppN fn args'
    else if n == ``Jvm.BlockChunkRes.done || n == ``Jvm.BlockResChunkRes.done then
      let res' ← normJvmBlkExpr initConsts extraProj args[2]!
      return mkAppN fn #[args[0]!, args[1]!, res']
    else if n == ``Jvm.BlockChunkRes.cont || n == ``Jvm.BlockResChunkRes.cont then
      let f' ← normJvmBlkExpr initConsts extraProj args[2]!
      let pc' ← normJvmBlkExpr initConsts extraProj args[3]!
      let st' ← normJvmBlkExpr initConsts extraProj args[5]!
      return mkAppN fn #[args[0]!, args[1]!, f', pc', args[4]!, st']
    else if n == ``Jvm.BlockChunkRes.jump || n == ``Jvm.BlockResChunkRes.jump then
      let f' ← normJvmBlkExpr initConsts extraProj args[2]!
      let st' ← normJvmBlkExpr initConsts extraProj args[3]!
      return mkAppN fn #[args[0]!, args[1]!, f', st']
    else if n == ``Jvm.JvmState.mk then
      let pc' ← normJvmBlkExpr initConsts extraProj args[2]!
      let stk' ← normJvmBlkExpr initConsts extraProj args[3]!
      let locs' ← reduceJvmStateProj initConsts extraProj args[4]!
      let jh' ← reduceJvmStateProj initConsts extraProj args[5]!
      let heap' ← reduceJvmStateProj initConsts extraProj args[6]!
      return mkAppN fn #[args[0]!, args[1]!, pc', stk', locs', jh', heap']
    else if n == ``Bool.rec then
      let args' ← args.mapM fun a => do
        let aw ← whnf a
        if aw.isLambda then
          lambdaTelescope aw fun xs body => do
            let body' ← normJvmBlkExpr initConsts extraProj body
            mkLambdaFVars xs body'
        else return a
      return mkAppN fn args'
    else
      return e
  | none => return e

partial def normJvmLocalsExpr (initConsts : List Name := [``Jvm.initJvmState])
    (extraProj : Expr → MetaM (Option Expr) := fun _ => pure none)
    (extraAppNames : List Name := []) (e : Expr) : MetaM Expr :=
  Meta.transform e
    (pre := fun sub => do
      if sub.isAppOfArity ``List.cons 3 && (sub.getArg! 0).isConstOf ``Jvm.JvmInstr then
        return .done sub
      else if sub.isAppOfArity ``List.nil 1 && (sub.getArg! 0).isConstOf ``Jvm.JvmInstr then
        return .done sub
      else if sub.isAppOfArity ``Jvm.setLocal 5 then
        let args := sub.getAppArgs
        if let (some nk, some nidx) := (← evalNatLit? args[2]!, ← evalNatLit? args[4]!) then
          if nidx == nk then
            return .visit args[3]!
          else
            return .visit (mkApp args[1]! args[4]!)
        return .continue
      else if sub.isAppOfArity ``List.foldl 6 then
        let args := sub.getAppArgs
        if Option.isSome (args[2]!.find? (·.isConstOf ``Jvm.setLocal)) then
          if let some _ ← evalNatLit? args[5]! then
            if args[4]!.isAppOfArity ``List.cons 3 || args[4]!.isAppOfArity ``List.nil 1 then
              return .visit (mkApp (foldInitLocals args[3]! args[4]!) args[5]!)
        return .continue
      else if sub.isProj then
        let sub' ← reduceJvmStateProj initConsts extraProj sub
        if sub' != sub then return .visit sub'
        return .continue
      else if sub.isAppOfArity ``Jvm.JvmState.locals 3 || sub.isAppOfArity ``Jvm.JvmState.heap 3 ||
              extraAppNames.any (fun nm => sub.isAppOfArity nm 1) then
        let sub' ← reduceJvmStateProj initConsts extraProj sub
        if sub' != sub then return .visit sub'
        return .continue
      else if sub.isApp && (sub.appFn!.isProj || sub.appFn!.isAppOfArity ``Jvm.JvmState.locals 3) then
        let locs' ← reduceJvmStateProj initConsts extraProj sub.appFn!
        if locs' != sub.appFn! then
          return .visit (mkApp locs' sub.appArg!)
        return .continue
      else if sub.isAppOfArity ``Jvm.JvmState.locals 4 then
        let s := sub.appFn!.getArg! 2
        let idx := sub.appArg!
        if let some _ ← evalNatLit? idx then
          let sw ← whnf s
          if sw.isAppOfArity ``Jvm.JvmState.mk 7 then
            let locs := sw.getArg! 4
            if locs.isAppOfArity ``List.foldl 5 then
              let folded := foldInitLocals (locs.getArg! 3) (locs.getArg! 4)
              return .visit (mkApp folded idx)
            else
              let next := mkApp locs idx
              if next != sub then return .visit next else return .continue
          else return .continue
        else return .continue
      else if sub.isApp && sub.appFn!.isLambda then
        let body := sub.appFn!.bindingBody!
        if !body.hasLooseBVars && !sub.appArg!.hasFVar && !sub.appArg!.hasLooseBVars then
          if let some _ ← evalNatLit? sub.appArg! then
            return .visit body
        return .continue
      else
        return .continue)
    (post := fun sub => do
      if sub.isAppOfArity ``Jvm.JvmVal.asI32? 2 then
        let a := sub.appArg!
        if a.isAppOfArity ``Jvm.JvmVal.i32 2 then
          return .done (mkAppN (mkConst ``Option.some [Level.zero]) #[mkConst ``UInt32, a.getArg! 1])
        return .done sub
      else if sub.isAppOfArity ``Jvm.JvmVal.asI64? 2 then
        let a := sub.appArg!
        if a.isAppOfArity ``Jvm.JvmVal.i64 2 then
          return .done (mkAppN (mkConst ``Option.some [Level.zero]) #[mkConst ``UInt64, a.getArg! 1])
        return .done sub
      else if sub.isAppOfArity ``Jvm.JvmVal.asF32? 2 then
        let a := sub.appArg!
        if a.isAppOfArity ``Jvm.JvmVal.f32 2 then
          return .done (mkAppN (mkConst ``Option.some [Level.zero]) #[mkConst ``Float32, a.getArg! 1])
        return .done sub
      else if sub.isAppOfArity ``Jvm.JvmVal.asF64? 2 then
        let a := sub.appArg!
        if a.isAppOfArity ``Jvm.JvmVal.f64 2 then
          return .done (mkAppN (mkConst ``Option.some [Level.zero]) #[mkConst ``Float, a.getArg! 1])
        return .done sub
      else if sub.isAppOfArity ``Jvm.JvmVal.isNull 2 then
        let a := sub.appArg!
        if a.isAppOfArity ``Jvm.JvmVal.null 1 then
          return .done (mkConst ``Bool.true)
        return .done sub
      else
        return .done sub)

partial def fastDropListEq (e : Expr) (n : Nat) : MetaM (Expr × Expr) := do
  let ty := mkConst ``Jvm.JvmInstr
  if n == 0 then
    let lhs := mkAppN (mkConst ``List.drop [Level.zero]) #[ty, toExpr 0, e]
    return (e, ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq lhs e))
  let mut cur := e
  let mut remaining := n
  let step := 40
  let mut accEq : Option Expr := none
  let mut dropped : Nat := 0
  while remaining > 0 do
    let k := min remaining step
    let curWhnf ← whnf cur
    let mut tail := curWhnf
    for _ in [:k] do
      let t ← whnf tail
      if t.isAppOfArity ``List.cons 3 then
        tail := t.getArg! 2
      else
        tail := t
        break
    let lhsStep := mkAppN (mkConst ``List.drop [Level.zero]) #[ty, toExpr k, curWhnf]
    let stepEq ← mkExpectedTypeHint (← mkEqRefl tail) (← mkEq lhsStep tail)
    match accEq with
    | none =>
      let origLhs := mkAppN (mkConst ``List.drop [Level.zero]) #[ty, toExpr k, e]
      let eq0 ← mkExpectedTypeHint stepEq (← mkEq origLhs tail)
      accEq := some eq0
      cur := tail
      dropped := k
    | some prevEq =>
      let fnDropK := mkApp2 (mkConst ``List.drop [Level.zero]) ty (toExpr k)
      let ap ← mkCongrArg fnDropK prevEq
      let eqCurWhnf ← mkEqTrans ap stepEq
      let ddrop := mkAppN (mkConst ``List.drop_drop [Level.zero]) #[ty, toExpr k, toExpr dropped, e]
      let symD ← mkEqSymm ddrop
      let ap1 ← mkEqTrans symD eqCurWhnf
      let newDropped := dropped + k
      let sumEq := mkAppN (mkConst ``List.drop [Level.zero]) #[ty, toExpr newDropped, e]
      let ap2 ← mkExpectedTypeHint ap1 (← mkEq sumEq tail)
      accEq := some ap2
      cur := tail
      dropped := newDropped
    remaining := remaining - k
  return (cur, accEq.get!)

def unwrapRunLhs (e : Expr) : Expr × Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Option.map 4 then
    ((e.getArg! 3).consumeMData, true)
  else
    (e, false)

def rwOptionMapResult : TacticM Unit := do
  let tgt ← getMainTarget
  let some (_, lhs, _) := tgt.consumeMData.eq? | return ()
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``Option.map 4 then
    let arg := lhs.appArg!.consumeMData
    if arg.isAppOfArity ``Option.some 2 then
      evalTactic (← `(tactic| (conv => lhs; rw [Jvm.option_map_some'])))
    else if arg.isAppOfArity ``Option.none 1 then
      evalTactic (← `(tactic| (conv => lhs; rw [Jvm.option_map_none'])))

def defaultEvalBranchThm (isRes : Bool) (instrName : Name) : Option Name :=
  if !isRes then
    if instrName == ``Jvm.JvmInstr.ifeq then some ``Jvm.evalBranchInstrCons_ifeq
    else if instrName == ``Jvm.JvmInstr.ifne then some ``Jvm.evalBranchInstrCons_ifne
    else if instrName == ``Jvm.JvmInstr.iflt then some ``Jvm.evalBranchInstrCons_iflt
    else if instrName == ``Jvm.JvmInstr.ifle then some ``Jvm.evalBranchInstrCons_ifle
    else if instrName == ``Jvm.JvmInstr.ifgt then some ``Jvm.evalBranchInstrCons_ifgt
    else if instrName == ``Jvm.JvmInstr.ifge then some ``Jvm.evalBranchInstrCons_ifge
    else if instrName == ``Jvm.JvmInstr.ifnull then some ``Jvm.evalBranchInstrCons_ifnull
    else if instrName == ``Jvm.JvmInstr.ifnonnull then some ``Jvm.evalBranchInstrCons_ifnonnull
    else if instrName == ``Jvm.JvmInstr.if_icmpeq then some ``Jvm.evalBranchInstrCons_if_icmpeq
    else if instrName == ``Jvm.JvmInstr.if_icmpne then some ``Jvm.evalBranchInstrCons_if_icmpne
    else if instrName == ``Jvm.JvmInstr.if_icmplt then some ``Jvm.evalBranchInstrCons_if_icmplt
    else if instrName == ``Jvm.JvmInstr.if_icmpge then some ``Jvm.evalBranchInstrCons_if_icmpge
    else if instrName == ``Jvm.JvmInstr.if_icmpgt then some ``Jvm.evalBranchInstrCons_if_icmpgt
    else if instrName == ``Jvm.JvmInstr.if_icmple then some ``Jvm.evalBranchInstrCons_if_icmple
    else if instrName == ``Jvm.JvmInstr.tableswitch then some ``Jvm.evalBranchInstrCons_tableswitch
    else if instrName == ``Jvm.JvmInstr.lookupswitch then some ``Jvm.evalBranchInstrCons_lookupswitch
    else if instrName == ``Jvm.JvmInstr.goto then some ``Jvm.evalBranchInstrCons_goto
    else none
  else
    if instrName == ``Jvm.JvmInstr.ifeq then some ``Jvm.evalResBranchInstrCons_ifeq
    else if instrName == ``Jvm.JvmInstr.ifne then some ``Jvm.evalResBranchInstrCons_ifne
    else if instrName == ``Jvm.JvmInstr.iflt then some ``Jvm.evalResBranchInstrCons_iflt
    else if instrName == ``Jvm.JvmInstr.ifle then some ``Jvm.evalResBranchInstrCons_ifle
    else if instrName == ``Jvm.JvmInstr.ifgt then some ``Jvm.evalResBranchInstrCons_ifgt
    else if instrName == ``Jvm.JvmInstr.ifge then some ``Jvm.evalResBranchInstrCons_ifge
    else if instrName == ``Jvm.JvmInstr.ifnull then some ``Jvm.evalResBranchInstrCons_ifnull
    else if instrName == ``Jvm.JvmInstr.ifnonnull then some ``Jvm.evalResBranchInstrCons_ifnonnull
    else if instrName == ``Jvm.JvmInstr.if_icmpeq then some ``Jvm.evalResBranchInstrCons_if_icmpeq
    else if instrName == ``Jvm.JvmInstr.if_icmpne then some ``Jvm.evalResBranchInstrCons_if_icmpne
    else if instrName == ``Jvm.JvmInstr.if_icmplt then some ``Jvm.evalResBranchInstrCons_if_icmplt
    else if instrName == ``Jvm.JvmInstr.if_icmpge then some ``Jvm.evalResBranchInstrCons_if_icmpge
    else if instrName == ``Jvm.JvmInstr.if_icmpgt then some ``Jvm.evalResBranchInstrCons_if_icmpgt
    else if instrName == ``Jvm.JvmInstr.if_icmple then some ``Jvm.evalResBranchInstrCons_if_icmple
    else if instrName == ``Jvm.JvmInstr.tableswitch then some ``Jvm.evalResBranchInstrCons_tableswitch
    else if instrName == ``Jvm.JvmInstr.lookupswitch then some ``Jvm.evalResBranchInstrCons_lookupswitch
    else if instrName == ``Jvm.JvmInstr.goto then some ``Jvm.evalResBranchInstrCons_goto
    else none

def rwEvalBranchByInstrWith (lookup : Bool → Name → Option Name := defaultEvalBranchThm)
    (isRes : Bool) (instr : Expr) : TacticM Unit := do
  let some n := instr.consumeMData.getAppFn.constName? | return ()
  if let some tn := lookup isRes n then
    let id := mkIdent tn
    evalTactic (← `(tactic| try rw [$id:ident]))
    if n == ``Jvm.JvmInstr.ifeq || n == ``Jvm.JvmInstr.ifne then
      let boolId := mkIdent (tn.appendAfter "_bool")
      evalTactic (← `(tactic| try rw [$boolId:ident]))

partial def normRunTailWith (runValName runResName : Name)
    (normSt : Expr → MetaM Expr) (b : Expr) : MetaM (Expr × Option Expr) := do
  if b.isAppOfArity ``Option.map 4 then
    let ma := b.getAppArgs
    let (inner', eqOpt) ← normRunTailWith runValName runResName normSt ma[3]!
    let newB := mkAppN b.getAppFn #[ma[0]!, ma[1]!, ma[2]!, inner']
    match eqOpt with
    | none => return (newB, none)
    | some eqP =>
      let pf3 := mkAppN b.getAppFn #[ma[0]!, ma[1]!, ma[2]!]
      return (newB, some (← mkCongrArg pf3 eqP))
  else if b.isAppOfArity runValName 5 || b.isAppOfArity runResName 5 then
    let ba := b.getAppArgs
    let fuel' ← whnf ba[0]!
    let pc' ← whnf ba[2]!
    let st' ← normSt ba[4]!
    let mut instrs' := ba[3]!
    let mut instrsEq : Option Expr := none
    if instrs'.isAppOfArity ``List.drop 3 then
      let da := instrs'.getAppArgs
      if let some n ← evalNatLit? da[1]! then
        let (rhs, eqP) ← fastDropListEq da[2]! n
        instrs' := rhs
        instrsEq := some eqP
    let newB := mkAppN b.getAppFn #[fuel', ba[1]!, pc', instrs', st']
    match instrsEq with
    | none => return (newB, none)
    | some eqP =>
      let lam := mkLambda `x .default (← inferType ba[3]!)
        (mkAppN b.getAppFn #[fuel', ba[1]!, pc', Expr.bvar 0, st'])
      let fullEq ← mkCongrArg lam eqP
      let prefixB := mkAppN b.getAppFn #[fuel', ba[1]!, pc', ba[3]!, st']
      let defEq ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq b prefixB)
      return (newB, some (← mkEqTrans defEq fullEq))
  else return (b, none)

def isRunJvmAtPred (runValName runResName : Name) (pred : Name) : TacticM Bool := do
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, _) := tgt.eq? | return false
  let (inner, _) := unwrapRunLhs lhs
  if inner.isAppOfArity runValName 5 || inner.isAppOfArity runResName 5 then
    let instrs ← whnf (inner.getArg! 3)
    if instrs.isAppOfArity ``List.cons 3 then
      let instr := instrs.getArg! 1
      let br ← whnf (mkApp (mkConst pred) instr)
      return br.isConstOf ``Bool.false
  return false

def isRunJvmAtForwardGoto (runValName runResName : Name) : TacticM Bool := do
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, _) := tgt.eq? | return false
  let (inner, _) := unwrapRunLhs lhs
  if inner.isAppOfArity runValName 5 || inner.isAppOfArity runResName 5 then
    let instrs ← whnf (inner.getArg! 3)
    if instrs.isAppOfArity ``List.cons 3 then
      let instr ← whnf (instrs.getArg! 1)
      if instr.isAppOfArity ``Jvm.JvmInstr.goto 1 then
        if let (some pcVal, some tgtVal) := (← evalNatLit? (inner.getArg! 2), ← evalNatLit? (instr.getArg! 0)) then
          return pcVal < tgtVal
  return false

/-! ### Reusable Auto-Stepping JVM Bytecode Tactics -/

/-- Decoded `runJvmResFast` or `runJvmResWithHandlersFast` call on the LHS of an equality goal. -/
private inductive FastExecCall where
  | plain (extTy heapTy hooks fuel prog pc instrs st : Expr)
  | withHandlers (extTy heapTy hooks handlers throwHook fuel prog pc instrs st : Expr)

private def decodeFastExecCall? (e : Expr) : Option FastExecCall :=
  let e := e.consumeMData
  if e.isAppOfArity ``Jvm.runJvmResFast 8 then
    let a := e.getAppArgs
    some (.plain a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]!)
  else if e.isAppOfArity ``Jvm.runJvmResWithHandlersFast 10 then
    let a := e.getAppArgs
    some (.withHandlers a[0]! a[1]! a[2]! a[3]! a[4]! a[5]! a[6]! a[7]! a[8]! a[9]!)
  else
    none

private def mkFastExecApp (call : FastExecCall) (fuel pc instrs st : Expr) : Expr :=
  match call with
  | .plain extTy heapTy hooks _ prog _ _ _ =>
    mkAppN (mkConst ``Jvm.runJvmResFast) #[extTy, heapTy, hooks, fuel, prog, pc, instrs, st]
  | .withHandlers extTy heapTy hooks handlers throwHook _ prog _ _ _ =>
    mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast)
      #[extTy, heapTy, hooks, handlers, throwHook, fuel, prog, pc, instrs, st]

private def isReturnInstrName (n : Name) : Bool :=
  n == ``Jvm.JvmInstr.ireturn || n == ``Jvm.JvmInstr.lreturn ||
  n == ``Jvm.JvmInstr.freturn || n == ``Jvm.JvmInstr.dreturn ||
  n == ``Jvm.JvmInstr.areturn || n == ``Jvm.JvmInstr.vreturn

/-- Shallowly normalizes a `Jvm.JvmState` constructor (evaluating `pc` to a Nat literal and
simplifying `Jvm.setLocal` lookups only on the `stack`) without unfolding opaque symbolic heaps. -/
private def normStepStateShallow (st : Expr) : MetaM Expr := do
  let stW ← whnf st
  if stW.isAppOfArity ``Jvm.JvmState.mk 7 then
    let a := stW.getAppArgs
    let pc' ← normJvmNatWith {} a[2]!
    return mkAppN stW.getAppFn #[a[0]!, a[1]!, pc', a[3]!, a[4]!, a[5]!, a[6]!]
  return stW

/-- Unpacks `some (a, b, c)` from `stepFastUntil` / `stepFastWithHandlersUntil`. -/
private def unpackTripleSome? (e : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let eW ← whnf e
  if !eW.isAppOfArity ``Option.some 2 then return none
  let p1 ← whnf (eW.getArg! 1)
  if !p1.isAppOfArity ``Prod.mk 4 then return none
  let rem ← normJvmNatWith {} (p1.getArg! 2)
  let p2 ← whnf (p1.getArg! 3)
  if !p2.isAppOfArity ``Prod.mk 4 then return none
  let instrs' := p2.getArg! 2
  let st' ← normStepStateShallow (p2.getArg! 3)
  return some (rem, instrs', st')

/-- Unpacks `some (a, b, c, d)` from `stepFastN` / `stepFastWithHandlersN`. -/
private def unpackQuadSome? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let eW ← whnf e
  if !eW.isAppOfArity ``Option.some 2 then return none
  let p1 ← whnf (eW.getArg! 1)
  if !p1.isAppOfArity ``Prod.mk 4 then return none
  let rem ← normJvmNatWith {} (p1.getArg! 2)
  let p2 ← whnf (p1.getArg! 3)
  if !p2.isAppOfArity ``Prod.mk 4 then return none
  let nextPc ← normJvmNatWith {} (p2.getArg! 2)
  let p3 ← whnf (p2.getArg! 3)
  if !p3.isAppOfArity ``Prod.mk 4 then return none
  let nextInstrs := p3.getArg! 2
  let nextSt ← normStepStateShallow (p3.getArg! 3)
  return some (rem, nextPc, nextInstrs, nextSt)

/-- Rewrites the LHS of the main equality goal `lhs = rhs` using `eqLhs : lhs = newLhs`,
handling both direct `lhs = rhs` and `(lhs).map f = rhs`. -/
private def rewriteMainEqLhs (eqLhs : Expr) (newLhs : Expr) : TacticM Unit := withMainContext do
  let mvarId ← getMainGoal
  let tgt := (← mvarId.getType).consumeMData
  let some (_, lhs, rhs) := tgt.eq? | throwError "expected an equality goal"
  let (inner, isMap) := unwrapRunLhs lhs
  let (fullNewLhs, fullEq) ←
    if isMap then
      let ma := lhs.getAppArgs
      let fullNew := mkAppN lhs.getAppFn #[ma[0]!, ma[1]!, ma[2]!, newLhs]
      let fnPrefix := mkAppN lhs.getAppFn #[ma[0]!, ma[1]!, ma[2]!]
      pure (fullNew, ← mkCongrArg fnPrefix eqLhs)
    else
      let _ := inner
      pure (newLhs, eqLhs)
  let newGoalTy ← mkEq fullNewLhs rhs
  let newMVar ← mkFreshExprSyntheticOpaqueMVar newGoalTy (← mvarId.getTag)
  let proof ← mkEqTrans fullEq newMVar
  mvarId.assign proof
  replaceMainGoal [newMVar.mvarId!]

/-- Converts a `Jvm.runJvm`, `Jvm.runJvmRes`, `Jvm.runJvmWithHandlers`, or
`Jvm.runJvmResWithHandlers` goal (including leading `∃ st', ...` and `∃ st', ... ∧ ...`)
into its `*Fast` form at PC 0. -/
def jvmToFastCore : TacticM Unit := withMainContext do
  let tgt := (← getMainTarget).consumeMData
  let mut trailingGoals : List MVarId := []
  if tgt.isAppOfArity ``Exists 2 then
    let mvarId ← getMainGoal
    let dom := tgt.getArg! 0
    let pred := tgt.getArg! 1
    let u ← getLevel dom
    let wMVar ← mkFreshExprMVar (some dom) .natural `st'
    let hTy := (pred.beta #[wMVar]).consumeMData
    if hTy.isAppOfArity ``And 2 then
      let lhsTy := hTy.getArg! 0
      let rhsTy := hTy.getArg! 1
      let h1 ← mkFreshExprSyntheticOpaqueMVar lhsTy (← mvarId.getTag)
      let h2 ← mkFreshExprSyntheticOpaqueMVar rhsTy (← mvarId.getTag)
      let andProof := mkApp4 (mkConst ``And.intro) lhsTy rhsTy h1 h2
      let exProof := mkAppN (mkConst ``Exists.intro [u]) #[dom, pred, wMVar, andProof]
      mvarId.assign exProof
      replaceMainGoal [h1.mvarId!]
      trailingGoals := [h2.mvarId!]
    else
      let hMVar ← mkFreshExprSyntheticOpaqueMVar hTy (← mvarId.getTag)
      let exProof := mkAppN (mkConst ``Exists.intro [u]) #[dom, pred, wMVar, hMVar]
      mvarId.assign exProof
      replaceMainGoal [hMVar.mvarId!]
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, _) := tgt.eq? |
    throwError "jvm_to_fast: expected an equality goal `Jvm.runJvm* ... = some ...`"
  let lhs := lhs.consumeMData
  if lhs.isAppOfArity ``Jvm.runJvmResFast 8 || lhs.isAppOfArity ``Jvm.runJvmResWithHandlersFast 10 then
    pure ()
  else if lhs.isAppOfArity ``Jvm.runJvmFast 8 then
    evalTactic (← `(tactic| unfold Jvm.runJvmFast))
  else if lhs.isAppOfArity ``Jvm.runJvmRes 6 then
    evalTactic (← `(tactic| refine Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (by first | rfl | assumption) ?_))
  else if lhs.isAppOfArity ``Jvm.runJvm 6 then
    evalTactic (← `(tactic| refine Jvm.runJvm_of_runJvmValFast0 _ (fun _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _ _ (by first | rfl | assumption) ?_))
  else if lhs.isAppOfArity ``Jvm.runJvmResWithHandlers 8 then
    evalTactic (← `(tactic| refine Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ (by first | rfl | assumption) ?_))
  else if lhs.isAppOfArity ``Jvm.runJvmWithHandlers 8 then
    evalTactic (← `(tactic| refine Jvm.runJvmWithHandlers_of_fast0 _ _ _ _ _ _ _ _ (by first | rfl | assumption) ?_))
  else
    throwError "jvm_to_fast: unrecognized JVM executor on LHS: {lhs.getAppFn}"
  if !trailingGoals.isEmpty then
    appendGoals trailingGoals

/-- Steps the LHS `runJvmResFast` / `runJvmResWithHandlersFast` goal forward until `stopPc` using
`stepFastUntil` / `stepFastWithHandlersUntil`. -/
def jvmStepToCore (stopPcExpr : Expr) : TacticM Unit := withMainContext do
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, _) := tgt.eq? | throwError "jvm_step_to: expected an equality goal"
  let (inner, _) := unwrapRunLhs lhs
  let some call := decodeFastExecCall? inner |
    throwError "jvm_step_to: LHS must be `Jvm.runJvmResFast` or `Jvm.runJvmResWithHandlersFast` (run `jvm_to_fast` first)"
  let stopPcNorm ← normJvmNatWith {} stopPcExpr
  match call with
  | .plain extTy heapTy hooks fuel prog pc instrs st =>
    let stepTerm := mkAppN (mkConst ``Jvm.stepFastUntil)
      #[extTy, heapTy, hooks, stopPcNorm, fuel, prog, pc, instrs, st]
    let some (rem, instrs', st') ← unpackTripleSome? stepTerm |
      throwError "jvm_step_to: `stepFastUntil` did not reduce to `some (...)` at stopPc={stopPcNorm} (hit symbolic branch/invoke or ran out of fuel)"
    let resTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
        (mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr))
        (mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy))
    let innerPair := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero])
      #[mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr),
        mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy, instrs', st']
    let outerPair := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero])
      #[mkConst ``Nat,
        mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
          (mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr))
          (mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy),
        rem, innerPair]
    let expectedSome := mkApp2 (mkConst ``Option.some [Level.zero]) resTy outerPair
    let hStep ← mkExpectedTypeHint (← mkEqRefl expectedSome) (← mkEq stepTerm expectedSome)
    let eqLhs := mkAppN (mkConst ``Jvm.runJvmResFast_of_stepFastUntil)
      #[extTy, heapTy, hooks, stopPcNorm, fuel, prog, pc, instrs, st, rem, instrs', st', hStep]
    let newLhs := mkFastExecApp call rem stopPcNorm instrs' st'
    rewriteMainEqLhs eqLhs newLhs
  | .withHandlers extTy heapTy hooks handlers throwHook fuel prog pc instrs st =>
    let stepTerm := mkAppN (mkConst ``Jvm.stepFastWithHandlersUntil)
      #[extTy, heapTy, hooks, handlers, throwHook, stopPcNorm, fuel, prog, pc, instrs, st]
    let some (rem, instrs', st') ← unpackTripleSome? stepTerm |
      throwError "jvm_step_to: `stepFastWithHandlersUntil` did not reduce to `some (...)` at stopPc={stopPcNorm}"
    let resTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat)
      (mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
        (mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr))
        (mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy))
    let innerPair := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero])
      #[mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr),
        mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy, instrs', st']
    let outerPair := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero])
      #[mkConst ``Nat,
        mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
          (mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr))
          (mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy),
        rem, innerPair]
    let expectedSome := mkApp2 (mkConst ``Option.some [Level.zero]) resTy outerPair
    let hStep ← mkExpectedTypeHint (← mkEqRefl expectedSome) (← mkEq stepTerm expectedSome)
    let eqLhs := mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast_of_stepUntil)
      #[extTy, heapTy, hooks, handlers, throwHook, stopPcNorm, fuel, prog, pc, instrs, st, rem, instrs', st', hStep]
    let newLhs := mkFastExecApp call rem stopPcNorm instrs' st'
    rewriteMainEqLhs eqLhs newLhs

/-- Steps the LHS `runJvmResFast` / `runJvmResWithHandlersFast` goal forward by exactly `n` steps
using `stepFastN` / `stepFastWithHandlersN`. -/
def jvmStepNCore (nExpr : Expr) : TacticM Unit := withMainContext do
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, _) := tgt.eq? | throwError "jvm_step_n: expected an equality goal"
  let (inner, _) := unwrapRunLhs lhs
  let some call := decodeFastExecCall? inner |
    throwError "jvm_step_n: LHS must be `Jvm.runJvmResFast` or `Jvm.runJvmResWithHandlersFast` (run `jvm_to_fast` first)"
  let nNorm ← normJvmNatWith {} nExpr
  let mkQuadSome (extTy heapTy rem nextPc nextInstrs nextSt : Expr) : Expr :=
    let instrsTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr)
    let stTy := mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy
    let p3Ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) instrsTy stTy
    let p2Ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) p3Ty
    let p1Ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) p2Ty
    let p3 := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[instrsTy, stTy, nextInstrs, nextSt]
    let p2 := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[mkConst ``Nat, p3Ty, nextPc, p3]
    let p1 := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[mkConst ``Nat, p2Ty, rem, p2]
    mkApp2 (mkConst ``Option.some [Level.zero]) p1Ty p1
  match call with
  | .plain extTy heapTy hooks fuel prog pc instrs st =>
    let stepTerm := mkAppN (mkConst ``Jvm.stepFastN)
      #[extTy, heapTy, hooks, nNorm, fuel, prog, pc, instrs, st]
    let some (rem, nextPc, nextInstrs, nextSt) ← unpackQuadSome? stepTerm |
      throwError "jvm_step_n: `stepFastN` did not reduce to `some (...)` for n={nNorm}"
    let expectedSome := mkQuadSome extTy heapTy rem nextPc nextInstrs nextSt
    let hStep ← mkExpectedTypeHint (← mkEqRefl expectedSome) (← mkEq stepTerm expectedSome)
    let eqLhs := mkAppN (mkConst ``Jvm.runJvmResFast_of_stepFastN)
      #[extTy, heapTy, hooks, nNorm, fuel, prog, pc, instrs, st, rem, nextPc, nextInstrs, nextSt, hStep]
    let newLhs := mkFastExecApp call rem nextPc nextInstrs nextSt
    rewriteMainEqLhs eqLhs newLhs
  | .withHandlers extTy heapTy hooks handlers throwHook fuel prog pc instrs st =>
    let stepTerm := mkAppN (mkConst ``Jvm.stepFastWithHandlersN)
      #[extTy, heapTy, hooks, handlers, throwHook, nNorm, fuel, prog, pc, instrs, st]
    let some (rem, nextPc, nextInstrs, nextSt) ← unpackQuadSome? stepTerm |
      throwError "jvm_step_n: `stepFastWithHandlersN` did not reduce to `some (...)` for n={nNorm}"
    let expectedSome := mkQuadSome extTy heapTy rem nextPc nextInstrs nextSt
    let hStep ← mkExpectedTypeHint (← mkEqRefl expectedSome) (← mkEq stepTerm expectedSome)
    let eqLhs := mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast_of_stepN)
      #[extTy, heapTy, hooks, handlers, throwHook, nNorm, fuel, prog, pc, instrs, st, rem, nextPc, nextInstrs, nextSt, hStep]
    let newLhs := mkFastExecApp call rem nextPc nextInstrs nextSt
    rewriteMainEqLhs eqLhs newLhs

/-- Unpacks a 4-tuple `(a, b, c, d)` from `stepFastAuto`. -/
private def unpackQuad? (e : Expr) : MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let p1 ← whnf e
  if !p1.isAppOfArity ``Prod.mk 4 then return none
  let rem ← normJvmNatWith {} (p1.getArg! 2)
  let p2 ← whnf (p1.getArg! 3)
  if !p2.isAppOfArity ``Prod.mk 4 then return none
  let nextPc ← normJvmNatWith {} (p2.getArg! 2)
  let p3 ← whnf (p2.getArg! 3)
  if !p3.isAppOfArity ``Prod.mk 4 then return none
  let nextInstrs := p3.getArg! 2
  let nextSt ← normStepStateShallow (p3.getArg! 3)
  return some (rem, nextPc, nextInstrs, nextSt)

/-- Automatically converts a `Jvm.runJvm*` goal to fast execution (if needed), steps through all
concrete instructions (straight-line, concrete branches, forward gotos, concrete exception dispatches)
up to `maxSteps` in a SINGLE pass via `stepFastAuto` (for plain runs), and finishes terminating
`*return`/uncaught `.athrow` steps automatically when possible. -/
def jvmAutoStepCore (maxSteps : Nat := 256) : TacticM Unit := withMainContext do
  let tgt0 := (← getMainTarget).consumeMData
  let needsInit :=
    tgt0.isAppOfArity ``Exists 2 ||
    match tgt0.eq? with
    | some (_, lhs, _) =>
      let (inner, _) := unwrapRunLhs lhs
      (decodeFastExecCall? inner).isNone
    | none => false
  if needsInit then
    jvmToFastCore
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, _) := tgt.eq? | throwError "jvm_auto_step: expected an equality goal"
  let (inner, _) := unwrapRunLhs lhs
  let some call := decodeFastExecCall? inner |
    throwError "jvm_auto_step: LHS must be `Jvm.runJvmResFast` or `Jvm.runJvmResWithHandlersFast`"
  match call with
  | .plain extTy heapTy hooks fuel prog pc instrs st =>
    -- Fast path: single-pass auto-step using `Jvm.stepFastAuto` (succeeds whenever no symbolic
    -- `if`/`match` blocks `Prod.mk` reduction).
    let stepTerm := mkAppN (mkConst ``Jvm.stepFastAuto)
      #[extTy, heapTy, hooks, toExpr maxSteps, fuel, prog, pc, instrs, st]
    if let some (rem, nextPc, nextInstrs, nextSt) ← unpackQuad? stepTerm then
      let instrsTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Jvm.JvmInstr)
      let stTy := mkApp2 (mkConst ``Jvm.JvmState) extTy heapTy
      let p3Ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) instrsTy stTy
      let p2Ty := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) p3Ty
      let p3 := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[instrsTy, stTy, nextInstrs, nextSt]
      let p2 := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[mkConst ``Nat, p3Ty, nextPc, p3]
      let expectedQuad := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[mkConst ``Nat, p2Ty, rem, p2]
      let hStep ← mkExpectedTypeHint (← mkEqRefl expectedQuad) (← mkEq stepTerm expectedQuad)
      let eqLhs := mkAppN (mkConst ``Jvm.runJvmResFast_of_stepFastAuto)
        #[extTy, heapTy, hooks, toExpr maxSteps, fuel, prog, pc, instrs, st, rem, nextPc, nextInstrs, nextSt, hStep]
      let newLhs := mkFastExecApp call rem nextPc nextInstrs nextSt
      rewriteMainEqLhs eqLhs newLhs
    else
      -- Symbolic branch encountered partway through: step up to the exact symbolic instruction.
      let mut steps : Nat := 0
      let mut curFuel := fuel
      let mut curPc := pc
      let mut curInstrs := instrs
      let mut curSt := st
      for _ in [:maxSteps] do
        let instrsW ← whnf curInstrs
        if !instrsW.isAppOfArity ``List.cons 3 then break
        let headInstr ← whnf (instrsW.getArg! 1)
        let headFn := headInstr.getAppFn.constName?
        if let some fn := headFn then
          if isReturnInstrName fn then break
          if fn == ``Jvm.JvmInstr.goto && headInstr.getAppNumArgs == 1 then
            if let (some pcN, some tgtN) := (← evalNatLit? curPc, ← evalNatLit? (headInstr.getArg! 0)) then
              if tgtN ≤ pcN then break
        let oneStep := mkAppN (mkConst ``Jvm.stepFastN)
          #[extTy, heapTy, hooks, toExpr (1 : Nat), curFuel, prog, curPc, instrsW, curSt]
        let some (rem1, nextPc1, nextInstrs1, nextSt1) ← unpackQuadSome? oneStep | break
        let some _ ← evalNatLit? nextPc1 | break
        steps := steps + 1
        curFuel := rem1
        curPc := nextPc1
        curInstrs := nextInstrs1
        curSt := nextSt1
      if steps > 0 then
        jvmStepNCore (toExpr steps)
  | .withHandlers extTy heapTy hooks handlers throwHook initFuel prog initPc initInstrs initSt =>
    let mut steps : Nat := 0
    let mut curFuel := initFuel
    let mut curPc := initPc
    let mut curInstrs := initInstrs
    let mut curSt := initSt
    for _ in [:maxSteps] do
      let instrsW ← whnf curInstrs
      if !instrsW.isAppOfArity ``List.cons 3 then break
      let headInstr ← whnf (instrsW.getArg! 1)
      let headFn := headInstr.getAppFn.constName?
      if let some fn := headFn then
        if isReturnInstrName fn then break
        if fn == ``Jvm.JvmInstr.goto && headInstr.getAppNumArgs == 1 then
          if let (some pcN, some tgtN) := (← evalNatLit? curPc, ← evalNatLit? (headInstr.getArg! 0)) then
            if tgtN ≤ pcN then break
      let oneStep := mkAppN (mkConst ``Jvm.stepFastWithHandlersN)
        #[extTy, heapTy, hooks, handlers, throwHook, toExpr (1 : Nat), curFuel, prog, curPc, instrsW, curSt]
      let some (rem1, nextPc1, nextInstrs1, nextSt1) ← unpackQuadSome? oneStep | break
      let some _ ← evalNatLit? nextPc1 | break
      steps := steps + 1
      curFuel := rem1
      curPc := nextPc1
      curInstrs := nextInstrs1
      curSt := nextSt1
    if steps > 0 then
      jvmStepNCore (toExpr steps)
  -- If we landed on a terminating instruction (`*return` or uncaught `.athrow`), reduce the final step!
  let tgtAfter := (← getMainTarget).consumeMData
  if let some (_, lhsAfter, rhsAfter) := tgtAfter.eq? then
    let (innerAfter, _) := unwrapRunLhs lhsAfter
    if let some callAfter := decodeFastExecCall? innerAfter then
      let instrsAfter := match callAfter with
        | .plain _ _ _ _ _ _ i _ => i
        | .withHandlers _ _ _ _ _ _ _ _ i _ => i
      let instrsW ← whnf instrsAfter
      let isTerminatingHead : Bool :=
        if instrsW.isAppOfArity ``List.cons 3 then
          match (instrsW.getArg! 1).consumeMData.getAppFn.constName? with
          | some fn => isReturnInstrName fn || fn == ``Jvm.JvmInstr.athrow
          | none => false
        else false
      if isTerminatingHead then
        let innerW ← whnf innerAfter
        if innerW.isAppOfArity ``Option.some 2 then
          let eqFinal ← mkExpectedTypeHint (← mkEqRefl innerW) (← mkEq innerAfter innerW)
          rewriteMainEqLhs eqFinal innerW
          rwOptionMapResult
          let tgtEnd := (← getMainTarget).consumeMData
          if let some (_, lEnd, rEnd) := tgtEnd.eq? then
            if ← isDefEq lEnd rEnd then
              evalTactic (← `(tactic| rfl))
          else
            let _ := rhsAfter

/-! ### High-Level Zero-Materialization Proof Tactic (`jvm_prove`) -/

/-- Flattens a right-associated conjunction `P₁ ∧ (P₂ ∧ ... ∧ Pₙ)` into its conjunct list. -/
private partial def splitAndSpine (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``And 2 then
    e.getArg! 0 :: splitAndSpine (e.getArg! 1)
  else
    [e]

/-- Builds nested `Prod.mk` of a non-empty list of expressions (right-associated). -/
private def mkNestedProd (es : List Expr) : MetaM Expr := do
  match es with
  | [] => return mkConst ``Unit.unit
  | [e] => return e
  | e :: rest =>
    let tail ← mkNestedProd rest
    mkAppM ``Prod.mk #[e, tail]

/-- Unpacks `h : (a₁, (a₂, ...)) = (b₁, (b₂, ...))` into a proof of `a₁ = b₁ ∧ (a₂ = b₂ ∧ ...)`. -/
private partial def unpackNestedProdEq (n : Nat) (h : Expr) : MetaM Expr := do
  if n ≤ 1 then
    return h
  else
    let hTy ← inferType h
    let prodTy := hTy.getAppArgs[0]!
    let fstFn ← withLocalDeclD `p prodTy fun p => do
      mkLambdaFVars #[p] (← mkAppM ``Prod.fst #[p])
    let sndFn ← withLocalDeclD `p prodTy fun p => do
      mkLambdaFVars #[p] (← mkAppM ``Prod.snd #[p])
    let h1 ← mkAppM ``congrArg #[fstFn, h]
    let h2 ← mkAppM ``congrArg #[sndFn, h]
    let tail ← unpackNestedProdEq (n - 1) h2
    mkAppM ``And.intro #[h1, tail]

/-- Proves `∃ endSt, runJvmRes* ... = some (v, endSt) [∧ P₁ ∧ ... ∧ Pₙ]` WITHOUT materializing
    `endSt` in the proof term (via `runJvmRes_exists_of_fast` / `runJvmRes_exists_of_proj` /
    `runJvmRes_exists_of_fast_pred`), closes direct `runJvm* ... = some ...` goals cleanly,
    and automatically splits top-level `∧` conjunctions of JVM goals. -/
partial def jvmProveOneGoal : TacticM Unit := withMainContext do
  -- Peel any leading zeta-`let` wrappers on the target cleanly.
  if (← getMainTarget).consumeMData.isLet then
    evalTactic (← `(tactic| dsimp only))
  let tgt := (← getMainTarget).consumeMData
  if tgt.isAppOfArity ``And 2 then
    evalTactic (← `(tactic| constructor))
    let goals ← getGoals
    let mut rem : List MVarId := []
    for g in goals do
      setGoals [g]
      jvmProveOneGoal
      rem := rem ++ (← getGoals)
    setGoals rem
    return ()
  if tgt.isAppOfArity ``Exists 2 then
    let dom := tgt.getArg! 0
    let pred := tgt.getArg! 1
    let mvarId ← getMainGoal
    lambdaBoundedTelescope pred 1 fun xs body => do
      if xs.size != 1 then
        throwError "jvm_prove: expected `∃ endSt, ...`"
      let endStVar := xs[0]!
      let conjuncts := splitAndSpine body
      match conjuncts with
      | [] => throwError "jvm_prove: empty existential body"
      | runEq :: postConjuncts =>
        let some (_, runLhs, runRhs) := runEq.consumeMData.eq? |
          throwError "jvm_prove: first conjunct must be `Jvm.runJvmRes* ... = some (v, endSt)`"
        let runLhs := runLhs.consumeMData
        let runRhs := runRhs.consumeMData
        if !runRhs.isAppOfArity ``Option.some 2 then
          throwError "jvm_prove: RHS must be `some (v, endSt)`"
        let someArg := runRhs.getArg! 1
        if !someArg.isAppOfArity ``Prod.mk 4 then
          throwError "jvm_prove: RHS must be `some (v, endSt)`"
        let retVal := someArg.getArg! 2
        let retSt := someArg.getArg! 3
        if retSt != endStVar then
          throwError "jvm_prove: expected `some (v, endSt)` referencing the bound existential state"
        let isPlain := runLhs.isAppOfArity ``Jvm.runJvmRes 6
        let isHandlers := runLhs.isAppOfArity ``Jvm.runJvmResWithHandlers 8
        if !isPlain && !isHandlers then
          throwError "jvm_prove: LHS must be `Jvm.runJvmRes` or `Jvm.runJvmResWithHandlers`"
        let a := runLhs.getAppArgs
        -- Build proof of `init.pc = 0` (`rfl` or `assumption`).
        let initSt := if isPlain then a[5]! else a[7]!
        let pcEqTy ← mkEq (← mkAppM ``Jvm.JvmState.pc #[initSt]) (toExpr (0 : Nat))
        let pcMVar ← mkFreshExprMVar pcEqTy
        let hpc ← do
          if ← isDefEq (← mkAppM ``Jvm.JvmState.pc #[initSt]) (toExpr (0 : Nat)) then
            mkEqRefl (toExpr (0 : Nat))
          else
            let lctx ← getLCtx
            let mut found : Option Expr := none
            for ldecl in lctx do
              if !ldecl.isImplementationDetail then
                if ← isDefEq ldecl.type pcEqTy then
                  found := some ldecl.toExpr
                  break
            match found with
            | some p => pure p
            | none => throwError "jvm_prove: could not prove `{pcEqTy}` by `rfl` or assumption"
        let _ := pcMVar
        if postConjuncts.isEmpty then
          -- Zero postconditions: use `runJvmRes_exists_of_fast` (zero `endSt` materialization!).
          let fstProj := mkApp2 (mkConst ``Prod.fst [Level.zero, Level.zero]) (← inferType retVal) dom
          let fastEqTerm ←
            if isPlain then
              let fastApp := mkAppN (mkConst ``Jvm.runJvmResFast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, toExpr (0 : Nat), a[4]!, a[5]!]
              mkAppM ``Option.map #[fstProj, fastApp]
            else
              let fastApp := mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, toExpr (0 : Nat), a[6]!, a[7]!]
              mkAppM ``Option.map #[fstProj, fastApp]
          let expectedSome ← mkAppM ``Option.some #[retVal]
          let hFast ← mkExpectedTypeHint (← mkEqRefl expectedSome) (← mkEq fastEqTerm expectedSome)
          let proof :=
            if isPlain then
              mkAppN (mkConst ``Jvm.runJvmRes_exists_of_fast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, retVal, hpc, hFast]
            else
              mkAppN (mkConst ``Jvm.runJvmResWithHandlers_exists_of_fast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, retVal, hpc, hFast]
          mvarId.assign proof
          replaceMainGoal []
          return ()
        -- Check whether every postcondition conjunct is an equality `lhsᵢ endSt = rhsᵢ` with `rhsᵢ` independent of `endSt`.
        let mut allEqProj := true
        let mut lhsList : List Expr := []
        let mut rhsList : List Expr := []
        for c in postConjuncts do
          match c.consumeMData.eq? with
          | some (_, l, r) =>
            if r.containsFVar endStVar.fvarId! then
              allEqProj := false
              break
            lhsList := lhsList ++ [l]
            rhsList := rhsList ++ [r]
          | none =>
            allEqProj := false
            break
        if allEqProj && !lhsList.isEmpty then
          -- Projected existential elimination: NEVER materializes `endSt` in the proof term!
          let projBody ← mkNestedProd lhsList
          let expectedTuple ← mkNestedProd rhsList
          let projFn ← mkLambdaFVars #[endStVar] projBody
          let projTy ← inferType expectedTuple
          let fastApp :=
            if isPlain then
              mkAppN (mkConst ``Jvm.runJvmResFast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, toExpr (0 : Nat), a[4]!, a[5]!]
            else
              mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, toExpr (0 : Nat), a[6]!, a[7]!]
          let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (← inferType retVal) dom
          let mapFn ← withLocalDeclD `p pairTy fun p => do
            let p1 ← mkAppM ``Prod.fst #[p]
            let p2 ← mkAppM ``Prod.snd #[p]
            let projP2 := projFn.beta #[p2]
            let bodyPair ← mkAppM ``Prod.mk #[p1, projP2]
            mkLambdaFVars #[p] bodyPair
          let mapped ← mkAppM ``Option.map #[mapFn, fastApp]
          let expectedPair ← mkAppM ``Prod.mk #[retVal, expectedTuple]
          let expectedSome ← mkAppM ``Option.some #[expectedPair]
          let hFast ← mkExpectedTypeHint (← mkEqRefl expectedSome) (← mkEq mapped expectedSome)
          let exProjProof :=
            if isPlain then
              mkAppN (mkConst ``Jvm.runJvmRes_exists_of_proj)
                #[a[0]!, a[1]!, projTy, a[2]!, a[3]!, a[4]!, a[5]!, retVal, projFn, expectedTuple, hpc, hFast]
            else
              mkAppN (mkConst ``Jvm.runJvmResWithHandlers_exists_of_proj)
                #[a[0]!, a[1]!, projTy, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, retVal, projFn, expectedTuple, hpc, hFast]
          if postConjuncts.length == 1 then
            mvarId.assign exProjProof
            replaceMainGoal []
          else
            -- Unpack `∃ st, run = some (v, st) ∧ (l₁, (l₂, ...)) = (r₁, (r₂, ...))` into the original target.
            let proof ← withLocalDeclD `w dom fun w => do
              let hRunTy := runEq.replaceFVar endStVar w
              let hTupleTy ← mkEq (projFn.beta #[w]) expectedTuple
              let hPairTy ← mkAppM ``And #[hRunTy, hTupleTy]
              withLocalDeclD `hp hPairTy fun hp => do
                let hRun ← mkAppM ``And.left #[hp]
                let hTuple ← mkAppM ``And.right #[hp]
                let hPosts ← unpackNestedProdEq postConjuncts.length hTuple
                let hFull ← mkAppM ``And.intro #[hRun, hPosts]
                let uDom ← getLevel dom
                let exIntro := mkAppN (mkConst ``Exists.intro [uDom]) #[dom, pred, w, hFull]
                let elimFn ← mkLambdaFVars #[w, hp] exIntro
                mkAppM ``Exists.elim #[exProjProof, elimFn]
            mvarId.assign proof
            replaceMainGoal []
          return ()
        else
          -- General predicate fallback: use `runJvmRes_exists_of_fast_pred`.
          let postBody := body.getArg! 1
          let pFn ← mkLambdaFVars #[endStVar] postBody
          let fastApp :=
            if isPlain then
              mkAppN (mkConst ``Jvm.runJvmResFast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, toExpr (0 : Nat), a[4]!, a[5]!]
            else
              mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, toExpr (0 : Nat), a[6]!, a[7]!]
          let u := Level.zero
          let pairTy := mkApp2 (mkConst ``Prod [u, u]) (← inferType retVal) dom
          let someBranch ← withLocalDeclD `p pairTy fun p => do
            let p1 ← mkAppM ``Prod.fst #[p]
            let p2 ← mkAppM ``Prod.snd #[p]
            let eqV ← mkEq p1 retVal
            let p2App := pFn.beta #[p2]
            mkLambdaFVars #[p] (← mkAppM ``And #[eqV, p2App])
          let resTy := mkAppN (mkConst ``Option.rec [Level.succ Level.zero, u])
            #[pairTy, mkLambda `_ .default (mkApp (mkConst ``Option [u]) pairTy) (mkSort Level.zero),
              mkConst ``False, someBranch, fastApp]
          let resMVar ← mkFreshExprSyntheticOpaqueMVar resTy (← mvarId.getTag)
          let proof :=
            if isPlain then
              mkAppN (mkConst ``Jvm.runJvmRes_exists_of_fast_pred)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, retVal, pFn, hpc, resMVar]
            else
              mkAppN (mkConst ``Jvm.runJvmResWithHandlers_exists_of_fast_pred)
                #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, retVal, pFn, hpc, resMVar]
          mvarId.assign proof
          replaceMainGoal [resMVar.mvarId!]
          evalTactic (← `(tactic| first | (repeat constructor) | rfl))
          return ()
    return ()
  -- Non-existential equality goals: `runJvm* ... = some ...`
  -- Construct `mkExpectedTypeHint (Eq.refl rhs) (fastLhs = rhs)` directly so the elaborator
  -- never evaluates `runJvmFast` twice (skipping slow MetaM `isDefEq`; the C++ kernel verifies 100%).
  let some (_, lhs, rhs) := tgt.eq? |
    throwError "jvm_prove: expected `Jvm.runJvm* ... = some ...` or `∃ endSt, Jvm.runJvmRes* ...`"
  let lhs := lhs.consumeMData
  let mvarId ← getMainGoal
  let provePc0 (initSt : Expr) : TacticM Expr := do
    let pcExpr ← mkAppM ``Jvm.JvmState.pc #[initSt]
    if ← isDefEq pcExpr (toExpr (0 : Nat)) then
      mkEqRefl (toExpr (0 : Nat))
    else
      let pcEqTy ← mkEq pcExpr (toExpr (0 : Nat))
      let lctx ← getLCtx
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then
          if ← isDefEq ldecl.type pcEqTy then
            return ldecl.toExpr
      throwError "jvm_prove: could not prove `{pcEqTy}` by `rfl` or assumption"
  if lhs.isAppOfArity ``Jvm.runJvm 6 && rhs.consumeMData.isAppOfArity ``Option.some 2 then
    let a := lhs.getAppArgs
    let v := rhs.consumeMData.getArg! 1
    let hpc ← provePc0 a[5]!
    let fastTerm := mkAppN (mkConst ``Jvm.runJvmValFast)
      #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, toExpr (0 : Nat), a[4]!, a[5]!]
    let hFast ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq fastTerm rhs)
    let hiteZTy ← do
      let valTy := mkApp (mkConst ``Jvm.JvmVal) a[0]!
      let optTy := mkApp (mkConst ``Option [Level.zero]) valTy
      withLocalDeclD `v valTy fun vv =>
        withLocalDeclD `t optTy fun tt =>
          withLocalDeclD `e optTy fun ee => do
            let lhsZ ← mkAppM ``Jvm.JvmHooks.iteZero? #[a[2]!, vv, tt, ee]
            mkForallFVars #[vv, tt, ee] (← mkEq lhsZ lhsZ)
    let _ := hiteZTy
    let rfl3 ← withLocalDeclD `v (mkApp (mkConst ``Jvm.JvmVal) a[0]!) fun vv =>
      withLocalDeclD `t (mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``Jvm.JvmVal) a[0]!)) fun tt =>
        withLocalDeclD `e (mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``Jvm.JvmVal) a[0]!)) fun ee => do
          let lhsZ ← mkAppM ``Jvm.JvmHooks.iteZero? #[a[2]!, vv, tt, ee]
          mkLambdaFVars #[vv, tt, ee] (← mkEqRefl lhsZ)
    let rfl3NZ ← withLocalDeclD `v (mkApp (mkConst ``Jvm.JvmVal) a[0]!) fun vv =>
      withLocalDeclD `t (mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``Jvm.JvmVal) a[0]!)) fun tt =>
        withLocalDeclD `e (mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``Jvm.JvmVal) a[0]!)) fun ee => do
          let lhsNZ ← mkAppM ``Jvm.JvmHooks.iteNonZero? #[a[2]!, vv, tt, ee]
          mkLambdaFVars #[vv, tt, ee] (← mkEqRefl lhsNZ)
    let proof := mkAppN (mkConst ``Jvm.runJvm_of_runJvmValFast0)
      #[a[0]!, a[1]!, a[2]!, rfl3, rfl3NZ, a[3]!, a[4]!, a[5]!, v, hpc, hFast]
    mvarId.assign proof
    replaceMainGoal []
  else if lhs.isAppOfArity ``Jvm.runJvmRes 6 && rhs.consumeMData.isAppOfArity ``Option.some 2 then
    let a := lhs.getAppArgs
    let res := rhs.consumeMData.getArg! 1
    let hpc ← provePc0 a[5]!
    let fastTerm := mkAppN (mkConst ``Jvm.runJvmResFast)
      #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, toExpr (0 : Nat), a[4]!, a[5]!]
    let hFast ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq fastTerm rhs)
    let proof := mkAppN (mkConst ``Jvm.runJvmRes_of_runJvmResFast0)
      #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, res, hpc, hFast]
    mvarId.assign proof
    replaceMainGoal []
  else if lhs.isAppOfArity ``Jvm.runJvmWithHandlers 8 && rhs.consumeMData.isAppOfArity ``Option.some 2 then
    let a := lhs.getAppArgs
    let out := rhs.consumeMData.getArg! 1
    let hpc ← provePc0 a[7]!
    let fastApp := mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast)
      #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, toExpr (0 : Nat), a[6]!, a[7]!]
    let stTy := mkApp2 (mkConst ``Jvm.JvmState) a[0]! a[1]!
    let outTy := mkApp (mkConst ``Jvm.JvmExecOutcome) a[0]!
    let fstProj := mkApp2 (mkConst ``Prod.fst [Level.zero, Level.zero]) outTy stTy
    let mapped ← mkAppM ``Option.map #[fstProj, fastApp]
    let hFast ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq mapped rhs)
    let exProof := mkAppN (mkConst ``Jvm.runJvmResWithHandlers_exists_of_fast)
      #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, out, hpc, hFast]
    let proof ← withLocalDeclD `w stTy fun w => do
      let runRes := mkAppN (mkConst ``Jvm.runJvmResWithHandlers)
        #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!]
      let pairW := mkAppN (mkConst ``Prod.mk [Level.zero, Level.zero]) #[outTy, stTy, out, w]
      let hTy ← mkEq runRes (← mkAppM ``Option.some #[pairW])
      withLocalDeclD `hw hTy fun hw => do
        let mapFn ← mkAppM ``Option.map #[fstProj]
        let step ← mkCongrArg mapFn hw
        let elimFn ← mkLambdaFVars #[w, hw] step
        mkAppM ``Exists.elim #[exProof, elimFn]
    mvarId.assign proof
    replaceMainGoal []
  else if lhs.isAppOfArity ``Jvm.runJvmResWithHandlers 8 && rhs.consumeMData.isAppOfArity ``Option.some 2 then
    let a := lhs.getAppArgs
    let res := rhs.consumeMData.getArg! 1
    let hpc ← provePc0 a[7]!
    let fastTerm := mkAppN (mkConst ``Jvm.runJvmResWithHandlersFast)
      #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, toExpr (0 : Nat), a[6]!, a[7]!]
    let hFast ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq fastTerm rhs)
    let proof := mkAppN (mkConst ``Jvm.runJvmResWithHandlers_of_fast0)
      #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, res, hpc, hFast]
    mvarId.assign proof
    replaceMainGoal []
  else
    let hDirect ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
    mvarId.assign hDirect
    replaceMainGoal []

/-- Converts a `Jvm.runJvm*` goal (including leading `∃ st', ...`) into its `*Fast` form at PC 0. -/
elab "jvm_to_fast" : tactic => jvmToFastCore

/-- Steps a `Jvm.runJvmResFast` / `Jvm.runJvmResWithHandlersFast` goal forward until `stopPc`. -/
elab "jvm_step_to " stopPc:term : tactic => do
  let e ← elabTerm stopPc (some (mkConst ``Nat))
  jvmStepToCore e

/-- Steps a `Jvm.runJvmResFast` / `Jvm.runJvmResWithHandlersFast` goal forward by `n` steps. -/
elab "jvm_step_n " n:term : tactic => do
  let e ← elabTerm n (some (mkConst ``Nat))
  jvmStepNCore e

/-- Automatically steps through concrete JVM bytecode instructions (including branches, forward
gotos, and exception-table dispatches) up to `maxSteps` (default 256) in a single pass, closing
terminating goals by `rfl` when possible and stopping cleanly at symbolic branches, invokes, or
backward loop edges. -/
elab "jvm_auto_step" maxSteps?:(num)? : tactic => do
  let cap := match maxSteps? with
    | some n => n.getNat
    | none => 256
  jvmAutoStepCore cap

/-- Closes a concrete `lhs = rhs` equality goal directly in the C++ kernel via
    `mkExpectedTypeHint (Eq.refl rhs) (lhs = rhs)`, skipping slow MetaM `isDefEq` when `rhs`
    contains no metavariables (falls back to `rfl` if metavariables are present). -/
def jvmRflCore : TacticM Unit := withMainContext do
  let tgt := (← getMainTarget).consumeMData
  let some (_, lhs, rhs) := tgt.eq? | throwError "jvm_rfl: expected an equality goal"
  if lhs.hasMVar || rhs.hasMVar then
    evalTactic (← `(tactic| rfl))
  else
    let mvarId ← getMainGoal
    let proof ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
    mvarId.assign proof
    replaceMainGoal []

/-- Closes a concrete equality goal directly in the C++ kernel without MetaM `isDefEq` overhead. -/
elab "jvm_rfl" : tactic => jvmRflCore

/-- High-level zero-materialization JVM bytecode proof tactic.
    - `jvm_prove` discharges `Jvm.runJvm* ... = some ...` and
      `∃ endSt, Jvm.runJvmRes* ... = some (v, endSt) [∧ lhs₁ = rhs₁ ∧ ... ∧ lhsₙ = rhsₙ]`
      using projected existential elimination (`runJvmRes_exists_of_proj` / `runJvmRes_exists_of_fast`)
      so `endSt` and its deep `locals` closure are NEVER materialized in the proof term.
    - `jvm_prove [x, y, ...]` first case-splits on each listed hypothesis/parameter before discharging
      every resulting branch automatically. -/
elab "jvm_prove" splits?:("[" ident,* "]")? : tactic => do
  match splits? with
  | none => jvmProveOneGoal
  | some stx =>
    let idents := stx.raw.getArgs[1]!.getSepArgs
    for id in idents do
      let idIdent : TSyntax `ident := ⟨id⟩
      evalTactic (← `(tactic| all_goals cases $idIdent:ident))
    let goals ← getGoals
    let mut rem : List MVarId := []
    for g in goals do
      setGoals [g]
      jvmProveOneGoal
      rem := rem ++ (← getGoals)
    setGoals rem

end Jvm.Tactics
