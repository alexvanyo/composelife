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
import Jvm.Audit

open Lean Meta

namespace ReplayAudit

private def trustedUpstreamRoots : List Name :=
  [`Init, `Std, `Lean, `Batteries, `Mathlib, `Aesop, `Qq, `ProofWidgets,
   `ImportGraph, `Plausible, `LeanSearchClient, `Cli, `Lake]

private def isTrustedUpstreamRoot (modName : Name) : Bool :=
  trustedUpstreamRoots.contains modName.getRoot

private def hasSuspiciousModComponent (modName : Name) : Bool :=
  let rec go : Name → Bool
    | .anonymous => false
    | .num p _ => go p
    | .str p s =>
      s.isEmpty || s == ".lake" || s == "." || s == ".." ||
      s.contains '/' || s.contains '\\' || go p
  go modName

/-- Collects canonicalized upstream library directories: `sysroot/lib/lean` plus each direct
`<cwd>/.lake/packages/<pkg>/.lake/build/lib/lean` directory (never `.lake/build/lib/lean` or temp dirs). -/
private def collectTrustedUpstreamSearchPath (sysroot : System.FilePath) : IO (List System.FilePath × Array String) := do
  let sysLib := sysroot / "lib" / "lean"
  let sysReal := (← IO.FS.realPath sysroot).toString
  let mut sp : List System.FilePath := [sysLib]
  let mut prefixes : Array String := #[sysReal ++ "/"]
  let pkgsDir : System.FilePath := ".lake" / "packages"
  if ← pkgsDir.pathExists then
    let pkgsReal := (← IO.FS.realPath pkgsDir).toString
    for entry in ← pkgsDir.readDir do
      let pkgLib := entry.path / ".lake" / "build" / "lib" / "lean"
      if ← pkgLib.pathExists then
        let libReal := (← IO.FS.realPath pkgLib).toString
        if libReal.startsWith (pkgsReal ++ "/") then
          sp := sp ++ [pkgLib]
          prefixes := prefixes.push (libReal ++ "/")
  return (sp, prefixes)

private def isTrustedUpstreamModule (trustedPrefixes : Array String) (modName : Name) : IO Bool := do
  unless isTrustedUpstreamRoot modName do return false
  if hasSuspiciousModComponent modName then return false
  let oleanPath ← Lean.findOLean modName
  let realPath := (← IO.FS.realPath oleanPath).toString
  return trustedPrefixes.any fun p => realPath.startsWith p

private def withSearchPath {α : Type} (sp : SearchPath) (act : IO α) : IO α := do
  let saved ← Lean.searchPathRef.get
  Lean.searchPathRef.set sp
  try
    act
  finally
    Lean.searchPathRef.set saved

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl (init := Name.anonymous) fun acc part =>
    if part.isEmpty then acc else Name.str acc part

private unsafe def evalBoolUnsafe (e : Expr) : MetaM Bool :=
  evalExpr Bool (mkConst ``Bool) e

@[implemented_by evalBoolUnsafe]
private opaque evalBool (e : Expr) : MetaM Bool

private unsafe def evalArityFnUnsafe (arityName : Name) : MetaM (String → String → String → Option Nat) :=
  let ty := mkForall `cls .default (mkConst ``String)
    (mkForall `method .default (mkConst ``String)
      (mkForall `desc .default (mkConst ``String)
        (mkApp (mkConst ``Option [0]) (mkConst ``Nat))))
  evalExpr (String → String → String → Option Nat) ty (mkConst arityName)

@[implemented_by evalArityFnUnsafe]
private opaque evalArityFn (arityName : Name) : MetaM (String → String → String → Option Nat)

private def runMetaOnEnv {α : Type} (env : Environment) (x : MetaM α) : IO α := do
  let opts : Options := ({} : Options).set `maxRecDepth (100000 : Nat)
  let coreCtx : Core.Context := {
    fileName := "<replay-audit>"
    fileMap := FileMap.ofString ""
    options := opts
    maxRecDepth := 100000
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := env }
  (x.run' {}).toIO' coreCtx coreState

private def isBvCheckAxiomShape (a : Name) (info : AxiomVal) : Option (Expr × Expr) := do
  let named := match a with
    | .str (.str (.str _ "_native") "bv_decide") _ => true
    | _ => false
  if !named then none
  if !info.levelParams.isEmpty then none
  if !info.type.isAppOfArity ``Eq 3 then none
  let lhs := info.type.getArg! 1
  let rhs := info.type.getArg! 2
  if !lhs.isAppOfArity `Std.Tactic.BVDecide.Reflect.verifyBVExpr 2 then none
  if !rhs.isConstOf ``Bool.true then none
  return (lhs.getArg! 0, lhs.getArg! 1)

private structure BvVerifierState where
  bvEnv? : Option Environment := none
  verified : Std.HashMap Name Bool := {}
  counter : Nat := 0

private unsafe def enableInitExecUnsafe : BaseIO Unit :=
  Lean.enableInitializersExecution

@[implemented_by enableInitExecUnsafe]
private opaque enableInitExec : BaseIO Unit

private def getOrInitBvEnv (sysroot : System.FilePath) (stRef : IO.Ref BvVerifierState) : IO Environment := do
  let st ← stRef.get
  if let some env := st.bvEnv? then
    return env
  let env ← withSearchPath [sysroot / "lib" / "lean"] do
    enableInitExec
    Lean.importModules #[{ module := `Std.Tactic.BVDecide.Reflect }] {} (trustLevel := 0) (loadExts := true)
  stRef.modify fun s => { s with bvEnv? := some env }
  return env

private def resolvePureTerm (replayedKEnv : Kernel.Environment) (bvKEnv : Kernel.Environment) (e : Expr) :
    Except String Expr := do
  let val ← match e with
    | .const c [] =>
      if (bvKEnv.find? c).isSome then
        pure e
      else
        match replayedKEnv.find? c with
        | some (.defnInfo d) =>
          if d.levelParams.isEmpty && d.safety == .safe then pure d.value
          else throw s!"bv_check helper '{c}' must be a monomorphic safe def"
        | _ => throw s!"bv_check helper '{c}' not found as safe def in replayed kernel environment"
    | _ => pure e
  for dep in val.getUsedConstants do
    unless (bvKEnv.find? dep).isSome do
      throw s!"bv_check term references non-stdlib constant '{dep}'"
  return val

/-- Re-verifies a `bv_check` axiom's LRAT certificate inside a clean `Std.Tactic.BVDecide.Reflect`
environment loaded strictly from `sysroot/lib/lean` (ZERO project `.olean`s, `.ir` files, or user extensions). -/
private def verifyBvCheckAxiomClean (sysroot : System.FilePath) (replayedKEnv : Kernel.Environment)
    (stRef : IO.Ref BvVerifierState) (a : Name) : IO Bool := do
  if let some ok := (← stRef.get).verified[a]? then
    return ok
  let some (.axiomInfo info) := replayedKEnv.find? a | return false
  let some (eArg, certArg) := isBvCheckAxiomShape a info | return false
  let bvEnv ← getOrInitBvEnv sysroot stRef
  let bvKEnv := bvEnv.toKernelEnv
  let eVal ← match resolvePureTerm replayedKEnv bvKEnv eArg with
    | .ok v => pure v
    | .error err =>
      IO.eprintln s!"[replay-audit] rejecting bv_check axiom {a}: {err}"
      stRef.modify fun s => { s with verified := s.verified.insert a false }
      return false
  let certVal ← match resolvePureTerm replayedKEnv bvKEnv certArg with
    | .ok v => pure v
    | .error err =>
      IO.eprintln s!"[replay-audit] rejecting bv_check axiom {a}: {err}"
      stRef.modify fun s => { s with verified := s.verified.insert a false }
      return false
  let idx ← stRef.modifyGet fun s => (s.counter, { s with counter := s.counter + 1 })
  let exprName := Name.mkSimple s!"_replay_bv_expr_{idx}"
  let certName := Name.mkSimple s!"_replay_bv_cert_{idx}"
  let ok ← runMetaOnEnv bvEnv do
    withOptions (fun opt => opt.set `compiler.extract_closed false) do
      addAndCompile <| .defnDecl {
        name := exprName
        levelParams := []
        type := mkConst `Std.Tactic.BVDecide.BVLogicalExpr
        value := eVal
        hints := .abbrev
        safety := .safe
      }
      addAndCompile <| .defnDecl {
        name := certName
        levelParams := []
        type := mkConst ``String
        value := certVal
        hints := .abbrev
        safety := .safe
      }
      let term := mkApp2 (mkConst `Std.Tactic.BVDecide.Reflect.verifyBVExpr)
        (mkConst exprName) (mkConst certName)
      evalBool term
  stRef.modify fun s => { s with verified := s.verified.insert a ok }
  return ok

private def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Iterative O(V + E) cycle-safe kernel axiom auditor.
Maintains a shared `visited` set across theorems in a run: every constant reachable from `thmName`
in `replayedKEnv` is visited at most once, failing closed if any constant is missing or if any
reachable `.axiomInfo` is neither a standard core axiom nor a clean-env verified `bv_check` axiom. -/
private def checkTheoremAxioms (sysroot : System.FilePath) (replayedKEnv : Kernel.Environment)
    (visitedRef : IO.Ref NameSet)
    (bvRef : IO.Ref BvVerifierState) (thmName : Name) : IO Unit := do
  let mut visited ← visitedRef.get
  let mut work : List Name := [thmName]
  let mut bad : Array Name := #[]
  let pushExpr (e : Expr) (w : List Name) (vis : NameSet) : List Name :=
    e.getUsedConstants.foldl (init := w) fun acc n =>
      if vis.contains n then acc else n :: acc
  while !work.isEmpty do
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if visited.contains c then continue
      visited := visited.insert c
      let some ci := replayedKEnv.find? c |
        throw <| IO.userError s!"while auditing '{thmName}': constant '{c}' is missing from kernel-replayed environment"
      match ci with
      | .axiomInfo v =>
        unless standardAxioms.contains c do
          let ok ← verifyBvCheckAxiomClean sysroot replayedKEnv bvRef c
          unless ok do
            bad := bad.push c
        work := pushExpr v.type work visited
      | .defnInfo v =>
        work := pushExpr v.type (pushExpr v.value work visited) visited
      | .thmInfo v =>
        work := pushExpr v.type (pushExpr v.value work visited) visited
      | .opaqueInfo v =>
        work := pushExpr v.type (pushExpr v.value work visited) visited
      | .quotInfo _ => pure ()
      | .ctorInfo v =>
        work := pushExpr v.type work visited
      | .recInfo v =>
        work := pushExpr v.type work visited
      | .inductInfo v =>
        work := pushExpr v.type work visited
        for ind in v.all do
          if !visited.contains ind then work := ind :: work
        for ctor in v.ctors do
          if !visited.contains ctor then work := ctor :: work
  visitedRef.set visited
  unless bad.isEmpty do
    throw <| IO.userError s!"theorem '{thmName}' depends on non-standard axioms: {bad.toList}"

/-- Collects all non-base safe `defnInfo`s transitively needed by `rootName` in topological order. -/
private partial def collectPureDefDeps (replayedKEnv : Kernel.Environment) (baseKEnv : Kernel.Environment)
    (rootName : Name) : Except String (Array DefinitionVal) := do
  let rec go (c : Name) (vis : NameSet) (order : Array DefinitionVal) :
      Except String (NameSet × Array DefinitionVal) := do
    if (baseKEnv.find? c).isSome || vis.contains c then
      return (vis, order)
    let some ci := replayedKEnv.find? c |
      throw s!"constant '{c}' missing from kernel-replayed environment"
    let .defnInfo dv := ci |
      throw s!"liftedDescArity dependency '{c}' is not a safe def"
    if dv.safety != .safe then
      throw s!"liftedDescArity dependency '{c}' is not safe"
    let mut v := vis.insert c
    let mut ord := order
    for dep in dv.type.getUsedConstants ++ dv.value.getUsedConstants do
      let (v', ord') ← go dep v ord
      v := v'; ord := ord'
    return (v, ord.push dv)
  let (_, ord) ← go rootName {} #[]
  return ord

/-- Compiles `liftedDescArity` cleanly from its kernel-replayed `ConstantInfo` inside `baseEnv`
(loading ZERO project `.ir` or `@[implemented_by]`/`@[extern]` extensions) and evaluates it. -/
private def compileCleanArityFn (baseEnv : Environment) (replayedKEnv : Kernel.Environment)
    (arityName : Name) : IO (String → String → String → Option Nat) := do
  let defs ← match collectPureDefDeps replayedKEnv baseEnv.toKernelEnv arityName with
    | .ok ds => pure ds
    | .error err => throw <| IO.userError s!"failed to prepare clean liftedDescArity '{arityName}': {err}"
  runMetaOnEnv baseEnv do
    for dv in defs do
      addAndCompile (.defnDecl dv)
    evalArityFn arityName

private structure ReplayBundle where
  sysroot : System.FilePath
  baseEnv : Environment
  replayedKEnv : Kernel.Environment
  replayedEnv : Environment
  projectConstants : Std.HashMap Name ConstantInfo
  projectModuleMap : Std.HashMap Name Name
  projectModules : NameSet
  regions : Array CompactedRegion

private def readModParts (mod : Name) : IO (Array (ModuleData × CompactedRegion)) := do
  let mFile ← Lean.findOLean mod
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module '{mod}' does not exist"
  let main ← Lean.readModuleData mFile
  if !main.1.isModule then
    return #[main]
  let mut files : Array System.FilePath := #[mFile]
  let serverFile := mFile.withExtension "olean.server"
  if ← serverFile.pathExists then files := files.push serverFile
  let privFile := mFile.withExtension "olean.private"
  if ← privFile.pathExists then files := files.push privFile
  Lean.readModuleDataParts files

private def sameThmHeader (a b : TheoremVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type == b.type && a.all == b.all

private def extractRawProjectData (trustedPrefixes : Array String) (rootMod : Name) :
    IO (Array Import × Std.HashMap Name ConstantInfo × Std.HashMap Name Name × NameSet × Array CompactedRegion) := do
  let mut queue : List Name := [rootMod]
  let mut visited : NameSet := {}
  let mut directUpstream : NameSet := {}
  let mut projectModules : NameSet := {}
  let mut projectConstants : Std.HashMap Name ConstantInfo := {}
  let mut projectModuleMap : Std.HashMap Name Name := {}
  let mut regions : Array CompactedRegion := #[]
  while !queue.isEmpty do
    match queue with
    | [] => break
    | m :: rest =>
      queue := rest
      if visited.contains m then continue
      visited := visited.insert m
      if ← isTrustedUpstreamModule trustedPrefixes m then
        directUpstream := directUpstream.insert m
      else
        projectModules := projectModules.insert m
        let parts ← readModParts m
        let mut modConsts : Std.HashMap Name ConstantInfo := {}
        for (mdata, reg) in parts do
          regions := regions.push reg
          for imp in mdata.imports do
            if !visited.contains imp.module then
              queue := imp.module :: queue
          for ci in mdata.constants do
            modConsts := modConsts.insert ci.name ci
        for (name, ci) in modConsts.toList do
          if let some prevMod := projectModuleMap[name]? then
            if prevMod != m then
              let allowSameLazyThm :=
                match projectConstants[name]?, ci with
                | some (.thmInfo prevThm), .thmInfo curThm =>
                  sameThmHeader prevThm curThm
                | _, _ => false
              unless allowSameLazyThm do
                throw <| IO.userError
                  s!"duplicate project constant '{name}' declared in both '{prevMod}' and '{m}'"
              continue
          projectConstants := projectConstants.insert name ci
          projectModuleMap := projectModuleMap.insert name m
  if directUpstream.isEmpty then
    directUpstream := directUpstream.insert `Init
  let upstreamImports : Array Import := directUpstream.toArray.map fun m => { module := m }
  return (upstreamImports, projectConstants, projectModuleMap, projectModules, regions)

private def collectReachableProjectDecls
    (rawProjectConstants : Std.HashMap Name ConstantInfo) (roots : Array Name) :
    Std.HashMap Name ConstantInfo × Bool := Id.run do
  let mut work : List Name := roots.toList
  let mut visited : NameSet := {}
  let mut out : Std.HashMap Name ConstantInfo := {}
  let mut needsLean := false
  while !work.isEmpty do
    match work with
    | [] => break
    | c :: rest =>
      work := rest
      if visited.contains c then continue
      visited := visited.insert c
      match rawProjectConstants[c]? with
      | none =>
        if c.getRoot == `Lean then
          needsLean := true
      | some ci =>
        out := out.insert c ci
        let mut deps : Array Name := ci.getUsedConstantsAsSet.toArray
        match ci with
        | .inductInfo v =>
          for n in v.all do deps := deps.push n
          for n in v.ctors do deps := deps.push n
        | .ctorInfo v =>
          deps := deps.push v.induct
        | .recInfo v =>
          for n in v.all do deps := deps.push n
        | _ => pure ()
        for d in deps do
          if !visited.contains d then
            work := d :: work
  return (out, needsLean)

private structure ReplayState where
  env : Environment
  remaining : NameSet := {}
  pending : NameSet := {}
  postponedConstructors : NameSet := {}
  postponedRecursors : NameSet := {}

private abbrev ReplayM := ReaderT (Std.HashMap Name ConstantInfo) <| StateRefT ReplayState IO

private def replayIsTodo (name : Name) : ReplayM Bool := do
  let r := (← get).remaining
  if r.contains name then
    modify fun s => { s with remaining := s.remaining.erase name, pending := s.pending.insert name }
    return true
  else
    return false

private def replayAddDecl (d : Declaration) : ReplayM Unit := do
  match (← get).env.addDeclCore 0 0 d (cancelTk? := none) (doCheck := true) with
  | .ok env => modify fun s => { s with env := env }
  | .error ex =>
    throw <| IO.userError <| (← ex.toMessageData {} |>.toString)

mutual
private partial def replayConst (name : Name) : ReplayM Unit := do
  if ← replayIsTodo name then
    let some ci := (← read)[name]? | return
    replayConsts ci.getUsedConstantsAsSet
    if (← get).pending.contains name then
      try
        match ci with
        | .defnInfo info => replayAddDecl (.defnDecl info)
        | .thmInfo info =>
          if let some (.thmInfo info') := (← get).env.toKernelEnv.find? ci.name then
            if info.name == info'.name &&
              info.type == info'.type &&
              info.levelParams == info'.levelParams &&
              info.all == info'.all
            then
              return
          replayAddDecl (.thmDecl info)
        | .axiomInfo info => replayAddDecl (.axiomDecl info)
        | .opaqueInfo info => replayAddDecl (.opaqueDecl info)
        | .inductInfo info =>
          let lparams := info.levelParams
          let nparams := info.numParams
          let newConsts ← read
          let all ← info.all.mapM fun n => do
            match newConsts[n]? with
            | some c => pure c
            | none => throw <| IO.userError s!"missing mutual inductive '{n}'"
          for o in all do
            modify fun s =>
              { s with remaining := s.remaining.erase o.name, pending := s.pending.erase o.name }
          let ctorInfo ← all.mapM fun indCi => do
            let ctors ← indCi.inductiveVal!.ctors.mapM fun n => do
              match newConsts[n]? with
              | some c => pure c
              | none => throw <| IO.userError s!"missing constructor '{n}'"
            pure (indCi, ctors)
          for (_, ctors) in ctorInfo do
            for ctor in ctors do
              replayConsts ctor.getUsedConstantsAsSet
          let types : List InductiveType := ctorInfo.map fun ⟨indCi, ctors⟩ =>
            { name := indCi.name
              type := indCi.type
              ctors := ctors.map fun c => { name := c.name, type := c.type } }
          replayAddDecl (.inductDecl lparams nparams types false)
        | .ctorInfo info =>
          modify fun s => { s with postponedConstructors := s.postponedConstructors.insert info.name }
        | .recInfo info =>
          modify fun s => { s with postponedRecursors := s.postponedRecursors.insert info.name }
        | .quotInfo _ =>
          replayConst `Eq
          replayAddDecl .quotDecl
        modify fun s => { s with pending := s.pending.erase name }
      catch ex =>
        throw <| IO.userError s!"while replaying declaration '{name}':\n{ex}"

private partial def replayConsts (names : NameSet) : ReplayM Unit := do
  for n in names do replayConst n
end

/-- Replays all safe project constants into `env` through Lean's C++ kernel at `trustLevel := 0`
(`Environment.addDeclCore 0 0 ... (doCheck := true)`), populating both the kernel environment and
`Environment.find?` (`asyncConstsMap`), and verifies every postponed constructor and recursor. -/
private def replayIntoEnv (env : Environment) (newConstants : Std.HashMap Name ConstantInfo) : IO Environment := do
  let mut remaining : NameSet := {}
  for (n, ci) in newConstants.toList do
    if !ci.isUnsafe && !ci.isPartial then
      remaining := remaining.insert n
  let (_, s) ← StateRefT'.run (s := { env, remaining }) do
    ReaderT.run (r := newConstants) do
      for n in remaining do
        replayConst n
      let kenv := (← get).env.toKernelEnv
      for ctor in (← get).postponedConstructors do
        match kenv.find? ctor, newConstants[ctor]? with
        | some (.ctorInfo info), some (.ctorInfo info') =>
          unless info == info' do
            throw <| IO.userError s!"invalid constructor '{ctor}'"
        | _, _ => throw <| IO.userError s!"missing kernel constructor '{ctor}'"
      for recName in (← get).postponedRecursors do
        match kenv.find? recName, newConstants[recName]? with
        | some (.recInfo info), some (.recInfo info') =>
          unless info == info' do
            throw <| IO.userError s!"invalid recursor '{recName}'"
        | _, _ => throw <| IO.userError s!"missing kernel recursor '{recName}'"
  return s.env

private def loadAndReplay (rootMod : Name) (needBaseExts : Bool)
    (selectRoots : Std.HashMap Name ConstantInfo → Std.HashMap Name Name → Array Name) : IO ReplayBundle := do
  let sysroot ← Lean.findSysroot
  Lean.initSearchPath sysroot
  let (upstreamSearchPath, trustedPrefixes) ← collectTrustedUpstreamSearchPath sysroot
  let (allUpstreamImports, rawProjectConstants, rawProjectModuleMap, projectModules, regions) ←
    extractRawProjectData trustedPrefixes rootMod
  let roots := selectRoots rawProjectConstants rawProjectModuleMap
  let (reachableProjectConstants, needsLean) := collectReachableProjectDecls rawProjectConstants roots
  let filteredUpstream :=
    let ups := allUpstreamImports.filter fun imp => needsLean || imp.module.getRoot != `Lean
    if ups.isEmpty then #[{ module := `Init }] else ups
  let baseEnv ← withSearchPath upstreamSearchPath do
    if needBaseExts then
      enableInitExec
    Lean.importModules filteredUpstream {} (trustLevel := 0) (loadExts := needBaseExts)
  let baseKEnv := baseEnv.toKernelEnv
  let mut projectConstants : Std.HashMap Name ConstantInfo := {}
  let mut projectModuleMap : Std.HashMap Name Name := {}
  for (name, ci) in reachableProjectConstants.toList do
    if let some baseCi := baseKEnv.find? name then
      let allowSameLazyThm :=
        match baseCi, ci with
        | .thmInfo baseThm, .thmInfo curThm => sameThmHeader baseThm curThm
        | _, _ => false
      if allowSameLazyThm then
        continue
      let modName := rawProjectModuleMap[name]?.getD Name.anonymous
      throw <| IO.userError
        s!"project module '{modName}' declares constant '{name}' colliding with trusted upstream constant"
    projectConstants := projectConstants.insert name ci
    if let some m := rawProjectModuleMap[name]? then
      projectModuleMap := projectModuleMap.insert name m
  let replayedEnv ← replayIntoEnv baseEnv projectConstants
  let replayedKEnv := replayedEnv.toKernelEnv
  return {
    sysroot
    baseEnv
    replayedKEnv
    replayedEnv
    projectConstants
    projectModuleMap
    projectModules
    regions
  }

private def auditAllProjectAxioms (bundle : ReplayBundle) (bvRef : IO.Ref BvVerifierState) : IO Unit := do
  for (name, ci) in bundle.projectConstants.toList do
    if ci matches .axiomInfo _ then
      let ok ← verifyBvCheckAxiomClean bundle.sysroot bundle.replayedKEnv bvRef name
      unless ok do
        let modName := bundle.projectModuleMap[name]?.getD Name.anonymous
        throw <| IO.userError
          s!"project module '{modName}' declares forbidden custom axiom '{name}'"

private def allProjectAxiomNames (rawProjectConstants : Std.HashMap Name ConstantInfo) : Array Name :=
  rawProjectConstants.fold (init := #[]) fun acc n ci =>
    if ci matches .axiomInfo _ then acc.push n else acc

private def runMasterMode (rootMod : Name) (masterMods : Array Name) (masterPrefixes : Array String)
    (proofMods : Array Name) (proofPrefixes : Array String) : IO Unit := do
  let isMaster (mod : Name) : Bool :=
    masterMods.contains mod || masterPrefixes.any fun p => p.isPrefixOf mod.toString
  let isProof (mod : Name) : Bool :=
    proofMods.contains mod || proofPrefixes.any fun p => p.isPrefixOf mod.toString
  let bundle ← loadAndReplay rootMod (needBaseExts := false) fun rawConsts rawModMap =>
    rawConsts.fold (init := allProjectAxiomNames rawConsts) fun acc n ci =>
      if n.isInternal then acc
      else match ci, rawModMap[n]? with
        | .thmInfo _, some mod =>
          if isMaster mod || mod.toString.endsWith "Mutations" ||
              (isProof mod && n.toString.endsWith "_Impl") then
            acc.push n
          else acc
        | _, _ => acc
  let bvRef ← IO.mkRef ({} : BvVerifierState)
  let axiomCacheRef ← IO.mkRef ({} : NameSet)
  auditAllProjectAxioms bundle bvRef
  let mut count := 0
  let mut masters : NameSet := {}
  for (n, ci) in bundle.projectConstants.toList do
    if n.isInternal then continue
    let some mod := bundle.projectModuleMap[n]? | continue
    unless ci matches .thmInfo _ do continue
    if isMaster mod || mod.toString.endsWith "Mutations" then
      count := count + 1
      checkTheoremAxioms bundle.sysroot bundle.replayedKEnv axiomCacheRef bvRef n
    if isMaster mod then
      masters := masters.insert n
      let .thmInfo info := ci | continue
      let .str _ last := n | continue
      for suffix in ["_Impl", "_spec", "_thm"] do
        if last.endsWith suffix then
          throw <| IO.userError s!"master theorem '{n}' ends in '{suffix}': name it for what it states"
      let impl := n.appendAfter "_Impl"
      let mut body := info.value
      while body.isLambda do body := body.bindingBody!
      unless body.getAppFn.isConstOf impl && body.getAppArgs.all (·.isBVar) do
        throw <| IO.userError s!"master theorem '{n}' must be '{impl}' applied to its parameters"
  if count == 0 then
    throw <| IO.userError s!"no master theorems found in '{rootMod}'"
  for (n, ci) in bundle.projectConstants.toList do
    unless ci matches .thmInfo _ do continue
    let .str pre last := n | continue
    unless last.endsWith "_Impl" do continue
    let some mod := bundle.projectModuleMap[n]? | continue
    unless isProof mod do continue
    unless masters.contains (.str pre (last.dropEnd 5).toString) do
      throw <| IO.userError s!"'{n}' is not the proof of a master theorem '{(last.dropEnd 5).toString}'"
  IO.println s!"[replay-audit] master OK: replayed {bundle.projectConstants.size} decls across {bundle.projectModules.size} project modules, verified {count} master/mutation theorems"

private def runJvmEquivMode (rootMod verifNs bytecodeNs bytecodeMod : Name) : IO Unit := do
  let arityName := Name.str bytecodeNs "liftedDescArity"
  let bundle ← loadAndReplay rootMod (needBaseExts := true) fun rawConsts _ =>
    rawConsts.fold (init := (allProjectAxiomNames rawConsts).push arityName) fun acc n ci =>
      if n.isInternal then acc
      else if verifNs.isPrefixOf n && (ci matches .thmInfo _ || ci matches .axiomInfo _) then
        acc.push n
      else if bytecodeNs.isPrefixOf n && (ci matches .defnInfo _) &&
          (n.toString.endsWith "_prog" || n.toString.endsWith "_handlers") then
        acc.push n
      else acc
  let bvRef ← IO.mkRef ({} : BvVerifierState)
  let axiomCacheRef ← IO.mkRef ({} : NameSet)
  auditAllProjectAxioms bundle bvRef
  unless bundle.projectModules.contains bytecodeMod do
    throw <| IO.userError s!"expected lifted bytecode project module '{bytecodeMod}' to be imported by '{rootMod}'"
  unless bundle.projectModuleMap[arityName]? == some bytecodeMod do
    throw <| IO.userError s!"expected '{arityName}' to originate from lifted bytecode module '{bytecodeMod}'"
  let arityFn ← compileCleanArityFn bundle.baseEnv bundle.replayedKEnv arityName
  runMetaOnEnv bundle.replayedEnv (Jvm.auditLiftedDescArityWithM bytecodeNs arityFn)
  let mut count := 0
  let mut bytecodeProgs := 0
  let mut verifThms : Array (Name × Expr) := #[]
  for (n, ci) in bundle.projectConstants.toList do
    unless verifNs.isPrefixOf n do continue
    if n.isInternal then continue
    if ci matches .axiomInfo _ then
      throw <| IO.userError s!"verification namespace '{verifNs}' must not declare custom axiom '{n}'"
    let .thmInfo info := ci | continue
    count := count + 1
    checkTheoremAxioms bundle.sysroot bundle.replayedKEnv axiomCacheRef bvRef n
    verifThms := verifThms.push (n, info.type)
  if count == 0 then
    throw <| IO.userError s!"no JVM equivalence theorems found in '{verifNs}'"
  let provenProgs ← runMetaOnEnv bundle.replayedEnv do
    let env ← getEnv
    let mut proven : NameSet := {}
    for (_, ty) in verifThms do
      let used := ty.getUsedConstants
      if Jvm.referencesJvmExec env used then
        for c in used do
          if bytecodeNs.isPrefixOf c && bundle.projectModuleMap[c]? == some bytecodeMod then
            if ← Jvm.provesExecutionOfM ty c then
              proven := proven.insert c
    return proven
  for (n, ci) in bundle.projectConstants.toList do
    unless bytecodeNs.isPrefixOf n do continue
    unless ci matches .defnInfo _ do continue
    if n.isInternal then continue
    if n.toString.endsWith "_prog" then
      unless bundle.projectModuleMap[n]? == some bytecodeMod do
        throw <| IO.userError s!"lifted JVM program '{n}' must originate from bytecode module '{bytecodeMod}'"
      if let some hName := Jvm.expectedHandlersConst? bundle.replayedEnv n then
        unless bundle.projectModuleMap[hName]? == some bytecodeMod do
          throw <| IO.userError s!"lifted JVM exception handlers '{hName}' must originate from bytecode module '{bytecodeMod}'"
      bytecodeProgs := bytecodeProgs + 1
      unless provenProgs.contains n do
        throw <| IO.userError s!"lifted JVM program '{n}' has no non-trivial JVM execution equivalence theorem in '{verifNs}'"
  if bytecodeProgs == 0 then
    throw <| IO.userError s!"no lifted *_prog definitions found in '{bytecodeNs}'"
  IO.println s!"[replay-audit] jvm-equiv OK: replayed {bundle.projectConstants.size} decls, verified {count} theorems covering {bytecodeProgs} programs"

private def runTheoremMode (rootMod thmName bytecodeNs bytecodeMod : Name) : IO Unit := do
  let arityName := Name.str bytecodeNs "liftedDescArity"
  let bundle ← loadAndReplay rootMod (needBaseExts := true) fun rawConsts _ =>
    let base := (allProjectAxiomNames rawConsts).push thmName |>.push arityName
    rawConsts.fold (init := base) fun acc n ci =>
      if !n.isInternal && bytecodeNs.isPrefixOf n && (ci matches .defnInfo _) &&
          (n.toString.endsWith "_prog" || n.toString.endsWith "_handlers") then
        acc.push n
      else acc
  let bvRef ← IO.mkRef ({} : BvVerifierState)
  let axiomCacheRef ← IO.mkRef ({} : NameSet)
  auditAllProjectAxioms bundle bvRef
  unless bundle.projectModules.contains bytecodeMod do
    throw <| IO.userError s!"expected lifted bytecode project module '{bytecodeMod}' to be imported by '{rootMod}'"
  unless bundle.projectModuleMap[arityName]? == some bytecodeMod do
    throw <| IO.userError s!"expected '{arityName}' to originate from lifted bytecode module '{bytecodeMod}'"
  let arityFn ← compileCleanArityFn bundle.baseEnv bundle.replayedKEnv arityName
  runMetaOnEnv bundle.replayedEnv (Jvm.auditLiftedDescArityWithM bytecodeNs arityFn)
  let some (.thmInfo info) := bundle.replayedKEnv.find? thmName |
    throw <| IO.userError s!"expected proven theorem '{thmName}' in kernel-replayed environment"
  unless bundle.projectModuleMap[thmName]? == some rootMod do
    throw <| IO.userError s!"expected theorem '{thmName}' to be declared in '{rootMod}'"
  checkTheoremAxioms bundle.sysroot bundle.replayedKEnv axiomCacheRef bvRef thmName
  let realProgs := info.type.getUsedConstants.filter fun c =>
    bytecodeNs.isPrefixOf c &&
    bundle.projectModuleMap[c]? == some bytecodeMod &&
    c.toString.endsWith "_prog"
  runMetaOnEnv bundle.replayedEnv do
    unless ← realProgs.anyM (Jvm.provesExecutionOfM info.type) do
      throwError m!"theorem {thmName} must conclude non-trivially about running (`runJvm*`) lifted real bytecode under {bytecodeNs}"
    forallTelescope info.type fun fvars _ => do
      for fv in fvars do
        let h ← inferType fv
        if ← realProgs.anyM (Jvm.assumesProgM h) then
          throwError m!"theorem {thmName} must not assume running or constraining real bytecode in a hypothesis"
  IO.println s!"[replay-audit] theorem OK: replayed {bundle.projectConstants.size} decls, verified '{thmName}'"

private def usage : String :=
  "Usage:\n" ++
  "  lean-replay-audit.lean --master <RootMod> [--master-mod <Mod>]... [--master-prefix <Prefix>]... [--proof-mod <Mod>]... [--proof-prefix <Prefix>]...\n" ++
  "  lean-replay-audit.lean --jvm-equiv <RootMod> --verif-ns <Ns> --bytecode-ns <Ns> --bytecode-mod <Mod>\n" ++
  "  lean-replay-audit.lean --theorem <RootMod> --theorem-name <Name> --bytecode-ns <Ns> --bytecode-mod <Mod>"

private unsafe def mainUnsafe (args : List String) : IO UInt32 := do
  Lean.enableInitializersExecution
  try
    match args with
    | "--master" :: rootStr :: rest =>
      let mut masterMods : Array Name := #[]
      let mut masterPrefixes : Array String := #[]
      let mut proofMods : Array Name := #[]
      let mut proofPrefixes : Array String := #[]
      let mut rem := rest
      while !rem.isEmpty do
        match rem with
        | "--master-mod" :: m :: tl => masterMods := masterMods.push (parseName m); rem := tl
        | "--master-prefix" :: p :: tl => masterPrefixes := masterPrefixes.push p; rem := tl
        | "--proof-mod" :: m :: tl => proofMods := proofMods.push (parseName m); rem := tl
        | "--proof-prefix" :: p :: tl => proofPrefixes := proofPrefixes.push p; rem := tl
        | other :: _ => throw <| IO.userError s!"unknown flag '{other}'\n{usage}"
        | [] => break
      runMasterMode (parseName rootStr) masterMods masterPrefixes proofMods proofPrefixes
      return 0
    | "--jvm-equiv" :: rootStr :: rest =>
      let mut verifNs? : Option Name := none
      let mut bytecodeNs? : Option Name := none
      let mut bytecodeMod? : Option Name := none
      let mut rem := rest
      while !rem.isEmpty do
        match rem with
        | "--verif-ns" :: v :: tl => verifNs? := some (parseName v); rem := tl
        | "--bytecode-ns" :: b :: tl => bytecodeNs? := some (parseName b); rem := tl
        | "--bytecode-mod" :: m :: tl => bytecodeMod? := some (parseName m); rem := tl
        | other :: _ => throw <| IO.userError s!"unknown flag '{other}'\n{usage}"
        | [] => break
      let some verifNs := verifNs? | throw <| IO.userError s!"missing --verif-ns\n{usage}"
      let some bytecodeNs := bytecodeNs? | throw <| IO.userError s!"missing --bytecode-ns\n{usage}"
      let some bytecodeMod := bytecodeMod? | throw <| IO.userError s!"missing --bytecode-mod\n{usage}"
      runJvmEquivMode (parseName rootStr) verifNs bytecodeNs bytecodeMod
      return 0
    | "--theorem" :: rootStr :: rest =>
      let mut thmName? : Option Name := none
      let mut bytecodeNs? : Option Name := none
      let mut bytecodeMod? : Option Name := none
      let mut rem := rest
      while !rem.isEmpty do
        match rem with
        | "--theorem-name" :: t :: tl => thmName? := some (parseName t); rem := tl
        | "--bytecode-ns" :: b :: tl => bytecodeNs? := some (parseName b); rem := tl
        | "--bytecode-mod" :: m :: tl => bytecodeMod? := some (parseName m); rem := tl
        | other :: _ => throw <| IO.userError s!"unknown flag '{other}'\n{usage}"
        | [] => break
      let some thmName := thmName? | throw <| IO.userError s!"missing --theorem-name\n{usage}"
      let some bytecodeNs := bytecodeNs? | throw <| IO.userError s!"missing --bytecode-ns\n{usage}"
      let some bytecodeMod := bytecodeMod? | throw <| IO.userError s!"missing --bytecode-mod\n{usage}"
      runTheoremMode (parseName rootStr) thmName bytecodeNs bytecodeMod
      return 0
    | _ =>
      IO.eprintln usage
      return 1
  catch ex =>
    IO.eprintln s!"[replay-audit] FAILED: {ex}"
    return 1

@[implemented_by mainUnsafe]
opaque runMain (args : List String) : IO UInt32

end ReplayAudit

def main (args : List String) : IO UInt32 :=
  ReplayAudit.runMain args
