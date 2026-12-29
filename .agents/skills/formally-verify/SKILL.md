---
name: formally-verify
description: >-
  Guides formal verification of algorithms, data structures, and properties in the ComposeLife project using Lean 4 and Mathlib.
  Covers both Lean-first Kotlin codegen (`lean -K`) and direct JVM bytecode semantics verification (`jvm-lean`) of compiled
  Kotlin `.class` files, including mathematical specification, equivalence reduction, metric-based completeness,
  invariant-based soundness, timeout avoidance, Lean modularization, bytecode lifting, axiom auditing, and verification checks.
---

# Formally Verify Skill

Use this skill when formally verifying an algorithm, data structure, or mathematical property in the **ComposeLife** codebase using Lean 4 and Mathlib.

See [`docs/lean.md`](../../../docs/lean.md) for the normative architecture guide. ComposeLife uses Lean 4 in two complementary ways:
1. **Lean-first Kotlin codegen (`lean -K`)**: Core algorithms and state machines are written in Lean using fixed-width types, formally proved against mathematical specifications, and compiled to multiplatform Kotlin.
2. **Direct JVM bytecode verification (`jvm-lean`)**: Compiled desktop JVM `.class` files—both from Lean-generated Kotlin (`JvmBytecode.lean`) and from **existing hand-written Kotlin** (`KotlinJvmBytecode.lean`)—are lifted via `script/jvm-bytecode2lean.py` into pure Lean `List JvmInstr` programs and proved equivalent to standalone Lean models and domain theorems under the shared `jvm-lean` operational semantics.

---

## 🎯 Verification Criteria (Definition of Done)

A verification task is only complete when:
1. **The Target Theorem is Proven in its Unmodified Form**: The master theorem statement matches the specification without introducing artificial preconditions or weakening the theorem's guarantees.
2. **Zero `sorry`s**: No `sorry`s anywhere in tracked project files.
3. **Zero Custom Axioms**: The theorem must depend strictly on the standard Lean 4 core axioms:
   ```lean
   [propext, Classical.choice, Quot.sound]
   ```
   (plus verified `bv_check` LRAT certificate axioms `._native.bv_decide.ax_*` for bit-level proofs). No custom `axiom` declarations, `bv_decide`, or unverified assumptions.
4. **Clean Compilation**: `lake build --wfail <Target>:static` succeeds with **0 warnings and 0 errors**.
5. **JVM Bytecode & Test Verification Pass**: For modules with `kotlinBytecodeClassPaths` or `entries`, `./gradlew :<module>:verifyLeanJvmBytecode` passes (including `#audit_jvm_equiv_axioms`), and all `*VerificationTests` suites (`:lean-test-fixtures`) and unit tests pass via `./gradlew :<module>:check`.
6. **Zero `project-unverified` Hooked Methods & 1:1 Module Alignment**: `python3 script/audit-lean-hooks.py --check-all` (and every module's `checkLeanHookedMethods` task) must pass with **`project-unverified = 0`** across all Lean modules. Always lift first-party classes in their own owning Gradle module (`kotlinBytecodeClassPaths`) rather than transitively via `dependencyBytecodeClassPaths` (reserved strictly for third-party JARs in `:lean-external-deps`), wire `leanDependencies` for all cross-module calls, and register closed-world interfaces/abstract classes (including `fun interface` SAM proxies) in `desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean`.
7. **Anti-Proof-Theater & Soundness Gate**: New behavioral/master JVM bytecode theorems must pass `python3 script/audit-lean-soundness.py` and an independent read-only adversarial review (`research` subagent) checking every rule in the Anti-Proof-Theater Checklist below before committing.

---

## 🛡️ Anti-Proof-Theater & Soundness Checklist (Mandatory)

Every JVM bytecode proof and hook must obey these rules (derived from adversarial audits):

1. **No Synthetic Bytecode or Forged Concurrency Metadata**:
   - **Never** hand-write `List JvmInstr` programs in `proofs/KotlinJvmEquiv/*.lean` to stand in for an unlifted class (e.g., `BaseDoubleCheck`). Lift the real `.class` file instead.
   - **Never** forge or override `MtJvmState.volatileFields` / `finalFields` — always pass `KotlinJvmBytecode.volatileFields` and `KotlinJvmBytecode.finalFields` directly, and never call `wrapSynchronizedInstanceMethod` on a method absent from `KotlinJvmBytecode.synchronizedMethods`.
2. **No Shadow-Model Substitutions**:
   - A theorem claiming a property of class `C` must execute `C`'s real lifted `*_prog` (or consume a bytecode-discharged `Contract.lean` exported by `C`'s owning module), never a pure-Lean arithmetic re-implementation disconnected from JVM execution.
   - Never let a downstream module hand-roll ad-hoc hooks for an upstream module (`:database` SQLite queries, `:filesystem` Okio paths, `:ui-mobile` `MeasurePolicy`); export one canonical `Contract.lean` from the owning module and consume it.
3. **Two-Sided & Fault-Path Specifications**:
   - Any guard, recomposition-skip, consent-gate, or fallback theorem must prove **both directions**: e.g., unchanged → skips **and** changing any parameter `k` / dirty bit / `defaultMask` → does *not* skip; unauthorized → blocked **and** authorized → invoked; normal path **and** real exception-handler (`catch`/`finally`) unwind path.
   - Never assert `Jvm.runJvmRes ... = none` to "prove" an exception throw (indistinguishable from out-of-fuel or a broken hook) — always use `Jvm.runJvmResWithHandlers` and assert `some (.thrown ex, endSt)` with the exact exception class.
4. **Faithful, Argument-Checking Hooks (No Oracle/Wildcard Shortcuts)**:
   - Match exact JVM method descriptors (`desc`) on `stepInvokeStatic` / `stepInvokeVirtual` / `stepInvokeInterface` hooks (never `_` wildcard on `desc` where overloads exist).
   - Never discard key input stack operands (`_ :: rest`) and return a pre-seeded oracle constant (e.g., ignoring `1200.dp`, `600`, `lerp(start, stop, p)`, `roundToInt(x)`, `buildQuadtreeBottomUp(cs)`, or `stepOneGen` lambda).
   - Model external runtime semantics faithfully (SQLite `UPDATE ... WHERE id` & `ORDER BY id DESC`, Okio `Path.parent` & `dir`, Kotlin signed `Duration`, `Constraints.Infinity`, `Rect.translate` addition, `Float` `NaN` rejection, `IntOffset` component-wise 32-bit add) and validate external hooks against real JVM libraries via differential tests in `desktopTest`.
   - Never overwrite post-execution heap fields or discard bytecode postconditions with `_` inside contract discharge wrappers.
5. **Non-Vacuity, No Dead Binders, Honest Preconditions**:
   - Provide a **concrete non-trivial witness** (`theorem *_concrete_witness`) for every master theorem carrying `Prop` hypotheses, proving every branch is constructively inhabited (e.g., normal mode as well as fallback mode).
   - Never leave unused theorem parameters (`_tab`, unused `dir`, unreachable `traceEnabled` or dead body-side-effect counters on skip-only paths).
   - Document every non-trivial precondition honestly in the docstring (e.g., `freeSpace > 0`, `c.minH ≤ minRowH`, `D + 2^k ≤ 29`), and file a GitHub issue when violating a precondition reveals a real production bug instead of hiding it silently.
6. **Bytecode Mutation Sensitivity & Mandatory Adversarial Review**:
   - Before committing any new major theorem wave, run a fresh read-only adversarial `research` subagent (zero shared proving context) to audit hooks against real Kotlin sources, check vacuity/coverage/overstated docstrings, and verify that mutating key branches/constants in the lifted bytecode would break the proofs. Fix all Critical/Moderate findings before pushing.

---

## 🏛️ Architecture & Workflow

Formal verification follows a 6-phase lifecycle:

```mermaid
graph TD
    A["Phase 1: Mathematical Specification vs Executable Model"] --> B["Phase 2: Master Theorem & Equivalence Reduction"]
    B --> C1["Phase 3: Completeness / Reachability (Metric Progress)"]
    B --> C2["Phase 4: Soundness / Invariant Preservation (Structural Candidates)"]
    C1 --> D["Phase 5: Submodule Modularization & DAG Architecture"]
    C2 --> D
    D --> E["Phase 6: C / Kotlin FFI & Differential Testing"]
    E --> F["Phase 7: Final Audit (Axioms, Sorries, Checks)"]
```

---

## 📋 Step-by-Step Guide

### Phase 1: Mathematical Specification vs Executable Model
1. **Define the Ground Truth Specification**:
   - Model the mathematical truth declaratively (e.g. relations, set comprehension, inductive predicates, or closed-form expressions).
   - Use exact, uncompromised mathematical types (such as `Nat`, `Int`, `Rat`, or inductive structures) rather than lossy representations to avoid rounding errors and floating-point ambiguity.
2. **Define the Executable Algorithmic Model**:
   - Model the algorithm as it executes in practice (e.g. step functions, recursors, loop iterations, or state machines).
   - Ensure the algorithmic model matches the design intended for production code in Kotlin.

---

### Phase 2: Master Theorem & Equivalence Reduction
1. **State the Master Theorem**:
   ```lean
   theorem algorithm_correctness (inputs : InputType) :
       algorithmExecutable inputs ↔ SpecificationPredicate inputs :=
     algorithm_correctness_Impl inputs
   ```
   The master theorem (in `<Component>Theorems.lean` or `theorems/`) has a plain descriptive name and no proof
   body; its proof is `algorithm_correctness_Impl` in a proof module, with the same statement. Follow the
   `X` / `X_Impl` naming rules in [`docs/lean.md`](../../../docs/lean.md#3-master-theorems-componenttheoremslean-or-theoremslean):
   no `_spec`, `_thm` or `_Impl` suffix on master theorems, and exactly one `_Impl` per master theorem.
2. **Prove a Reduction Lemma Early**:
   - Factor out trivial edge cases (e.g. empty collections, identity inputs, degenerate bounds) into base lemmas.
   - Separate the equivalence into two independent directions:
     - **Completeness (No False Negatives)**: Every element or state satisfying the specification is produced or reached by the algorithm.
     - **Soundness (No False Positives)**: Every element or state produced by the algorithm satisfies the specification.

---

### Phase 3: Proving Completeness (Progress & Reachability)
1. **Construct a Strictly Monotonic Progress Metric**:
   - When an algorithm iterates or steps toward a goal state, avoid inducting directly on complex multidimensional structures.
   - Construct a non-negative progress metric $D : \text{State} \to \mathbb{N}$ that measures distance to completion or target state.
2. **Prove Abstract Reachability**:
   - Prove that for every non-terminal state $s$ with $D(s) > 0$:
     - The step does not prematurely terminate.
     - The next state either achieves the goal or strictly decreases the metric: $D(\text{step}(s)) < D(s)$.
3. **Bound the Fuel / Iteration Budget**:
   - Prove by well-founded induction on $D(s)$ (or natural number induction on fuel) that any initial budget $\text{fuel} \ge D(s_0)$ guarantees reaching the target state without skipping.

---

### Phase 4: Proving Soundness & Avoiding Timeouts
1. **Formulate Inductive Invariants**:
   - Define an invariant predicate $I(s)$ that holds on the initial state $s_0$ and implies the desired postcondition at termination.
   - Prove step preservation: $I(s) \implies I(\text{step}(s))$.
2. **Prevent Combinatorial State Explosion (Deterministic Timeouts)**:
   > [!CAUTION]
   > Never unfold recursive functions with complex nested conditionals directly inside arithmetic goals or heavy automation (`simp`, `split_ifs`, `whnf`). This causes exponential branch blowup and deterministic timeouts.
3. **The Structural Candidate Lemma Pattern**:
   - Encapsulate the finite transition possibilities of the step function into a simple membership lemma:
     ```lean
     theorem step_candidates (s : State) :
         step s ∈ [candidate₁ s, candidate₂ s, ..., candidateₖ s]
     ```
   - Case split on the finite list of candidates rather than destructing internal condition trees.
4. **Domain Partitioning**:
   - When conditions involve directional signs or inequalities, partition the input domain into disjoint regions where sign variables are fixed.
   - In fixed-sign subdomains, denominators do not change sign, and linear arithmetic (`linarith`), normalization (`ring`), and positivity (`positivity`) tactics can resolve goals in constant time without branching.

---

### Phase 5: Submodule Modularization & Clean File Organization
When a verification file exceeds 1,500–2,000 lines, split it into a clean Directed Acyclic Graph (DAG) of submodules:

- **`Specification.lean` / `Types.lean`**: Domain types, predicates, and declarative specifications.
- **`Step.lean` / `Model.lean`**: Executable transitions, structural candidate lemmas, and directional properties.
- **`Completeness.lean`**: Progress metric definition, distance descent lemmas, and reachability theorems.
- **`Soundness.lean`**: Invariant preservation across partitioned domains and soundness induction.
- **`Properties.lean`**: High-level module importing submodules and stating the master correctness theorems.

> [!IMPORTANT]
> - Ensure **every `.lean` file** begins with the Apache 2.0 license header from `config/license.template`.
> - Modularization enables Lake to compile submodules in parallel, cutting build times and preventing editor lockups.
> - Remove all leftover exploratory duplicate theorems (e.g. `*_dup`).

---

### Phase 6: JVM Bytecode Verification (`jvm-lean`) & Kotlin Test Integration
When verifying existing hand-written Kotlin `.class` output directly (or closing the gap on Lean-generated Kotlin):
1. **Configure Bytecode Lifting**:
   - Add target `.class` paths under `lean { kotlinBytecodeClassPaths.add(...) }` in `<module>/build.gradle.kts` (and document any intentionally unlifted methods in `kotlinBytecodeUnliftedMethods`).
   - Run `./gradlew :<module>:verifyLeanJvmBytecode` to lift the desktop JVM `.class` files via `script/jvm-bytecode2lean.py` into `<module>/build/generated/lean/jvm/KotlinJvmBytecode.lean`.
2. **Model Module Hooks (`<module>/lean/JvmSemantics.lean`)**:
   - Import the shared `Jvm` library (`jvm-lean`) and define module-specific extension values and `JvmHooks` (e.g., Compose value classes, Kotlin collections, Compose `Composer` slot-table helpers, or cross-class lifted-program dispatch).
   - Keep hooks fail-closed and document every trusted boundary.
3. **Prove Bytecode Equivalence (`proofs/KotlinJvmEquiv/*.lean` + `proofs/KotlinJvmEquiv.lean`)**:
   - Use `Jvm.FastExec` / `Jvm.Proofs` / `Jvm.Tactics` (`runJvmValFast`, `runJvmResFast`, block-chunked stepping) to prove that executing each lifted `*_prog` matches the standalone Lean model (`models/<Name>Model.lean`) and preserves any `<clinit>` static-field invariants.
   - End `proofs/KotlinJvmEquiv.lean` with `#audit_jvm_equiv_axioms <Module>.KotlinJvmVerification <Module>.KotlinJvmBytecode` so every lifted `*_prog` is audited for coverage and standard axioms.
4. **Expose Live-Classpath `@Test` Verification (`:lean-test-fixtures`)**:
   - Add `<Name>VerificationTests.kt` in `<module>/src/desktopTest/` using `JvmBytecodeVerificationSpec` and `verifyTheorem` to lift the live `.class` resource from the test classpath and elaborate the theorems against `RealJvmBytecode`.
5. **Mutation & Non-Vacuity Proofs (`proofs/Mutations.lean`)**:
   - Add mutant and non-vacuity proofs to ensure master theorems reject buggy implementations and have satisfiable hypotheses.

---

## 🤖 Multi-Agent Proving Architecture & Cadence Management

For non-trivial formal verification tasks, structuring the proving process across specialized subagents with strict cadences and automated supervisory audits ensures steady progress and prevents stalling:

```mermaid
graph TD
    User["User Request"] --> Main["Main Agent (Supervisor & Auditor)"]
    Main -->|Schedules| Cron["4-Min Recurring Check-In (schedule cron)"]
    Main -->|Spawns & Oversees| PM["Proof Manager (Architect)"]
    PM -->|Delegates 2-3 min lemmas| LP["Lemma Prover (Tactical)"]
    LP -->|Proves & commits lemma| Code["Lean 4 Codebase"]
    Code -->|lake build check| PM
    Cron -.->|Wakes up & audits| Main
    Main -->|Anti-cheat audit: 0 sorry, 0 axiom, unweakened signatures| Code
```

### Agent Roles & Separation of Concerns

1. **Main Agent (Supervisor & Anti-Cheat Auditor)**:
   - **High-level control**: Maintains the master plan, initiates the subagent team, and delivers the final walkthrough to the user.
   - **Recurring audit cron**: Schedules a 4-minute recurring background check-in (`schedule` with `CronExpression: "*/4 * * * *"`, `IsDaemon: false`).
   - **Anti-cheat enforcement**:
     - Audits for 0 `sorry`s, 0 `admit`s, and 0 custom `axiom`s.
     - Strictly verifies that **target theorem signatures are not weakened** (e.g. ensuring subagents do not add intermediate conditions or invariants as unproven hypotheses on the master theorem instead of discharging them).
     - Confirms `#print axioms` strictly reports `[propext, Classical.choice, Quot.sound]`.
     - Validates full builds via `lake build <Target>:static` and `./gradlew :<module>:check`.

2. **`proof_manager` (Proof Architect & Manager)**:
   - **Architecture & DAG**: Defines the roadmap of intermediate lemmas across domain submodules.
   - **Delegation**: Supplies `lemma_prover` with precise lemma signatures, target files, and tactical hints.
   - **Cadence management**: Enforces that `lemma_prover` must make progress on a ~3-minute cadence. If `lemma_prover` stalls or takes longer than 3 minutes on a single lemma, `proof_manager` immediately decomposes the lemma into smaller sub-lemmas.
   - **Assembly**: Chains proven lemmas together into higher-level theorems and verifies static builds.

3. **`lemma_prover` (Tactical Lemma Prover)**:
   - **Single focus**: Proves isolated, tightly scoped lemmas and integrates them directly into the `.lean` files.
   - **Tactic specialization**: Applies local solvers (`omega`, `linarith`, `ring`, `aesop`, `positivity`, `split_ifs`) without needing to understand the global architectural DAG.

### Operational Rules

- **The 3-Minute Progress Rule**: A lemma that takes longer than 3 minutes to discharge is almost always too large or missing a key structural helper (e.g., candidate set enumeration, monotonicity lemma, or domain partition). Decompose early.
- **The 4-Minute Audit Loop**: The Main Agent uses background cron triggers to verify that active subagents are making observable git changes, compile builds cleanly, and respect all anti-cheat rules.
- **Strict Signature Invariance**: Intermediate hypotheses (such as step sign equality or transition classifications) must be discharged as lemmas from the input preconditions, never hoisted into the master theorem's signature.

---

## 🔍 Verification Commands & Audit Checklist

Execute these exact verification checks before concluding any formal verification task:

```bash
# 1. Clean Lake build (must compile with 0 warnings, 0 errors)
cd <path-to-lean-module>
lake clean && lake build <Target>:static

# 2. Axioms verification (must only report [propext, Classical.choice, Quot.sound])
lake env lean --run - << 'EOF'
import <Module>.Properties
#print axioms <Module>.<MasterTheorem>
EOF

# 3. Check for any sorrys in the codebase (must return 0 results)
grep -rn "sorry" <path-to-lean-module>/

# 4. Check for any custom axioms (must return 0 results)
grep -rn "axiom" <path-to-lean-module>/

# 5. Run full Gradle checks, conformance tests, and Detekt inspections
cd <project-root>
./gradlew :<module>:check --no-build-cache
```

---

## 💡 Practical Proof Tactics Reference

| Tactic | Best Used For |
| :--- | :--- |
| `omega` | Natural number and integer linear arithmetic, modulo arithmetic, Presburger constraints, fuel bounds. |
| `linarith` | Linear real, rational, or ordered field inequalities with hypotheses. |
| `ring` | Ring equalities on algebraic structures (expanding polynomials, verifying common denominators). |
| `positivity` | Automatically discharging strict positivity ($> 0$), non-negativity ($\ge 0$), or non-zero ($\ne 0$) goals. |
| `rcases` / `obtain` | Destructing existential hypotheses (`∃ x, ...`) and conjunctions without deeply nested indentation. |
| `split_ifs with h` | Splitting conditional expressions while retaining the condition hypothesis $h$. |
| `aesop` | Automated proof search for propositional logic, set memberships, and basic structural goals. |
| `grind` / `simp_all` / `decide` | Core-Lean closers for mixed equalities, rewriting, and small decidable goals. |
| `jvm_prove` / `jvm_prove [x, y]` | One-line zero-materialization JVM bytecode proof tactic: closes `Jvm.runJvm*`, `∃ endSt, Jvm.runJvmRes* ... [∧ e₁ = r₁ ∧ ...]`, and top-level conjunctions directly in the C++ kernel (`trustLevel := 0`) without elaborator `isDefEq` double-evaluation or `endSt` materialization. |
| `jvm_rfl` | Closes concrete `runJvmResFast` / projected `Option.map` equalities directly in the C++ kernel, avoiding slow elaborator `isDefEq` on large Compose/bytecode terms. |
| `jvm_auto_step` / `jvm_step_to` / `jvm_step_n` | Single-pass concrete stepper (`stepFastAuto`) for symbolic proofs that stop at a branch/lemma rewrite before continuing. |

### Fast JVM Hook Authoring Rules
- Use `Jvm.JvmHeap.readField?` / `Jvm.JvmHeap.writeField` (list-backed, proof-free) instead of dependent `Array.set`.
- Use `Jvm.composeStdStaticStep` and `Jvm.kotlinCoroStdStaticStep` for standard Compose/Coroutine runtime bookkeeping, and `Jvm.stepInvokeDynamicPopN` (dispatching on stack arity rather than comparing 200–700 byte `LambdaMetafactory` descriptor strings in kernel `String.decEq`).
- Avoid `deriving DecidableEq` on large `Ext` inductives (write a tiny sentinel-only `beqRefExt` instead) and dispatch custom hooks on short `method` names before long class names.

See the Proof Tactics Guide in `docs/lean.md` for when to use `aesop` and the other tactics.
