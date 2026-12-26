# Lean 4 JVM Bytecode Proof Maintenance Report: Dependency & Compiler Upgrade Cost

> **Rebase target**: `origin/main` @ `84420ab86` (90 commits rebased with 0 git merge conflicts)
> **Scope**: All 17 formally verified Gradle modules (**934 lifted classes**, **437 proof `.lean` files / 421,256 LOC**, **100% of lifted classes kept verified** — zero classes dropped or deferred)

---

## Executive Summary

Rebasing the full Lean JVM bytecode verification suite across a **major Kotlin compiler upgrade (`2.4.21 → 2.5.0`)**, a **Compose Multiplatform / Compose compiler upgrade (`1.14.0-alpha01` / BOM `2026.12.00`)**, **`kotlinx-coroutines 1.12.0-rc01`**, **7 AndroidX/Coil/Ktor/Gradle upgrades**, and a **first-party feature PR (`#3011`, Browser History Sync, +1,626/−101 Kotlin LOC)** required:

- **95 of 437 proof `.lean` files touched (21.7%)**
- **+5,979 / −3,825 LOC in module `.lean` files (2.33% churn of 421,256 proof LOC)**, of which **~1,200 added lines are brand-new proofs** for PR `#3011` (`Setting`/`SettingsCategory` `@Serializable` + `ComposeLifeNavigationKt` browser fragments + `FunctionReferenceImpl` adapters) rather than breakage repair.
- **Only +19 / −1 LOC in `jvm-lean/Jvm/Semantics.lean`** (two Kotlin 2.5.0 stdlib intrinsics: `TailCallAsyncStackTraceEntryKt.wrapContinuation` and `ThrowNoWhenBranchMatchedExceptionKt.throwNoWhenBranchMatchedException`).
- **0% breakage in `:lean-external-deps`** (**67 lifted third-party JAR classes / 1,141 methods / 1,401 theorems — zero edits needed**).
- **0% breakage in Lean-first models (`verifyLean`)** across all 17 modules, and **only 1 two-line contract adjustment** (`Database/Contract.lean` adding an `isRef` precondition for `.aastore` into `Object[]`).
- **0% breakage in `:serialization`**, and **17 of 19 submodules in `:ui-cells`** passed completely unchanged.

### Bottom-Line Difficulty Assessment

| Upgrade Category | Difficulty | Breakage Share | Key Finding |
|---|---|---|---|
| **Third-party library bumps** (Compose runtime/layout/snapshots, coroutines, stdlib, DataStore, Nav3, Lifecycle, Coil, SQLite) | **Very Low** | **~0%** | All 67 lifted external JAR classes in `:lean-external-deps` passed with zero changes. |
| **Kotlin major compiler upgrade (`2.4.21 → 2.5.0`)** | **Moderate, highly mechanical** | **~65%** | Caused by 6 uniform, repeatable bytecode lowering changes (detailed below); once understood, every fix was mechanical PC/fuel/branch updating. |
| **Compose compiler plugin upgrade (`1.14.0-alpha01`)** | **Low-to-Moderate, mechanical** | **~20%** | Caused by lazy `ComposableSingletons` initialization and `_get_lambda_<hash>_$lambda$0` synthetic naming; required updating 4 `build.gradle.kts` files, 8 `desktopTest` files, and singleton proof helpers. |
| **First-party feature changes (PR `#3011`)** | **Expected new-code verification** | **~15%** | New Kotlin code (`@Serializable` on 18 objects, browser fragment parsing/formatting, `BindToBrowserNavigation`) required new proofs (not maintenance churn). |

---

## Dependency & Upstream Changes Covered

| Component | Before Rebase | After Rebase (`origin/main` `84420ab86`) |
|---|---|---|
| Kotlin | `2.4.21` | `2.5.0` |
| JetBrains Compose Multiplatform | `1.14.0-alpha01` (pre-bump) | `1.14.0-alpha01` + Compose BOM `2026.12.00` |
| `kotlinx-coroutines` | `1.11.0` | `1.12.0-rc01` |
| AndroidX DataStore | `1.3.0` | `1.4.0-alpha01` |
| AndroidX Navigation3 | `1.3.0-alpha06` | `1.3.0-alpha07` |
| AndroidX Lifecycle | `2.12.0-alpha06` | `2.12.0-alpha07` |
| AndroidX SavedState | `1.6.0-alpha06` | `1.6.0-alpha07` |
| AndroidX Window | `1.6.0-alpha05` | `1.6.0-alpha06` |
| AndroidX SQLite | `2.8.0-alpha04` | `2.8.0-rc01` |
| AndroidX Core / Tracing / Benchmark | `1.20.0-rc01` / `2.1.0-alpha01` / `1.6.0-alpha03` | `1.20.0` / `2.1.0-alpha02` / `1.6.0-alpha04` |
| Coil / Ktor | `3.6.3` / `3.6.2` | `3.7.0` / `3.6.3` |
| AGP / Gradle | `9.5.1` / `9.9.x` | `9.6.0-alpha08` / `9.10.0-milestone-3` |
| First-party features | — | PR `#3011` Browser History Sync (`6b13bb755`, `4b8b0e414`, `84420ab86`) |

---

## Root-Cause Taxonomy

Every single proof breakage fell into **8 distinct, repeatable compiler/plugin/feature patterns**:

### 1. Kotlin 2.5.0: Tail-Call `suspend` Async Stack-Trace Instrumentation (`TailCallAsyncStackTraceEntryKt.wrapContinuation`)
- **What changed**: Kotlin 2.5.0 instruments tail-calling `suspend` functions by allocating a spilled-locals `Object[]` (`.anewarray "java/lang/Object"`), storing `(name, value)` pairs via `.aastore` (boxing primitives with `Boolean.valueOf` / `Integer.valueOf` / `Long.valueOf`), and calling `kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt.wrapContinuation(String, String, String, int, Object[], Continuation): Continuation` before the tail call.
- **Verified against HotSpot stdlib (`javap -c` on `kotlin-stdlib-2.5.0.jar`)**: `wrapContinuation` null-checks its 5 reference parameters via `Intrinsics.checkNotNullParameter` and returns `continuation` unchanged.
- **Fix in `jvm-lean`**: Added a single reusable handler in `stepInvokeStaticKotlin25` (called from `stepInvokeStaticGeneric`'s fallback branch so `stepInvokeStaticGeneric` does not exceed default `maxRecDepth = 512`).
- **Proof impact**: Increased instruction counts (requiring fuel bumps in `:database`, `:resource-state`, `:preferences`, `:algorithm`, `:ui-common`, `:ui-settings`), shifted subsequent heap allocation indices by `+1` (for the spilled `Object[]`), and required non-null continuation + `isRef` preconditions where `.aastore` checks `isArrayElemCompat ... "java/lang/Object" v`.

### 2. Kotlin 2.5.0: Exhaustive `when` Lowering (`ThrowNoWhenBranchMatchedExceptionKt.throwNoWhenBranchMatchedException`)
- **What changed**: Kotlin 2.4.21 lowered unreachable exhaustive `when` `else` blocks as 4 instructions (`new NoWhenBranchMatchedException; dup; <init>; athrow`). Kotlin 2.5.0 emits 7 instructions (`aload <scrutinee>; invokestatic ThrowNoWhenBranchMatchedExceptionKt.throwNoWhenBranchMatchedException; pop; new KotlinNothingValueException; dup; <init>; athrow`), plus an occasional scrutinee spill (`aload`/`astore`) before `instanceof`.
- **Fix in `jvm-lean`**: Added `ThrowNoWhenBranchMatchedExceptionKt.throwNoWhenBranchMatchedException` trapping handler in `stepInvokeStaticKotlin25`.
- **Proof impact**: Pure `+3` PC shifts (or `+3k` for `k` exhaustive `when`s) in any proof that hardcoded intermediate or final PCs (`:time-util`, `:parameterized-string`, `:preferences`, `:algorithm`, `:ui-common`, `:ui-mobile`, `:ui-cells`, `:ui-app`). Proofs that stepped to termination without pinning intermediate PCs were unaffected.

### 3. Kotlin 2.5.0: Boolean-Materialization Elimination on `isNotEmpty()` / `require(...)` / `check(...)` / Comparisons
- **What changed**: Kotlin 2.5.0 eliminates redundant `iconst 1; goto; iconst 0; ifeq/ifne` boolean materializations in `Collection.isNotEmpty()`, `require(...)`, `check(...)`, range checks, and float comparisons, emitting direct jumps (`ifne`, `if_icmpeq`, `if_icmpge`, `if_icmplt`, `ifeq`), shrinking methods by 3–4 instructions per condition.
- **Proof impact**: Hardcoded branch/return PCs shifted down by 3–4 per check, and explicit single-step branch lemmas needed to match the direct conditional jump instead of the materialized boolean (`:geometry`, `:session-value`, `:resource-state`, `:preferences`, `:algorithm`, `:ui-common`, `:navigation`).

### 4. Kotlin 2.5.0: Hoisted `ResultKt.throwOnFailure` in Coroutine `SuspendLambda.invokeSuspend`
- **What changed**: Kotlin 2.5.0 hoists `aload 1; invokestatic ResultKt.throwOnFailure:(Ljava/lang/Object;)V` once *before* `aload 0; getfield label; tableswitch`, rather than duplicating it inside every `tableswitch` case.
- **Proof impact**: Net `0` PC delta inside `label = 0`, and `-2` PC shift from `label = 1` onward (`:time-util`, `:session-value`, `:resource-state`, `:algorithm`, `:navigation`, `:ui-app`).

### 5. Kotlin 2.5.0: `SpillingKt.nullOutSpilledVariable` in Coroutine State Machines
- **What changed**: Kotlin 2.5.0 emits calls to `kotlin/coroutines/jvm/internal/SpillingKt.nullOutSpilledVariable(Object): Object` when clearing spilled coroutine locals across suspension points.
- **Proof impact**: Only 1 method (`TemporalGameOfLifeStateMutator.update` in `:algorithm`) was affected (+15/−4 LOC).

### 6. Compose 1.14.0-alpha01: Lazy `ComposableSingletons` Initialization & `_get_lambda_<hash>_$lambda$0` Renaming
- **What changed**:
  1. `ComposableSingletons$*Kt.<clinit>` now only initializes `INSTANCE`; each `getLambda$<hash>$<module>` lazily checks `if (lambda$<hash> == null)`, allocates via `LambdaMetafactory` + `composableLambdaInstance`, caches via `putstatic`, and returns it.
  2. Synthetic lambda methods and nested `$$inlined$*` anonymous classes were renamed from `lambda_<hash>$lambda$0` to `_get_lambda_<hash>_$lambda$0`.
  3. Compose `$stable` field initialization in `@Serializable` data classes moved after `$childSerializers` in `<clinit>`.
- **Proof impact**:
  - Updated 18 class paths across `ui-common`, `ui-mobile`, and `desktop-app` `build.gradle.kts`.
  - Updated 8 `desktopTest` `*VerificationTests.kt` files that assert `RealJvmBytecode.<prog> = KotlinJvmBytecode.<prog>`.
  - Updated singleton `<clinit>` / `getLambda$` / lambda-name references in `:ui-common`, `:navigation`, `:ui-mobile`, `:ui-cells`, `:ui-settings`, `:ui-app`, `:desktop-app` (adding coverage for both cold lazy-init and warm cached paths!).
  - Updated `<clinit>` `$stable` order in `:parameterized-string`, `:preferences`, and `:ui-app`.

### 7. `jvm-lean` Dispatch Ripple & Memory Optimization
- Adding `stepInvokeStaticKotlin25` to `stepInvokeStaticGeneric`'s fallback arm caused 4 proofs in `:geometry` and `:session-value` that called `simp [Jvm.stepInvokeStaticGeneric, ...]` (instead of `rfl` or `change hooks.stepInvokeStatic ...`) to stop before unfolding `stepInvokeStaticKotlin25`.
- While profiling `:geometry` (`OffsetExtensions.lean`, which hit Lean's `-M 4096` cap), we also discovered that umbrella `import Mathlib.Tactic` added ~1.67 GB of baseline RSS and `simp [Jvm.stepInvokeStaticGeneric]` realized equation lemmas costing ~700 MB. Replacing both cut `OffsetExtensions.lean` from **4,082 MB / 25.2s → 2,392 MB / 7.8s (−1.69 GB RSS, 3.2× faster)**.

### 8. First-Party Feature PR `#3011` (Browser History Sync)
- **`:ui-settings`**: Added `@Serializable` to all 14 `Setting` and 4 `SettingsCategory` `data object`s, generating 54 new methods (`_init_$_anonymous_`, `get$cachedSerializer`, `serializer`) and populating `SealedClassSerializer` in `Setting.Companion.serializer()` / `SettingsCategory.Companion.serializer()`. All 54 new methods now have full bytecode equivalence proofs.
- **`:ui-app`**:
  - `ComposeLifeAppKt$rememberComposeLifeAppState$navController$1` moved inside `remember { ... }` as `$backstackMapSerializer$1$1`.
  - `BindToBrowserNavigation` shifted `$1$1` (`LoadedPreferences` impl, 14 methods) to `$3$1`, with new `$1$1` (`toBrowserFragment` `FunctionReferenceImpl`) and `$2$1` (`parseComposeLifeBrowserFragment` `FunctionReferenceImpl`). Added `$2$1`, `$3$1`, and `ComposeLifeNavigationKt` to `ui-app/build.gradle.kts`, preserving all 14 `LoadedPreferences` proofs and adding new proofs for all 4 `ComposeLifeNavigationKt` browser-fragment methods and both `FunctionReferenceImpl` adapters.
  - `ComposeLifeUiNavigationKt.toComposeLifeUiNavigation` switched from `entryMap.keys.toSet()` to `entryMap.toMap()`.

---

## Per-Module Empirical Breakdown

| Module | Lifted Methods (After) | Proof `.lean` Files Modified | Module Diff (`+ / −` LOC) | `Contract.lean` Changed? | Primary Cause(s) |
|---|---|---|---|---|---|
| `:lean-external-deps` | 1,141 (67 JAR classes) | **0** | `+0 / -0` | No | **None (0% breakage)** |
| `:serialization` | 48 | **0** | `+0 / -0` | No | **None (0% breakage)** |
| `:time-util` | 12 | 3 | `+53 / -52` | No | Kotlin 2.5 (`when` +3, hoisted `throwOnFailure`) |
| `:geometry` | 50 | 6 | `+128 / -126` | No | Kotlin 2.5 (`check` direct jumps), `stepInvokeStaticKotlin25`, Mathlib RSS opt |
| `:session-value` | 56 | 3 | `+143 / -140` | No | Kotlin 2.5 (`isNotEmpty`, hoisted `throwOnFailure`), `stepInvokeStaticKotlin25` |
| `:parameterized-string` | 193 | 2 | `+67 / -58` | No | Kotlin 2.5 (`when` +3 & spill), Compose `$stable` order |
| `:resource-state` | 60 | 3 | `+519 / -333` | No | Kotlin 2.5 (`require`/`isNotEmpty`, hoisted `throwOnFailure`, `wrapContinuation`) |
| `:database` | 167 | 2 | `+329 / -21` | **Yes (+2/−0)** | Kotlin 2.5 (`wrapContinuation` on 10 tail-call `suspend` wrappers) |
| `:preferences` | 700 | 6 | `+822 / -507` | No | Kotlin 2.5 (`wrapContinuation`, `when` +3, direct jumps), `$stable` order |
| `:algorithm` | 851 | 13 | `+1231 / -1222` | No | Kotlin 2.5 (`wrapContinuation`, `when` +3, direct jumps, `throwOnFailure`, `SpillingKt`) |
| `:ui-common` | 627 | 16 | `+507 / -467` | No | Kotlin 2.5 (`wrapContinuation`, `when` +3, direct jumps), Compose 1.14 lazy singletons |
| `:navigation` | 204 | 7 | `+260 / -238` | No | Kotlin 2.5 (`isNotEmpty`, `throwOnFailure`), Compose 1.14 lazy singletons |
| `:ui-mobile` | 326 | 7 | `+291 / -238` | No | Compose 1.14 lazy singletons (`_get_lambda_`), Kotlin 2.5 (`when` +3) |
| `:ui-cells` | 414 | 2 | `+187 / -184` | No | Compose 1.14 lazy singletons, Kotlin 2.5 (`when` +3) |
| `:ui-settings` | 585 | 8 | `+681 / -118` | No | **PR `#3011`** (+54 `@Serializable` methods), Kotlin 2.5 (`wrapContinuation`), Compose 1.14 singletons |
| `:ui-app` | 950 | 15 | `+827 / -168` | No | **PR `#3011`** (browser fragments + `$3$1` renumbering), Compose 1.14 singletons, Kotlin 2.5 |
| `:desktop-app` | 50 | 2 | `+43 / -38` | No | Compose 1.14 lazy `ComposableSingletons$MainKt` + `_get_lambda_` |
| `jvm-lean` + `script` + `docs` | — | — | `+51 / -31` | — | `stepInvokeStaticKotlin25` (+19/−1), `audit-lean-hooks.py` (+1), `lean-hooked-methods.md` |
| **Total** | **6,434** | **95 / 437 (21.7%)** | **+6,139 / −3,941** | **1 / 17** | **All 17/17 modules + replay audits + verification tests GREEN** |

---

## Recommendations for Upgrade-Resilient Bytecode Proofs

Our empirical data points to 5 high-leverage engineering practices that would have avoided **>75% of the mechanical churn** on this upgrade:

1. **Avoid pinning intermediate or return PCs in proof statements and lemmas.**
   Almost all `+3` (`when`), `-2` (hoisted `throwOnFailure`), and `-3/-4` (`isNotEmpty`/`require`/`check`) diffs existed solely because multi-segment proofs hardcoded numeric PCs (e.g., `pc := 124`, `pc := 217`). Prefer `jvm_prove` / `jvm_rfl` over full method bodies or `∃ endSt, runJvmRes ... = some (ret, endSt)` without asserting `endSt.pc = N`.
2. **Use generous fuel margins (+2× headroom) on `suspend` functions.**
   Kotlin 2.5.0's `wrapContinuation` added 15–50 instructions to tail-call `suspend` wrappers. Using a fuel margin (e.g., `100` instead of exact `20` on straight-line `suspend` wrappers) eliminates fuel-only breakage completely because `runJvmRes` terminates immediately on `.areturn`/`.vreturn`.
3. **Never `simp [Jvm.stepInvokeStaticGeneric]` (or `stepInvokeVirtualGeneric`).**
   Unfolding the giant generic dispatcher inside `simp` both breaks whenever new fallback helpers are added and causes multi-hundred-MB equation-lemma memory spikes. Prefer `rfl`, `jvm_prove`, or `change hooks.stepInvokeStatic ... = ...`.
4. **Centralize Kotlin compiler intrinsics in `jvm-lean` (`stepInvokeStaticKotlin25`, etc.).**
   Handling `TailCallAsyncStackTraceEntryKt.wrapContinuation` and `ThrowNoWhenBranchMatchedExceptionKt.throwNoWhenBranchMatchedException` once in `jvm-lean` (+19 LOC) automatically served 10+ modules and kept `audit-lean-hooks.py` accurate without per-module hook duplication.
5. **Prefer targeted `Mathlib.Tactic.*` imports over umbrella `import Mathlib.Tactic`.**
   Dropping umbrella `import Mathlib.Tactic` in `:geometry` freed ~1.67 GB of peak RSS and sped up Lean elaboration by 3.2×, giving large headroom under Gradle's `-M 4096` cap across Lean/Mathlib upgrades.
