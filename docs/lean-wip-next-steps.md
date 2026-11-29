# Lean JVM Bytecode & `@Composable` Verification — WIP Handoff & Next Steps

This is a temporary WIP handoff document to resume work seamlessly on another machine.

## Current Branch State

- **Main WIP branch:** `wip/kotlin-bytecode-proofs-areas-1-10` (HEAD: `6e74cbed8` + this WIP commit)
  - Waves 1–4 of `@Composable` JVM bytecode verification are complete and 100% green (`verifyLeanJvmBytecode`, `detekt`, desktop `*VerificationTests`).
  - 4 rounds of adversarial security/soundness audits (`ef4ab949b`) are complete and green.
  - Wave 4 added 5 areas across 4 modules:
    1. `:ui-cells`: `TransientSelectingBoxOverlay` (`TransientSelectingBoxOverlayUi.lean`)
    2. `:ui-app`: `CellUniversePane` (`CellUniversePaneUi.lean`)
    3. `:ui-mobile`: `TextFieldDropdown` (`TextFieldDropdownUi.lean`)
    4. `:ui-settings`: `SettingUi` + `QuickAccessSetting.setting` (`SettingUi{Base,RoutesA,RoutesB,}.lean`)
    5. `:ui-settings`: `CellShapeConfigUi` (`CellShapeConfigUi.lean`)
  - Shared zero-TCB infrastructure added in `compose-jvm-lean/ComposeJvmSemantics.lean`:
    - `runJvmResClean` / `runComposeUiClean` (O(1) sequential stepping without `i2l`/`land` lookahead or `Decidable` `pc` check).
    - `FlatState` / `stepFlatChunk` + `runJvmRes_of_stepFlatChunk` + `mkComposeHooks_preservesLocals` (pure-data `List`-backed checkpointing for splitting large `@Composable` proofs under `-M 4096`).
    - Optional `userLambdaArity (pc : Nat) (bsmArg : String) : Option Nat` on `mkComposeHooks` to avoid Lean 4.34 kernel `String.beq` / `ByteArray` blowups on 350–1,290-byte `LambdaMetafactory` signatures.
- **TCB Reduction Phase 1 branch:** `origin/wip/tcb-reduction-phase-1` (commit `5ff1ebe90`, branched from `ef4ab949b`)
  - Implemented and 100% verified (`BUILD SUCCESSFUL` across `:lean-test-fixtures:check`, `:geometry`, `:preferences`, and all 5 UI modules' `verifyLeanJvmBytecode` + `*VerificationTests`):
    - **1.1 Pre-computed method arities:** `liftedDescArity` emitted by `script/jvm-bytecode2lean.py`, deleting `compose*Arity?` (139 LOC) and all 14 Wave 1–3 `*UserArity` tables.
    - **1.2 Deduplicated stdlib hooks:** `Long.hashCode` and `Float.{floatToRawIntBits,intBitsToFloat}` moved once into `jvm-lean/Jvm/Semantics.lean`.
    - **1.3 Promoted common Compose primitives:** `recomposeCalls`, `contentDesc`, `toggleState`, `recordRecompose`, `Composer.{start,end}MovableGroup`, `SemanticsPropertiesKt.{setContentDescription,setToggleableState}`, and kernel-reducible `materialIconName?`.
    - **1.4 Direct execution of already-lifted same-class helpers:** `evalLiftedStatic` replacing 4 hand-stubs (`shouldUseDarkTheme`, `computeImplementationType`, `ActionCardNavigationBar$lambda$0`, `SelectionHandle_FNF3uiM$lambda$0$0/$0$1`).
    - **1.5 Live classpath `(cls, method, arity)` signature auditor:** `JvmClasspathSignatureAuditor.kt` + `JvmClasspathSignatureAuditorTests.kt`, wired into `JvmBytecodeLeanVerifier.verifyBytecodeTheorem`.
  - Net impact: **−465 Lean + lifter TCB LOC** (Compose UI TCB **−537 LOC**).

---

## Immediate Next Steps

### Step 1: Merge TCB Reduction Phase 1 onto `wip/kotlin-bytecode-proofs-areas-1-10`
1. Merge `origin/wip/tcb-reduction-phase-1` into `wip/kotlin-bytecode-proofs-areas-1-10` (or cherry-pick `5ff1ebe90`):
   ```bash
   git checkout wip/kotlin-bytecode-proofs-areas-1-10
   git merge origin/wip/tcb-reduction-phase-1
   ```
2. Resolve the small conflicts in `compose-jvm-lean/ComposeJvmSemantics.lean` and `jvm-lean/Jvm/Semantics.lean`:
   - Keep **both** Phase 1's `descArity := liftedDescArity`, `materialIconName?`, `recordRecompose`, `evalLiftedStatic`, `startMovableGroup`/`endMovableGroup`, `SemanticsPropertiesKt` **and** Wave 4's `runJvmResClean`, `FlatState`/`stepFlatChunk`, `mkComposeHooks_preservesLocals`, `Alignment$Companion.{getStart,getCenterHorizontally}`, `Arrangement.getTop`, `ColumnKt.columnMeasurePolicy`, `.interactionSource` cast, `.lambda` `instanceof`, and `userLambdaArity`.
   - **Important Lean 4.34 kernel note (`-M 4096`):** When `script/jvm-bytecode2lean.py` emits `liftedDescArity`, matching 350–1,290-byte `LambdaMetafactory` `bsmArg` strings with `==` in Lean 4.34's kernel can blow up memory (`>4096 MB`). For `invokedynamic "LambdaMetafactory"` (or any `desc` > ~200 chars), either keep `userLambdaArity` by PC on `SettingUi`/`TextFieldDropdown` or have `jvm-bytecode2lean.py` emit `arity` directly / key `LambdaMetafactory` arities cleanly without 1,200-byte kernel `String.beq`.
3. Migrate the 5 Wave 4 files (`TransientSelectingBoxOverlayUi.lean`, `CellUniversePaneUi.lean`, `TextFieldDropdownUi.lean`, `SettingUi*.lean`, `CellShapeConfigUi.lean`) to use Phase 1's `descArity := liftedDescArity`, `ComposeHeap.recomposeCalls` / `recordRecompose`, `Jvm/Semantics.lean`'s `Float.*Bits`, and `ComposeJvmSemantics`'s `startMovableGroup`/`endMovableGroup` & `materialIconName?`.
4. Verify everything (including the new `JvmClasspathSignatureAuditor` on all Wave 4 hooks):
   ```bash
   ./gradlew :lean-test-fixtures:check \
     :ui-common:verifyLeanJvmBytecode :ui-mobile:verifyLeanJvmBytecode \
     :ui-cells:verifyLeanJvmBytecode :ui-app:verifyLeanJvmBytecode \
     :ui-settings:verifyLeanJvmBytecode \
     :ui-common:desktopTest :ui-mobile:desktopTest :ui-cells:desktopTest \
     :ui-app:desktopTest :ui-settings:desktopTest --tests "*VerificationTests"
   ```

### Step 2: TCB Reduction Phase 2 (Structural Wins, ~1,050 TCB LOC removed)
1. **2.1 Emit `liftedDirectSupers` & `liftedProgTable` in `script/jvm-bytecode2lean.py`:**
   - Parse `super_class`, `interfaces`, and `BootstrapMethods` from `javap -v`.
   - Auto-wire `liftedDirectSupers` into `isSubtypeOf`/`checkCast`/`instanceof` and `liftedProgTable` into `mkComposeHooks` to eliminate fragile hand-copied `Lam*Sig` strings, manual `userCheckCast`/`isSubtypeOf`, and `*ExecLeaf`/`*ExecMid` trampolines.
2. **2.2 Split `ComposeJvmSemantics.lean` + create `ComposeLifeUiHooks.lean`:**
   - Split `ComposeJvmSemantics.lean` into `ComposeUiModel.lean` (pure AST), `ComposeRuntimeSemantics.lean`, `ComposeMaterial3Boundary.lean`, and `ComposeCallSoundness.lean` (0 TCB).
   - Extract shared ComposeLife domain hooks (`ParameterizedString`, `LoadedComposeLifePreferences`, `$stable`) into a shared `ComposeLifeUiHooks.lean`.
3. **2.3 Compositional `@Composable` Verification via Proved Child Summaries:**
   - Prove generic substitution lemma `runJvmRes_compose_subst` in `ComposeCallSoundness.lean`.
   - Convert child composable stubs (`SelectingBox`, `SelectionHandle`, `LabeledSwitch`, `AnimatedVisibility`, `QuickAccessSettingHeader`, `TextFieldDropdown`, etc.) from trusted stubs to proved summaries discharged by their existing bytecode theorems.

### Step 3: TCB Reduction Phase 3 (Deep TCB Reduction & Mechanical Validation)
1. **3.1 Lift pure Compose value-class `.class` files** (`Dp`, `IntOffset`, `IntOffsetKt`, `IntRect`, `Offset`, `CornerRadius`, `Rect`, `Role`, `ToggleableStateKt`, `Color`) from desktop classpath JARs into a shared `ComposeValueClassesBytecode.lean` executed via `resolveProg`.
2. **3.2 Differential validation:**
   - Differential `runComposeUiTest` checks validating `ComposeMaterial3Boundary.lean` against real Compose Desktop semantics trees.
   - Differential JVM fuzzing of `Jvm/Semantics.lean` intrinsics.
3. **3.3 Enforce per-module TCB allowlist** in `LeanVerificationAudit.kt` forbidding re-stubbing anything already in `liftedProgTable` or `Jvm/Semantics.lean`.

### Step 4: Clean Up This Handoff Doc & Continue Wave 5
- Remove `docs/lean-wip-next-steps.md` once no longer needed.
- Continue expanding `@Composable` verification (Wave 5) and run another adversarial review round after Phase 2 lands.
