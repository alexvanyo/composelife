# Lean JVM Verification Burndown: Next Steps Report

This report inventories what remains in ComposeLife's Lean JVM hooked-methods boundary after **Wave 8B** (`project-unverified = 32` across 19 classes, down **93.0%** from 455; `project-closed-world = 99` across 47 types; `dependency-verified = 352`; `jvm-lean` generic semantics = **409**; **931** lifted classes total including **67 external JAR classes / 1,141 programs / 1,401 theorems** in `:lean-external-deps`, now with first-class `#audit_jvm_equiv_axioms` + `LeanReplayAuditor` SC-DRF multithreaded audit support; `11 / 17` modules at **0** `project-unverified`), and lays out a concrete, sequenced engineering plan to continue burning down both first-party and third-party hooks.

---

## 1. Current State After Wave 8B

| Metric | After Wave 8A | After Wave 8B | Delta |
|---|---:|---:|---:|
| **Lifted & verified classes** | 926 | **931** | **+5 SC-DRF external JARs** |
| **Self-lifted calls (verified in-module)** | 3,439 | **3,489** | **+50** |
| **`jvm-lean` generic semantics** | 408 | **409** | **+1** |
| **`project-unverified` (primary target)** | 32 (29 uniq, 19 cls) | **32 (29 uniq, 19 cls)** | 0 (−93.0% from 455) |
| **`project-closed-world` (guarded in `:desktop-app`)** | 99 (47 types) | **99 (47 types)** | 0 |
| **`project-cross-module` (verified upstream)** | 184 | **184** | 0 |
| **`dependency-verified` (lifted JAR upstream)** | 352 (150 uniq) | **352 (150 uniq)** | 0 |
| **`external-runtime`** | 2,030 | **2,077** | +47 *(new leaf runtime calls inside 5 newly lifted synchronized/CAS external JARs in `:lean-external-deps`)* |

Per-module `project-unverified` remaining (**11 / 17 modules are at 0**):
- `:ui-app`: **17** | `:desktop-app`: **10** | `:ui-mobile`: **2** | `:ui-common`: **1** | `:ui-settings`: **1** | `:ui-cells`: **1**

### Wave 8B Highlights (Completed)
- **First-class SC-DRF multithreaded audit (`jvm-lean/Jvm/Audit.lean` + `LeanReplayAuditor`)**: Extended `resolveJvmExecKind`, `directExecHandlersModeM`, and `conclusionProvesExecOfM` with fail-closed `.mtStepped` support for `Jvm.Concurrency.runMtSchedule` / `runMtBursts` (verifying non-empty schedule/bursts, PC-0 `.running` thread matching exact lifted `*_prog` and companion `*_handlers` or `wrapSynchronizedInstanceMethod`, and concrete `.stepped _` outcome). Verified against `LeanVerificationAuditTests` and full `LeanReplayAuditor` kernel replay.
- **`:lean-external-deps` (`allowConcurrency = true`, 62 → 67 classes, 1,062 → 1,141 programs, 1,401 theorems)**: Promoted **5 core concurrent external JAR classes** (+79 methods, 3,462 JVM instructions, 4 exception handler tables):
  - **`ScDrfLazyAndMutexImplEquiv.lean` (29 methods + 2 handler tables)**: `kotlin.SynchronizedLazyImpl` (2-thread DCL contention/blocking, single-init race-freedom, volatile fast path, and exception-table `monitorexit` release) and `kotlinx.coroutines.sync.MutexImpl` (lock-free CAS race, unlock→tryLock handoff, spin-retry across `NO_OWNER`, `lockSuspend` catch-handler cleanup).
  - **`ScDrfComposeSnapshotsEquiv.lean` (50 methods + 2 handler tables)**: `androidx.compose.runtime.SnapshotMutableIntStateImpl` and `SnapshotMutableStateImpl` (2-thread monitor-protected snapshot writes, contention blocking, no-op equality short-circuit, and exception-table `monitorexit` cleanup) plus `androidx.compose.runtime.snapshots.SnapshotIdSet` (full 20-method persistent bitset algebra).

### Wave 8A Highlights (Completed)
- **`:lean-external-deps` (34 → 62 classes, 516 → 1,062 verified programs, 1,254 theorems)**: Promoted **28 pure external JAR classes** (+546 methods, 6,961 JVM instructions), retiring **64** downstream `external-runtime` call sites (`dependency-verified`: **288 → 352**):
  - **`ComposeOffsetVelocityColorCompanionEquiv.lean` (95 methods)**: `Offset`, `Velocity`, `Velocity$Companion`, `VelocityKt`, `Color$Companion` (exercising bit-exact Wave 7 `Jvm.frem32` in `Offset.rem`, `Velocity.rem`, `Color$Companion.hsvToRgbComponent`/`hslToRgbComponent`).
  - **`KotlinMathLazyResultStateMutexEquiv.lean` (167 methods + 3 exception handler tables)**: `MathKt`, `MathKt__MathJVMKt`, `InitializedLazyImpl`, `LazyKt`, `LazyKt__LazyJVMKt`, `SafePublicationLazyImpl`, `Result`, `Result$Failure`, `KotlinNothingValueException`, `NotImplementedError`, `StateObjectImpl` (inductive lock-free CAS retry loop proof), `MutexKt` (`withLock` normal + exception `finally`-unlock paths across all 3 lifted handler tables).
  - **`KotlinUnsignedAndComparisonsEquiv.lean` (185 methods)**: `UInt`, `ULong`, `UnsignedKt`, `ComparisonsKt`, `ComparisonsKt__ComparisonsKt` (including inductive loop invariant for `compareValuesByImpl`).
  - **`ComposeLayoutMeasureAndModifiersEquiv.lean` (99 methods)**: Real Compose Foundation layout measure policies & modifier nodes — `RowColumnMeasurePolicyKt` (579-instruction weighted + unweighted Row/Column measure algorithm), `BoxMeasurePolicy`, `RowMeasurePolicy`, `ColumnMeasurePolicy`, `PaddingNode`, and `SizeNode`.

### Wave 7 Highlights (Completed)
- **Bit-exact IEEE 754 `frem` / `drem` opcodes (`jvm-lean` + `script/jvm-bytecode2lean.py`)**: Added kernel-reducible `frem32` / `drem64` operational semantics matching HotSpot `fmodf`/`fmod` (verified against HotSpot in `JvmSemanticsDifferentialTests`), immediately unblocking `Offset`, `Velocity*`, and `Color$Companion` lifting.
- **Pure `java/lang/*` generic semantics (`jvm-lean/Jvm/Semantics.lean` + `audit-lean-hooks.py` parser fix)**: Added HotSpot-differential-tested generic handlers for `Object.<init>`, `String.{hashCode,equals}`, `Float.{isNaN,hashCode,compare}`, `Double.{doubleToRawLongBits,isNaN,hashCode,compare}`, `Math.{abs(F),min(II),min(FF),max(FF)}`, `Integer/Boolean/Character.hashCode`, `Long.{bitCount,numberOfTrailingZeros}`, and `RuntimeException`/`UnsupportedOperationException.<init>`, and anchored `parse_jvm_lean_generic_handlers` so inner `StringBuilder` wildcards no longer hide `append`/`toString` (**66 → 101** generic handlers; **−95** `external-runtime` sites across all 17 modules).
- **Gradle `allowConcurrency` + fresh `Jvm` build hygiene (`build-logic`)**: Wired `lean.allowConcurrency` into `LeanConventionPlugin` / `VerifyLeanJvmBytecodeTask` (`--allow-concurrency`), and ensured `VerifyLeanJvmBytecodeTask` runs `lake build --wfail Jvm` before compiling bytecode proofs so optional `Jvm.Coroutines` / `Jvm.Concurrency` oleans never go stale.

### Wave 6 Highlights (Completed)
- **`:ui-common` (4 → 1 `project-unverified`, +22 classes)**: Lifted & proved the complete `SizeAnimationModifier*` (6 classes, 61 methods) and `AnchoredDraggable2DNode` / `DragGestureNode` / `DragEvent*` (16 classes, 98 methods + exception handlers) closures including `Jvm.Coroutines` cancellation proofs. Only `AnimatedContentKt` remains in `:ui-common`.
- **`:ui-mobile` (3 → 2 `project-unverified`) & `:ui-settings` (2 → 1 `project-unverified`, +29 classes)**: Lifted & proved the full `ListDetailPaneScaffoldKt*` / `ComposableSingletons$ListDetailPaneScaffoldKt*` (including 14 `$$inlined$animateDp`/`animateFloat` classes, 3,221-instruction transition lambda + exception handlers, `ListDetailPaneScaffold_desktopKt`, `LocalBackgroundColorKt*`, `ListAndDetailLayoutTypes*`, 132 methods total).
- **`:ui-app` (19 → 17 `project-unverified`, +8 classes)**: Lifted & proved the full `DeserializationInfoPaneKt*` (5 classes) and `CellUniverseInfoCardKt*` / `CellUniverseInfoItemStateKt` (3 classes, 54 methods total).
- **`:desktop-app` `ClosedWorld.lean` (46 → 47 types)**: Closed `com/alexvanyo/composelife/model/DeserializationResult` (`Successful`, `Unsuccessful`, both verified in `:algorithm`).

---

## 2. Classification of the Remaining 39 `project-unverified` Call Sites

Every remaining first-party hook falls into one of **five distinct structural categories**:

### Category A — Metro DI Graphs & Generated Composable Callables (**15 sites**)
- **DI Graph interfaces/factories (`:desktop-app` 7, `:ui-mobile` 1):**
  - `DesktopApplicationGraph` (`close`, `getAppUpdatables`) & `DesktopApplicationGraph$Factory.create`
  - `DesktopUiGraph` (`close`, `getComposeLifeAppUi`, `getUiUpdatables`) & `DesktopUiGraph$Factory.create`
  - `ComposeLifePreferencesProvider.getComposeLifePreferences`
- **Metro `__GENERATED__CALLABLES__Kt` Composable wrappers (`:ui-app` 6, `:desktop-app` 1, `:ui-settings` 1):**
  - `ui/app/__GENERATED__CALLABLES__Kt` (`ComposeLifeAppUi`, `CellUniversePane`, `ComposeLifeAppUiWithLoadedPreferences`, `InteractiveCellUniverse`)
  - `ui/app/action/__GENERATED__CALLABLES__Kt` (`CellUniverseActionCard`)
  - `ui/app/component/__GENERATED__CALLABLES__Kt` (`GameOfLifeProgressIndicator`)
  - `ui/settings/__GENERATED__CALLABLES__Kt` (`FullscreenSettingsDetailPane`)
- **Why not lifted yet (NOT a technical blocker):** All Metro-generated classes lift 100% cleanly under `jvm-bytecode2lean.py --strict --allow-concurrency`. The bottleneck is **graph-root fanout**: lifting `DesktopApplicationGraph$Impl` (1,260 instrs) immediately pulls in **44 unverified `$MetroFactory` / `Bindings` classes** across the repo plus **20 `dev.zacsweers.metro.internal.*` calls** (`DoubleCheck`, `GraphLifecycleState`, `ProviderKt`).
- **How to burn down cleanly:**
  1. Promote `dev.zacsweers.metro.internal.DoubleCheck` (standard double-checked locking — identical SC-DRF pattern to `SynchronizedLazyImpl`) and `GraphLifecycleState` into `:lean-external-deps` once `allowConcurrency` is wired into `LeanConventionPlugin`.
  2. Write a reusable Lean tactic (`prove_metro_factory`) that discharges boilerplate 30–65 instruction `$MetroFactory` / `$MetroFactory$Companion` classes in one line per class.
  3. Lift leaf `$MetroFactory` classes bottom-up in their owning modules, then lift `DesktopApplicationGraph$Impl` + `DesktopUiGraphImpl` and close `DesktopApplicationGraph` / `DesktopUiGraph` in `ClosedWorld.lean`.

### Category B — Closed-World Interface + `suspend` Closures (**7 sites**)
- `:ui-app` (2): `CellStateRepository` (`autosaveCellState`, `getAutosavedCellState`)
  - Only **1 concrete production implementation** (`:data` `CellStateRepositoryImpl`, 22 methods / 655 instrs, already lifts cleanly!).
  - **Action:** Add Lean bytecode verification to `:data` (or lift `CellStateRepositoryImpl` into `:ui-app`/`:data`), verify its `suspend` methods with `Jvm.Coroutines`, and close `CellStateRepository` in `ClosedWorld.lean`.
- `:desktop-app` (2): `ComposableSingletons$MainKt$lambda$-1161379260$1$2$1$1$1$1` & `$1$3$1$1$2$1$1$1$1` (5 methods / 64 instrs each!)
  - Both ONLY call `com.alexvanyo.composelife.updatable.Updatable.update`.
  - **Action:** Audit all `Updatable` implementations on `:desktop-app`'s classpath (`PowerableUpdatable` + app/UI updatables), close `Updatable` in `ClosedWorld.lean`, and lift both 64-instruction lambdas.
- `:ui-app` (2): `InteractiveCellUniverseStateKt$...$onCopy$1` (91 instrs) & `$onPaste$1` (94 instrs)
  - `$onCopy$1` calls `ClipboardReaderWriter.setText`; `$onPaste$1` calls `ClipboardCellStateParser_nonAndroidKt.parseCellState` → `ClipboardReader.getText` + `CellStateParserKt.parseCellState`.
  - **Action:** Close `ClipboardReader` / `ClipboardReaderWriter` in `ClosedWorld.lean` (desktop has a single concrete implementation) and lift `ClipboardCellStateParser_nonAndroidKt` + both lambdas.
- `:ui-app` (1): `CellWindowKt.getSelectedCellState` (in `:ui-cells`, 1002 instrs total in `CellWindowKt.class`, calls 7 `CellWindowUiState` constructors/defaults).
  - **Action:** Lift `CellWindowUiState` subtypes + `CellWindowKt` in `:ui-cells` (requires also closing `CellWindowImpl` generated callable, or refactoring only if desired — keep production code untouched and lift the whole `CellWindow` cluster together).

### Category C — Modifier / Drag Gesture Sub-Closures (**3 sites**)
- `:ui-common` (3): `AnchoredDraggable2DNode` (`<init>`, `update`, 11 methods / 129 instrs) and `SizeAnimationModifierElement` (`<init>`, 17 methods / 202 instrs).
- **Fanout:** `AnchoredDraggable2DNode` pulls in `DragGestureNode` (29 methods) + `DragEvent` subtypes + 2 suspend lambdas; `SizeAnimationModifierElement` pulls in `SizeAnimationModifierNode` (15 methods) + `LayoutModifierNodeWithPassThroughIntrinsics` + `AnimData`.
- **Action:** Two self-contained waves in `:ui-common` (each ~5–7 classes, 100% pure Kotlin + `Jvm.Coroutines`, zero cross-module impact) drop `:ui-common` from **4 → 1** (leaving only `AnimatedContentKt`).

### Category D — Remaining Medium State-Holder / Overlay Helpers (**5 sites**)
- `:ui-app` (4): `InteractiveCellUniverseStateKt` (`access$...$lambda$4`, `lambda$18`, `setIsActionCardExpanded`, `setIsInfoCardExpanded`).
  - These 4 static accessors live inside `InteractiveCellUniverseStateKt.class` alongside the full `rememberInteractiveCellUniverseState` composable. Lifting `InteractiveCellUniverseStateKt.class` requires proving all methods of that file (medium fanout).
- `:ui-cells` (1): `SelectionOverlayKt.isDraggingOrAnimating` — the **LAST remaining `project-unverified` site in `:ui-cells`**!
  - Lives inside `SelectionOverlayKt.class` (19 methods / 2,393 instrs, calling `FixedSelectingBoxOverlayKt`, `TransientSelectingBoxOverlayKt`, `CellStateDragAndDropKt`, `CellStateDropStateKt`).
  - **Action:** Lift the `SelectionOverlay` cluster as a dedicated `:ui-cells` wave to take `:ui-cells` to **0**!

### Category E — Large Multi-Slot Composable Orchestrators (**9 sites across 5 classes**)
- `AnimatedContentKt.AnimatedContent` (`:ui-app`, `:ui-common`, `:ui-mobile` — 3 sites)
- `ListDetailPaneScaffoldKt.ListDetailPaneScaffold` (`:ui-mobile`, `:ui-settings` — 2 sites; its measure/placement policy is already verified in [ListDetailLayoutBounds.lean](file:///home/xela/Projects/composelife/ui-mobile/lean/proofs/KotlinJvmEquiv/ListDetailLayoutBounds.lean))
- `NavDisplayKt.MaterialPredictiveNavDisplay` (`:ui-app` — 1 site)
- `DeserializationInfoPaneKt.DeserializationInfoPane` (`:ui-app` — 1 site)
- `CellUniverseInfoCardKt.CellUniverseInfoCard` (`:ui-app` — 1 site)
- **Action:** Verify these after Categories B–D using the modular `ComposeJvmSemantics` + `ComposeLayout` patterns established in `OverlayAndMeasurePolicies.lean` and `ListDetailLayoutBounds.lean`.

---

## 3. High-ROI `external-runtime` Burndown Plan (Next Waves)

Wave 5 proved that promoting real external JAR classes into `:lean-external-deps` pays dividends across all 17 modules at once (+43 `dependency-verified` sites in one wave). Four concrete infrastructure unlockers now open up **300+ more `external-runtime` call sites**:

### Unlock 1 — Add `frem` (1 JVM Opcode) to `jvm-lean` → **Immediately unlocks ~40 sites**
- **Blocker discovered empirically:** `androidx.compose.ui.geometry.Offset.class` (**33 sites**), `androidx.compose.ui.unit.Velocity.class` (**4 sites**), and `androidx.compose.ui.graphics.Color$Companion.class` (**3 sites**) ALL failed `--strict` lifting on **one single missing opcode**: `frem` (`0x72`, float remainder).
- **Action:** Add `frem` (and `drem` `0x73` for symmetry) to `Jvm/Instr.lean`, `Jvm/Semantics.lean`, `script/jvm-bytecode2lean.py`, and `JvmSemanticsDifferentialTests.kt` (batch any other `jvm-lean` opcode additions together since editing `Jvm/Instr.lean` triggers a one-time rebuild of all 17 modules), then promote `Offset`, `Velocity`, and `Color$Companion` into `:lean-external-deps`.

### Unlock 2 — Wire Optional `allowConcurrency` Flag into `LeanConventionPlugin` → **Unlocks ~60–80 SC-DRF sites**
- We already proved `SynchronizedLazyImpl`, `SafePublicationLazyImpl`, `StateObjectImpl`, `SnapshotMutableIntStateImpl`, `SnapshotIdSet`, `SnapshotKt`, `MutexImpl`, `SemaphoreAndMutexImpl`, and `SingleProcessCoordinator` under SC-DRF in [JvmConcurrencyScDrfTests.kt](file:///home/xela/Projects/composelife/lean-test-fixtures/src/jvmTest/kotlin/com/alexvanyo/composelife/lean/JvmConcurrencyScDrfTests.kt) and [JvmTier2ConcurrencyScDrfTests.kt](file:///home/xela/Projects/composelife/lean-test-fixtures/src/jvmTest/kotlin/com/alexvanyo/composelife/lean/JvmTier2ConcurrencyScDrfTests.kt).
- **Action:**
  1. Add `val allowConcurrency: Property<Boolean>` to `LeanExtension` in `build-logic/convention/src/main/kotlin/LeanConventionPlugin.kt` (passing `--allow-concurrency` to `script/jvm-bytecode2lean.py` and adding `Jvm.Concurrency` to `lakefile.toml` when enabled).
  2. Enable `allowConcurrency = true` on `:lean-external-deps` (or a dedicated `:lean-external-concurrency-deps` module so downstream pure modules don't even recompile!) and promote:
     - `kotlin/LazyKt__LazyJVMKt` + `SynchronizedLazyImpl` + `SafePublicationLazyImpl` (**13 sites**)
     - `androidx/compose/runtime/SnapshotStateKt__*` + `SnapshotMutableIntStateImpl` + `StateObjectImpl` + `SnapshotIdSet` + `SnapshotKt` (**31+ sites**)
     - `kotlinx/coroutines/sync/MutexImpl` + `SemaphoreAndMutexImpl` + `MutexKt` (**6 sites**)
     - `androidx/datastore/core/SingleProcessCoordinator` + `dev/zacsweers/metro/internal/DoubleCheck` + `GraphLifecycleState`.

### Unlock 3 — Promote Pure JDK / Kotlin Stdlib Helpers into `jvm-lean` Generic Semantics → **Unlocks ~120–160 sites**
Looking at the top remaining `external-runtime` call sites in [docs/lean-hooked-methods.md](file:///home/xela/Projects/composelife/docs/lean-hooked-methods.md):
- `java/lang/Object` (`equals`, `hashCode`, `toString`, `<init>` — **33 sites**), `java/lang/Float` (**20 sites**), `java/lang/Math` (**12 sites**), `java/lang/Double` (**11 sites**), `java/lang/String` (**10 sites**), `java/lang/Number` (**9 sites**) → centralize pure, HotSpot-differential-tested handlers in `jvm-lean/Jvm/Semantics.lean` (tested by `JvmSemanticsDifferentialTests.kt`) so `audit-lean-hooks.py` classifies them as `jvm-lean` generic across all 17 modules!
- `kotlin/ranges/RangesKt___RangesKt` (**13 sites**), `kotlin/math/MathKt__MathJVMKt` (**6 sites**), `kotlin/UInt` & `kotlin/ULong` (already `--strict`-clean!) → lift in `:lean-external-deps`.
- `kotlin/collections/CollectionsKt__*`, `MapsKt__*`, `SetsKt__*` (**82 sites**) → lift the pure core collection helpers used by ComposeLife (`listOf`, `mapOf`, `setOf`, `plus`, `minus`, `map`, `filter`, `fold`) into `:lean-external-deps`.

### Unlock 4 — Future Refinement: Lift the Compose Layout Coordinator & Modifier Layer
To progressively shrink the layout modeling boundary in [ComposeLayout.lean](file:///home/xela/Projects/composelife/compose-jvm-lean/ComposeLayout.lean) (empirically verified to lift cleanly under `--strict --allow-concurrency` against Compose Desktop `1.14.0-alpha01`):
1. **Phase A — Pure Measure & Layout Modifier Layer (~2,500–4,000 instrs, High ROI):**
   - Lift `RowColumnMeasurePolicyKt` (2m, 606 instrs), `BoxMeasurePolicy` (16m), `RowMeasurePolicy` (21m), `ColumnMeasurePolicy` (21m), `PaddingNode` (19m, 426 instrs), `SizeNode` (20m, 550 instrs), `FillNode`, `OffsetNode`, and `WrapContentNode` into `:lean-external-deps`.
   - Eliminates virtually all layout-math approximations for `Box`/`Row`/`Column`/`padding`/`size`/`offset` without pulling in `Owner` or `SnapshotStateObserver`.
2. **Phase B — Full Compose `LayoutNode` / `NodeCoordinator` Engine (~30k–50k instrs, Long-Term Refinement):**
   - Lift `LayoutNode` (197m, 5,196 instrs), `NodeCoordinator` (136m, 6,572 instrs), `MeasurePassDelegate` (82m, 2,542 instrs), `LayoutNodeLayoutDelegate` (54m, 642 instrs), `InnerNodeCoordinator` (19m, 443 instrs), and their transitive closure (`NodeChain`, `LayoutModifierNodeCoordinator`, `MeasureAndLayoutDelegate`, `HitTestResult`, `LookaheadPassDelegate`).
   - Requires symbolic `Float32`/4×4-matrix lemmas and automated tactic support to absorb Compose BOM upgrades cleanly.
3. **Text Shaping Boundary (Native C++ HarfBuzz / SkParagraph):**
   - `org.jetbrains.skia.paragraph.Paragraph` (30m) and `ParagraphBuilder` (7m) are thin JNI wrappers over native C++ (`libskiko` → SkParagraph + HarfBuzz + ICU + FreeType + OS `.ttf`/`.otf` fonts), so no HarfBuzz JVM bytecode exists.
   - Pair `ComposeJvm.Layout.ValidTextMetrics` with a **headless Skiko `ParagraphBuilder` / `Paragraph.layout()` differential test** in `:lean-test-fixtures` (mirroring [LeanDisplayDifferentialTests.kt](file:///home/xela/Projects/composelife/lean-test-fixtures/src/jvmTest/kotlin/com/alexvanyo/composelife/lean/LeanDisplayDifferentialTests.kt)) to empirically validate that ComposeLife's concrete UI strings and font scales satisfy the Lean layout preconditions.

---

## 4. Recommended Execution Order (Next 5 Waves)

| Wave | Scope | Expected Burndown Impact | Effort |
|---|---|---|---:|
| **Wave 6 (Done)** | **UI Modifier/Gesture & Scaffold/Pane Closures**: `SizeAnimationModifier*` + `AnchoredDraggable2DNode`/`DragGestureNode` (`:ui-common`), full `ListDetailPaneScaffold*` (`:ui-mobile`), `DeserializationInfoPane*` + `CellUniverseInfoCard*` (`:ui-app`), `DeserializationResult` closed-world (`:desktop-app`) | `project-unverified`: **39 → 32** (**−93.0%** from 455; `:ui-common` → 1, `:ui-mobile` → 2, `:ui-settings` → 1, `:ui-app` → 17); **+59 lifted classes** | Done |
| **Wave 7 (Done)** | **Batched `jvm-lean` Semantics Upgrade (`frem`/`drem` + pure `Object`/`Float`/`Double`/`Integer`/`Boolean`/`Character`/`Long`/`Math`/`String` generics + `audit-lean-hooks.py` parser fix) + `allowConcurrency` in `LeanConventionPlugin`** | `jvm-lean` generic: **295 → 390 (+95)**; `external-runtime`: **2,048 → 1,953 (−95)**; unlocks `Offset`/`Velocity`/`Color$Companion` & SC-DRF JAR promotion | Done |
| **Wave 8A (Done)** | **Promote 28 Unlocked Pure & Compose Layout Measure/Modifier JARs into `:lean-external-deps`** (`Offset`, `Velocity*`, `Color$Companion`, `MathKt*`, `UInt`/`ULong`/`UnsignedKt`, `ComparisonsKt*`, `Result*`, `LazyKt*`/`InitializedLazyImpl`/`SafePublicationLazyImpl`, `StateObjectImpl`, `MutexKt`, `RowColumnMeasurePolicyKt`, `Box`/`Row`/`ColumnMeasurePolicy`, `PaddingNode`, `SizeNode`) | **+64 `dependency-verified`** (`288 → 352`, 150 uniq); **+28 lifted external JARs** (1,062 verified programs in `:lean-external-deps`); closes pure Compose layout measure/modifier TCB | Done |
| **Wave 8B (Done)** | **SC-DRF Concurrency Audit (`Jvm/Audit.lean` `.mtStepped` support) + 5 Concurrent External JARs** (`SynchronizedLazyImpl`, `SnapshotMutableIntStateImpl`, `SnapshotMutableStateImpl`, `SnapshotIdSet`, `MutexImpl`) | First-class `#audit_jvm_equiv_axioms` + `LeanReplayAuditor` support for `monitorenter`/`monitorexit`/`ACC_SYNCHRONIZED` bytecode; **+5 SC-DRF JARs** (`1,141` verified programs / `1,401` theorems in `:lean-external-deps`) | Done |
| **Wave 9** | **Closed-World Interfaces (`CellStateRepository`, `Updatable`, `ClipboardReaderWriter`) + Metro DI Bottom-Up Automation + Remaining UI Clusters** (`prove_metro_factory` tactic → leaf `$MetroFactory`s → `DesktopApplicationGraph$Impl` / `DesktopUiGraphImpl`; `SelectionOverlayKt` to take `:ui-cells` → 0; `AnimatedContentKt`, `NavDisplayKt`) | `project-unverified`: **32 → < 10** (`:ui-cells` → 0, `:desktop-app` → 0) | High |
| **Wave 10 (Refinement)** | **Compose Coordinator Runtime (`LayoutNode` / `NodeCoordinator` / `MeasurePassDelegate`) + Headless Skiko `ParagraphBuilder` Text Differential Oracle** | Removes `LayoutNode`/`NodeCoordinator` modeling boundary and validates real SkParagraph/HarfBuzz text metrics | Very High |
