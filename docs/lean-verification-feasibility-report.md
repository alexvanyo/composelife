<!--
  Copyright 2026 The Android Open Source Project

  Licensed under the Apache License, Version 2.0 (the "License");
  you may not use this file except in compliance with the License.
  You may obtain a copy of the License at

       https://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS,
  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
  See the License for the specific language governing permissions and
  limitations under the License.
-->

# Formal Verification Feasibility Report: Coroutines, SC-DRF Multithreading, Compose Layout Bounds, and a "Lean Display" Pixel Space

This report synthesizes empirical results from ComposeLife's Lean 4 JVM bytecode verification stack (`jvm-lean`, `compose-jvm-lean`, `script/jvm-bytecode2lean.py`, and `LeanReplayAuditor` at `trustLevel := 0`) and evaluates the concrete engineering feasibility of four next-generation verification frontiers:

1. **Cooperative Coroutine Scheduling** (`jvm-lean/Jvm/Coroutines.lean` — implemented & verified)
2. **SC-DRF Multithreaded JVM Semantics for External Dependencies** (`jvm-lean/Jvm/Concurrency.lean` — prototyped & empirically tested against real `kotlin-stdlib` and `androidx.compose.runtime` JAR bytecode)
3. **Pure Compose Layout & Bounds Engine** (measuring and placing real lifted Compose layouts without pixel rendering)
4. **"Lean Display" Semantic Pixel-Reasoning Space** (mathematical framebuffer + SKSL/AGSL shader semantics for proving pixel-level rendering properties)

---

## 0. Current Verification Baseline

Following the Wave 1–4C hook burndown on branch `hook-burndown-in-project`:

| Metric | Before Burndown | Current | Change |
|---|---:|---:|---:|
| **`project-unverified` call sites** | 455 | **44** (26 classes) | **−90.3%** |
| Modules at **0** `project-unverified` | 2 / 17 | **11 / 17** (`:algorithm`, `:preferences`, `:database`, `:geometry`, `:lean-external-deps`, `:navigation`, `:parameterized-string`, `:resource-state`, `:serialization`, `:session-value`, `:time-util`) | +9 modules |
| Closed-world guarded interfaces & abstract classes (`ClosedWorld.lean`) | 0 | **46** (enforced live against `:desktop-app` runtime classpath by `JvmClosedWorldInterfaceAuditor`) | +46 types |
| Self-lifted verified call sites | ~1,400 | **2,969** | +112% |
| `jvm-lean` generic semantics call sites | ~240 | **283** | +18% |
| External runtime hooks (unique signatures) | — | **993** (1,842 call sites) | Primary next TCB frontier |

The remaining **44** `project-unverified` call sites fall cleanly into four high-fanout buckets:
- **Metro DI generated graph factories** (8 sites: `DesktopApplicationGraph*`, `DesktopUiGraph*`, `ComposeLifePreferencesProvider`)
- **DI-compiler `__GENERATED__CALLABLES__Kt` wrappers** (6 sites across `:desktop-app`, `:ui-app`, `:ui-settings`)
- **High-fanout multi-screen Compose UI composables** (22 sites: `AnimatedContentKt`, `ListDetailPaneScaffoldKt`, `NavDisplayKt`, `DeserializationInfoPaneKt`, `CellUniverseInfoCardKt`, `SelectionOverlayKt`, `CellWindowKt`, `InteractiveCellUniverseStateKt`)
- **Remaining repository/drag helpers** (8 sites: `CellStateRepository`, `AnchoredDraggable2DKt`/`Node`, `SizeAnimationModifierElement`, 2 `Updatable` launch lambdas)

---

## 1. Cooperative Coroutine Scheduler (`jvm-lean/Jvm/Coroutines.lean`)

### What Was Built & Verified
Kotlin compiles every `suspend` function and lambda into a JVM `ContinuationImpl` / `SuspendLambda` state machine (`label` field, spilled locals `L$0`/`I$0`, `ResultKt.throwOnFailure`, `IntrinsicsKt.getCOROUTINE_SUSPENDED`, and JVM `Code_attribute.exception_table` handlers for `try`/`catch`/`finally`).

`jvm-lean/Jvm/Coroutines.lean` models a **cooperative single-threaded coroutine scheduler** directly over lifted JVM bytecode and exception tables:
- **Shared mutable `JvmHeap`**, explicit task table (`CoroutineTask` with `contRef`, `status`, `pendingResume`, `cancelRequested`, and `parent?` for structured concurrency `Job` trees).
- **`coroThrowOnFailureHook`**: inspects the operand stack at `kotlin/ResultKt.throwOnFailure` and injects `Result.Failure(ex)` directly into `Jvm.runJvmResWithHandlers` so real lifted `try`/`catch`/`finally` handlers execute verbatim.
- **Proven meta-theorems** (`Jvm.Coroutines`): `cancelJobTree_marks_root`, `cancelJobTree_wakes_suspended_child`, `cancelJobTree_preserves_jvmHeap`, `runSchedule_append`, and `runSchedule_preserves_invariant`.
- **End-to-end verified test suite** (`JvmCoroutineSchedulerTests.kt`, matched against live HotSpot and replay-audited via `LeanReplayAuditor`):
  - Proves universally over `cancelPoint : Fin 3` (normal completion, cancel at suspension point 1, cancel at suspension point 2) that a real `kotlinc`-compiled 2-suspension-point `try`/`finally` coroutine ALWAYS restores `resource.lockCount = 0`.
  - Proves structured parent→child `cancelTree` wakes a suspended child with `CancellationException` and unwinds its lifted JVM `finally` block.
  - Proves two cooperatively interleaved coroutines sharing a heap counter preserve total sum across both interleavings (`A1→B1→A2→B2` and `A1→B1→B2→A2`) while faithfully distinguishing their return values (`112/115` vs `115/113`).

### Immediate High-Value Next Steps (High Feasibility — Days)
Because Wave 4A–4C already lifted ComposeLife's own `suspend` state machines AND their exception tables, `Jvm.Coroutines` can immediately prove whole-app cancellation/interleaving properties on production bytecode with **zero new `jvm-lean` infrastructure**:
1. **`OkioDiskPreferencesDataStore.update`** (`:preferences`, already lifted with exception table): prove mutex unlock under cancellation at every suspension point (`mutex.lock()` → `withContext(IO)` → `finally { mutex.unlock() }`).
2. **`TemporalGameOfLifeStateImpl.evolve`** (`:algorithm`, already lifted with 3 nested `finally` exception tables): prove that cancelling evolution at any step restores `seedCellState = cellState`, unlocks `evolveMutex`, and disposes Compose snapshots without applying partial mutations.
3. **`AnchoredDraggable2DState.anchoredDrag`** (`:ui-common`, already lifted with all 3 `try`/`finally` exception tables): prove that cancelling an in-flight drag or snapping concurrently always resets `dragTarget = null` and releases `dragMutex`.
4. **`DefaultComposeLifePreferences.update`** (`:preferences`, already lifted with snapshot `try`/`catch`/`finally`): prove snapshot `restoreCurrent` + `dispose` on cancellation/failure and atomic state publication on normal completion.

---

## 2. SC-DRF Multithreaded JVM Semantics (`jvm-lean/Jvm/Concurrency.lean`)

### Prototype Architecture & Empirical Proof Results
We extended the bytecode toolchain and `jvm-lean` with an **SC-DRF (Sequential Consistency for Data-Race-Free Programs)** multithreaded operational semantics:
- **Bytecode lifting (`script/jvm-bytecode2lean.py --allow-concurrency`)**: lifts `monitorenter` (`0xc2`), `monitorexit` (`0xc3`), and `ACC_SYNCHRONIZED` methods, and extracts exact `ACC_VOLATILE` (`0x0040`) and `ACC_FINAL` (`0x0010`) field metadata directly from binary `.class` files (`volatileFields`, `finalFields`, `synchronizedMethods`). Sequential lifting remains fail-closed by default.
- **Operational semantics (`jvm-lean/Jvm/Concurrency.lean`)**:
  - Per-instruction multithreaded interleaving (`stepMtThread`, `runMtSchedule`, `runMtBursts`) over a shared `JvmHeap`.
  - Reentrant object monitors `(owner, count)` with mutual exclusion (`.blocked tid addr`), `IllegalMonitorStateException` detection, and `monitorexit → monitorenter` vector-clock synchronization edges (JMM §17.4.4).
  - Automatic volatile acquire/release vector-clock edges for every field in `volatileFields`, plus `MtSyncHook` for atomic CAS (`AtomicReferenceFieldUpdater.compareAndSet`, `AtomicInt.get`/`compareAndSet`).
  - **Fail-closed vector-clock data-race detector**: every plain (non-volatile, non-final) field read/write checks happens-before against prior conflicting writes/reads and halts immediately with `MtStepOutcome.dataRace tid addr field` on any concurrent conflict.
  - **General meta-theorems**: `monitor_mutual_exclusion`, `vcGet_vcJoin_ge_left/right`, `syncEdge_establishes_happensBefore`, `runMtSchedule_preserves_invariant`.

#### Real External Dependency JAR Proofs (Verified End-to-End in `JvmConcurrencyScDrfTests.kt` + `LeanReplayAuditor`)
Using actual compiled `.class` files extracted straight from ComposeLife's runtime JARs (total compile + proof + replay time: **~5 seconds**):

| External JAR Class | Source Artifact | Concurrency Mechanism | Proven Properties (SC-DRF, `trustLevel := 0`) |
|---|---|---|---|
| `kotlin.SynchronizedLazyImpl` | `kotlin-stdlib-2.5.0.jar` | `@Volatile _value` + `final lock` + `monitorenter`/`monitorexit` + exception table + plain `initializer = null` | Contended `monitorenter` blocks Thread 1; 2-thread double-checked locking runs `initializer` **exactly once**, both threads return identical value, monitor unlocks (`monitors = []`), **0 data races**; exception in `initializer` unwinds `monitorexit` so Thread 1 never deadlocks |
| `kotlin.SafePublicationLazyImpl` | `kotlin-stdlib-2.5.0.jar` | `@Volatile _value`/`initializer` + `AtomicReferenceFieldUpdater.compareAndSet` | 2-thread concurrent CAS race: Thread 0 wins CAS, Thread 1 loses CAS and re-reads `@Volatile _value`; both agree on winner with **0 data races** |
| `androidx.compose.runtime.snapshots.StateObjectImpl` | `androidx.compose.runtime:runtime-desktop:1.14.0-alpha02` | Lock-free `AtomicInt.compareAndSet` retry loop (`recordReadIn`) | 2-thread concurrent bitmask update (`0x1` vs `0x4`): Thread 0's first CAS fails, loops back (`.ifeq 0`), re-reads `4`, and wins retry CAS `4 → 5`; both bits preserved, **0 lost updates**, **0 data races** |
| Unsynchronized plain write fixture | `JvmConcurrencyScDrfTests.kt` | Plain `putfield` without monitor/volatile | Fail-closed detection: halts immediately with `.dataRace 1 0 "plainField"` |

### Empirical Lifting Probe Across 18 External Dependency Classes
We tested `script/jvm-bytecode2lean.py --strict --allow-concurrency` across 18 high-value third-party classes already on ComposeLife's classpath — **all 18 lifted 100% cleanly with zero unsupported opcodes**:

| Tier | External Dependency Classes | Lifted Progs | Sync Primitives | Feasibility & Proof Cost |
|---|---|---:|---|---|
| **Tier 1: Immediate & High ROI** (days) | `kotlin.SynchronizedLazyImpl`, `kotlin.SafePublicationLazyImpl`, `androidx.compose.runtime.snapshots.StateObjectImpl`, `SnapshotIdSet` (20p), `SnapshotMutableIntStateImpl` (15p, 1 `monitorenter`), `androidx.compose.runtime.internal.AtomicInt` / `ThreadMap`, `androidx.datastore.core.RunOnce` / `SingleProcessCoordinator` (6p) | 6–30 progs/class | Monitors, `@Volatile`, `AtomicInt` CAS | **Very High.** Direct fit for `Jvm.Concurrency`. Eliminates core Compose state & Kotlin stdlib lazy assumptions in days. |
| **Tier 2: Tractable with Modest Extensions** (1–3 weeks) | `androidx.compose.runtime.snapshots.SnapshotKt` (83p, 19 `monitorenter`s), `kotlinx.coroutines.sync.MutexImpl` (23p, 1 vol) & `SemaphoreAndMutexImpl` (33p, 5 vol), `androidx.datastore.core.DataStoreImpl` (43p) | 23–83 progs/class | Reentrant monitors, `AtomicReferenceFieldUpdater`/`AtomicLongFieldUpdater` CAS, linked wait queues | **High.** Needs (a) `ACC_SYNCHRONIZED` wrapper support in `stepMtThread` (trivial: implicit `monitorenter`/`monitorexit` around call), (b) `AtomicLongFieldUpdater` / `AtomicIntegerFieldUpdater` hooks in `MtSyncHook`, and (c) parametric induction over arbitrary thread counts (`∀ n`, not just concrete 2-thread schedules). |
| **Tier 3: Heavyweight / Diminishing Returns** (months) | `kotlinx.coroutines.channels.BufferedChannel` (186p, 9 vol), `kotlinx.coroutines.JobSupport` (lock-free Treiber/Michael-Scott state machine), `java.util.concurrent.ConcurrentHashMap` | 150–400+ progs/class | Lock-free segment queues, benign/racy reads, `VarHandle` / `Unsafe` | **Low-to-Medium.** Although `BufferedChannel` *lifts* cleanly, proving linearizability for arbitrary $N$-thread lock-free ring buffers requires Iris-style concurrent separation logic or simulation proofs, and any intentional benign data race (e.g., `String.hash` lazy cache or `ConcurrentHashMap` relaxed reads) would falsely trigger SC-DRF's fail-closed race detector unless downgraded to an axiomatized JMM weak-memory model. |
| **Hard Boundary (Out of Scope)** | `java.lang.Thread`, `Unsafe`/`VarHandle` native intrinsics, `LockSupport.park/unpark`, Okio/SQLite JNI (`FileChannel`, `sqlite-jdbc`), Skiko C++/Skia native rendering | Native / JNI | OS syscalls, futexes, GPU drivers | **Not feasible via JVM bytecode lifting.** Must remain explicit trusted runtime contracts (validated by differential/integration testing). |

**Bottom line on SC-DRF:** Proving **Tier 1 + selected Tier 2** (`SnapshotMutable*StateImpl`, `SnapshotIdSet`, core `SnapshotKt` read/write paths, `MutexImpl`, `SingleProcessCoordinator`, Kotlin lazy impls) is **highly feasible and high-leverage** because these exact classes sit directly underneath ComposeLife's state and preference invariants. Going beyond Tier 2 into full `BufferedChannel` / `JobSupport` / `ConcurrentHashMap` linearizability is a research-grade effort better served by keeping concise axiomatized contracts for `kotlinx.coroutines` dispatchers/channels and focusing formal effort on ComposeLife's own logic and Tier 1–2 runtime layers.

---

## 3. Pure Compose Layout & Bounds Engine (Zero Rendering)

### Empirical Finding: Compose's Core Layout Math Lifts 100% `--strict` Today
Running `script/jvm-bytecode2lean.py --strict` against Compose Desktop's JARs revealed that the ENTIRE core layout measurement stack lifts cleanly with **zero** unsupported opcodes, zero monitors, and zero volatiles:

| Compose Layout Class | Lifted Progs | What It Computes |
|---|---:|---|
| `androidx.compose.ui.unit.Constraints` | 29 | Bit-packed 64-bit `(minWidth, maxWidth, minHeight, maxHeight)` |
| `androidx.compose.ui.unit.ConstraintsKt` | 21 | `constrainWidth`, `constrainHeight`, `offset`, `fixed`, `fitPrioritizing*` |
| `androidx.compose.ui.BiasAlignment` & `Alignment$Companion` | 44 | Exact `(IntSize, IntSize, LayoutDirection) → IntOffset` child alignment |
| `androidx.compose.foundation.layout.BoxMeasurePolicy` | 16 | `Box` 2-pass measurement + alignment placement |
| `androidx.compose.foundation.layout.RowMeasurePolicy` | 21 | `Row` weighted/unweighted horizontal layout & arrangement |
| `androidx.compose.foundation.layout.ColumnMeasurePolicy` | 21 | `Column` weighted/unweighted vertical layout & arrangement |
| `androidx.compose.foundation.layout.RowColumnMeasurePolicyKt` | 2 | Shared linear flex-layout solver |

Moreover, ComposeLife's OWN custom `SealedEnumMeasurePolicy` implementations are **already lifted and verified** (Wave 4C):
- `InteractiveCellUniverseOverlayKt$InteractiveCellUniverseOverlay$1$1` (`:ui-app`)
- `CellUniverseActionCardKt$CellUniverseActionCard$4$1$2$1` (`:ui-app`)
- `ListDetailPaneScaffoldKt$ListDetailPaneScaffold$1$2$1` (`:ui-mobile`)
- Plus `LayoutDirectionAwareScopeExtensionsKt`, `PlaceableExtensionsKt`, `LayoutCoordinatesExtensionsKt`, and `SealedEnumLayoutKt` (`:ui-common`).

### Proposed Architecture (`compose-jvm-lean/ComposeJvm/Layout.lean`)
A **pure headless layout & bounds engine** needs NO Skia, NO GPU, NO fonts, and NO rasterizer — just ~400–600 lines of Lean extending `compose-jvm-lean`:

1. **Lift `Constraints` + `ConstraintsKt` + `BiasAlignment` into `:lean-external-deps`** (~94 progs, pure integer/bit-packing math — identical to `IntOffset`/`Offset`/`Dp` already verified there!).
2. **Pure `LayoutNode` tree & 2-pass evaluator in `compose-jvm-lean`**:
   ```lean
   structure IntRect where left top right bottom : Int
   structure LayoutNode where
     tag : String                         -- semantic/testTag or SealedEnum key
     modifier : List LayoutModifierOp     -- padding, size, fillMaxSize, widthIn, offset, requiredSize
     policy : MeasurePolicySpec           -- Box / Row / Column / CustomLiftedBytecode
     children : List LayoutNode
   structure PlacedNode where
     tag : String
     boundsInRoot : IntRect               -- exact root-relative coordinates!
     zIndex : Float
     children : List PlacedNode
   ```
   - **Pass 1 (Measure)**: top-down `Constraints` propagation through `modifier` wrappers (padding subtracts `offset(-h, -v)`, `sizeIn` clamps, etc.) into `policy.measure(measurables, constraints)` — for ComposeLife's custom policies (`InteractiveCellUniverseOverlay`, `ListDetailPaneScaffold`, `CellUniverseActionCard`), we execute their **actual lifted JVM bytecode** directly inside the measure pass!
   - **Pass 2 (Place)**: top-down accumulation of parent origin `(rootX, rootY)` + each `placeable.place(x, y)` / `placeRelative(x, y)` (respecting `LayoutDirection.Ltr` / `Rtl`!) producing exact `boundsInRoot : IntRect` for every node in the tree.
3. **Parametric Leaf Metrics (Text / Icon Oracle)**:
   - Icons & spacers have exact `Dp × density` pixel sizes (zero approximation).
   - Text nodes take an abstract parametric intrinsic-size function `textMetrics : String → MaxWidth → IntSize` constrained only by monotonic axioms (`0 ≤ w ≤ maxWidth`, `0 ≤ h`, non-empty text has `w > 0 ∧ h ≥ lineHeight`). Proofs hold **for ALL font engines / locales / font-scales** satisfying those bounds — strictly stronger than a single-font screenshot test!

### Concrete Theorems Enabled (Zero Rendering Needed!)
- **Non-overlap of HUD overlays**: in `InteractiveCellUniverseOverlay`, `CellUniverseInfoCard` and `CellUniverseActionCard` NEVER overlap (`bounds(infoCard) ∩ bounds(actionCard) = ∅`) whenever `windowHeight ≥ infoCard.height + actionCard.height + topInsets + bottomInsets`, and otherwise gracefully follow the verified overflow rule.
- **Two-pane List-Detail partitioning**: in `ListDetailPaneScaffold`, for every valid drag fraction `f ∈ [0, 1]` and screen width `W`, `listBounds.right ≤ detailBounds.left` (zero overlap), `listBounds.left = 0`, `detailBounds.right = W`, and the drag divider stays within `[minListWidth, W - minDetailWidth]`.
- **Accessibility touch-target minimums**: every interactive button/handle (`ActionControlRow`, `SelectionHandle`) has `width ≥ 48dp` and `height ≥ 48dp` (when screen constraints permit) and stays inside `[0, W] × [0, H]` (no off-screen clipping).
- **Hit-test soundness**: clicking any point `(x, y) ∈ boundsInRoot(node)` routes pointer input to `node` (modulo higher-`zIndex` overlays), closing the gap between abstract UI-state navigation proofs ("tapping Settings opens Settings") and actual screen coordinates!

### Feasibility Rating: **VERY HIGH (1–2 weeks for MVP + real ComposeLife screen bounds proofs)**
- No multithreading, no JNI, no font rasterization, no GPU shaders.
- Every single prerequisite class (`Constraints`, `BiasAlignment`, `Box`/`Row`/`Column` policies, and all 3 ComposeLife `SealedEnumMeasurePolicy` lambdas) ALREADY lifts cleanly under `--strict`!

---

## 4. "Lean Display": A Semantic Pixel-Reasoning Space

### Core Idea: From Layout Bounds to Provable Pixels
Even with exact `boundsInRoot : IntRect`, a layout engine does not prove *what color appears at pixel `(x, y)`* — e.g., whether an alive Game of Life cell is actually drawn in `aliveCellColor`, whether rounded-rectangle cells bleed outside their cell tile, whether the Canvas and SKSL renderers draw the same cells, or whether text/cell foreground vs. background meets contrast requirements.

A **"Lean Display"** provides a pure mathematical framebuffer semantics:
$$\text{Framebuffer} \triangleq (W : \mathbb{N}) \times (H : \mathbb{N}) \times (\text{Fin } W \to \text{Fin } H \to \text{RGBA})$$
driven directly by Compose's `DrawScope` command stream and SKSL/AGSL shader math — with **zero** Skia/OpenGL/Vulkan C++ inside the Lean TCB, cross-checked against headless Skiko bitmaps via differential tests!

### Empirical Foundation Already in ComposeLife
1. **`androidx.compose.ui.graphics.Color` (31 progs) and `ColorKt` (20 progs)** already lift 100% `--strict` (verified in our probe above), and `Offset` / `Size` / `IntOffset` are already lifted in `:lean-external-deps`.
2. **ComposeLife's actual cell renderers are ALREADY lifted and verified** in `:ui-cells` (Wave 4B) and `:ui-mobile` (Wave 4A):
   - `CanvasNonInteractableCellsKt` (Canvas `drawRect` / `drawRoundRect` loop over `cellWindow`)
   - `SKSLNonInteractableCellsKt` (uniform binding + 30-line pure mathematical SDF shader `SHADER_SRC`)
   - `DashedDrawingKt` (dashed selection box line segments)
   - `ComposeLifeTheme` (`aliveCellColor`, `deadCellColor`, Material3 color scheme)

### Proposed 3-Layer "Lean Display" Architecture
1. **Layer 1 — Display-List Capture (`DrawScope` Recorder in `compose-jvm-lean`)**:
   - Extend `compose-jvm-lean` with a pure `DrawCommand` AST capturing every primitive invoked by ComposeLife's lifted draw lambdas:
     ```lean
     inductive DrawCmd where
       | fillRect (rect : FloatRect) (color : RGBA) (alpha : Float)
       | fillRoundRect (rect : FloatRect) (rx ry : Float) (color : RGBA) (alpha : Float)
       | strokeLine (p0 p1 : Float2) (strokeWidth : Float) (dash : Option DashSpec) (color : RGBA)
       | clipRect (rect : FloatRect) (inner : List DrawCmd)
       | translate (dx dy : Float) (inner : List DrawCmd)
       | drawShaderRect (rect : FloatRect) (shader : ShaderProgram)
     ```
   - Executing lifted `CanvasNonInteractableCellsKt` or `SKSLNonInteractableCellsKt` bytecode emits a concrete `List DrawCmd` (with `clipRect` and `translate` automatically derived from the Layer-3 Layout Engine's `boundsInRoot`!).
2. **Layer 2 — Pure Mathematical Rasterizer & Shader Evaluator (`LeanDisplay.Raster`)**:
   - **Porter-Duff `SrcOver` alpha compositing** over `RGBA` (`[0, 1]^4` or 8-bit quantized `UInt8^4`).
   - **Exact geometric coverage predicates** for axis-aligned `fillRect`, `fillRoundRect` (exact Euclidean signed-distance function `roundRectSDF(p, halfSize, radius) ≤ 0`), `strokeLine`, and `clipRect`.
   - **SKSL/AGSL Fragment-Shader Semantics**: ComposeLife's `SKSLNonInteractableCells.kt` shader (`SHADER_SRC`, lines 74–106) is a 30-line pure function of `(fragCoord : Float2)` with NO loops, NO branching side effects, and exact SDF evaluation:
     ```lean
     def skslCellPixel (u : CellShaderUniforms) (cells : Int → Int → Bool) (fragCoord : Float2) : RGBA :=
       let cellWindowPx := u.scaledCellPixelSize * u.cellWindowSize
       let offset := (u.size - cellWindowPx) / 2 - u.pixelOffsetFromCenter
       let cellCoord := (fragCoord - offset) / u.scaledCellPixelSize
       if cells (floor cellCoord.x) (floor cellCoord.y) then
         if u.shapeType == 0 then
           let local := fract cellCoord - (0.5, 0.5)
           if roundRectSDF local (u.sizeFraction / 2) (u.cornerFraction * u.sizeFraction) ≤ 0
           then u.aliveColor else u.deadColor
         else u.aliveColor
       else u.deadColor
     ```
   - **Two semantic modes** for clean reasoning:
     - **Exact-interior / symbolic real-arithmetic mode** (for universal proofs over arbitrary `(x, y)`, arbitrary `CellState`, arbitrary viewport scale/offset — avoids floating-point noise on interior pixels!).
     - **Executable `Float32` / 8-bit `ARGB` rasterizer mode** (for differential testing against headless Skiko!).
3. **Layer 3 — Headless Skiko Differential Oracle (Same Pattern as `JvmSemanticsDifferentialTests`)**:
   - Just as `JvmSemanticsDifferentialTests` validates `jvm-lean` against live HotSpot, a `LeanDisplayDifferentialTests` test renders small `CanvasNonInteractableCells` and `SKSLNonInteractableCells` scenes via Skiko's offscreen `Surface.makeRasterN32Premul(W, H)` and compares every interior pixel (`|sdf(x, y)| > 0.75 px`, outside 1-pixel anti-aliasing fringes) against `LeanDisplay.Raster`! This empirically anchors the rasterizer TCB against the real Skia engine shipped in `:desktop-app`.

### Concrete Pixel-Level Theorems Enabled by "Lean Display"
1. **Cell visibility & faithful grid rendering**: for every alive cell `(cx, cy)` inside `cellWindow` with `sizeFraction > 0` and `scaledCellPixelSize ≥ 2`, the cell's center pixel renders `aliveCellColor`; for every dead cell, EVERY pixel inside its tile renders `deadCellColor`.
2. **Zero visual bleed across cells**: whenever `0 ≤ sizeFraction ≤ 1` and `0 ≤ cornerFraction ≤ 0.5`, the rounded-rectangle SDF of cell `(cx, cy)` is strictly contained within tile `[cx, cx+1) × [cy, cy+1)` — no alive cell can ever paint a pixel belonging to a neighboring dead cell.
3. **Canvas ↔ SKSL Renderer Equivalence**: for every `CellState`, `CellWindow`, `CurrentShape.RoundRectangle`, and pixel `(x, y)` strictly away from shape boundaries (`|sdf| > ε`), the pixel emitted by `CanvasNonInteractableCells` equals the pixel emitted by `SKSLNonInteractableCells`! (Catches subtle viewport-centering, `pixelOffsetFromCenter` sign, or `cornerFraction` formula drift between the Canvas and GPU shader renderers!)
4. **Clip-bounds containment**: under `clipRect(boundsInRoot)`, no child composable can ever modify a pixel outside its assigned layout box.
5. **Theme contrast ratios**: using lifted `ComposeLifeTheme` colors + `Color.luminance()`, prove WCAG relative-luminance contrast between `aliveCellColor` and `deadCellColor` (for both light and dark themes) exceeds a formal threshold!

### Honest Boundaries & Limits of "Lean Display"
| What "Lean Display" **Can** Prove Soundly | What Remains Outside / Approximate |
|---|---|
| Exact interior pixel color for `Rect`, `RoundRect`, lines, dashed borders, clip regions, and pure SKSL/AGSL SDF shaders | Sub-pixel anti-aliasing coverage weights (Skia MSAA/analytic AA varies slightly by backend/driver) — handle via boundary exclusion band `\|sdf\| > 0.75 px` |
| Renderer equivalence (Canvas vs. SKSL/AGSL) and coordinate/viewport transform correctness | Text glyph rasterization (FreeType/HarfBuzz/CoreText hinting & subpixel LCD AA) — treat text as opaque bounding-box occlusion + background/foreground contrast check rather than rasterizing Bezier outlines |
| Z-order occlusion (e.g., modal dialog or action card covers underlying cells) and theme contrast ratios | GPU driver IEEE-754 fast-math / FMA / sRGB transfer-function rounding beyond 1 LSB — verify up to `±1/255` channel tolerance in differential tests |
| Non-bleeding & clip-containment invariants | Hardware compositing / OS window manager / display color profiles |

### Feasibility Rating: **HIGH for Game-of-Life Grid & UI Primitives (2–3 weeks); LOW for Full Arbitrary Text/Skia**
Because ComposeLife's primary visual surface is a **mathematical cell grid rendered via simple rects, rounded rects, dashed lines, and a 30-line pure SDF shader**, ComposeLife is an unusually ideal target for a "Lean Display". Scoped cleanly to Compose's geometric draw primitives + SKSL/AGSL SDF shaders (with text treated as parametric bounding boxes), it is completely practical and yields genuinely strong visual correctness theorems (like Canvas↔SKSL pixel equivalence!) that screenshot tests can only sample on finite inputs.

---

## 5. Recommended Sequenced Roadmap

| Priority | Milestone | Estimated Effort | Core Payoff |
|---|---|---:|---|
| **1 (Quickest Win)** | **Apply `Jvm.Coroutines` to ComposeLife's lifted suspend bytecode** (`OkioDiskPreferencesDataStore.update`, `TemporalGameOfLifeStateImpl.evolve`, `AnchoredDraggable2DState.anchoredDrag`, `DefaultComposeLifePreferences.update`) | 2–4 days | Proves cancellation-safe `finally` lock/snapshot cleanup across real production bytecode |
| **2 (High-Impact UI)** | **Pure Compose Layout & Bounds Engine** (lift `Constraints`+`BiasAlignment`+`Box`/`Row`/`Column` policies; add `ComposeJvm.Layout` 2-pass evaluator; prove HUD non-overlap, List-Detail partitioning, and ≥48dp targets on `InteractiveCellUniverseOverlay` & `ListDetailPaneScaffold`) | 1–2 weeks | Proves real screen-space layout invariants for ALL window sizes & font metrics without rendering |
| **3 (External TCB Cut)** | **Tier 1–2 SC-DRF External Proofs** (`SnapshotMutableIntStateImpl`, `SnapshotIdSet`, `SnapshotKt` core paths, `MutexImpl`, `SingleProcessCoordinator`; add `ACC_SYNCHRONIZED` wrapper & `AtomicLongFieldUpdater` to `Jvm.Concurrency`) | 1–2 weeks | Shrinks external Compose Snapshot & Coroutines Mutex TCB with machine-checked DRF proofs |
| **4 (Visual Proof Frontier)** | **"Lean Display" MVP + Skiko Differential Oracle** (`DrawCmd` recorder + exact SDF/rect rasterizer + `SKSLNonInteractableCells` shader semantics + Canvas↔SKSL pixel-equivalence proof + headless Skiko test) | 2–3 weeks | End-to-end mathematical proof from Game of Life `CellState` → layout bounds → rendered pixels |
| **5 (Future Refinement — Coordinator Layer)** | **Lift Full Compose Layout Coordinator & Modifier Runtime** (Phase 5a: pure measure/modifier layer `RowColumnMeasurePolicyKt`, `PaddingNode`, `SizeNode`, `FillNode`, `OffsetNode`, `WrapContentNode`; Phase 5b: core coordinator layer `LayoutNode`, `LayoutNodeLayoutDelegate`, `MeasurePassDelegate`, `NodeCoordinator`, `InnerNodeCoordinator` + headless Skiko `ParagraphBuilder` text-shaping differential oracle) | 3–6+ weeks | Eliminates the `LayoutNode`/`NodeCoordinator` tree-composition and modifier-chain modeling boundary completely (leaving only native C++ HarfBuzz/Skia behind differential oracles) |

### Future Refinement: Lifting the Entire Compose Coordinator Layer

Empirical probe against Compose Desktop `1.14.0-alpha01` confirms that **all core coordinator classes already lift cleanly** under `script/jvm-bytecode2lean.py --strict --allow-concurrency`:

| Layer | Representative Classes | Methods | JVM Instrs | Notes |
|---|---|---:|---:|---|
| **Phase 5a: Pure Measure & Modifier Nodes** | `RowColumnMeasurePolicyKt`, `PaddingNode`, `SizeNode`, `BoxMeasurePolicy`, `RowMeasurePolicy`, `ColumnMeasurePolicy` | ~90 | ~2,500–4,000 | Pure Kotlin layout math; avoids `Owner`/`SnapshotStateObserver`; removes nearly all layout-math approximations |
| **Phase 5b: Core Coordinator Engine** | `LayoutNode`, `LayoutNodeLayoutDelegate`, `MeasurePassDelegate`, `NodeCoordinator`, `InnerNodeCoordinator` | 488 | 15,395 | Full transitive closure (`NodeChain`, `LayoutModifierNodeCoordinator`, `MeasureAndLayoutDelegate`, `MutableVector`, `HitTestResult`, `LookaheadPassDelegate`) is ~30k–50k instrs; requires symbolic `Float32`/matrix handling and proof automation to absorb Compose alpha BOM upgrades |
| **Text Shaping Boundary (Native C++)** | `org.jetbrains.skia.paragraph.Paragraph` / `ParagraphBuilder` | 37 | 909 | Thin JNI wrappers over native C++ (`libskiko` → SkParagraph + HarfBuzz + ICU + FreeType + OS `.ttf`/`.otf` fonts); close empirically via a headless Skiko `ParagraphBuilder` differential oracle validating concrete UI strings/font scales against `ValidTextMetrics` preconditions |
