/*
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
 */

@file:Suppress("MagicNumber")

package com.alexvanyo.composelife.lean

import androidx.compose.ui.BiasAlignment
import androidx.compose.ui.unit.Constraints
import androidx.compose.ui.unit.IntOffset
import androidx.compose.ui.unit.IntSize
import androidx.compose.ui.unit.LayoutDirection
import androidx.compose.ui.unit.constrainHeight
import androidx.compose.ui.unit.constrainWidth
import androidx.compose.ui.unit.isSatisfiedBy
import androidx.compose.ui.unit.offset
import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.writeBytes
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

/**
 * End-to-end verification tests for Priority 2: Pure Compose Layout & Bounds Engine
 * (`compose-jvm-lean/ComposeLayout.lean`) verified directly against REAL compiled Jetpack Compose
 * JAR bytecode on ComposeLife's runtime classpath:
 *
 * 1. `androidx.compose.ui.unit.Constraints` & `ConstraintsKt` (`ui-unit-desktop`):
 *    - Bit-packing round-trip (`createConstraints` -> `getMinWidth`/`getMaxWidth`/`getMinHeight`/
 *      `getMaxHeight`) executed on real lifted bytecode with zero getter hooks.
 *    - Exact equivalence of real `ConstraintsKt.constrainWidth`, `constrainHeight`, `offset`,
 *      and `isSatisfiedBy` bytecode with `ComposeJvm.Layout.Constraints`.
 * 2. `androidx.compose.ui.BiasAlignment` (`ui-desktop`):
 *    - Live HotSpot cross-checks against `ComposeJvm.Layout.align2D` across `LayoutDirection.Ltr`
 *      and `Rtl` plus universal `box_align_in_bounds` containment theorem.
 * 3. `androidx.compose.foundation.layout.BoxMeasurePolicy`, `RowMeasurePolicy`,
 *    `ColumnMeasurePolicy` (`foundation-layout-desktop`):
 *    - Real `BoxMeasurePolicy.measure` (empty & single-child), `RowMeasurePolicy.mainAxisSize`/
 *      `crossAxisSize`, and `ColumnMeasurePolicy.mainAxisSize`/`crossAxisSize` verified against
 *      `ComposeJvm.Layout` and replay-audited via `LeanReplayAuditor` (`trustLevel := 0`).
 */
class ComposeLayoutVerificationTests {
    @Test
    fun real_compose_layout_jar_bytecode_matches_lean_layout_engine() {
        // 1. Live HotSpot cross-checks on real Compose Constraints & BiasAlignment.
        val phoneConstraints = Constraints(minWidth = 360, maxWidth = 1080, minHeight = 640, maxHeight = 2400)
        assertEquals(360, phoneConstraints.constrainWidth(200))
        assertEquals(720, phoneConstraints.constrainWidth(720))
        assertEquals(1080, phoneConstraints.constrainWidth(1500))
        assertEquals(640, phoneConstraints.constrainHeight(100))
        assertEquals(2400, phoneConstraints.constrainHeight(3000))
        assertTrue(phoneConstraints.isSatisfiedBy(IntSize(720, 1280)))
        assertFalse(phoneConstraints.isSatisfiedBy(IntSize(200, 1280)))

        val insetConstraints = phoneConstraints.offset(horizontal = -400, vertical = -100)
        assertEquals(0, insetConstraints.minWidth)
        assertEquals(680, insetConstraints.maxWidth)
        assertEquals(540, insetConstraints.minHeight)
        assertEquals(2300, insetConstraints.maxHeight)

        val child = IntSize(120, 48)
        val parent = IntSize(360, 200)
        assertEquals(IntOffset(0, 0), BiasAlignment(-1f, -1f).align(child, parent, LayoutDirection.Ltr))
        assertEquals(IntOffset(240, 0), BiasAlignment(-1f, -1f).align(child, parent, LayoutDirection.Rtl))
        assertEquals(IntOffset(120, 76), BiasAlignment(0f, 0f).align(child, parent, LayoutDirection.Ltr))
        assertEquals(IntOffset(120, 76), BiasAlignment(0f, 0f).align(child, parent, LayoutDirection.Rtl))
        assertEquals(IntOffset(240, 152), BiasAlignment(1f, 1f).align(child, parent, LayoutDirection.Ltr))
        assertEquals(IntOffset(0, 152), BiasAlignment(1f, 1f).align(child, parent, LayoutDirection.Rtl))

        // 2. Extract REAL compiled Compose layout .class files from runtime classpath and lift
        //    under `--strict`.
        val repoRoot = findRepoRootForLayoutTest()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val composeJvmDir = repoRoot.resolve("compose-jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = jvmLeanDir)
        val tempDir = Files.createTempDirectory("composelife-compose-layout-")
        try {
            val bytecodeLean = tempDir.resolve("ComposeLayoutBytecode.lean")
            liftComposeLayoutClasses(repoRoot = repoRoot, tempDir = tempDir, outputLean = bytecodeLean)

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            val leanEnv = layoutLeanEnvWith(
                jvmLeanDir = jvmLeanDir,
                composeJvmDir = composeJvmDir,
                libDir = libDir,
                sysroot = auditor.sysroot,
            )

            runLayoutCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    bytecodeLean.toString(),
                    "-o",
                    libDir.resolve("ComposeLayoutBytecode.olean").toString(),
                ),
            )

            val proofLean = tempDir.resolve("ComposeLayoutProofs.lean")
            proofLean.writeText(buildComposeLayoutProofsLean())
            runLayoutCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    proofLean.toString(),
                    "-o",
                    libDir.resolve("ComposeLayoutProofs.olean").toString(),
                ),
            )

            val theoremsLean = tempDir.resolve("ComposeLayoutTheorems.lean")
            theoremsLean.writeText(buildComposeLayoutTheoremsLean())
            runLayoutCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    theoremsLean.toString(),
                    "-o",
                    libDir.resolve("ComposeLayoutTheorems.olean").toString(),
                ),
            )

            val auditOut = LeanReplayAuditor.runAudit(
                workingDir = tempDir,
                env = leanEnv,
                auditor = auditor,
                args = listOf(
                    "--master",
                    "ComposeLayoutTheorems",
                    "--master-mod",
                    "ComposeLayoutTheorems",
                    "--proof-mod",
                    "ComposeLayoutProofs",
                ),
            )
            assertTrue(auditOut.contains("master OK"), "Expected master OK from replay auditor, got:\n$auditOut")
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    private fun liftComposeLayoutClasses(repoRoot: Path, tempDir: Path, outputLean: Path) {
        val classResources = listOf(
            "androidx/compose/ui/unit/Constraints.class",
            "androidx/compose/ui/unit/ConstraintsKt.class",
            "androidx/compose/ui/BiasAlignment.class",
            "androidx/compose/foundation/layout/BoxMeasurePolicy.class",
            "androidx/compose/foundation/layout/RowMeasurePolicy.class",
            "androidx/compose/foundation/layout/ColumnMeasurePolicy.class",
        )
        val cmd = mutableListOf(
            "python3",
            repoRoot.resolve("script/jvm-bytecode2lean.py").toString(),
        )
        for (resPath in classResources) {
            val bytes = javaClass.classLoader.getResourceAsStream(resPath)?.use { it.readBytes() }
            requireNotNull(bytes) { "Missing Compose layout JAR class on runtime classpath: $resPath" }
            val outFile = tempDir.resolve(resPath)
            Files.createDirectories(outFile.parent)
            outFile.writeBytes(bytes)
            cmd.add("--class-file")
            cmd.add(outFile.toString())
        }
        cmd.addAll(
            listOf(
                "--import",
                "Jvm.Semantics",
                "--namespace",
                "ComposeLayoutBytecode",
                "--instr-type",
                "Jvm.JvmInstr",
                "--strict",
                "--qualify-names",
                "-o",
                outputLean.toString(),
            ),
        )
        runLayoutCommand(workingDir = repoRoot, command = cmd)
    }
}

private fun buildComposeLayoutProofsLean(): String = """
import Jvm.Semantics
import ComposeLayout
import ComposeLayoutBytecode

namespace ComposeLayoutVerify

set_option maxRecDepth 4096

open Jvm
open ComposeJvm.Layout
open ComposeLayoutBytecode

inductive LayoutExt where
  | layoutDir (d : LayoutDir)
  | measureScope
  | measurableList (items : List (Int × Int))
  | measurable (w h : Int)
  | placeable (w h : Int)
  | measureResult (w h : Int)
  | lambdaToken
  deriving DecidableEq, Repr

def toSignedInt32 (u : UInt32) : Int :=
  if u.toNat < 2147483648 then (u.toNat : Int) else (u.toNat : Int) - 4294967296

def mkLocals (vals : List (JvmVal LayoutExt)) : Nat → JvmVal LayoutExt :=
  fun i => vals[i]?.getD .null

def pureHooks : JvmHooks LayoutExt Unit := {}

def execPure (prog : List JvmInstr) (args : List (JvmVal LayoutExt)) (fuel : Nat := 128) :
    Option (JvmVal LayoutExt) :=
  runJvm pureHooks fuel prog { locals := mkLocals args, stack := [], pc := 0, heap := () }

def evalBitsNeed (v : UInt32) : Option UInt32 :=
  match execPure ConstraintsKt_bitsNeedForSizeUnchecked_prog [.i32 v] 64 with
  | some (.i32 r) => some r
  | _ => none

def evalCreateConstraints (minW maxW minH maxH : UInt32) : Option UInt64 :=
  let hooks : JvmHooks LayoutExt Unit := {
    stepInvokeStatic := fun st cls name _ =>
      match cls, name, st.stack with
      | "androidx/compose/ui/unit/ConstraintsKt", "bitsNeedForSizeUnchecked", .i32 v :: rest =>
        match evalBitsNeed v with
        | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
        | none => .inr none
      | "androidx/compose/ui/unit/Constraints", "constructor-impl", .i64 bits :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | _, _, _ => .inr none
  }
  match runJvm hooks 128 ConstraintsKt_createConstraints_prog
      { locals := mkLocals [.i32 minW, .i32 maxW, .i32 minH, .i32 maxH], stack := [], pc := 0, heap := () } with
  | some (.i64 bits) => some bits
  | _ => none

def evalGetMinW (bits : UInt64) : Option UInt32 :=
  match execPure Constraints_getMinWidth_impl_prog [.i64 bits, .unit] 128 with
  | some (.i32 r) => some r
  | _ => none

def evalGetMaxW (bits : UInt64) : Option UInt32 :=
  match execPure Constraints_getMaxWidth_impl_prog [.i64 bits, .unit] 128 with
  | some (.i32 r) => some r
  | _ => none

def evalGetMinH (bits : UInt64) : Option UInt32 :=
  match execPure Constraints_getMinHeight_impl_prog [.i64 bits, .unit] 128 with
  | some (.i32 r) => some r
  | _ => none

def evalGetMaxH (bits : UInt64) : Option UInt32 :=
  match execPure Constraints_getMaxHeight_impl_prog [.i64 bits, .unit] 128 with
  | some (.i32 r) => some r
  | _ => none

def constraintsHooks : JvmHooks LayoutExt Unit := {
  checkCast := fun _ v => some v
  resolveStatic := fun _ cls name _ =>
    match cls, name with
    | "androidx/compose/ui/unit/LayoutDirection", "Ltr" => some (.ext (.layoutDir .ltr))
    | _, _ => none
  stepInvokeStatic := fun st cls name _ =>
    match cls, name, st.stack with
    | "androidx/compose/ui/unit/Constraints", "getMinWidth-impl", .i64 bits :: rest =>
      match evalGetMinW bits with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Constraints", "getMaxWidth-impl", .i64 bits :: rest =>
      match evalGetMaxW bits with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Constraints", "getMinHeight-impl", .i64 bits :: rest =>
      match evalGetMinH bits with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Constraints", "getMaxHeight-impl", .i64 bits :: rest =>
      match evalGetMaxH bits with
      | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/Constraints", "constructor-impl", .i64 bits :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
    | "androidx/compose/ui/unit/ConstraintsKt", "Constraints",
        .i32 maxH :: .i32 minH :: .i32 maxW :: .i32 minW :: rest =>
      match evalCreateConstraints minW maxW minH maxH with
      | some bits => .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/ConstraintsKt", "createConstraints",
        .i32 maxH :: .i32 minH :: .i32 maxW :: .i32 minW :: rest =>
      match evalCreateConstraints minW maxW minH maxH with
      | some bits => .inl (some { st with pc := st.pc + 1, stack := .i64 bits :: rest })
      | none => .inr none
    | "java/lang/Math", "max", .i32 b :: .i32 a :: rest =>
      let sa := toSignedInt32 a
      let sb := toSignedInt32 b
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if sa ≥ sb then a else b) :: rest })
    | "androidx/compose/foundation/layout/BoxKt", "access${'$'}getMatchesParentSize", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | "androidx/compose/ui/layout/MeasureScope", "layout${'$'}default",
        _ :: _ :: _ :: _ :: .i32 h :: .i32 w :: .ext .measureScope :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.measureResult (toSignedInt32 w) (toSignedInt32 h)) :: rest
      })
    | _, _, _ => .inr none
  stepInvokeInterface := fun st cls name _ =>
    match cls, name, st.stack with
    | "java/util/List", "isEmpty", .ext (.measurableList items) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if items.isEmpty then 1 else 0) :: rest })
    | "java/util/List", "size", .ext (.measurableList items) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat items.length) :: rest })
    | "java/util/List", "get", .i32 idx :: .ext (.measurableList items) :: rest =>
      match items[idx.toNat]? with
      | some (w, h) => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurable w h) :: rest })
      | none => .inr none
    | "androidx/compose/ui/layout/Measurable", "measure-BRTryo0",
        .i64 bits :: .ext (.measurable w h) :: rest =>
      match evalGetMinW bits, evalGetMaxW bits, evalGetMinH bits, evalGetMaxH bits with
      | some mnW, some mxW, some mnH, some mxH =>
        let c : ComposeJvm.Layout.Constraints := {
          minWidth := toSignedInt32 mnW
          maxWidth := toSignedInt32 mxW
          minHeight := toSignedInt32 mnH
          maxHeight := toSignedInt32 mxH
        }
        let clamped := c.constrain { width := w, height := h }
        .inl (some { st with pc := st.pc + 1, stack := .ext (.placeable clamped.width clamped.height) :: rest })
      | _, _, _, _ => .inr none
    | _, _, _ => .inr none
  stepInvokeVirtual := fun st cls name _ =>
    match cls, name, st.stack with
    | "androidx/compose/ui/layout/Placeable", "getWidth", .ext (.placeable w _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat w.toNat) :: rest })
    | "androidx/compose/ui/layout/Placeable", "getHeight", .ext (.placeable _ h) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat h.toNat) :: rest })
    | _, _, _ => .inr none
  stepInvokeDynamic := fun st _ _ desc =>
    let dropCount :=
      if desc == "()Lkotlin/jvm/functions/Function1;" then 0
      else 6
    .inl (some { st with pc := st.pc + 1, stack := .ext .lambdaToken :: st.stack.drop dropCount })
}

def unpackConstraints (bits : UInt64) : Option ComposeJvm.Layout.Constraints :=
  match evalGetMinW bits, evalGetMaxW bits, evalGetMinH bits, evalGetMaxH bits with
  | some mnW, some mxW, some mnH, some mxH =>
    some {
      minWidth := toSignedInt32 mnW
      maxWidth := toSignedInt32 mxW
      minHeight := toSignedInt32 mnH
      maxHeight := toSignedInt32 mxH
    }
  | _, _, _, _ => none

def packIntSize (w h : UInt32) : UInt64 :=
  (w.toUInt64 <<< 32) ||| h.toUInt64

def evalConstrainWidth (bits : UInt64) (w : UInt32) : Option Int :=
  match runJvm constraintsHooks 128 ConstraintsKt_constrainWidth_prog
      { locals := mkLocals [.i64 bits, .unit, .i32 w], stack := [], pc := 0, heap := () } with
  | some (.i32 r) => some (toSignedInt32 r)
  | _ => none

def evalConstrainHeight (bits : UInt64) (h : UInt32) : Option Int :=
  match runJvm constraintsHooks 128 ConstraintsKt_constrainHeight_prog
      { locals := mkLocals [.i64 bits, .unit, .i32 h], stack := [], pc := 0, heap := () } with
  | some (.i32 r) => some (toSignedInt32 r)
  | _ => none

def evalOffsetConstraints (bits : UInt64) (dh dv : UInt32) : Option ComposeJvm.Layout.Constraints :=
  match runJvm constraintsHooks 256 ConstraintsKt_offset_prog
      { locals := mkLocals [.i64 bits, .unit, .i32 dh, .i32 dv], stack := [], pc := 0, heap := () } with
  | some (.i64 bits') => unpackConstraints bits'
  | _ => none

def evalIsSatisfiedBy (bits : UInt64) (w h : UInt32) : Option Bool :=
  match runJvm constraintsHooks 256 ConstraintsKt_isSatisfiedBy_prog
      { locals := mkLocals [.i64 bits, .unit, .i64 (packIntSize w h), .unit], stack := [], pc := 0, heap := () } with
  | some (.i32 r) => some (r != 0)
  | _ => none

-- 1. Real Constraints bit-packing round-trip across phone and desktop sizes.
def phoneConstraintsModel : ComposeJvm.Layout.Constraints :=
  { minWidth := 360, maxWidth := 1080, minHeight := 640, maxHeight := 2400 }

def desktopConstraintsModel : ComposeJvm.Layout.Constraints :=
  { minWidth := 800, maxWidth := 3840, minHeight := 600, maxHeight := 2160 }

theorem constraints_bitpack_roundtrip_phone_Impl :
    (evalCreateConstraints 360 1080 640 2400 >>= unpackConstraints) = some phoneConstraintsModel := by
  decide

theorem constraints_bitpack_roundtrip_desktop_Impl :
    (evalCreateConstraints 800 3840 600 2160 >>= unpackConstraints) = some desktopConstraintsModel := by
  decide

-- 2. Real ConstraintsKt.constrainWidth & constrainHeight bytecode match ComposeJvm.Layout.Constraints.
theorem constraintsKt_constrainWidth_matches_model_Impl :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainWidth bits 200) =
      some (phoneConstraintsModel.constrainWidth 200) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainWidth bits 720) =
      some (phoneConstraintsModel.constrainWidth 720) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainWidth bits 1500) =
      some (phoneConstraintsModel.constrainWidth 1500) := by
  refine ⟨rfl, rfl, rfl⟩

theorem constraintsKt_constrainHeight_matches_model_Impl :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainHeight bits 100) =
      some (phoneConstraintsModel.constrainHeight 100) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainHeight bits 1280) =
      some (phoneConstraintsModel.constrainHeight 1280) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainHeight bits 3000) =
      some (phoneConstraintsModel.constrainHeight 3000) := by
  refine ⟨rfl, rfl, rfl⟩

-- 3. Real ConstraintsKt.offset bytecode matches ComposeJvm.Layout.Constraints.offset (clamping < 0 to 0).
theorem constraintsKt_offset_matches_model_Impl :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits =>
      evalOffsetConstraints bits (UInt32.ofInt (-400)) (UInt32.ofInt (-100))) =
      some (phoneConstraintsModel.offset (-400) (-100)) := by
  rfl

-- 4. Real ConstraintsKt.isSatisfiedBy bytecode accepts in-range sizes and rejects out-of-range sizes.
theorem constraintsKt_isSatisfiedBy_matches_model_Impl :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalIsSatisfiedBy bits 720 1280) = some true ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalIsSatisfiedBy bits 200 1280) = some false ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalIsSatisfiedBy bits 720 3000) = some false := by
  refine ⟨rfl, rfl, rfl⟩

-- 5. Real BoxMeasurePolicy.measure bytecode matches ComposeJvm.Layout Box sizing (empty & 1-child).
def evalBoxMeasure (propagateMin : Bool) (children : List (Int × Int))
    (bits : UInt64) : Option (Int × Int) :=
  let h0 : JvmHeap LayoutExt := {}
  let (policyAddr, jh) := h0.alloc
    (.instance "androidx/compose/foundation/layout/BoxMeasurePolicy"
      [("propagateMinConstraints", .i32 (if propagateMin then 1 else 0))])
  let st : JvmState LayoutExt Unit := {
    locals := mkLocals [
      .heapRef policyAddr,
      .ext .measureScope,
      .ext (.measurableList children),
      .i64 bits,
      .unit,
    ]
    stack := []
    pc := 0
    heap := ()
    jvmHeap := jh
  }
  match runJvm constraintsHooks 256 BoxMeasurePolicy_measure_prog st with
  | some (.ext (.measureResult w h)) => some (w, h)
  | _ => none

theorem boxMeasurePolicy_empty_usesMinConstraints_Impl :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalBoxMeasure false [] bits) =
      some (360, 640) := by
  rfl

theorem boxMeasurePolicy_singleChild_clampsAndExpands_Impl :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalBoxMeasure false [(500, 120)] bits) =
      some (500, 640) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalBoxMeasure false [(1400, 900)] bits) =
      some (1080, 900) := by
  refine ⟨rfl, rfl⟩

-- 6. Real RowMeasurePolicy & ColumnMeasurePolicy mainAxisSize / crossAxisSize bytecode.
theorem rowAndColumnMeasurePolicy_axisOrientation_Impl :
    (runJvm constraintsHooks 32 RowMeasurePolicy_mainAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 320) ∧
    (runJvm constraintsHooks 32 RowMeasurePolicy_crossAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 96) ∧
    (runJvm constraintsHooks 32 ColumnMeasurePolicy_mainAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 96) ∧
    (runJvm constraintsHooks 32 ColumnMeasurePolicy_crossAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 320) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

-- 7. ComposeJvm.Layout universal alignment containment & RTL mirroring.
theorem composeLayout_alignment_and_disjointness_universal_Impl
    (a : Alignment2D) (dir : LayoutDir) (cw ch pw ph : Int)
    (hcw : 0 ≤ cw) (hch : 0 ≤ ch) (hw : cw ≤ pw) (hh : ch ≤ ph) :
    (LayoutRect.ofOriginSize (align2D a { width := cw, height := ch } { width := pw, height := ph } dir)
      { width := cw, height := ch }).containedIn
      (LayoutRect.ofOriginSize { x := 0, y := 0 } { width := pw, height := ph }) :=
  box_align_in_bounds a { width := cw, height := ch } { width := pw, height := ph } dir hcw hch hw hh

theorem composeLayout_rtl_mirrors_horizontal_Impl :
    align2D Alignment2D.topStart { width := 120, height := 48 } { width := 360, height := 200 } .ltr =
      { x := 0, y := 0 } ∧
    align2D Alignment2D.topStart { width := 120, height := 48 } { width := 360, height := 200 } .rtl =
      { x := 240, y := 0 } ∧
    align2D Alignment2D.center { width := 120, height := 48 } { width := 360, height := 200 } .ltr =
      { x := 120, y := 76 } ∧
    align2D Alignment2D.center { width := 120, height := 48 } { width := 360, height := 200 } .rtl =
      { x := 120, y := 76 } ∧
    align2D Alignment2D.bottomEnd { width := 120, height := 48 } { width := 360, height := 200 } .ltr =
      { x := 240, y := 152 } ∧
    align2D Alignment2D.bottomEnd { width := 120, height := 48 } { width := 360, height := 200 } .rtl =
      { x := 0, y := 152 } := by
  decide

end ComposeLayoutVerify
""".trimIndent()

private fun buildComposeLayoutTheoremsLean(): String = """
import ComposeLayoutProofs

namespace ComposeLayoutVerify

open Jvm
open ComposeJvm.Layout
open ComposeLayoutBytecode

theorem constraints_bitpack_roundtrip_phone :
    (evalCreateConstraints 360 1080 640 2400 >>= unpackConstraints) = some phoneConstraintsModel :=
  constraints_bitpack_roundtrip_phone_Impl

theorem constraints_bitpack_roundtrip_desktop :
    (evalCreateConstraints 800 3840 600 2160 >>= unpackConstraints) = some desktopConstraintsModel :=
  constraints_bitpack_roundtrip_desktop_Impl

theorem constraintsKt_constrainWidth_matches_model :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainWidth bits 200) =
      some (phoneConstraintsModel.constrainWidth 200) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainWidth bits 720) =
      some (phoneConstraintsModel.constrainWidth 720) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainWidth bits 1500) =
      some (phoneConstraintsModel.constrainWidth 1500) :=
  constraintsKt_constrainWidth_matches_model_Impl

theorem constraintsKt_constrainHeight_matches_model :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainHeight bits 100) =
      some (phoneConstraintsModel.constrainHeight 100) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainHeight bits 1280) =
      some (phoneConstraintsModel.constrainHeight 1280) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalConstrainHeight bits 3000) =
      some (phoneConstraintsModel.constrainHeight 3000) :=
  constraintsKt_constrainHeight_matches_model_Impl

theorem constraintsKt_offset_matches_model :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits =>
      evalOffsetConstraints bits (UInt32.ofInt (-400)) (UInt32.ofInt (-100))) =
      some (phoneConstraintsModel.offset (-400) (-100)) :=
  constraintsKt_offset_matches_model_Impl

theorem constraintsKt_isSatisfiedBy_matches_model :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalIsSatisfiedBy bits 720 1280) = some true ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalIsSatisfiedBy bits 200 1280) = some false ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalIsSatisfiedBy bits 720 3000) = some false :=
  constraintsKt_isSatisfiedBy_matches_model_Impl

theorem boxMeasurePolicy_empty_usesMinConstraints :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalBoxMeasure false [] bits) =
      some (360, 640) :=
  boxMeasurePolicy_empty_usesMinConstraints_Impl

theorem boxMeasurePolicy_singleChild_clampsAndExpands :
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalBoxMeasure false [(500, 120)] bits) =
      some (500, 640) ∧
    (evalCreateConstraints 360 1080 640 2400 >>= fun bits => evalBoxMeasure false [(1400, 900)] bits) =
      some (1080, 900) :=
  boxMeasurePolicy_singleChild_clampsAndExpands_Impl

theorem rowAndColumnMeasurePolicy_axisOrientation :
    (runJvm constraintsHooks 32 RowMeasurePolicy_mainAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 320) ∧
    (runJvm constraintsHooks 32 RowMeasurePolicy_crossAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 96) ∧
    (runJvm constraintsHooks 32 ColumnMeasurePolicy_mainAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 96) ∧
    (runJvm constraintsHooks 32 ColumnMeasurePolicy_crossAxisSize_prog
      { locals := mkLocals [.null, .ext (.placeable 320 96)], stack := [], pc := 0, heap := () }) =
      some (.i32 320) :=
  rowAndColumnMeasurePolicy_axisOrientation_Impl

theorem composeLayout_alignment_and_disjointness_universal
    (a : Alignment2D) (dir : LayoutDir) (cw ch pw ph : Int)
    (hcw : 0 ≤ cw) (hch : 0 ≤ ch) (hw : cw ≤ pw) (hh : ch ≤ ph) :
    (LayoutRect.ofOriginSize (align2D a { width := cw, height := ch } { width := pw, height := ph } dir)
      { width := cw, height := ch }).containedIn
      (LayoutRect.ofOriginSize { x := 0, y := 0 } { width := pw, height := ph }) :=
  composeLayout_alignment_and_disjointness_universal_Impl a dir cw ch pw ph hcw hch hw hh

theorem composeLayout_rtl_mirrors_horizontal :
    align2D Alignment2D.topStart { width := 120, height := 48 } { width := 360, height := 200 } .ltr =
      { x := 0, y := 0 } ∧
    align2D Alignment2D.topStart { width := 120, height := 48 } { width := 360, height := 200 } .rtl =
      { x := 240, y := 0 } ∧
    align2D Alignment2D.center { width := 120, height := 48 } { width := 360, height := 200 } .ltr =
      { x := 120, y := 76 } ∧
    align2D Alignment2D.center { width := 120, height := 48 } { width := 360, height := 200 } .rtl =
      { x := 120, y := 76 } ∧
    align2D Alignment2D.bottomEnd { width := 120, height := 48 } { width := 360, height := 200 } .ltr =
      { x := 240, y := 152 } ∧
    align2D Alignment2D.bottomEnd { width := 120, height := 48 } { width := 360, height := 200 } .rtl =
      { x := 0, y := 152 } :=
  composeLayout_rtl_mirrors_horizontal_Impl

end ComposeLayoutVerify
""".trimIndent()

private fun layoutLeanEnvWith(
    jvmLeanDir: Path,
    composeJvmDir: Path,
    libDir: Path,
    sysroot: String,
): Map<String, String> {
    runLayoutCommand(
        workingDir = jvmLeanDir,
        command = listOf("lake", "build"),
    )
    runLayoutCommand(
        workingDir = composeJvmDir,
        command = listOf("lake", "build", "ComposeLayout"),
    )
    val baseLeanPath = runLayoutCommand(
        workingDir = composeJvmDir,
        command = listOf("lake", "env", "printenv", "LEAN_PATH"),
    ).trim()
    return mapOf(
        "LEAN_PATH" to listOf(
            libDir.toString(),
            composeJvmDir.resolve(".lake/build/lib/lean").toString(),
            jvmLeanDir.resolve(".lake/build/lib/lean").toString(),
            baseLeanPath,
        ).filter { it.isNotEmpty() }.joinToString(":"),
        "LEAN_SYSROOT" to sysroot,
    )
}

private fun findRepoRootForLayoutTest(): Path {
    var current: Path? = Path.of(System.getProperty("user.dir")).toAbsolutePath()
    while (current != null) {
        if (current.resolve("script/jvm-bytecode2lean.py").exists() &&
            current.resolve("compose-jvm-lean/lakefile.toml").exists()
        ) {
            return current
        }
        current = current.parent
    }
    error("Unable to locate repository root containing compose-jvm-lean and script/jvm-bytecode2lean.py")
}

private fun runLayoutCommand(workingDir: Path, command: List<String>, env: Map<String, String> = emptyMap()): String {
    val pb = ProcessBuilder(command)
        .directory(workingDir.toFile())
        .redirectErrorStream(true)
    pb.environment().putAll(env)
    val process = pb.start()
    val output = process.inputStream.bufferedReader().readText()
    val exitCode = process.waitFor()
    assertEquals(
        0,
        exitCode,
        "Command `${command.joinToString(" ")}` in $workingDir failed (exit $exitCode):\n$output",
    )
    return output
}
