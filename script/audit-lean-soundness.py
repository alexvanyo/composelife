#!/usr/bin/env python3
#
# Copyright 2026 The Android Open Source Project
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#      https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
#
"""Static anti-proof-theater & soundness auditor for ComposeLife Lean JVM bytecode proofs.

Scans `*/lean/proofs/KotlinJvmEquiv/*.lean` (and `desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean`
vs `*/lean/hooked-methods.txt`) for high-signal proof-theater patterns discovered in adversarial reviews:

  1. SYNTHETIC_BYTECODE: Hand-written `List JvmInstr` / `Jvm.JvmInstr` programs inside proof files
     instead of lifting the real `.class` file via `jvm-bytecode2lean.py`.
  2. FORGED_CONCURRENCY_META: Hand-crafted `volatileFields :=` / `finalFields :=` list literals
     in proof files instead of passing `KotlinJvmBytecode.volatileFields` / `.finalFields`.
  3. NONE_THROW_ASSERTION: `runJvmRes ... = none` in a theorem statement (indistinguishable from
     out-of-fuel or an unhandled hook; exception paths must use `runJvmResWithHandlers ... = some (.thrown ...)`).
  4. UNUSED_THEOREM_BINDER: Underscore-prefixed named binders `(_foo : T)` in theorem signatures.
  5. WILDCARD_PROJECT_DESC: Hooks matching `"com/alexvanyo/composelife/..."` with a wildcard `_`
     on the JVM method descriptor `desc` (risks overload confusion).
  6. DUPLICATE_PRIVATE_DECL: Duplicate `private` declaration names in the same namespace across
     sibling proof files in a module (causes Lean 4.34 `lean-replay-audit` panics).
  7. CLOSED_WORLD_INTERFACE_BYPASS: `invokeinterface` sites on first-party interfaces listed in
     `hooked-methods.txt` as `project-cross-module` rather than `project-closed-world` (signals an
     interface `.class` bypassing `ClosedWorld.lean`).

Usage:
  python3 script/audit-lean-soundness.py                  # Full report across all 30 Lean modules
  python3 script/audit-lean-soundness.py --module ui-app  # Single module report
  python3 script/audit-lean-soundness.py --strict         # Exit non-zero if any CRITICAL finding exists
"""

from __future__ import annotations

import argparse
import glob
import os
import re
import sys
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


@dataclass
class Finding:
    severity: str  # CRITICAL | WARNING
    code: str
    module: str
    file: str
    line: int
    detail: str


def strip_line_comment(line: str) -> str:
    idx = line.find("--")
    return line if idx == -1 else line[:idx]


def audit_proof_file(module: str, path: Path) -> list[Finding]:
    findings: list[Finding] = []
    rel = str(path.relative_to(REPO_ROOT))
    lines = path.read_text(encoding="utf-8").splitlines()

    in_block_comment = False
    in_theorem_sig = False
    theorem_start_line = 0
    theorem_buf: list[str] = []

    for lineno, raw in enumerate(lines, 1):
        line = raw
        if "/-" in line and "-/" not in line:
            in_block_comment = True
            continue
        if in_block_comment:
            if "-/" in line:
                in_block_comment = False
            continue
        code = strip_line_comment(line)

        # 1. Hand-written synthetic List JvmInstr bytecode in proof files (ignore `.drop`/`.take` slices of real `*_prog`)
        if re.search(r"\b(?:def|private\s+def|abbrev)\s+\S+\s*:\s*List\s+(?:Jvm\.)?JvmInstr\b", code):
            rhs = code.split(":=", 1)[1].strip() if ":=" in code else ""
            if "_prog.drop" not in rhs and "_prog.take" not in rhs and not re.match(r"^[A-Za-z0-9_]+_prog\b", rhs):
                findings.append(
                    Finding(
                        "CRITICAL",
                        "SYNTHETIC_BYTECODE",
                        module,
                        rel,
                        lineno,
                        f"Hand-written `List JvmInstr` in proof file: {code.strip()}",
                    )
                )

        # 2. Forged volatileFields / finalFields literal list
        if re.search(r"\b(?:volatileFields|finalFields)\s*:=\s*\[", code):
            if "[]" not in code and "KotlinJvmBytecode" not in code:
                findings.append(
                    Finding(
                        "CRITICAL",
                        "FORGED_CONCURRENCY_META",
                        module,
                        rel,
                        lineno,
                        f"Hand-crafted volatileFields/finalFields list: {code.strip()}",
                    )
                )
        if re.search(r"\b(?:volatileFields|finalFields)\s*:=\s*\S+\s*\+\+", code) or re.search(
            r"\+\+\s*\[\s*\(", code
        ):
            if "volatile" in code.lower() or "finalfields" in code.lower():
                findings.append(
                    Finding(
                        "CRITICAL",
                        "FORGED_CONCURRENCY_META",
                        module,
                        rel,
                        lineno,
                        f"Appended custom entries to volatileFields/finalFields: {code.strip()}",
                    )
                )

        # 5. Wildcard `_` on JVM descriptor for first-party project class hooks
        if re.search(r'"com/alexvanyo/composelife/[^"]+"\s*,\s*"[^"]+"\s*,\s*_\s*,', code):
            findings.append(
                Finding(
                    "WARNING",
                    "WILDCARD_PROJECT_DESC",
                    module,
                    rel,
                    lineno,
                    f"Wildcard `_` descriptor on project class hook: {code.strip()}",
                )
            )

        # Track theorem signatures for (3) `= none` assertions and (4) unused `_name` binders
        if re.match(r"^\s*(?:private\s+)?theorem\s+", code):
            in_theorem_sig = True
            theorem_start_line = lineno
            theorem_buf = [code]
        elif in_theorem_sig:
            theorem_buf.append(code)

        if in_theorem_sig and (":=" in code):
            sig = " ".join(theorem_buf).split(":=", 1)[0]
            in_theorem_sig = False
            # 3. `runJvmRes... = none` in theorem statement
            if re.search(r"\b(?:runJvmRes|runJvmVal|runJvmResFast|runJvmResWithHandlers)\b[^=]*=\s*none\b", sig):
                findings.append(
                    Finding(
                        "WARNING",
                        "NONE_THROW_ASSERTION",
                        module,
                        rel,
                        theorem_start_line,
                        "Theorem asserts `runJvm* ... = none` (use `runJvmResWithHandlers ... = some (.thrown ...)` for throws)",
                    )
                )
            # 4. Unused `_foo` named binders in theorem signature
            for m in re.finditer(r"\(\s*(_[A-Za-z][A-Za-z0-9_']*)\s*:", sig):
                findings.append(
                    Finding(
                        "WARNING",
                        "UNUSED_THEOREM_BINDER",
                        module,
                        rel,
                        theorem_start_line,
                        f"Unused underscore-prefixed theorem binder `{m.group(1)}`",
                    )
                )

    return findings


def audit_duplicate_privates(module: str, proof_dir: Path) -> list[Finding]:
    seen: dict[tuple[str, str], tuple[str, int]] = {}
    findings: list[Finding] = []
    for path in sorted(proof_dir.glob("*.lean")):
        rel = str(path.relative_to(REPO_ROOT))
        ns = ""
        for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            mn = re.match(r"^namespace\s+(\S+)", raw)
            if mn:
                ns = mn.group(1)
            m = re.match(
                r"^private\s+(?:def|theorem|lemma|abbrev|structure|inductive|instance|noncomputable\s+def)\s+([A-Za-z0-9_.']+)",
                raw,
            )
            if m:
                key = (ns, m.group(1))
                if key in seen and seen[key][0] != rel:
                    findings.append(
                        Finding(
                            "WARNING",
                            "DUPLICATE_PRIVATE_DECL",
                            module,
                            rel,
                            lineno,
                            f"Duplicate private `{m.group(1)}` in namespace `{ns}` (also in {seen[key][0]}:{seen[key][1]})",
                        )
                    )
                else:
                    seen[key] = (rel, lineno)
    return findings


def audit_closed_world_bypasses(target_modules: list[str]) -> list[Finding]:
    cw_path = REPO_ROOT / "desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean"
    if not cw_path.is_file():
        return []
    cw_text = cw_path.read_text(encoding="utf-8")
    cw_ifaces = set(re.findall(r'\(\s*"(com/alexvanyo/composelife/[^"]+)"\s*,\s*\[', cw_text))

    findings: list[Finding] = []
    seen_ifaces: set[tuple[str, str]] = set()
    for mod in target_modules:
        hm_path = REPO_ROOT / mod / "lean/hooked-methods.txt"
        if not hm_path.is_file():
            continue
        section = ""
        for lineno, line in enumerate(hm_path.read_text(encoding="utf-8").splitlines(), 1):
            s = line.strip()
            if s.startswith("[") and s.endswith("]"):
                section = s[1:-1]
                continue
            if section == "project-cross-module" and s.startswith("invokeinterface com/alexvanyo/composelife/"):
                m = re.match(r"^invokeinterface\s+(com/alexvanyo/composelife/\S+)\s+", s)
                if m:
                    iface = m.group(1)
                    if iface not in cw_ifaces and (mod, iface) not in seen_ifaces:
                        seen_ifaces.add((mod, iface))
                        findings.append(
                            Finding(
                                "CRITICAL",
                                "CLOSED_WORLD_INTERFACE_BYPASS",
                                mod,
                                str(hm_path.relative_to(REPO_ROOT)),
                                lineno,
                                f"`invokeinterface {iface}` classified as project-cross-module but NOT in ClosedWorld.lean",
                            )
                        )
    return findings


def main() -> int:
    parser = argparse.ArgumentParser(description="Static anti-proof-theater & soundness audit for Lean JVM proofs.")
    parser.add_argument("--module", help="Audit a single Gradle module directory (e.g. ui-app)")
    parser.add_argument("--strict", action="store_true", help="Exit 1 if any CRITICAL finding is reported")
    parser.add_argument("--summary-only", action="store_true", help="Print counts by finding code only")
    args = parser.parse_args()

    if args.module:
        modules = [args.module]
    else:
        modules = sorted(
            os.path.dirname(os.path.relpath(p, REPO_ROOT))
            for p in glob.glob(str(REPO_ROOT / "*/build.gradle.kts"))
            if "convention.lean" in Path(p).read_text(encoding="utf-8")
        )

    findings: list[Finding] = []
    for mod in modules:
        proof_dir = REPO_ROOT / mod / "lean/proofs/KotlinJvmEquiv"
        if proof_dir.is_dir():
            for path in sorted(proof_dir.glob("*.lean")):
                findings.extend(audit_proof_file(mod, path))
            findings.extend(audit_duplicate_privates(mod, proof_dir))

    findings.extend(audit_closed_world_bypasses(modules))

    by_code: dict[str, int] = {}
    crit_count = 0
    warn_count = 0
    for f in findings:
        by_code[f.code] = by_code.get(f.code, 0) + 1
        if f.severity == "CRITICAL":
            crit_count += 1
        else:
            warn_count += 1

    print(f"Soundness audit across {len(modules)} Lean module(s): {crit_count} CRITICAL, {warn_count} WARNING")
    for code, count in sorted(by_code.items()):
        print(f"  {code}: {count}")

    if not args.summary_only and findings:
        print("\nDetails:")
        for f in findings:
            print(f"[{f.severity}] {f.code} {f.file}:{f.line} — {f.detail}")

    if args.strict and crit_count > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
