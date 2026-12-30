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
"""Auditable inventory and burndown tracker for Lean JVM bytecode hooks.

Inspects all lifted JVM bytecode definitions (`JvmBytecode.lean` and
`KotlinJvmBytecode.lean`) across Lean-verified Gradle modules, classifies every
invoked callee against:
  1. Same-module lifted classes (`self-lifted`)
  2. Generic `jvm-lean/Jvm/Semantics.lean` handlers (`jvm-lean-generic`)
  3. Cross-module verified first-party classes (`project-cross-module`)
  4. Closed-world verified first-party interfaces & abstract classes (`project-closed-world`)
  5. Unverified first-party classes (`project-unverified`, primary burndown targets)
  6. External runtime / library methods (`external-runtime`)

Maintains per-module committed baselines at `<module>/lean/hooked-methods.txt`
and a repo-wide burndown dashboard at `docs/lean-hooked-methods.md`.

Usage:
    # Regenerate all `<module>/lean/hooked-methods.txt` baselines and
    # `docs/lean-hooked-methods.md`:
    python3 script/audit-lean-hooks.py --update

    # Verify a single module against its committed baseline (used by Gradle):
    python3 script/audit-lean-hooks.py --check-module ui-app \\
        --bytecode-dir ui-app/build/generated/lean/jvm \\
        --baseline ui-app/lean/hooked-methods.txt

    # Verify all modules and `docs/lean-hooked-methods.md` are up to date:
    python3 script/audit-lean-hooks.py --check-all
"""

from __future__ import annotations

import argparse
import collections
import dataclasses
import pathlib
import re
import struct
import sys
import zipfile

PROJECT_PREFIX = "com/alexvanyo/composelife/"

ACC_PRIVATE = 0x0002
ACC_FINAL = 0x0010
ACC_INTERFACE = 0x0200
ACC_ABSTRACT = 0x0400

LEAN_STR = r'"((?:[^"\\]|\\.)*)"'

INVOKE_RE = re.compile(
    rf"\.(invokestatic|invokevirtual|invokeinterface|invokespecial)\s+{LEAN_STR}\s+{LEAN_STR}\s+{LEAN_STR}"
)
INDY_RE = re.compile(
    rf'\.invokedynamic\s+"LambdaMetafactory"\s+{LEAN_STR}\s+{LEAN_STR}'
)
INDY_TARGET_RE = re.compile(
    r'^(REF_\w+)\s+("[^"]+"|[^.\s]+)\.("[^"]+"|[^:\s]+):(.+)$'
)
PROG_DEF_RE = re.compile(r"^def\s+([A-Za-z0-9_']+)_prog\s*:")

REF_KIND_MAP = {
    "REF_invokeStatic": "invokestatic",
    "REF_invokeVirtual": "invokevirtual",
    "REF_invokeInterface": "invokeinterface",
    "REF_invokeSpecial": "invokespecial",
    "REF_newInvokeSpecial": "invokespecial",
}

SKIP_DIRS = {".git", ".gradle", ".lake", "build", "build-logic"}


@dataclasses.dataclass(frozen=True)
class ModuleLeanConfig:
    module_id: str  # e.g. "ui-app" or "foo/bar"
    gradle_path: str  # e.g. ":ui-app" or ":foo:bar"
    build_file: pathlib.Path
    lean_dir: pathlib.Path
    lifted_classes: frozenset[str]
    lifted_dependency_classes: frozenset[str]
    unlifted_methods: frozenset[str]
    lean_deps: frozenset[str]

    def all_lifted_classes(self) -> frozenset[str]:
        return self.lifted_classes | self.lifted_dependency_classes


@dataclasses.dataclass(frozen=True)
class CallSite:
    kind: str
    cls: str
    method: str
    desc: str

    def key(self) -> tuple[str, str, str, str]:
        return (self.kind, self.cls, self.method, self.desc)

    def format_base(self) -> str:
        return f"{self.kind} {self.cls} {self.method} {self.desc}"


@dataclasses.dataclass
class ModuleAuditResult:
    config: ModuleLeanConfig
    self_lifted: set[CallSite]
    jvm_lean_generic: set[CallSite]
    project_unverified: set[CallSite]
    project_closed_world: dict[CallSite, tuple[str, ...]]
    project_cross_module: dict[CallSite, tuple[tuple[str, ...], bool]]
    dependency_verified: dict[CallSite, tuple[tuple[str, ...], bool]]
    external_runtime: set[CallSite]
    callers_by_site: dict[CallSite, set[str]]

    def total_hooked(self) -> int:
        return (
            len(self.project_unverified)
            + len(self.project_closed_world)
            + len(self.project_cross_module)
            + len(self.dependency_verified)
            + len(self.external_runtime)
        )


def strip_lean_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    text = re.sub(r"--.*", "", text)
    return text


def parse_closed_world_manifest(repo_root: pathlib.Path) -> dict[str, tuple[str, ...]]:
    manifest_file = repo_root / "desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean"
    if not manifest_file.is_file():
        return {}
    stripped = strip_lean_comments(manifest_file.read_text(encoding="utf-8"))
    entries: dict[str, tuple[str, ...]] = {}
    for match in re.finditer(r'\(\s*"([A-Za-z0-9_$/-]+)"\s*,\s*\[([^\]]*)\]\s*\)', stripped, re.S):
        supertype = match.group(1)
        impls = tuple(sorted(set(re.findall(r'"([A-Za-z0-9_$/#-]+)"', match.group(2)))))
        if impls:
            entries[supertype] = impls
    return entries


def strip_kotlin_comments(text: str) -> str:
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"//.*", "", text)
    return text


def extract_lean_block(text: str) -> str | None:
    match = re.search(r"(?m)^\s*lean\s*\{", text)
    if not match:
        return None
    depth = 0
    start = match.end() - 1
    for i in range(start, len(text)):
        ch = text[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start : i + 1]
    return None


def parse_string_list_calls(joined_block: str, prop_name: str) -> list[str]:
    values: list[str] = []
    pattern = re.compile(rf"\b{re.escape(prop_name)}\.(?:addAll|add)\s*\(([^)]*)\)", re.S)
    for match in pattern.finditer(joined_block):
        for raw in re.findall(r'"([^"]*)"', match.group(1)):
            values.append(raw.replace(r"\$", "$"))
    return values


def parse_module_lean_config(repo_root: pathlib.Path, build_file: pathlib.Path) -> ModuleLeanConfig | None:
    raw = build_file.read_text(encoding="utf-8")
    if "convention.lean" not in raw and "com.alexvanyo.composelife.lean" not in raw:
        return None
    clean = strip_kotlin_comments(raw)
    block = extract_lean_block(clean)
    if block is None:
        return None

    rel_dir = build_file.parent.relative_to(repo_root)
    module_id = rel_dir.as_posix()
    gradle_path = ":" + module_id.replace("/", ":")
    lean_dir = build_file.parent / "lean"

    pkg_match = re.search(r'\bpackageName\s*=\s*"([^"]+)"', block)
    default_pkg = pkg_match.group(1) if pkg_match else ""

    joined = re.sub(r'"\s*\+\s*"', "", block)

    lifted: set[str] = set()
    desktop_classes_dir = build_file.parent / "build/classes/kotlin/desktop/main"
    for spec in parse_string_list_calls(joined, "kotlinBytecodeClassPaths"):
        if spec.endswith("/"):
            dir_path = desktop_classes_dir / spec
            if dir_path.is_dir():
                for cf in dir_path.rglob("*.class"):
                    rel_cls = cf.relative_to(desktop_classes_dir).as_posix()
                    lifted.add(rel_cls.removesuffix(".class"))
        else:
            lifted.add(spec.removesuffix(".class"))

    entries_match = re.search(r"\bentries\s*\{(.*)\}", block, re.S)
    if entries_match:
        for reg_match in re.finditer(
            r'register\s*\(\s*"([^"]+)"\s*\)\s*\{([^}]*)\}', entries_match.group(1), re.S
        ):
            entry_name = reg_match.group(1)
            entry_body = reg_match.group(2)
            epkg_match = re.search(r'\bpackageName\s*=\s*"([^"]+)"', entry_body)
            epkg = epkg_match.group(1) if epkg_match else default_pkg
            cap_name = entry_name[0].upper() + entry_name[1:]
            pkg_path = epkg.replace(".", "/")
            lifted.add(f"{pkg_path}/{cap_name}LeanKt")

    lifted_deps: set[str] = {
        spec.removesuffix(".class")
        for spec in parse_string_list_calls(joined, "dependencyBytecodeClassPaths")
    }

    unlifted = frozenset(parse_string_list_calls(joined, "kotlinBytecodeUnliftedMethods"))
    lean_deps = frozenset(
        dep.lstrip(":").replace(":", "/")
        for dep in parse_string_list_calls(joined, "leanDependencies")
    )

    return ModuleLeanConfig(
        module_id=module_id,
        gradle_path=gradle_path,
        build_file=build_file,
        lean_dir=lean_dir,
        lifted_classes=frozenset(lifted),
        lifted_dependency_classes=frozenset(lifted_deps),
        unlifted_methods=unlifted,
        lean_deps=lean_deps,
    )


def discover_lean_modules(repo_root: pathlib.Path) -> dict[str, ModuleLeanConfig]:
    modules: dict[str, ModuleLeanConfig] = {}
    for root, dirs, files in pathlib.os.walk(repo_root):
        dirs[:] = sorted(d for d in dirs if not d.startswith(".") and d not in SKIP_DIRS)
        if "build.gradle.kts" not in files:
            continue
        build_file = pathlib.Path(root) / "build.gradle.kts"
        if build_file.parent == repo_root:
            continue
        cfg = parse_module_lean_config(repo_root, build_file)
        if cfg is not None:
            modules[cfg.module_id] = cfg
    return dict(sorted(modules.items()))


def extract_lean_def_body(text: str, def_name: str) -> str:
    match = re.search(rf"(?m)^def\s+{re.escape(def_name)}\b", text)
    if not match:
        raise RuntimeError(f"Could not find `def {def_name}` in jvm-lean/Jvm/Semantics.lean")
    rest = text[match.start() :]
    next_decl = re.search(
        r"(?m)^(?:private\s+)?(?:def|theorem|lemma|structure|inductive|abbrev|/--)\b",
        rest[1:],
    )
    if next_decl:
        return rest[: next_decl.start() + 1]
    return rest


def parse_jvm_lean_generic_handlers(
    semantics_file: pathlib.Path,
) -> set[tuple[str, str, str, str | None]]:
    """Parse generic invoke handlers from `jvm-lean/Jvm/Semantics.lean`.

    Returns a set of `(kind, cls, method, desc_or_none)` where `None` matches
    any descriptor for `(kind, cls, method)`.
    """
    text = semantics_file.read_text(encoding="utf-8")
    handlers: set[tuple[str, str, str, str | None]] = set()

    def parse_cls_dispatched(def_name: str, kind: str) -> None:
        body = extract_lean_def_body(text, def_name)
        current_cls: str | None = None
        matches_desc = False
        for line in body.splitlines():
            stripped = line.strip()
            if stripped.startswith("--"):
                continue
            cls_match = re.match(r'^  \|\s*"([^"]+)"\s*=>\s*$', line)
            if cls_match:
                current_cls = cls_match.group(1)
                matches_desc = False
                continue
            if re.match(r"^  \|\s*_\s*=>", line):
                current_cls = None
                matches_desc = False
                continue
            if current_cls is None:
                continue
            if stripped.startswith("match method, desc,"):
                matches_desc = True
                continue
            if stripped.startswith("match method,"):
                matches_desc = False
                continue
            if matches_desc:
                arm = re.match(r'^\|\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,', stripped)
                if arm:
                    handlers.add((kind, current_cls, arm.group(1), arm.group(2)))
            else:
                arm = re.match(r'^\|\s*"([^"]+)"\s*,', stripped)
                if arm:
                    handlers.add((kind, current_cls, arm.group(1), None))

    parse_cls_dispatched("stepInvokeVirtualGeneric", "invokevirtual")
    parse_cls_dispatched("stepInvokeSpecialGeneric", "invokespecial")
    parse_cls_dispatched("stepInvokeStaticGeneric", "invokestatic")
    parse_cls_dispatched("stepInvokeStaticKotlin25", "invokestatic")

    iface_body = extract_lean_def_body(text, "stepInvokeInterfaceGeneric")
    for line in iface_body.splitlines():
        stripped = line.strip()
        if stripped.startswith("--"):
            continue
        arm = re.match(r'^\|\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,', stripped)
        if arm:
            handlers.add(("invokeinterface", arm.group(1), arm.group(2), arm.group(3)))

    if len(handlers) < 30:
        raise RuntimeError(
            f"Expected >= 30 generic handlers from {semantics_file}, parsed only {len(handlers)}"
        )
    return handlers


def is_unlifted(unlifted: frozenset[str], cls: str, method: str, desc: str) -> bool:
    return f"{cls}.{method}:{desc}" in unlifted or f"{cls}.{method}" in unlifted


def unescape_lean_str(s: str) -> str:
    return s.replace(r'\"', '"').replace(r"\\", "\\")


def strip_javap_quotes(s: str) -> str:
    if len(s) >= 2 and s[0] == '"' and s[-1] == '"':
        return s[1:-1]
    return s


def parse_bytecode_invokes(bytecode_dir: pathlib.Path) -> tuple[set[CallSite], dict[CallSite, set[str]]]:
    sites: set[CallSite] = set()
    callers: dict[CallSite, set[str]] = collections.defaultdict(set)
    if not bytecode_dir.is_dir():
        raise FileNotFoundError(
            f"Generated Lean bytecode directory not found: {bytecode_dir}. "
            "Run `./gradlew verifyLeanJvmBytecode` first."
        )
    lean_files = sorted(
        f for f in bytecode_dir.iterdir() if f.is_file() and f.name in {"JvmBytecode.lean", "KotlinJvmBytecode.lean"}
    )
    if not lean_files:
        raise FileNotFoundError(
            f"No JvmBytecode.lean or KotlinJvmBytecode.lean found in {bytecode_dir}."
        )
    for lean_file in lean_files:
        for line in lean_file.read_text(encoding="utf-8").splitlines():
            prog_match = PROG_DEF_RE.match(line)
            if not prog_match:
                continue
            caller = prog_match.group(1)
            for kind, raw_cls, raw_method, raw_desc in INVOKE_RE.findall(line):
                cls = strip_javap_quotes(unescape_lean_str(raw_cls))
                method = strip_javap_quotes(unescape_lean_str(raw_method))
                desc = unescape_lean_str(raw_desc)
                site = CallSite(kind=kind, cls=cls, method=method, desc=desc)
                sites.add(site)
                callers[site].add(caller)
            for raw_arg, _raw_desc in INDY_RE.findall(line):
                arg = unescape_lean_str(raw_arg)
                target_match = INDY_TARGET_RE.match(arg)
                if not target_match:
                    continue
                ref_kind, raw_cls, raw_method, desc = target_match.groups()
                mapped = REF_KIND_MAP.get(ref_kind)
                if mapped:
                    cls = strip_javap_quotes(raw_cls)
                    method = strip_javap_quotes(raw_method)
                    site = CallSite(kind=mapped, cls=cls, method=method, desc=desc)
                    sites.add(site)
                    callers[site].add(caller)
    return sites, callers


@dataclasses.dataclass(frozen=True)
class ClassFileMeta:
    name: str
    access_flags: int
    super_name: str | None
    methods: dict[tuple[str, str], int]

    @property
    def is_final_concrete(self) -> bool:
        return (self.access_flags & ACC_FINAL) != 0 and (
            self.access_flags & (ACC_ABSTRACT | ACC_INTERFACE)
        ) == 0


def parse_class_file_meta(data: bytes) -> ClassFileMeta | None:
    """Parse minimal JVM class access flags, superclass, and method access flags."""
    if len(data) < 10 or struct.unpack_from(">I", data, 0)[0] != 0xCAFEBABE:
        return None
    cp_count = struct.unpack_from(">H", data, 8)[0]
    pos = 10
    utf8: dict[int, str] = {}
    cls_pool: dict[int, int] = {}
    idx = 1
    while idx < cp_count:
        tag = data[pos]
        pos += 1
        if tag == 1:  # CONSTANT_Utf8
            length = struct.unpack_from(">H", data, pos)[0]
            pos += 2
            utf8[idx] = data[pos : pos + length].decode("utf-8", errors="replace")
            pos += length
            idx += 1
        elif tag in (3, 4):  # Integer, Float
            pos += 4
            idx += 1
        elif tag in (5, 6):  # Long, Double
            pos += 8
            idx += 2
        elif tag == 7:  # Class
            cls_pool[idx] = struct.unpack_from(">H", data, pos)[0]
            pos += 2
            idx += 1
        elif tag in (8, 16, 19, 20):  # String, MethodType, Module, Package
            pos += 2
            idx += 1
        elif tag in (9, 10, 11, 12, 17, 18):  # Fieldref..InvokeDynamic
            pos += 4
            idx += 1
        elif tag == 15:  # MethodHandle
            pos += 3
            idx += 1
        else:
            return None
    acc_flags, this_idx, super_idx = struct.unpack_from(">HHH", data, pos)
    pos += 6
    this_name = utf8.get(cls_pool.get(this_idx, -1), "")
    super_name = utf8.get(cls_pool.get(super_idx, -1), "") if super_idx else None
    iface_count = struct.unpack_from(">H", data, pos)[0]
    pos += 2 + iface_count * 2
    fields_count = struct.unpack_from(">H", data, pos)[0]
    pos += 2
    for _ in range(fields_count):
        pos += 6
        attr_count = struct.unpack_from(">H", data, pos)[0]
        pos += 2
        for _ in range(attr_count):
            attr_len = struct.unpack_from(">I", data, pos + 2)[0]
            pos += 6 + attr_len
    methods_count = struct.unpack_from(">H", data, pos)[0]
    pos += 2
    methods: dict[tuple[str, str], int] = {}
    for _ in range(methods_count):
        m_acc, m_name_idx, m_desc_idx, attr_count = struct.unpack_from(">HHHH", data, pos)
        pos += 8
        for _ in range(attr_count):
            attr_len = struct.unpack_from(">I", data, pos + 2)[0]
            pos += 6 + attr_len
        methods[(utf8.get(m_name_idx, ""), utf8.get(m_desc_idx, ""))] = m_acc
    return ClassFileMeta(
        name=this_name,
        access_flags=acc_flags,
        super_name=super_name,
        methods=methods,
    )


class ProjectClassMetaCache:
    """Lazy, cached loader for compiled first-party JVM `.class` metadata."""

    def __init__(self, all_modules: dict[str, ModuleLeanConfig]) -> None:
        self._all_modules = all_modules
        self._class_to_modules: dict[str, list[ModuleLeanConfig]] = collections.defaultdict(list)
        for mod in all_modules.values():
            for cls in mod.lifted_classes:
                self._class_to_modules[cls].append(mod)
        self._cache: dict[str, ClassFileMeta | None] = {}

    def _read_from_module(self, mod: ModuleLeanConfig, cls: str) -> ClassFileMeta | None:
        mod_dir = mod.build_file.parent
        for sub in ("build/classes/kotlin/desktop/main", "build/classes/kotlin/jvm/main"):
            cf = mod_dir / sub / f"{cls}.class"
            if cf.is_file():
                return parse_class_file_meta(cf.read_bytes())
        libs_dir = mod_dir / "build/libs"
        if libs_dir.is_dir():
            entry_name = f"{cls}.class"
            for jar_path in sorted(libs_dir.glob("*.jar")):
                name_lower = jar_path.name.lower()
                if "test" in name_lower or "sources" in name_lower or "javadoc" in name_lower:
                    continue
                try:
                    with zipfile.ZipFile(jar_path) as zf:
                        if entry_name in zf.namelist():
                            return parse_class_file_meta(zf.read(entry_name))
                except (zipfile.BadZipFile, OSError):
                    continue
        return None

    def get(self, cls: str) -> ClassFileMeta | None:
        if cls in self._cache:
            return self._cache[cls]
        meta: ClassFileMeta | None = None
        for mod in self._class_to_modules.get(cls, ()):
            meta = self._read_from_module(mod, cls)
            if meta is not None:
                break
        if meta is None:
            for mod in self._all_modules.values():
                meta = self._read_from_module(mod, cls)
                if meta is not None:
                    break
        self._cache[cls] = meta
        return meta

    def find_final_first_party_declarer(self, cls: str, method: str, desc: str) -> str | None:
        """Walk first-party superclasses of `cls`; return the class declaring `(method, desc)` as
        concrete `ACC_FINAL` or `ACC_PRIVATE`, or `None` if abstract, overridable, external, or unknown."""
        seen: set[str] = set()
        cur: str | None = cls
        while cur is not None and cur.startswith(PROJECT_PREFIX) and cur not in seen:
            seen.add(cur)
            meta = self.get(cur)
            if meta is None:
                return None
            if (meta.access_flags & ACC_INTERFACE) != 0:
                return None
            m_acc = meta.methods.get((method, desc))
            if m_acc is not None:
                if (m_acc & ACC_ABSTRACT) == 0 and (m_acc & (ACC_FINAL | ACC_PRIVATE)) != 0:
                    return cur
                return None
            cur = meta.super_name
        return None


def audit_module(
    cfg: ModuleLeanConfig,
    all_modules: dict[str, ModuleLeanConfig],
    generic_handlers: set[tuple[str, str, str, str | None]],
    closed_world_manifest: dict[str, tuple[str, ...]],
    bytecode_dir: pathlib.Path,
    class_meta_cache: ProjectClassMetaCache | None = None,
) -> ModuleAuditResult:
    sites, callers = parse_bytecode_invokes(bytecode_dir)
    if class_meta_cache is None:
        class_meta_cache = ProjectClassMetaCache(all_modules)

    class_to_modules: dict[str, list[ModuleLeanConfig]] = collections.defaultdict(list)
    dep_class_to_modules: dict[str, list[ModuleLeanConfig]] = collections.defaultdict(list)
    for other in all_modules.values():
        for cls in other.lifted_classes:
            class_to_modules[cls].append(other)
        for cls in other.lifted_dependency_classes:
            dep_class_to_modules[cls].append(other)

    all_lifted_project_classes: set[str] = set(class_to_modules.keys()) | {
        cls for cls in dep_class_to_modules.keys() if cls.startswith(PROJECT_PREFIX)
    }

    self_lifted: set[CallSite] = set()
    jvm_lean_generic: set[CallSite] = set()
    project_unverified: set[CallSite] = set()
    project_closed_world: dict[CallSite, tuple[str, ...]] = {}
    project_cross_module: dict[CallSite, tuple[tuple[str, ...], bool]] = {}
    dependency_verified: dict[CallSite, tuple[tuple[str, ...], bool]] = {}
    external_runtime: set[CallSite] = set()

    for site in sites:
        if (site.kind, site.cls, site.method, site.desc) in generic_handlers or (
            site.kind,
            site.cls,
            site.method,
            None,
        ) in generic_handlers:
            jvm_lean_generic.add(site)
            continue

        # Dynamic dispatch via `invokeinterface` on a first-party interface cannot be discharged
        # by lifting the interface `.class` alone (whether in the same module or cross-module):
        # every concrete runtime implementation on `:desktop-app`'s classpath must be manifested
        # in `ClosedWorld.lean` and lifted in its owning Gradle module.
        if site.kind == "invokeinterface" and site.cls.startswith(PROJECT_PREFIX):
            cw_impls = closed_world_manifest.get(site.cls)
            if cw_impls and all(impl.split("#", 1)[0] in all_lifted_project_classes for impl in cw_impls):
                project_closed_world[site] = cw_impls
            else:
                project_unverified.add(site)
            continue

        # Dynamic dispatch via `invokevirtual` on a first-party abstract or non-final class cannot
        # be discharged by lifting the superclass `.class` alone unless the resolved method is a
        # concrete `ACC_FINAL`/`ACC_PRIVATE` method declared on a lifted first-party class (which
        # the JVM forbids subclasses from overriding). All abstract, open/overridable, or
        # externally inherited virtual calls must be guarded via `ClosedWorld.lean`.
        if site.kind == "invokevirtual" and site.cls.startswith(PROJECT_PREFIX):
            meta = class_meta_cache.get(site.cls)
            is_polymorphic_receiver = (meta is not None and not meta.is_final_concrete) or (
                meta is None and site.cls in closed_world_manifest
            )
            if is_polymorphic_receiver:
                final_declarer = class_meta_cache.find_final_first_party_declarer(
                    site.cls, site.method, site.desc
                )
                if final_declarer is None:
                    cw_impls = closed_world_manifest.get(site.cls)
                    if cw_impls and all(
                        impl.split("#", 1)[0] in all_lifted_project_classes for impl in cw_impls
                    ):
                        project_closed_world[site] = cw_impls
                    else:
                        project_unverified.add(site)
                    continue
                if final_declarer in cfg.all_lifted_classes() and not is_unlifted(
                    cfg.unlifted_methods, final_declarer, site.method, site.desc
                ):
                    self_lifted.add(site)
                    continue
                other_owners = sorted(
                    other.module_id
                    for other in class_to_modules.get(final_declarer, [])
                    if other.module_id != cfg.module_id
                    and not is_unlifted(other.unlifted_methods, final_declarer, site.method, site.desc)
                )
                if other_owners:
                    has_dep = any(owner in cfg.lean_deps for owner in other_owners)
                    project_cross_module[site] = (tuple(other_owners), has_dep)
                else:
                    project_unverified.add(site)
                continue

        if site.cls in cfg.all_lifted_classes() and not is_unlifted(
            cfg.unlifted_methods, site.cls, site.method, site.desc
        ):
            self_lifted.add(site)
            continue

        if site.cls.startswith(PROJECT_PREFIX):
            other_owners = sorted(
                other.module_id
                for other in class_to_modules.get(site.cls, [])
                if other.module_id != cfg.module_id
                and not is_unlifted(other.unlifted_methods, site.cls, site.method, site.desc)
            )
            if other_owners:
                has_dep = any(owner in cfg.lean_deps for owner in other_owners)
                project_cross_module[site] = (tuple(other_owners), has_dep)
            else:
                cw_impls = closed_world_manifest.get(site.cls)
                if cw_impls and all(impl.split("#", 1)[0] in all_lifted_project_classes for impl in cw_impls):
                    project_closed_world[site] = cw_impls
                else:
                    project_unverified.add(site)
        else:
            dep_owners = sorted(
                other.module_id
                for other in dep_class_to_modules.get(site.cls, [])
                if other.module_id != cfg.module_id
                and not is_unlifted(other.unlifted_methods, site.cls, site.method, site.desc)
            )
            if dep_owners:
                has_dep = any(owner in cfg.lean_deps for owner in dep_owners)
                dependency_verified[site] = (tuple(dep_owners), has_dep)
            else:
                external_runtime.add(site)

    return ModuleAuditResult(
        config=cfg,
        self_lifted=self_lifted,
        jvm_lean_generic=jvm_lean_generic,
        project_unverified=project_unverified,
        project_closed_world=project_closed_world,
        project_cross_module=project_cross_module,
        dependency_verified=dependency_verified,
        external_runtime=external_runtime,
        callers_by_site=callers,
    )


def render_module_baseline(result: ModuleAuditResult) -> str:
    lines: list[str] = [
        f"# Auditable Lean JVM hooked-methods inventory for {result.config.gradle_path}",
        "# Generated by script/audit-lean-hooks.py --update",
        "#",
        "# Summary:",
        f"#   project-unverified:   {len(result.project_unverified)}",
        f"#   project-closed-world: {len(result.project_closed_world)}",
        f"#   project-cross-module: {len(result.project_cross_module)}",
        f"#   dependency-verified:  {len(result.dependency_verified)}",
        f"#   external-runtime:     {len(result.external_runtime)}",
        f"#   total-hooked:         {result.total_hooked()}",
        "#",
        "# Do not edit by hand. After verifying classes or updating hooked calls, run:",
        "#   python3 script/audit-lean-hooks.py --update",
        "",
        "[project-unverified]",
    ]
    for site in sorted(result.project_unverified, key=lambda s: s.key()):
        lines.append(site.format_base())

    lines.extend(["", "[project-closed-world]"])
    for site in sorted(result.project_closed_world.keys(), key=lambda s: s.key()):
        impls = result.project_closed_world[site]
        n = len(impls)
        lines.append(f"{site.format_base()} [closed-world: {n}/{n} impls verified in :desktop-app]")

    lines.extend(["", "[project-cross-module]"])
    for site in sorted(result.project_cross_module.keys(), key=lambda s: s.key()):
        owners, has_dep = result.project_cross_module[site]
        owner_str = ",".join(owners)
        dep_tag = "lean-dep" if has_dep else "missing-lean-dep"
        lines.append(f"{site.format_base()} [verified-in:{owner_str}, {dep_tag}]")

    lines.extend(["", "[dependency-verified]"])
    for site in sorted(result.dependency_verified.keys(), key=lambda s: s.key()):
        owners, has_dep = result.dependency_verified[site]
        owner_str = ",".join(owners)
        dep_tag = "lean-dep" if has_dep else "missing-lean-dep"
        lines.append(f"{site.format_base()} [verified-in:{owner_str}, {dep_tag}]")

    lines.extend(["", "[external-runtime]"])
    for site in sorted(result.external_runtime, key=lambda s: s.key()):
        lines.append(site.format_base())

    lines.append("")
    return "\n".join(lines)


def parse_baseline_sections(text: str) -> dict[str, set[str]]:
    sections: dict[str, set[str]] = {
        "project-unverified": set(),
        "project-closed-world": set(),
        "project-cross-module": set(),
        "dependency-verified": set(),
        "external-runtime": set(),
    }
    current: str | None = None
    for raw_line in text.splitlines():
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("[") and line.endswith("]"):
            current = line[1:-1]
            sections.setdefault(current, set())
            continue
        if current is not None:
            sections[current].add(line)
    return sections


def format_diff_message(module_id: str, baseline_path: pathlib.Path, expected_text: str, actual_text: str) -> str:
    old_sections = parse_baseline_sections(actual_text)
    new_sections = parse_baseline_sections(expected_text)
    out: list[str] = [
        f"Hooked-methods inventory mismatch for :{module_id} ({baseline_path}):",
    ]
    any_entry_diff = False
    for sec in (
        "project-unverified",
        "project-closed-world",
        "project-cross-module",
        "dependency-verified",
        "external-runtime",
    ):
        added = sorted(new_sections.get(sec, set()) - old_sections.get(sec, set()))
        removed = sorted(old_sections.get(sec, set()) - new_sections.get(sec, set()))
        if added or removed:
            any_entry_diff = True
            out.append(f"  [{sec}] (+{len(added)} added, -{len(removed)} removed)")
            for item in added[:25]:
                out.append(f"    + {item}")
            if len(added) > 25:
                out.append(f"    + ... ({len(added) - 25} more)")
            for item in removed[:25]:
                out.append(f"    - {item}")
            if len(removed) > 25:
                out.append(f"    - ... ({len(removed) - 25} more)")
    if not any_entry_diff:
        out.append("  (header counts or formatting changed)")
    out.append("Run `python3 script/audit-lean-hooks.py --update` to refresh baselines and docs/lean-hooked-methods.md.")
    return "\n".join(out)


def package_bucket(cls: str) -> str:
    parts = cls.split("/")
    if cls.startswith("androidx/compose/"):
        return "/".join(parts[:3])
    if cls.startswith("androidx/"):
        return "/".join(parts[:2])
    if cls.startswith("kotlinx/"):
        return "/".join(parts[:2])
    if cls.startswith("kotlin/"):
        return "/".join(parts[:2])
    if cls.startswith("java/"):
        return "/".join(parts[:2])
    if cls.startswith("dev/zacsweers/metro"):
        return "dev/zacsweers/metro"
    if cls.startswith("app/cash/sqldelight"):
        return "app/cash/sqldelight"
    if cls.startswith("org/jetbrains/"):
        return "/".join(parts[:3])
    return "/".join(parts[:2]) if len(parts) >= 2 else cls


def render_dashboard_markdown(
    results: list[ModuleAuditResult],
    closed_world_manifest: dict[str, tuple[str, ...]],
) -> str:
    total_self = sum(len(r.self_lifted) for r in results)
    total_generic = sum(len(r.jvm_lean_generic) for r in results)
    total_unverified = sum(len(r.project_unverified) for r in results)
    total_closed_world = sum(len(r.project_closed_world) for r in results)
    total_cross = sum(len(r.project_cross_module) for r in results)
    total_dep_ver = sum(len(r.dependency_verified) for r in results)
    total_external = sum(len(r.external_runtime) for r in results)
    total_hooked = total_unverified + total_closed_world + total_cross + total_dep_ver + total_external

    unique_unverified: set[CallSite] = set()
    unique_closed_world: set[CallSite] = set()
    unique_cross: set[CallSite] = set()
    unique_dep_ver: set[CallSite] = set()
    unique_external: set[CallSite] = set()
    unique_unverified_classes: dict[str, set[CallSite]] = collections.defaultdict(set)
    unverified_class_modules: dict[str, set[str]] = collections.defaultdict(set)
    missing_lean_dep_entries: list[tuple[str, CallSite, tuple[str, ...]]] = []
    ext_by_bucket: dict[str, set[CallSite]] = collections.defaultdict(set)

    for r in results:
        for site in r.project_unverified:
            unique_unverified.add(site)
            unique_unverified_classes[site.cls].add(site)
            unverified_class_modules[site.cls].add(r.config.gradle_path)
        for site in r.project_closed_world:
            unique_closed_world.add(site)
        for site, (owners, has_dep) in r.project_cross_module.items():
            unique_cross.add(site)
            if not has_dep:
                missing_lean_dep_entries.append((r.config.gradle_path, site, owners))
        for site, (owners, has_dep) in r.dependency_verified.items():
            unique_dep_ver.add(site)
            if not has_dep:
                missing_lean_dep_entries.append((r.config.gradle_path, site, owners))
        for site in r.external_runtime:
            unique_external.add(site)
            ext_by_bucket[package_bucket(site.cls)].add(site)

    lines: list[str] = [
        "# Lean JVM Hooked-Methods Inventory & Burndown Dashboard",
        "",
        "<!-- Generated by `python3 script/audit-lean-hooks.py --update`. Do not edit by hand. -->",
        "",
        "This dashboard tracks every JVM method call (`invokestatic`, `invokevirtual`, `invokeinterface`, `invokespecial`, and `LambdaMetafactory` targets) made by Lean-verified JVM bytecode across all modules, separating verified calls from hooked boundaries so hooked assumptions can be audited and burned down over time.",
        "",
        "## Classification Legend",
        "",
        "| Category | Meaning | Burndown Goal |",
        "|---|---|---|",
        "| **Self-lifted** | Callee class (first-party or lifted dependency JAR) is lifted & verified inside the same module. | Already verified in-module. |",
        "| **`jvm-lean` generic** | Handled centrally by `jvm-lean/Jvm/Semantics.lean` (tested by `JvmSemanticsDifferentialTests`). | Shared JVM operational semantics. |",
        "| **Project unverified** | First-party `com/alexvanyo/composelife/...` method whose class is **not yet lifted in any module** (and not closed-world guarded). | **Primary burndown target**: lift & verify the class (or all concrete runtime subtypes for interfaces/abstract classes). |",
        "| **Project closed-world** | First-party interface or abstract-class dispatch whose complete finite set of concrete runtime implementations/subclasses on `:desktop-app`'s classpath is **lifted & verified in Lean** and enforced by `JvmClosedWorldInterfaceAuditor` (`ClosedWorld.lean`). | Verified across the final application classpath. |",
        "| **Project cross-module** | First-party `com/alexvanyo/composelife/...` method **lifted & verified in another module**. | Wire `leanDependencies` and consume `ComposeLife.<Mod>.Contract` (no duplicate stubs). |",
        "| **Dependency verified** | Third-party dependency JAR class **lifted & verified in another module** via `dependencyBytecodeClassPaths`. | Wire `leanDependencies` and consume the verified dependency model. |",
        "| **External runtime** | Third-party / stdlib / Compose runtime method not yet lifted or handled generically by `jvm-lean`. | Lift directly via `dependencyBytecodeClassPaths` or promote pure JDK/Kotlin helpers into `jvm-lean`. |",
        "",
        "## Repo-Wide Totals",
        "",
        "| Metric | Sum Across Modules | Unique Signatures Repo-Wide |",
        "|---|---:|---:|",
        f"| **Project unverified (burndown target)** | {total_unverified} | {len(unique_unverified)} ({len(unique_unverified_classes)} classes) |",
        f"| **Project closed-world (interfaces/abstract classes guarded in `:desktop-app`)** | {total_closed_world} | {len(unique_closed_world)} ({len(closed_world_manifest)} manifested types) |",
        f"| **Project cross-module (verified upstream)** | {total_cross} | {len(unique_cross)} |",
        f"| **Dependency verified (lifted JAR upstream)** | {total_dep_ver} | {len(unique_dep_ver)} |",
        f"| **External runtime hooks** | {total_external} | {len(unique_external)} |",
        f"| **Total hooked call sites** | {total_hooked} | {len(unique_unverified | unique_closed_world | unique_cross | unique_dep_ver | unique_external)} |",
        f"| Self-lifted (verified in-module) | {total_self} | — |",
        f"| `jvm-lean` generic semantics | {total_generic} | — |",
        "",
        "## Per-Module Breakdown",
        "",
        "| Module | Baseline | Lifted Classes | Self-Lifted | `jvm-lean` Generic | Project Unverified | Closed-World | Project Cross-Module | Dep Verified | External Runtime | Total Hooked |",
        "|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]

    for r in results:
        baseline_rel = f"../{r.config.module_id}/lean/hooked-methods.txt"
        lines.append(
            f"| `{r.config.gradle_path}` | [`hooked-methods.txt`]({baseline_rel}) "
            f"| {len(r.config.all_lifted_classes())} "
            f"| {len(r.self_lifted)} "
            f"| {len(r.jvm_lean_generic)} "
            f"| **{len(r.project_unverified)}** "
            f"| {len(r.project_closed_world)} "
            f"| {len(r.project_cross_module)} "
            f"| {len(r.dependency_verified)} "
            f"| {len(r.external_runtime)} "
            f"| {r.total_hooked()} |"
        )

    lines.extend(
        [
            f"| **Total** | {len(results)} modules "
            f"| **{sum(len(r.config.all_lifted_classes()) for r in results)}** "
            f"| {total_self} "
            f"| {total_generic} "
            f"| **{total_unverified}** "
            f"| {total_closed_world} "
            f"| {total_cross} "
            f"| {total_dep_ver} "
            f"| {total_external} "
            f"| **{total_hooked}** |",
            "",
            "## Top Unverified First-Party Classes (Burndown Queue)",
            "",
            "First-party classes with hooked calls from verified bytecode, ranked by unique hooked method count and number of dependent modules:",
            "",
            "| Rank | Unverified Class | Unique Hooked Methods | Calling Modules |",
            "|---:|---|---:|---|",
        ]
    )

    ranked_classes = sorted(
        unique_unverified_classes.items(),
        key=lambda kv: (-len(kv[1]), -len(unverified_class_modules[kv[0]]), kv[0]),
    )
    for idx, (cls, methods) in enumerate(ranked_classes[:40], start=1):
        mods = ", ".join(f"`{m}`" for m in sorted(unverified_class_modules[cls]))
        lines.append(f"| {idx} | `{cls}` | {len(methods)} | {mods} |")
    if len(ranked_classes) > 40:
        lines.append(
            f"\n_Showing top 40 of {len(ranked_classes)} unverified first-party classes. "
            "See individual `<module>/lean/hooked-methods.txt` files for the complete list._"
        )

    lines.extend(["", "## Cross-Module `leanDependencies` Coverage", ""])
    if not missing_lean_dep_entries:
        lines.append(
            "All cross-module verified project calls have their owning module declared in `leanDependencies`."
        )
    else:
        by_pair: dict[tuple[str, str], int] = collections.defaultdict(int)
        for mod, _site, owners in missing_lean_dep_entries:
            for owner in owners:
                by_pair[(mod, f":{owner.replace('/', ':')}")] += 1
        lines.extend(
            [
                "Cross-module calls where the callee is verified in another module that is **not yet listed** in the caller's `leanDependencies`:",
                "",
                "| Caller Module | Verified Callee Module | Cross-Module Call Count |",
                "|---|---|---:|",
            ]
        )
        for (caller_mod, owner_mod), count in sorted(by_pair.items(), key=lambda kv: (-kv[1], kv[0])):
            lines.append(f"| `{caller_mod}` | `{owner_mod}` | {count} |")

    lines.extend(
        [
            "",
            "## External Runtime Hooks by Package",
            "",
            "| Package Prefix | Unique Hooked Methods |",
            "|---|---:|",
        ]
    )
    for bucket, methods in sorted(ext_by_bucket.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        lines.append(f"| `{bucket}` | {len(methods)} |")

    lines.extend(
        [
            "",
            "## Workflow: Auditing & Burning Down Hooks",
            "",
            "1. **CI enforcement**: Every Lean module registers `checkLeanHookedMethods` (wired into `./gradlew check`), which runs `script/audit-lean-hooks.py --check-module` against `<module>/lean/hooked-methods.txt` after `verifyLeanJvmBytecode`.",
            "2. **Reviewing PR diffs**: Any new hooked assumption appears as a `+` line in `<module>/lean/hooked-methods.txt`; retiring a hook by lifting a class or promoting a helper to `jvm-lean` appears as a `-` line (or moves from `[project-unverified]` to `[project-cross-module]`).",
            "3. **Updating baselines**: After lifting new classes, wiring `leanDependencies`, or modifying hooked calls, regenerate all baselines and this dashboard:",
            "   ```bash",
            "   python3 script/audit-lean-hooks.py --update",
            "   ```",
            "4. **Full repo check**:",
            "   ```bash",
            "   python3 script/audit-lean-hooks.py --check-all",
            "   ```",
            "",
        ]
    )
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--repo-root",
        type=pathlib.Path,
        default=pathlib.Path(__file__).resolve().parent.parent,
        help="Path to repository root (defaults to parent of script/).",
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--update",
        action="store_true",
        help="Regenerate every <module>/lean/hooked-methods.txt and docs/lean-hooked-methods.md.",
    )
    mode.add_argument(
        "--check-all",
        action="store_true",
        help="Verify all <module>/lean/hooked-methods.txt baselines and docs/lean-hooked-methods.md.",
    )
    mode.add_argument(
        "--check-module",
        metavar="MODULE_ID",
        help="Verify a single module (e.g. ui-app) against its baseline file.",
    )
    parser.add_argument(
        "--bytecode-dir",
        type=pathlib.Path,
        help="Override generated Lean bytecode directory for --check-module.",
    )
    parser.add_argument(
        "--baseline",
        type=pathlib.Path,
        help="Override baseline file path for --check-module.",
    )
    args = parser.parse_args()

    repo_root = args.repo_root.resolve()
    semantics_file = repo_root / "jvm-lean/Jvm/Semantics.lean"
    generic_handlers = parse_jvm_lean_generic_handlers(semantics_file)
    all_modules = discover_lean_modules(repo_root)
    closed_world_manifest = parse_closed_world_manifest(repo_root)
    class_meta_cache = ProjectClassMetaCache(all_modules)

    if args.check_module:
        module_id = args.check_module.lstrip(":").replace(":", "/")
        if module_id not in all_modules:
            print(f"ERROR: Unknown Lean module '{module_id}'. Known: {sorted(all_modules)}", file=sys.stderr)
            return 2
        cfg = all_modules[module_id]
        bytecode_dir = (
            args.bytecode_dir.resolve()
            if args.bytecode_dir
            else repo_root / module_id / "build/generated/lean/jvm"
        )
        baseline_path = args.baseline.resolve() if args.baseline else cfg.lean_dir / "hooked-methods.txt"
        result = audit_module(
            cfg, all_modules, generic_handlers, closed_world_manifest, bytecode_dir, class_meta_cache
        )
        expected = render_module_baseline(result)
        if not baseline_path.is_file():
            print(
                f"ERROR: Missing hooked-methods baseline {baseline_path}. "
                "Run `python3 script/audit-lean-hooks.py --update`.",
                file=sys.stderr,
            )
            return 1
        actual = baseline_path.read_text(encoding="utf-8")
        if actual != expected:
            print(format_diff_message(module_id, baseline_path, expected, actual), file=sys.stderr)
            return 1
        if result.project_unverified:
            print(
                f"ERROR {cfg.gradle_path}: {len(result.project_unverified)} project-unverified hook(s) found "
                "(policy requires project-unverified == 0 across all Lean modules):\n"
                + "\n".join(f"  - {s.format_base()}" for s in sorted(result.project_unverified, key=lambda x: x.key()))
                + "\nLift and verify each first-party class in its owning Gradle module's `lean` block "
                "(1:1 Gradle-to-Lean module alignment), or register all concrete runtime implementations in "
                "`desktop-app/lean/ComposeLife/DesktopApp/ClosedWorld.lean` for interfaces/abstract classes.",
                file=sys.stderr,
            )
            return 1
        print(
            f"OK {cfg.gradle_path}: {len(result.project_unverified)} project-unverified, "
            f"{len(result.project_closed_world)} project-closed-world, "
            f"{len(result.project_cross_module)} project-cross-module, "
            f"{len(result.dependency_verified)} dependency-verified, "
            f"{len(result.external_runtime)} external-runtime "
            f"({len(result.self_lifted)} self-lifted, {len(result.jvm_lean_generic)} jvm-lean-generic)"
        )
        return 0

    results: list[ModuleAuditResult] = []
    for module_id, cfg in all_modules.items():
        bytecode_dir = repo_root / module_id / "build/generated/lean/jvm"
        results.append(
            audit_module(
                cfg, all_modules, generic_handlers, closed_world_manifest, bytecode_dir, class_meta_cache
            )
        )

    dashboard_path = repo_root / "docs/lean-hooked-methods.md"
    dashboard_md = render_dashboard_markdown(results, closed_world_manifest)

    if args.update:
        for r in results:
            baseline_path = r.config.lean_dir / "hooked-methods.txt"
            baseline_path.parent.mkdir(parents=True, exist_ok=True)
            baseline_path.write_text(render_module_baseline(r), encoding="utf-8")
        dashboard_path.write_text(dashboard_md, encoding="utf-8")
        total_unv = sum(len(r.project_unverified) for r in results)
        total_cw = sum(len(r.project_closed_world) for r in results)
        total_cross = sum(len(r.project_cross_module) for r in results)
        total_dep = sum(len(r.dependency_verified) for r in results)
        total_ext = sum(len(r.external_runtime) for r in results)
        print(
            f"Updated {len(results)} module baselines and {dashboard_path.relative_to(repo_root)} "
            f"(project-unverified={total_unv}, project-closed-world={total_cw}, "
            f"project-cross-module={total_cross}, "
            f"dependency-verified={total_dep}, external-runtime={total_ext}, "
            f"generic-handlers-parsed={len(generic_handlers)})."
        )
        return 0

    # --check-all
    failures = 0
    for r in results:
        baseline_path = r.config.lean_dir / "hooked-methods.txt"
        expected = render_module_baseline(r)
        if not baseline_path.is_file():
            print(f"ERROR: Missing baseline {baseline_path}", file=sys.stderr)
            failures += 1
            continue
        actual = baseline_path.read_text(encoding="utf-8")
        if actual != expected:
            print(format_diff_message(r.config.module_id, baseline_path, expected, actual), file=sys.stderr)
            failures += 1
        if r.project_unverified:
            print(
                f"ERROR {r.config.gradle_path}: {len(r.project_unverified)} project-unverified hook(s) found "
                "(policy requires project-unverified == 0 across all Lean modules):\n"
                + "\n".join(f"  - {s.format_base()}" for s in sorted(r.project_unverified, key=lambda x: x.key())),
                file=sys.stderr,
            )
            failures += 1

    if not dashboard_path.is_file() or dashboard_path.read_text(encoding="utf-8") != dashboard_md:
        print(
            f"ERROR: {dashboard_path} is out of date. "
            "Run `python3 script/audit-lean-hooks.py --update`.",
            file=sys.stderr,
        )
        failures += 1

    if failures:
        return 1
    print(f"OK: All {len(results)} module hooked-methods baselines and docs/lean-hooked-methods.md are up to date.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
