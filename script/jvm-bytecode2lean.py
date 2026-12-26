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
"""Generic JVM `.class` bytecode-to-Lean 4 lifter.

Disassembles compiled JVM `.class` files with `javap -v -p` and translates each
method's bytecode instructions into pure Lean 4 `List JvmInstr` definitions.
All operational semantics, equivalence theorems, and proofs live in `.lean`
source files rather than in this script.

Usage:

    ./script/jvm-bytecode2lean.py \\
        --class-file path/to/FooKt.class \\
        --import Module.JvmSemantics \\
        --namespace Module.JvmBytecode \\
        -o build/generated/lean/jvm/Module/JvmBytecode.lean
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import struct
import subprocess
import sys


SIMPLE_OPCODES = frozenset({
    "nop", "dup", "pop", "pop2", "swap", "athrow", "monitorenter", "monitorexit",
    "iadd", "isub", "imul", "idiv", "irem", "ineg", "iand", "ior", "ixor", "ishl", "ishr", "iushr",
    "ladd", "lsub", "lmul", "ldiv", "lrem", "lneg", "land", "lor", "lxor", "lshl", "lshr", "lushr",
    "fadd", "fsub", "fmul", "fdiv", "frem", "fneg", "fcmpg", "fcmpl",
    "dadd", "dsub", "dmul", "ddiv", "drem", "dneg", "dcmpg", "dcmpl",
    "i2l", "l2i", "i2b", "i2c", "i2s", "i2f", "l2f", "f2i", "f2l", "i2d", "l2d", "d2i", "d2l", "f2d", "d2f", "lcmp",
    "arraylength",
    "aaload", "aastore",
    "baload", "bastore",
    "caload", "castore",
    "saload", "sastore",
    "iaload", "iastore",
    "laload", "lastore",
    "faload", "fastore",
    "daload", "dastore",
    "ireturn", "lreturn", "areturn", "freturn", "dreturn",
})

BRANCH_OPCODES = frozenset({
    "ifeq", "ifne", "iflt", "ifle", "ifgt", "ifge",
    "ifnull", "ifnonnull",
    "if_icmpeq", "if_icmpne", "if_icmplt", "if_icmpge", "if_icmpgt", "if_icmple",
    "if_acmpeq", "if_acmpne",
    "goto",
})

_CODE_SECTION_END_PREFIXES = (
    "Exception table:",
    "LineNumberTable:",
    "LocalVariableTable:",
    "LocalVariableTypeTable:",
    "StackMapTable:",
    "RuntimeVisibleTypeAnnotations:",
    "RuntimeInvisibleTypeAnnotations:",
    "RuntimeVisibleAnnotations:",
    "RuntimeInvisibleAnnotations:",
    "RuntimeVisibleParameterAnnotations:",
    "RuntimeInvisibleParameterAnnotations:",
    "Deprecated:",
    "Synthetic:",
    "Signature:",
    "Exceptions:",
    "MethodParameters:",
    "AnnotationDefault:",
)


@dataclass(frozen=True)
class DisassembledMethod:
    """A single JVM method disassembled by `javap -v -p`."""

    owner_internal: str
    jvm_name: str
    descriptor_params: str
    raw_instrs: list[tuple[int, str, str]]
    const_pool: dict[int, tuple[str, str]]
    bootstrap_methods: dict[int, tuple[str, str]]
    has_exception_table: bool = False
    jvm_descriptor: str = ""
    is_native: bool = False
    is_synchronized: bool = False
    code_length: int = 0
    exception_table: tuple[tuple[int, int, int, str | None], ...] = ()


def to_u32_lit(val: int | str) -> str:
    """Formats a signed 32-bit integer as an unsigned 32-bit Lean literal."""
    v = int(val)
    return str((1 << 32) + v if v < 0 else v)


def to_i32_lit(val: int | str) -> str:
    """Formats a signed 32-bit integer as a Lean `Int32` literal."""
    v = int(val)
    return f"({v})" if v < 0 else str(v)


def to_u64_lit(val_str: str) -> str:
    """Formats a signed 64-bit `javap` long literal as an unsigned 64-bit Lean literal."""
    v = int(val_str.rstrip("lL"))
    return str((1 << 64) + v if v < 0 else v)


def lean_str_lit(s: str) -> str:
    """Escapes a Python string as a Lean 4 string literal. Fails closed on lone UTF-16 surrogates."""
    out: list[str] = ['"']
    for ch in s:
        code = ord(ch)
        if 0xD800 <= code <= 0xDFFF:
            raise ValueError(f"Unpaired UTF-16 surrogate U+{code:04X} in string constant cannot be lifted to Lean UTF-8")
        if ch == "\\":
            out.append("\\\\")
        elif ch == '"':
            out.append('\\"')
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif code < 0x20 or code == 0x7F:
            out.append(f"\\x{code:02x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def read_class_const_pool(
    class_file: Path,
) -> tuple[
    dict[int, str],
    dict[int, int],
    dict[int, int],
    list[tuple[str, str, bool, bool, int, tuple[tuple[int, int, int, str | None], ...]]],
]:
    """Reads exact constant pool entries and non-abstract method metadata (including binary exception tables)."""
    data = class_file.read_bytes()
    if len(data) < 10 or struct.unpack_from(">I", data, 0)[0] != 0xCAFEBABE:
        raise ValueError(f"Not a valid JVM class file: {class_file}")
    cp_count = struct.unpack_from(">H", data, 8)[0]
    pos = 10
    utf8_pool: dict[int, str] = {}
    class_pool: dict[int, int] = {}
    float_bits_pool: dict[int, int] = {}
    double_bits_pool: dict[int, int] = {}
    idx = 1
    while idx < cp_count:
        tag = data[pos]
        pos += 1
        if tag == 1:  # CONSTANT_Utf8
            length = struct.unpack_from(">H", data, pos)[0]
            pos += 2
            raw = data[pos:pos + length]
            pos += length
            s = raw.replace(b"\xc0\x80", b"\x00").decode("utf-8", errors="surrogatepass")
            try:
                s = s.encode("utf-16", errors="surrogatepass").decode("utf-16")
            except UnicodeDecodeError:
                pass
            utf8_pool[idx] = s
            idx += 1
        elif tag == 3:  # Integer
            pos += 4
            idx += 1
        elif tag == 4:  # Float (exact IEEE 754 binary32 bits)
            float_bits_pool[idx] = struct.unpack_from(">I", data, pos)[0]
            pos += 4
            idx += 1
        elif tag == 5:  # Long
            pos += 8
            idx += 2
        elif tag == 6:  # Double (exact IEEE 754 binary64 bits)
            double_bits_pool[idx] = struct.unpack_from(">Q", data, pos)[0]
            pos += 8
            idx += 2
        elif tag == 7:  # Class
            class_pool[idx] = struct.unpack_from(">H", data, pos)[0]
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
            raise ValueError(f"Unsupported constant pool tag {tag} in {class_file} at {pos - 1}")
    # Parse access_flags(2), this_class(2), super_class(2), interfaces
    this_class_idx = struct.unpack_from(">H", data, pos + 2)[0]
    this_class_name = utf8_pool.get(class_pool.get(this_class_idx, -1), "")
    pos += 6
    iface_count = struct.unpack_from(">H", data, pos)[0]
    pos += 2 + iface_count * 2
    # Parse fields (recording ACC_VOLATILE=0x0040 and ACC_FINAL=0x0010 metadata)
    fields_count = struct.unpack_from(">H", data, pos)[0]
    pos += 2
    binary_fields: list[tuple[str, str, str, bool, bool]] = []
    for _ in range(fields_count):
        f_acc, f_name_idx, f_desc_idx, attr_count = struct.unpack_from(">HHHH", data, pos)
        pos += 8
        for _ in range(attr_count):
            attr_len = struct.unpack_from(">I", data, pos + 2)[0]
            pos += 6 + attr_len
        binary_fields.append(
            (
                this_class_name,
                utf8_pool[f_name_idx],
                utf8_pool[f_desc_idx],
                (f_acc & 0x0040) != 0,
                (f_acc & 0x0010) != 0,
            )
        )
    # Parse methods table
    methods_count = struct.unpack_from(">H", data, pos)[0]
    pos += 2
    binary_methods: list[
        tuple[str, str, bool, bool, int, tuple[tuple[int, int, int, str | None], ...]]
    ] = []
    for _ in range(methods_count):
        acc, name_idx, desc_idx, attr_count = struct.unpack_from(">HHHH", data, pos)
        pos += 8
        has_code = False
        code_length = 0
        exc_entries: list[tuple[int, int, int, str | None]] = []
        for _ in range(attr_count):
            attr_name_idx = struct.unpack_from(">H", data, pos)[0]
            attr_len = struct.unpack_from(">I", data, pos + 2)[0]
            attr_end = pos + 6 + attr_len
            if utf8_pool.get(attr_name_idx) == "Code":
                has_code = True
                if attr_len < 10:
                    raise ValueError(f"Truncated Code attribute in {class_file}")
                code_length = struct.unpack_from(">I", data, pos + 10)[0]
                exc_off = pos + 14 + code_length
                if exc_off + 2 > attr_end:
                    raise ValueError(f"Truncated Code bytecode/exception table in {class_file}")
                exc_len = struct.unpack_from(">H", data, exc_off)[0]
                if exc_off + 2 + exc_len * 8 > attr_end:
                    raise ValueError(f"Truncated exception table entries in {class_file}")
                for i_exc in range(exc_len):
                    start_pc, end_pc, handler_pc, catch_type = struct.unpack_from(
                        ">HHHH", data, exc_off + 2 + i_exc * 8
                    )
                    if catch_type == 0:
                        catch_cls: str | None = None
                    else:
                        cls_name_idx = class_pool.get(catch_type)
                        if cls_name_idx is None or cls_name_idx not in utf8_pool:
                            raise ValueError(
                                f"Invalid catch_type CP index #{catch_type} in {class_file}"
                            )
                        catch_cls = utf8_pool[cls_name_idx]
                    exc_entries.append((start_pc, end_pc, handler_pc, catch_cls))
            pos = attr_end
        is_abstract = (acc & 0x0400) != 0
        is_native = (acc & 0x0100) != 0
        is_synchronized = (acc & 0x0020) != 0
        if not is_abstract and (has_code or is_native):
            binary_methods.append(
                (
                    utf8_pool[name_idx],
                    utf8_pool[desc_idx],
                    is_native,
                    is_synchronized,
                    code_length,
                    tuple(exc_entries),
                )
            )
    return utf8_pool, float_bits_pool, double_bits_pool, binary_methods, binary_fields


def unescape_javap_utf8(raw: str) -> str:
    """Decodes `javap -v` constant-pool Utf8 escape sequences into a Python string."""
    out: list[str] = []
    i = 0
    n = len(raw)
    while i < n:
        ch = raw[i]
        if ch == "\\" and i + 1 < n:
            nxt = raw[i + 1]
            if nxt == "u" and i + 5 < n:
                hex_part = raw[i + 2:i + 6]
                try:
                    out.append(chr(int(hex_part, 16)))
                    i += 6
                    continue
                except ValueError:
                    pass
            escapes = {"n": "\n", "r": "\r", "t": "\t", "b": "\b", "f": "\f", "\\": "\\", '"': '"', "'": "'"}
            if nxt in escapes:
                out.append(escapes[nxt])
                i += 2
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _split_unquoted(s: str, sep: str) -> tuple[str, bool, str]:
    """Splits `s` on the first occurrence of `sep` outside double-quoted strings."""
    in_quotes = False
    escaped = False
    for i, ch in enumerate(s):
        if escaped:
            escaped = False
        elif ch == "\\" and in_quotes:
            escaped = True
        elif ch == '"':
            in_quotes = not in_quotes
        elif ch == sep and not in_quotes:
            return s[:i], True, s[i + 1 :]
    return s, False, ""


def parse_method_ref(comment: str, default_owner: str) -> tuple[str, str, str]:
    """Extracts `(owner, method_name, descriptor)` from a `javap` invoke comment."""
    m = re.search(r"//\s*(?:Interface)?Method\s+(.*)", comment)
    if not m:
        raise ValueError(f"Expected Method/InterfaceMethod comment, got: {comment!r}")
    ref = m.group(1).strip()
    target, sep, desc = _split_unquoted(ref, ":")
    if not sep:
        raise ValueError(f"Missing descriptor in method ref: {ref!r}")
    owner_part, has_dot, member_part = _split_unquoted(target, ".")
    if has_dot:
        owner, member = owner_part, member_part
    else:
        owner, member = default_owner, target
    return owner.strip('"'), member.strip('"'), desc


def parse_field_ref(comment: str, default_owner: str) -> tuple[str, str, str]:
    """Extracts `(owner, field_name, descriptor)` from a `javap` Field comment."""
    m = re.search(r"//\s*Field\s+(.*)", comment)
    if not m:
        raise ValueError(f"Expected Field comment, got: {comment!r}")
    ref = m.group(1).strip()
    target, sep, desc = _split_unquoted(ref, ":")
    if not sep:
        raise ValueError(f"Missing descriptor in field ref: {ref!r}")
    owner_part, has_dot, member_part = _split_unquoted(target, ".")
    if has_dot:
        owner, member = owner_part, member_part
    else:
        owner, member = default_owner, target
    return owner.strip('"'), member.strip('"'), desc


def parse_class_ref(comment: str) -> str:
    """Extracts the internal class name from a `javap` class comment."""
    m = re.search(r"//\s*class\s+(.*)", comment)
    if not m:
        raise ValueError(f"Expected class comment, got: {comment!r}")
    ref = m.group(1).strip()
    if ref.startswith('"'):
        name_part, _, _ = _split_unquoted(ref, " ")
        return name_part.strip('"')
    return ref.split()[0].strip('"')


def parse_invokedynamic_ref(comment: str) -> tuple[int, str, str]:
    """Extracts `(bsm_index, method_name, descriptor)` from a `javap` InvokeDynamic comment."""
    m = re.search(r"//\s*InvokeDynamic\s+#(\d+):(.*)", comment)
    if not m:
        raise ValueError(f"Expected InvokeDynamic comment, got: {comment!r}")
    rest = m.group(2).strip()
    name_part, sep, desc_part = _split_unquoted(rest, ":")
    if not sep:
        raise ValueError(f"Missing descriptor in InvokeDynamic comment: {comment!r}")
    return int(m.group(1)), name_part.strip('"'), desc_part.split()[0]


def disassemble_class_file(class_file: Path) -> list[DisassembledMethod]:
    """Disassembles one `.class` file with `javap -v -p`."""
    output = subprocess.check_output(["javap", "-v", "-p", str(class_file)], text=True)
    cp_re = re.compile(r"^\s+#(\d+)\s+=\s+(\S+)(.*)$")
    sig_re = re.compile(r"^  (?!\s)(?:.*\s)?([A-Za-z0-9_.$-]+)\(([^)]*)\)(?:\s+throws\s+[^;]+)?;$")
    clinit_re = re.compile(r"^  static\s*\{\};$")
    instr_re = re.compile(r"^\s+(\d+):\s+([a-z][a-z0-9_]*)(?:\s+(.*))?$")
    bsm_entry_re = re.compile(r"^\s{2}(\d+):\s+#\d+\s+(.*)$")
    bsm_arg_re = re.compile(r"^\s+#(\d+)\s*(.*)$")

    # `javap -v` names the class being disassembled on its `this_class:` line. Same-class member refs omit the
    # owner, so they must be qualified with this full internal name (not the file stem) to match cross-class refs.
    this_class_m = re.search(r"^\s*this_class:\s*#\d+\s*//\s*(.+?)\s*$", output, re.MULTILINE)
    if not this_class_m:
        raise ValueError(f"Could not find this_class in javap output for {class_file}")
    owner_internal = this_class_m.group(1).strip().strip('"')
    utf8_pool: dict[int, str] = {}
    const_pool_raw: dict[int, tuple[str, str]] = {}
    bootstrap_methods_raw: dict[int, tuple[str, int | None, str]] = {}

    lines = output.splitlines()
    in_cp = False
    in_bsm = False
    cur_bsm_idx: int | None = None
    in_bsm_args = False
    bsm_arg_pos = 0

    # First pass: collect constant pool and BootstrapMethods section.
    for line in lines:
        stripped = line.strip()
        if stripped == "Constant pool:":
            in_cp = True
            in_bsm = False
            continue
        if stripped == "BootstrapMethods:":
            in_bsm = True
            in_cp = False
            cur_bsm_idx = None
            in_bsm_args = False
            continue
        if stripped == "{":
            in_cp = False
            continue
        if in_cp:
            cm = cp_re.match(line)
            if cm:
                idx = int(cm.group(1))
                tag = cm.group(2)
                rest = cm.group(3)
                if tag == "Utf8":
                    # `javap -v` pads `= Utf8` with 15 spaces for non-empty values and 0 spaces for "".
                    val_raw = rest[15:] if len(rest) >= 15 else ""
                    utf8_pool[idx] = unescape_javap_utf8(val_raw)
                else:
                    const_pool_raw[idx] = (tag, rest.strip())
            elif stripped == "" or not line.startswith("  "):
                in_cp = False
        elif in_bsm:
            if not line.startswith("  ") and stripped != "":
                in_bsm = False
                continue
            bm = bsm_entry_re.match(line)
            if bm:
                cur_bsm_idx = int(bm.group(1))
                desc_part = bm.group(2)
                in_bsm_args = False
                bsm_arg_pos = 0
                if "java/lang/invoke/StringConcatFactory.makeConcatWithConstants" in desc_part:
                    kind = "makeConcatWithConstants"
                elif "java/lang/invoke/LambdaMetafactory.altMetafactory" in desc_part:
                    kind = "LambdaAltMetafactory"
                elif "java/lang/invoke/LambdaMetafactory" in desc_part:
                    kind = "LambdaMetafactory"
                else:
                    kind = desc_part
                bootstrap_methods_raw[cur_bsm_idx] = (kind, None, "")
                continue
            if stripped == "Method arguments:":
                in_bsm_args = True
                bsm_arg_pos = 0
                continue
            if in_bsm_args and cur_bsm_idx is not None:
                am = bsm_arg_re.match(line)
                if am:
                    kind, existing_cp, existing_txt = bootstrap_methods_raw[cur_bsm_idx]
                    want_pos = 1 if kind == "LambdaMetafactory" else 0
                    if bsm_arg_pos == want_pos and existing_cp is None:
                        bootstrap_methods_raw[cur_bsm_idx] = (
                            kind,
                            int(am.group(1)),
                            unescape_javap_utf8(am.group(2)),
                        )
                        in_bsm_args = False
                    bsm_arg_pos += 1

    # Overlay exact `CONSTANT_Utf8`, `CONSTANT_Float`, and `CONSTANT_Double` bits + binary methods table.
    utf8_exact, float_bits_exact, double_bits_exact, binary_methods, _binary_fields = read_class_const_pool(
        class_file
    )
    utf8_pool.update(utf8_exact)

    const_pool: dict[int, tuple[str, str]] = {}
    for idx, val in utf8_pool.items():
        const_pool[idx] = ("Utf8", val)
    for idx, (tag, rest) in const_pool_raw.items():
        if tag == "String":
            m_ref = re.match(r"#(\d+)", rest)
            if m_ref:
                const_pool[idx] = ("String", utf8_pool.get(int(m_ref.group(1)), ""))
        elif tag == "Class":
            m_ref = re.match(r"#(\d+)", rest)
            if m_ref:
                const_pool[idx] = ("Class", utf8_pool.get(int(m_ref.group(1)), ""))
        elif tag == "Integer":
            const_pool[idx] = ("Integer", rest.split()[0])
        elif tag == "Long":
            const_pool[idx] = ("Long", rest.split()[0])
        elif tag == "Float":
            bits = float_bits_exact.get(idx)
            const_pool[idx] = ("Float", str(bits) if bits is not None else rest.split()[0])
        elif tag == "Double":
            bits = double_bits_exact.get(idx)
            const_pool[idx] = ("Double", str(bits) if bits is not None else rest.split()[0])

    bootstrap_methods: dict[int, tuple[str, str]] = {}
    for bsm_idx, (kind, arg_cp, fallback_txt) in bootstrap_methods_raw.items():
        if arg_cp is not None and arg_cp in const_pool and const_pool[arg_cp][0] in ("String", "Utf8"):
            bootstrap_methods[bsm_idx] = (kind, const_pool[arg_cp][1])
        else:
            bootstrap_methods[bsm_idx] = (kind, fallback_txt)

    # Second pass: parse method bodies.
    exc_row_re = re.compile(r"^\s+\d+\s+\d+\s+\d+\s+\S+")
    results: list[DisassembledMethod] = []
    cur_name: str | None = None
    cur_params = ""
    cur_descriptor = ""
    cur_instrs: list[tuple[int, str, str]] = []
    cur_exc_row_count = 0
    in_class_body = False
    in_code = False
    in_exc_table = False
    in_switch: tuple[int, str, list[str]] | None = None
    parsed_exc_counts: list[int] = []

    def flush_current() -> None:
        if cur_name is not None and cur_instrs:
            results.append(
                DisassembledMethod(
                    owner_internal=owner_internal,
                    jvm_name=cur_name,
                    descriptor_params=cur_params,
                    raw_instrs=cur_instrs,
                    const_pool=const_pool,
                    bootstrap_methods=bootstrap_methods,
                    has_exception_table=cur_exc_row_count > 0,
                    jvm_descriptor=cur_descriptor,
                )
            )
            parsed_exc_counts.append(cur_exc_row_count)

    for line in lines:
        if not in_class_body:
            if line == "{":
                in_class_body = True
            continue
        if line == "}" and in_switch is None:
            in_code = False
            in_exc_table = False
            flush_current()
            cur_name = None
            in_class_body = False
            continue
        if not in_code and not in_exc_table and in_switch is None:
            sig_match = sig_re.match(line)
            if sig_match:
                flush_current()
                cur_name = sig_match.group(1)
                cur_params = sig_match.group(2)
                cur_descriptor = ""
                cur_instrs = []
                cur_exc_row_count = 0
                continue
            if clinit_re.match(line):
                flush_current()
                cur_name = "<clinit>"
                cur_params = ""
                cur_descriptor = "()V"
                cur_instrs = []
                cur_exc_row_count = 0
                continue
        if cur_name is None:
            continue
        stripped = line.strip()
        if not in_code and not in_exc_table and stripped.startswith("descriptor:"):
            cur_descriptor = stripped.partition(":")[2].strip()
            continue
        if not in_code and not in_exc_table and line.startswith("  ") and not line.startswith("    ") and stripped.endswith(";"):
            # Unrecognized method/field declaration resets pending method state so a subsequent
            # unmatched method's `Code:` cannot append into `cur_instrs`.
            if not stripped.startswith("descriptor:") and not stripped.startswith("Signature:"):
                flush_current()
                cur_name = None
                cur_descriptor = ""
                cur_instrs = []
                cur_exc_row_count = 0
                continue
        if stripped == "Code:":
            in_code = True
            in_exc_table = False
            in_switch = None
            continue
        if in_exc_table:
            if exc_row_re.match(line):
                cur_exc_row_count += 1
                continue
            if stripped == "" or stripped == "}" or stripped.startswith(_CODE_SECTION_END_PREFIXES) or not line.startswith("  "):
                in_exc_table = False
            else:
                continue
        if not in_code:
            continue
        if in_switch is not None:
            sw_off, sw_op, sw_lines = in_switch
            if stripped == "}":
                cur_instrs.append((sw_off, sw_op, "\n".join(sw_lines)))
                in_switch = None
            else:
                sw_lines.append(stripped)
            continue
        if stripped == "Exception table:":
            in_code = False
            in_exc_table = True
            continue
        if stripped == "" or stripped == "}" or stripped.startswith(_CODE_SECTION_END_PREFIXES):
            in_code = False
            continue
        im = instr_re.match(line)
        if im:
            off = int(im.group(1))
            op = im.group(2)
            arg = (im.group(3) or "").strip()
            if op in ("tableswitch", "lookupswitch"):
                in_switch = (off, op, [])
            else:
                cur_instrs.append((off, op, arg))
        elif re.match(r"^\s+stack=\d+,\s+locals=\d+,\s+args_size=\d+\s*$", line):
            continue
        else:
            raise ValueError(f"Unexpected line inside Code section of {owner_internal}.{cur_name}: {line!r}")

    flush_current()
    # Cross-check against the binary `.class` methods table so no non-abstract method is ever silently dropped.
    binary_code_info: dict[
        tuple[str, str], tuple[bool, int, tuple[tuple[int, int, int, str | None], ...]]
    ] = {
        (b_name, b_desc): (b_sync, b_code_len, b_exc_table)
        for b_name, b_desc, b_native, b_sync, b_code_len, b_exc_table in binary_methods
        if not b_native
    }
    parsed_keys: set[tuple[str, str]] = set()
    for idx_m, m in enumerate(results):
        canon_name = "<init>" if m.jvm_name == owner_internal.replace("/", ".") else m.jvm_name
        key = (canon_name, m.jvm_descriptor)
        parsed_keys.add(key)
        info = binary_code_info.get(key)
        if info is None:
            raise ValueError(
                f"Parsed method {owner_internal}.{canon_name}:{m.jvm_descriptor} not found in binary .class {class_file}"
            )
        b_sync, b_code_len, b_exc_table = info
        if parsed_exc_counts[idx_m] != len(b_exc_table):
            raise ValueError(
                f"Exception table length mismatch for {owner_internal}.{canon_name}:{m.jvm_descriptor}: "
                f"javap parsed {parsed_exc_counts[idx_m]} rows vs binary {len(b_exc_table)} entries"
            )
        results[idx_m] = DisassembledMethod(
            owner_internal=m.owner_internal,
            jvm_name=m.jvm_name,
            descriptor_params=m.descriptor_params,
            raw_instrs=m.raw_instrs,
            const_pool=m.const_pool,
            bootstrap_methods=m.bootstrap_methods,
            has_exception_table=len(b_exc_table) > 0,
            jvm_descriptor=m.jvm_descriptor,
            is_native=m.is_native,
            is_synchronized=b_sync,
            code_length=b_code_len,
            exception_table=b_exc_table,
        )
    missing_non_native: list[str] = []
    for b_name, b_desc, b_native, b_sync, _b_code_len, _b_exc_table in binary_methods:
        if b_native:
            results.append(
                DisassembledMethod(
                    owner_internal=owner_internal,
                    jvm_name=b_name,
                    descriptor_params="",
                    raw_instrs=[],
                    const_pool=const_pool,
                    bootstrap_methods=bootstrap_methods,
                    has_exception_table=False,
                    jvm_descriptor=b_desc,
                    is_native=True,
                    is_synchronized=b_sync,
                )
            )
        elif (b_name, b_desc) not in parsed_keys:
            missing_non_native.append(f"{owner_internal}.{b_name}:{b_desc}")
    if missing_non_native:
        raise ValueError(
            f"Binary .class methods not parsed from javap output in {class_file}: {missing_non_native}"
        )
    return results


def parse_switch_entries(payload: str) -> tuple[list[tuple[int, int]], int]:
    """Parses `(cases, default_offset)` from `tableswitch`/`lookupswitch` body lines."""
    cases: list[tuple[int, int]] = []
    default_off: int | None = None
    for line in payload.splitlines():
        k, sep, v = line.partition(":")
        if not sep:
            raise ValueError(f"Malformed switch line: {line!r}")
        key = k.strip()
        target = int(v.strip())
        if key == "default":
            default_off = target
        else:
            cases.append((int(key), target))
    if default_off is None:
        raise ValueError(f"Missing default target in switch: {payload!r}")
    return cases, default_off


def count_desc_args(desc: str) -> int:
    """Counts parameter slots in a JVM method descriptor `(...)R`."""
    if not desc.startswith("("):
        return 0
    i = 1
    count = 0
    while i < len(desc) and desc[i] != ")":
        ch = desc[i]
        if ch == "[":
            i += 1
            continue
        if ch == "L":
            end = desc.find(";", i)
            if end < 0:
                break
            i = end + 1
            count += 1
        else:
            i += 1
            count += 1
    return count


def lift_method(
    method: DisassembledMethod,
    collected_arities: dict[tuple[str, str], dict[str, int]] | None = None,
    allow_concurrency: bool = False,
) -> list[str]:
    """Translates raw `(offset, opcode, arg)` tuples into generic Lean `JvmInstr` strings."""
    if method.is_native:
        raise ValueError(f"Method {method.jvm_name} is native (no JVM bytecode)")
    if method.is_synchronized and not allow_concurrency:
        raise ValueError(
            f"Method {method.jvm_name} is ACC_SYNCHRONIZED "
            "(monitor semantics are outside supported JVM subset; pass --allow-concurrency for SC-DRF lifting)",
        )
    offset_to_idx = {off: idx for idx, (off, _, _) in enumerate(method.raw_instrs)}
    lifted: list[str] = []

    def resolve_target(target_off: int, op_name: str) -> int:
        target_idx = offset_to_idx.get(target_off)
        if target_idx is None:
            raise ValueError(
                f"Branch instruction {op_name} in {method.jvm_name} targets invalid bytecode offset {target_off}",
            )
        return target_idx

    for _, op, arg in method.raw_instrs:
        if op in SIMPLE_OPCODES:
            if op in ("monitorenter", "monitorexit") and not allow_concurrency:
                raise ValueError(
                    f"Unsupported JVM opcode {op!r} at offset {off} "
                    "(pass --allow-concurrency for SC-DRF monitor lifting)"
                )
            lifted.append(f".{op}")
        elif op == "return":
            lifted.append(".vreturn")
        elif op == "aconst_null":
            lifted.append(".aconstNull")
        elif op == "fconst_0":
            lifted.append(".fconst 0")
        elif op == "fconst_1":
            lifted.append(".fconst 1065353216")
        elif op == "fconst_2":
            lifted.append(".fconst 1073741824")
        elif op == "dconst_0":
            lifted.append(".dconst0")
        elif op == "dconst_1":
            lifted.append(".dconst1")
        elif op.startswith("iconst_"):
            suffix = op.removeprefix("iconst_")
            val = -1 if suffix == "m1" else int(suffix)
            lifted.append(f".iconst {to_u32_lit(val)}")
        elif op in ("bipush", "sipush"):
            lifted.append(f".iconst {to_u32_lit(arg)}")
        elif op in ("ldc", "ldc_w"):
            cp_m = re.match(r"#(\d+)", arg)
            if cp_m:
                cp_idx = int(cp_m.group(1))
                entry = method.const_pool.get(cp_idx)
                if entry is not None:
                    tag, val = entry
                    if tag == "Integer":
                        lifted.append(f".iconst {to_u32_lit(val)}")
                        continue
                    if tag == "Float":
                        lifted.append(f".fconst {int(val)}")
                        continue
                    if tag == "String":
                        lifted.append(f".ldcStr {lean_str_lit(val)}")
                        continue
                    if tag == "Class":
                        lifted.append(f".ldcClass {lean_str_lit(val)}")
                        continue
            int_m = re.search(r"// int (-?\d+)", arg)
            str_m = re.search(r"// String(?: (.*))?$", arg)
            if int_m:
                lifted.append(f".iconst {to_u32_lit(int_m.group(1))}")
            elif str_m:
                lifted.append(f".ldcStr {lean_str_lit(str_m.group(1) or '')}")
            elif re.search(r"//\s*class\s+", arg):
                lifted.append(f".ldcClass {lean_str_lit(parse_class_ref(arg))}")
            else:
                raise ValueError(f"Unsupported constant pool entry for {op}: {arg}")
        elif op.startswith("lconst_"):
            lifted.append(f".lconst {op.removeprefix('lconst_')}")
        elif op == "ldc2_w":
            cp_m = re.match(r"#(\d+)", arg)
            if cp_m:
                entry = method.const_pool.get(int(cp_m.group(1)))
                if entry is not None and entry[0] == "Long":
                    lifted.append(f".lconst {to_u64_lit(entry[1])}")
                    continue
                if entry is not None and entry[0] == "Double":
                    lifted.append(f".dconst {int(entry[1])}")
                    continue
            m = re.search(r"// long (-?\d+l?)", arg)
            if not m:
                raise ValueError(f"Unsupported constant pool entry for {op}: {arg}")
            lifted.append(f".lconst {to_u64_lit(m.group(1))}")
        elif op.startswith(("iload", "lload", "aload", "fload", "dload", "istore", "lstore", "astore", "fstore", "dstore")):
            base, _, slot_suffix = op.partition("_")
            slot = int(arg) if slot_suffix in ("", "w") else int(slot_suffix)
            lifted.append(f".{base} {slot}")
        elif op in ("iinc", "iinc_w"):
            idx_str, _, delta_str = arg.partition(",")
            if not _:
                raise ValueError(f"Malformed {op} arg: {arg!r}")
            lifted.append(f".iinc {int(idx_str.strip())} {to_i32_lit(delta_str.strip())}")
        elif op == "goto_w":
            target_idx = resolve_target(int(arg), op)
            lifted.append(f".goto {target_idx}")
        elif op in BRANCH_OPCODES:
            target_idx = resolve_target(int(arg), op)
            lifted.append(f".{op} {target_idx}")
        elif op == "tableswitch":
            cases, default_off = parse_switch_entries(arg)
            low = cases[0][0] if cases else 0
            for idx, (k, _) in enumerate(cases):
                if k != low + idx:
                    raise ValueError(f"Non-contiguous tableswitch key {k} (expected {low + idx})")
            targets = ", ".join(str(resolve_target(t, op)) for _, t in cases)
            lifted.append(f".tableswitch {to_i32_lit(low)} [{targets}] {resolve_target(default_off, op)}")
        elif op == "lookupswitch":
            cases, default_off = parse_switch_entries(arg)
            pairs = ", ".join(f"({to_i32_lit(k)}, {resolve_target(t, op)})" for k, t in cases)
            lifted.append(f".lookupswitch [{pairs}] {resolve_target(default_off, op)}")
        elif op == "new":
            cls = parse_class_ref(arg)
            lifted.append(f".newClass {lean_str_lit(cls)}")
        elif op == "newarray":
            lifted.append(f".newarray {lean_str_lit(arg.strip())}")
        elif op == "anewarray":
            cls = parse_class_ref(arg)
            lifted.append(f".anewarray {lean_str_lit(cls)}")
        elif op in ("checkcast", "instanceof"):
            cls = parse_class_ref(arg)
            lifted.append(f".{op} {lean_str_lit(cls)}")
        elif op in ("getfield", "putfield", "getstatic", "putstatic"):
            owner, member, desc = parse_field_ref(arg, method.owner_internal)
            lifted.append(f".{op} {lean_str_lit(owner)} {lean_str_lit(member)} {lean_str_lit(desc)}")
        elif op in ("invokestatic", "invokevirtual", "invokespecial", "invokeinterface"):
            owner, member, desc = parse_method_ref(arg, method.owner_internal)
            if collected_arities is not None:
                descs = collected_arities.setdefault((owner, member), {})
                descs[desc] = descs.get(desc, 0) + 1
            lifted.append(f".{op} {lean_str_lit(owner)} {lean_str_lit(member)} {lean_str_lit(desc)}")
        elif op == "invokedynamic":
            bsm_idx, member, desc = parse_invokedynamic_ref(arg)
            if bsm_idx not in method.bootstrap_methods:
                raise ValueError(
                    f"Missing BootstrapMethods entry #{bsm_idx} for invokedynamic {member}:{desc} "
                    f"in {method.owner_internal}.{method.jvm_name}"
                )
            bsm_kind, bsm_arg = method.bootstrap_methods[bsm_idx]
            if collected_arities is not None:
                descs = collected_arities.setdefault(("<invokedynamic>", bsm_kind), {})
                descs[desc] = descs.get(desc, 0) + 1
                if bsm_kind == "LambdaMetafactory":
                    sam_descs = collected_arities.setdefault(("<invokedynamic-packed>", bsm_kind), {})
                    sam_descs[desc] = sam_descs.get(desc, 0) + 1
            lifted.append(
                f".invokedynamic {lean_str_lit(bsm_kind)} {lean_str_lit(bsm_arg)} {lean_str_lit(desc)}"
            )
        else:
            raise ValueError(f"Unsupported JVM opcode: {op} {arg}")

    return lifted


def lift_exception_table(method: DisassembledMethod) -> list[str]:
    """Translates a method's binary exception table into Lean `Jvm.JvmExceptionHandler` terms."""
    if not method.exception_table:
        return []
    offset_to_idx = {off: idx for idx, (off, _, _) in enumerate(method.raw_instrs)}
    num_instrs = len(method.raw_instrs)
    lifted_handlers: list[str] = []
    for start_pc, end_pc, handler_pc, catch_cls in method.exception_table:
        from_idx = offset_to_idx.get(start_pc)
        if from_idx is None:
            raise ValueError(
                f"Exception table start_pc={start_pc} in {method.jvm_name} does not match any instruction offset"
            )
        if end_pc == method.code_length:
            to_idx = num_instrs
        else:
            to_idx = offset_to_idx.get(end_pc)
            if to_idx is None:
                raise ValueError(
                    f"Exception table end_pc={end_pc} in {method.jvm_name} does not match any instruction offset "
                    f"or code_length={method.code_length}"
                )
        handler_idx = offset_to_idx.get(handler_pc)
        if handler_idx is None:
            raise ValueError(
                f"Exception table handler_pc={handler_pc} in {method.jvm_name} does not match any instruction offset"
            )
        if not (0 <= from_idx < to_idx <= num_instrs) or not (0 <= handler_idx < num_instrs):
            raise ValueError(
                f"Exception table entry ({from_idx}, {to_idx}, {handler_idx}) out of bounds [0, {num_instrs}) "
                f"in {method.jvm_name}"
            )
        catch_expr = "none" if catch_cls is None else f"(some {lean_str_lit(catch_cls)})"
        lifted_handlers.append(
            f"Jvm.JvmExceptionHandler.mk {from_idx} {to_idx} {handler_idx} {catch_expr}"
        )
    return lifted_handlers


def parse_sam_arity(desc: str) -> int | None:
    """Returns N if `desc` has return type `Lkotlin/jvm/functions/FunctionN;` for N in 0..6."""
    idx = desc.find(")")
    if idx < 0:
        return None
    ret = desc[idx + 1:]
    prefix = "Lkotlin/jvm/functions/Function"
    if ret.startswith(prefix) and ret.endswith(";"):
        digit = ret[len(prefix):-1]
        if len(digit) == 1 and "0" <= digit <= "6":
            return int(digit)
    return None


def strip_kotlin_mangle(jvm_name: str) -> str:
    """Strips Kotlin inline-class hash suffix `-xxxxxxx` from a method name."""
    return re.sub(r"--?[A-Za-z0-9_-]{7}$", "", jvm_name)


def lean_ident(text: str) -> str:
    """Replaces every character that is not valid in a Lean identifier component with `_`."""
    return re.sub(r"[^A-Za-z0-9_]", "_", text)


def is_constructor(m: DisassembledMethod) -> bool:
    """`javap` prints constructors under the dotted class name."""
    return m.jvm_name == m.owner_internal.replace("/", ".")


def method_id(m: DisassembledMethod) -> str:
    """Stable `<internal class name>.<method>` identifier, with JVM `<init>` / `<clinit>` names."""
    name = "<init>" if is_constructor(m) else m.jvm_name
    return f"{m.owner_internal}.{name}"


def assign_lean_names(
    methods: list[DisassembledMethod],
    qualify: bool = False,
) -> list[tuple[DisassembledMethod, str]]:
    """Assigns unique Lean identifier names `<name>_prog` for each method.

    A name never depends on lifting order: overloads within a class are numbered `_1`, `_2`, ... in class file
    order, and a name is never given a numeric suffix because of another class. With `qualify`, every name is
    prefixed with its class's simple name, so lifting other classes alongside can never rename an existing
    definition. Without it, only names that several classes produce are prefixed with the class's simple name; a
    newly colliding class therefore removes the unprefixed name (a compile error) rather than re-pointing it.
    """
    bases: list[tuple[DisassembledMethod, str, str]] = []
    used: dict[tuple[str, str], int] = {}
    owners_by_name: dict[str, set[str]] = {}
    for m in methods:
        simple = lean_ident(m.owner_internal.rsplit("/", 1)[-1])
        if m.jvm_name == "<clinit>":
            base = "clinit" if qualify else f"clinit_{simple}"
        elif qualify and is_constructor(m):
            base = "init"
        else:
            base = lean_ident(strip_kotlin_mangle(m.jvm_name))
        count = used.get((m.owner_internal, base), 0)
        used[(m.owner_internal, base)] = count + 1
        suffixed = base if count == 0 else f"{base}_{count}"
        bases.append((m, simple, suffixed))
        owners_by_name.setdefault(suffixed, set()).add(m.owner_internal)

    assigned: list[tuple[DisassembledMethod, str]] = []
    seen_final: dict[str, str] = {}
    for m, simple, suffixed in bases:
        prefix = qualify or len(owners_by_name[suffixed]) > 1
        final_name = f"{simple}_{suffixed}_prog" if prefix else f"{suffixed}_prog"
        full_sig = f"{m.owner_internal}.{m.jvm_name}:{m.jvm_descriptor}"
        if final_name in seen_final:
            raise ValueError(f"Lifted name {final_name} collides between {seen_final[final_name]} and {full_sig}")
        seen_final[final_name] = full_sig
        assigned.append((m, final_name))
    return assigned


def method_id_with_desc(m: DisassembledMethod) -> str:
    """Exact `<internal class name>.<method>:<descriptor>` identifier."""
    return f"{method_id(m)}:{m.jvm_descriptor}"


def generate_lean_bytecode_file(
    class_files: list[Path],
    imports: list[str],
    namespace: str,
    instr_type: str,
    required_methods: list[str],
    strict: bool = False,
    allowed_unlifted: list[str] | None = None,
    qualify_names: bool = False,
    allow_concurrency: bool = False,
) -> tuple[str, int, int]:
    """Lifts bytecode from `class_files` into pure Lean data definitions."""
    all_methods: list[DisassembledMethod] = []
    all_binary_fields: list[tuple[str, str, str, bool, bool]] = []
    for cf in class_files:
        all_methods.extend(disassemble_class_file(cf))
        if allow_concurrency:
            _, _, _, _, b_fields = read_class_const_pool(cf)
            all_binary_fields.extend(b_fields)

    overload_counts: dict[str, int] = {}
    for m in all_methods:
        mid = method_id(m)
        overload_counts[mid] = overload_counts.get(mid, 0) + 1

    lifted_entries: list[tuple[DisassembledMethod, list[str], list[str]]] = []
    skipped: list[tuple[str, str, str]] = []
    collected_arities: dict[tuple[str, str], dict[str, int]] = {}
    required_set = set(required_methods)

    for m in all_methods:
        matches_required = m.jvm_name in required_set or strip_kotlin_mangle(m.jvm_name) in required_set
        method_arities: dict[tuple[str, str], dict[str, int]] = {}
        try:
            instrs = lift_method(m, method_arities, allow_concurrency=allow_concurrency)
            handlers = lift_exception_table(m)
        except ValueError as exc:
            if matches_required:
                raise ValueError(f"Required method {m.jvm_name} failed to lift: {exc}") from exc
            skipped.append((method_id(m), method_id_with_desc(m), str(exc)))
            continue
        for key, descs in method_arities.items():
            bucket = collected_arities.setdefault(key, {})
            for desc, cnt in descs.items():
                bucket[desc] = bucket.get(desc, 0) + cnt
        lifted_entries.append((m, instrs, handlers))

    if strict:
        allowed = set(allowed_unlifted or [])
        used_allowed: set[str] = set()
        unexpected: list[tuple[str, str]] = []
        for short_id, full_id, reason in skipped:
            if full_id in allowed:
                used_allowed.add(full_id)
            elif short_id in allowed:
                if overload_counts.get(short_id, 0) > 1:
                    unexpected.append(
                        (
                            full_id,
                            f"ambiguous --allow-unlifted `{short_id}` matches multiple overloads; "
                            f"specify exact descriptor `{full_id}` ({reason})",
                        )
                    )
                else:
                    used_allowed.add(short_id)
            else:
                unexpected.append((full_id, reason))
        if unexpected:
            preview = "; ".join(f"{name}: {reason}" for name, reason in unexpected)
            raise ValueError(f"--strict: {len(unexpected)} method(s) failed to lift: {preview}")
        stale = sorted(allowed - used_allowed)
        if stale:
            raise ValueError(f"--strict: --allow-unlifted methods were not found or now lift: {stale}")

    assigned = assign_lean_names([m for m, _, _ in lifted_entries], qualify=qualify_names)
    lifted_by_obj = {id(m): (instrs, handlers) for m, instrs, handlers in lifted_entries}

    found_names = {m.jvm_name for m, _ in assigned} | {strip_kotlin_mangle(m.jvm_name) for m, _ in assigned} | {
        lean_name for _, lean_name in assigned
    }
    missing = [req for req in required_methods if req not in found_names]
    if missing:
        raise KeyError(f"Required methods not found or failed to lift: {missing}")

    lines: list[str] = [
        "/-",
        " * Automatically lifted JVM bytecode definitions (generated by script/jvm-bytecode2lean.py).",
        " -/",
        "",
    ]
    for imp in imports:
        lines.append(f"import {imp}")
    if imports:
        lines.append("")
    if namespace:
        lines.append(f"namespace {namespace}")
        lines.append("")

    total_instrs = 0
    for m, lean_name in assigned:
        instrs, handlers = lifted_by_obj[id(m)]
        total_instrs += len(instrs)
        lines.append(f"def {lean_name} : List {instr_type} := [{', '.join(instrs)}]")
        if handlers:
            handlers_name = f"{lean_name.removesuffix('_prog')}_handlers"
            lines.append(f"def {handlers_name} : List Jvm.JvmExceptionHandler := [{', '.join(handlers)}]")

    if allow_concurrency:
        vol_entries = [
            f"({lean_str_lit(cls)}, {lean_str_lit(fname)})"
            for cls, fname, _desc, is_vol, _is_fin in all_binary_fields
            if is_vol
        ]
        fin_entries = [
            f"({lean_str_lit(cls)}, {lean_str_lit(fname)})"
            for cls, fname, _desc, _is_vol, is_fin in all_binary_fields
            if is_fin
        ]
        sync_entries = [
            lean_str_lit(lean_name)
            for m, lean_name in assigned
            if m.is_synchronized
        ]
        lines.append("")
        lines.append(f"def volatileFields : List (String × String) := [{', '.join(vol_entries)}]")
        lines.append(f"def finalFields : List (String × String) := [{', '.join(fin_entries)}]")
        lines.append(f"def synchronizedMethods : List String := [{', '.join(sync_entries)}]")

    lines.append("")
    if collected_arities:
        # Group by method name first (short string), then owner class (short string).
        # For `(cls, method)` with a single observed arity across all lifted call sites:
        # - match exact `desc` when every descriptor is <= 80 bytes (fast in Lean kernel),
        # - otherwise match `(cls, method)` directly to avoid quadratic Lean 4.28 kernel
        #   UTF-8 expansion on 200-450 byte Compose descriptors.
        # For overloaded `(cls, method)` pairs with distinct arities, match exact `desc` ordered
        # by frequency (and shortest-first on ties).
        by_method: dict[str, dict[str, dict[str, int]]] = {}
        for (owner, member), descs in collected_arities.items():
            by_method.setdefault(member, {})[owner] = descs

        ordered_methods = sorted(
            by_method.items(),
            key=lambda kv: (-sum(sum(ds.values()) for ds in kv[1].values()), kv[0]),
        )
        method_entries: list[tuple[str, bool, list[str]]] = []
        for member, owners in ordered_methods:
            ordered_owners = sorted(
                owners.items(),
                key=lambda kv: (-sum(kv[1].values()), kv[0]),
            )
            owner_arms: list[str] = []
            member_uses_desc = False
            for owner, descs in ordered_owners:
                if owner == "<invokedynamic-packed>":
                    parsed_map = {d: parse_sam_arity(d) for d in descs}
                    all_supported = all(a is not None for a in parsed_map.values())
                    packed_vals = {
                        count_desc_args(d) * 16 + a
                        for d, a in parsed_map.items()
                        if a is not None
                    }
                    if not packed_vals:
                        continue
                    max_desc_len = max(len(d) for d in descs)
                    if all_supported and len(packed_vals) == 1 and max_desc_len > 80:
                        owner_arms.append(
                            f"    | {lean_str_lit(owner)} => some {next(iter(packed_vals))}"
                        )
                    else:
                        member_uses_desc = True
                        owner_arms.append(f"    | {lean_str_lit(owner)} =>")
                        owner_arms.append("      match desc with")
                        for desc, _ in sorted(
                            descs.items(), key=lambda kv: (len(kv[0]), -kv[1], kv[0])
                        ):
                            sam_arity = parsed_map[desc]
                            if sam_arity is not None:
                                packed = count_desc_args(desc) * 16 + sam_arity
                                owner_arms.append(
                                    f"      | {lean_str_lit(desc)} => some {packed}"
                                )
                        owner_arms.append("      | _ => none")
                    continue
                arities = {count_desc_args(d) for d in descs}
                max_desc_len = max(len(d) for d in descs)
                if len(arities) == 1 and max_desc_len > 80:
                    # Verified against `countDescArgs` on every lifted call site by `Jvm.Audit`.
                    owner_arms.append(f"    | {lean_str_lit(owner)} => some {next(iter(arities))}")
                elif len(arities) == 1:
                    member_uses_desc = True
                    owner_arms.append(f"    | {lean_str_lit(owner)} =>")
                    owner_arms.append("      match desc with")
                    for desc, _ in sorted(descs.items(), key=lambda kv: (len(kv[0]), -kv[1], kv[0])):
                        owner_arms.append(f"      | {lean_str_lit(desc)} => some {count_desc_args(desc)}")
                    owner_arms.append("      | _ => none")
                else:
                    member_uses_desc = True
                    owner_arms.append(f"    | {lean_str_lit(owner)} =>")
                    owner_arms.append("      match desc with")
                    for desc, _ in sorted(descs.items(), key=lambda kv: (len(kv[0]), -kv[1], kv[0])):
                        owner_arms.append(f"      | {lean_str_lit(desc)} => some {count_desc_args(desc)}")
                    owner_arms.append("      | _ => none")
            if owner_arms:
                arm_lines = [f"  | {lean_str_lit(member)} =>", "    match cls with"]
                arm_lines.extend(owner_arms)
                arm_lines.append("    | _ => none")
                method_entries.append((member, member_uses_desc, arm_lines))
        if not method_entries:
            lines.append("def liftedDescArity (_ _ _ : String) : Option Nat := none")
        elif len(method_entries) <= 20:
            uses_desc = any(u for _, u, _ in method_entries)
            desc_param = "desc" if uses_desc else "_"
            lines.append(f"def liftedDescArity (cls method {desc_param} : String) : Option Nat :=")
            lines.append("  match method with")
            for _, _, arm_lines in method_entries:
                lines.extend(arm_lines)
            lines.append("  | _ => none")
        else:
            # Partition by UTF-8 byte size into separate helper `def`s so Lean's kernel
            # only unfolds the small length bucket matching `method` instead of a huge flat match.
            buckets: dict[int, list[tuple[str, bool, list[str]]]] = {}
            bucket_weight: dict[int, int] = {}
            for member, m_uses, arm_lines in method_entries:
                blen = len(member.encode("utf-8"))
                buckets.setdefault(blen, []).append((member, m_uses, arm_lines))
                w = sum(sum(ds.values()) for ds in by_method[member].values())
                bucket_weight[blen] = bucket_weight.get(blen, 0) + w
            ordered_buckets = sorted(buckets.items(), key=lambda kv: (-bucket_weight[kv[0]], kv[0]))
            any_uses_desc = False
            for blen, entries in ordered_buckets:
                b_uses = any(u for _, u, _ in entries)
                if b_uses:
                    any_uses_desc = True
                b_desc_param = "desc" if b_uses else "_"
                lines.append(f"private def liftedDescArity_len_{blen} (cls method {b_desc_param} : String) : Option Nat :=")
                lines.append("  match method with")
                for _, _, arm_lines in entries:
                    lines.extend(arm_lines)
                lines.append("  | _ => none")
                lines.append("")
            desc_param = "desc" if any_uses_desc else "_"
            lines.append(f"def liftedDescArity (cls method {desc_param} : String) : Option Nat :=")
            lines.append("  match method.utf8ByteSize with")
            for blen, entries in ordered_buckets:
                b_uses = any(u for _, u, _ in entries)
                desc_arg = "desc" if b_uses else "\"\""
                lines.append(f"  | {blen} => liftedDescArity_len_{blen} cls method {desc_arg}")
            lines.append("  | _ => none")
    else:
        lines.append("def liftedDescArity (_ _ _ : String) : Option Nat := none")

    if skipped:
        lines.append("")
        lines.append(f"-- Not lifted ({len(skipped)} methods using out-of-subset JVM opcodes):")
        for _, full_id, reason in skipped:
            safe_id = full_id.replace("\r", " ").replace("\n", " ")
            safe_reason = reason.replace("\r", " ").replace("\n", " ")
            lines.append(f"--   {safe_id}: {safe_reason}")

    if namespace:
        lines.append("")
        lines.append(f"end {namespace}")
    lines.append("")

    return "\n".join(lines), len(assigned), total_instrs


def main(argv: list[str] | None = None) -> int:
    """CLI entry point."""
    parser = argparse.ArgumentParser(
        description="Lift compiled JVM .class bytecode into pure Lean 4 `List JvmInstr` definitions.",
    )
    parser.add_argument(
        "--class-file",
        type=Path,
        action="append",
        default=[],
        help="Compiled `.class` file to disassemble and lift (repeatable).",
    )
    parser.add_argument(
        "--class-dir",
        type=Path,
        action="append",
        default=[],
        help="Directory to search recursively for `.class` files (repeatable).",
    )
    parser.add_argument(
        "--import",
        dest="imports",
        action="append",
        default=[],
        help="Lean module to import at the top of the generated file (repeatable).",
    )
    parser.add_argument(
        "--namespace",
        default="",
        help="Optional Lean namespace wrapping the lifted definitions.",
    )
    parser.add_argument(
        "--instr-type",
        default="JvmInstr",
        help="Lean instruction type name (default: JvmInstr).",
    )
    parser.add_argument(
        "--require",
        action="append",
        default=[],
        help="Require that this JVM/Lean method name was successfully lifted (repeatable).",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Fail if any method fails to lift instead of skipping it (except --allow-unlifted methods).",
    )
    parser.add_argument(
        "--allow-unlifted",
        action="append",
        default=[],
        help="With --strict, a `<internal class>.<method>` known not to lift; it must exist and fail to lift.",
    )
    parser.add_argument(
        "--qualify-names",
        action="store_true",
        help="Prefix every lifted definition name with its class's simple name.",
    )
    parser.add_argument(
        "--allow-concurrency",
        action="store_true",
        help="Lift monitorenter/monitorexit and ACC_SYNCHRONIZED methods and emit volatile/final/sync metadata.",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=Path,
        default=None,
        help="Write the generated Lean 4 file to this path (defaults to stdout).",
    )
    args = parser.parse_args(argv)

    class_files: list[Path] = []
    for cf in args.class_file:
        if not cf.is_file():
            raise FileNotFoundError(f"Class file not found: {cf}")
        class_files.append(cf)
    for cd in args.class_dir:
        if not cd.is_dir():
            raise FileNotFoundError(f"Class directory not found: {cd}")
        class_files.extend(sorted(cd.rglob("*.class")))

    if not class_files:
        raise ValueError("Provide at least one --class-file or --class-dir.")

    lean_source, method_count, total_instrs = generate_lean_bytecode_file(
        class_files=class_files,
        imports=args.imports,
        namespace=args.namespace,
        instr_type=args.instr_type,
        required_methods=args.require,
        strict=args.strict,
        allowed_unlifted=args.allow_unlifted,
        qualify_names=args.qualify_names,
        allow_concurrency=args.allow_concurrency,
    )

    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(lean_source, encoding="utf-8")
        print(f"Lifted {method_count} methods ({total_instrs} JVM instructions) to {args.output}.")
    else:
        sys.stdout.write(lean_source)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
