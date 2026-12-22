#!/usr/bin/env bash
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

set -euo pipefail

BASE_REF="${1:-HEAD}"
MODULE="${2:-}"
echo "Comparing screenshots against base ref: $BASE_REF (module: ${MODULE:-all})"

WORKTREE_DIR=".gradle/compare-base-worktree"
rm -rf "$WORKTREE_DIR"
git worktree prune 2>/dev/null || true

cleanup() {
    echo "Cleaning up temporary worktree and local snapshot images..."
    if command -v elan >/dev/null 2>&1; then
        for lean_dir in algorithm/lean session-value/lean; do
            if [ -d "$WORKTREE_DIR/$lean_dir" ]; then
                (cd "$WORKTREE_DIR/$lean_dir" && elan override unset) 2>/dev/null || true
            fi
        done
    fi
    git worktree remove --force "$WORKTREE_DIR" 2>/dev/null || rm -rf "$WORKTREE_DIR"
    git worktree prune 2>/dev/null || true
    find . -name "*.png" -path "*/snapshots/*" -delete 2>/dev/null || true
}
trap cleanup EXIT

echo "Creating temporary git worktree at $WORKTREE_DIR for $BASE_REF..."
git worktree add --detach "$WORKTREE_DIR" "$BASE_REF"
if [ -f local.properties ]; then
    cp local.properties "$WORKTREE_DIR/local.properties"
fi
if command -v elan >/dev/null 2>&1; then
    elan_overrides=$(elan override list)
    for lean_dir in algorithm/lean session-value/lean; do
        if [ -d "$lean_dir" ] && [ -d "$WORKTREE_DIR/$lean_dir" ]; then
            src_abs=$(cd "$lean_dir" && pwd -P)
            toolchain=$(printf '%s\n' "$elan_overrides" | awk -F'\t' -v p="$src_abs" '$1 == p { print $2 }')
            if [ -n "$toolchain" ]; then
                (cd "$WORKTREE_DIR/$lean_dir" && elan override set "$toolchain")
            fi
        fi
    done
fi

RECORD_TASK="recordRoborazzi"
COMPARE_TASK="compareRoborazzi"
if [ -n "$MODULE" ]; then
    RECORD_TASK=":$MODULE:recordRoborazzi"
    COMPARE_TASK=":$MODULE:compareRoborazzi"
fi

if [ -n "$(find "$WORKTREE_DIR" -name "*.png" -path "*/snapshots/*" -print -quit)" ]; then
    echo "Base ref $BASE_REF already contains committed snapshot PNGs; skipping $RECORD_TASK."
else
    echo "Recording baseline screenshots on $BASE_REF using $RECORD_TASK..."
    (cd "$WORKTREE_DIR" && ./gradlew "$RECORD_TASK")
fi

echo "Copying baseline images to local workspace..."
python3 -c '
import os, shutil
src_root = ".gradle/compare-base-worktree"
for root, dirs, files in os.walk(src_root):
    if "snapshots" in root:
        rel_dir = os.path.relpath(root, src_root)
        os.makedirs(rel_dir, exist_ok=True)
        for f in files:
            if f.endswith(".png"):
                shutil.copy2(os.path.join(root, f), os.path.join(rel_dir, f))
'

echo "Cleaning any stale comparison outputs..."
find . \( -name "*_compare.png" -o -name "*_actual.png" \) \( -path "*/build/outputs/roborazzi/*" -o -path "*/build/intermediates/roborazzi/*" \) -delete 2>/dev/null || true

echo "Running $COMPARE_TASK on current workspace..."
./gradlew "$COMPARE_TASK" || true

echo "Comparison complete! Check build/outputs/roborazzi/ directories for visual diffs and reports."
