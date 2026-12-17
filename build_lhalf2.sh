#!/usr/bin/env bash
set -euo pipefail

# Build and verify all 67 Lean 4 modules (36 LHalf2 + 8 LHalf2Compact + 8 LHalf2CompactV2 + 6 LHalf2CompactV3 + 4 LHalf2CompactV4 + 5 ATGDefense) in topological order.
#
# Usage:
#   ./build_lhalf2.sh <MATHLIB_PACKAGES_DIR> <V1_OBJECTS_DIR> <SQRT12_OBJECTS_DIR> <OUT_OBJECTS_DIR> [JOBS]

if [ "$#" -lt 4 ]; then
  echo "Usage: $0 <MATHLIB_PACKAGES_DIR> <V1_OBJECTS_DIR> <SQRT12_OBJECTS_DIR> <OUT_OBJECTS_DIR> [JOBS]" >&2
  exit 1
fi

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
PACKAGES="$1"
V1="$2"
SQRT12="$3"
OUT="$4"
JOBS="${5:-4}"

LIBS="$OUT:$SQRT12:$V1"
for d in "$PACKAGES"/*/.lake/build/lib/lean; do
  LIBS="$LIBS:$d"
done
export LEAN_PATH="$LIBS"

cd "$SCRIPT_DIR"
mkdir -p "$OUT/LHalf2" "$OUT/LHalf2Compact" "$OUT/LHalf2CompactV2" "$OUT/LHalf2CompactV3" "$OUT/LHalf2CompactV4" "$OUT/ATGDefense"

python3 - <<'PY' | while read -r mod; do
import glob, os, re
from collections import defaultdict, deque

mods = {}
for folder in ("LHalf2", "LHalf2Compact", "LHalf2CompactV2", "LHalf2CompactV3", "LHalf2CompactV4", "ATGDefense"):
    for p in sorted(glob.glob(f"{folder}/*.lean")):
        name = f"{folder}." + os.path.basename(p)[:-5]
        mods[name] = re.findall(r"^import\s+((?:LHalf2|LHalf2Compact|LHalf2CompactV2|LHalf2CompactV3|LHalf2CompactV4|ATGDefense)\.[A-Za-z0-9_]+)", open(p).read(), re.M)

indeg = {m: 0 for m in mods}
rev = defaultdict(list)
for m, imps in mods.items():
    for d in imps:
        if d in mods:
            indeg[m] += 1
            rev[d].append(m)

q = deque(sorted(m for m, deg in indeg.items() if deg == 0))
while q:
    u = q.popleft()
    print(u)
    for v in sorted(rev[u]):
        indeg[v] -= 1
        if indeg[v] == 0:
            q.append(v)
PY
  rel="${mod//.//}"
  target="$OUT/${rel}.olean"
  if [ ! -f "$target" ]; then
    echo "[build] $mod"
    lean -j "$JOBS" -DwarningAsError=true -o "$target" "${rel}.lean"
  fi
done

echo "[verify] Running leanchecker --verbose --fresh LHalf2.Theorem11"
leanchecker --verbose --fresh LHalf2.Theorem11
echo "[verify] Running leanchecker --verbose --fresh LHalf2Compact.Main"
leanchecker --verbose --fresh LHalf2Compact.Main
echo "[verify] Running leanchecker --verbose --fresh LHalf2CompactV2.Main"
leanchecker --verbose --fresh LHalf2CompactV2.Main
echo "[verify] Running leanchecker --verbose --fresh LHalf2CompactV3.Main"
leanchecker --verbose --fresh LHalf2CompactV3.Main
echo "[verify] Running leanchecker --verbose --fresh LHalf2CompactV4.Main"
leanchecker --verbose --fresh LHalf2CompactV4.Main
echo "[verify] Running leanchecker --verbose --fresh ATGDefense.Main"
leanchecker --verbose --fresh ATGDefense.Main
echo "[ok] All six entrypoints (LHalf2.Theorem11, LHalf2Compact..V4.Main, ATGDefense.Main) verified cleanly!"
