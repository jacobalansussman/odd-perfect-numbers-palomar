#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

echo "=== 1. Module-header and line-cap check (check-lean-sources.py) ==="
python3 scripts/check-lean-sources.py

echo "=== 2. formalization.yaml v0.4 validation ==="
ruby scripts/validate-formalization.rb formalization.yaml

echo "=== 3. Zero-cheat scan (excluding Challenge.lean) ==="
if grep -rnE '(^|[[:space:]])(sorry|admit|axiom|unsafe|implemented_by|native_decide|sorryAx|ofReduceBool)\b' \
    OddPerfectPalomar.lean OddPerfectPalomar/ Solution.lean Statement.lean Compare.lean; then
  echo "ERROR: Forbidden cheat token found outside Challenge.lean!"
  exit 1
fi
echo "ZERO cheat tokens found outside Challenge.lean."

echo "=== 4. Lake build (OddPerfectPalomar, Challenge, Solution, Statement, Compare) ==="
lake build OddPerfectPalomar Challenge Solution Statement Compare

echo "=== 5. Strict -DautoImplicit=false -DwarningAsError=true on non-Challenge wrapper & interface modules ==="
lake env lean -DautoImplicit=false Challenge.lean
for f in Statement.lean OddPerfectPalomar.lean Solution.lean Compare.lean; do
  echo "  Checking $f ..."
  lake env lean -DautoImplicit=false -DwarningAsError=true "$f"
done

echo "=== 6. Fresh independent kernel replay (leanchecker) ==="
lake env leanchecker --verbose --fresh Compare

echo "=== 7. Palomar Comparator check ==="
prefix=$(lean --print-prefix)
tmp_cfg=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$tmp_cfg"' EXIT
python3 - comparator.json "$tmp_cfg" "$prefix" <<'PY'
import json, pathlib, sys
src, dst, prefix = sys.argv[1:]
cfg = json.loads(pathlib.Path(src).read_text(encoding="utf-8"))
assert "external_kernels" not in cfg, "comparator.json must not contain external_kernels"
cfg["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(dst).write_text(json.dumps(cfg, indent=2) + "\n", encoding="utf-8")
PY
if command -v bwrap >/dev/null 2>&1; then
  lake comparator --config "$tmp_cfg"
else
  echo "NOTE: bwrap not installed on host; running lake comparator --inadvisably-no-sandbox"
  lake comparator --inadvisably-no-sandbox --config "$tmp_cfg"
fi

echo "=== ALL PALOMAR VERIFICATION CHECKS PASSED ==="
