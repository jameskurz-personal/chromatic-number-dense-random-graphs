#!/usr/bin/env bash
# verify_all.sh: deterministic verification of scripts/, verify/ 100-digit interval certificates,
# paper integrity, and optional Lean 4.37.0 companion library checks.
#
# Usage:
#   ./verify_all.sh                # Python/interval suites + paper + Lean hygiene (+ Lean build/replay if lake is available)
#   ./verify_all.sh --python-only  # Fast mode: Python/interval suites + paper + Lean static hygiene only
#   ./verify_all.sh --with-lean    # Require Lean 4.37.0 and run full 4-gate lean/verify_all.sh
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PYTHON="${PYTHON:-python3}"

LEAN_MODE="auto"
for arg in "$@"; do
  case "$arg" in
    --python-only) LEAN_MODE="skip" ;;
    --with-lean)   LEAN_MODE="require" ;;
    -h|--help)
      echo "Usage: $0 [--python-only | --with-lean]"
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      echo "Usage: $0 [--python-only | --with-lean]" >&2
      exit 2
      ;;
  esac
done

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }

unset PYTHONOPTIMIZE
OUT="$(mktemp -d)"
trap 'rm -rf "$OUT"' EXIT

echo "=== Part 1: Deterministic Python & 100-digit interval-arithmetic checks"
if ! "$PYTHON" -B -c 'import mpmath, numpy, sys; sys.exit(mpmath.__version__ != "1.3.0")' 2>/dev/null; then
  echo "  Installing numpy and mpmath 1.3.0 in a temporary environment."
  if ! { "$PYTHON" -m venv "$OUT/venv" && "$OUT/venv/bin/python" -m pip install --quiet --disable-pip-version-check numpy mpmath==1.3.0; }; then
    echo "Install numpy and mpmath==1.3.0 and retry." >&2
    exit 1
  fi
  PYTHON="$OUT/venv/bin/python"
fi

SCRIPTS=(
  "scripts/verify_v7_jammed.py"
  "scripts/verify_v7_boundaries.py"
  "verify/verify_v6_intervals.py"
  "verify/verify_v61_100d_iv.py"
  "verify/verify_v62_allp_iv.py"
  "verify/verify_v62_allp_100d_iv.py"
)

PY_JOBS="${PYTHON_JOBS:-2}"
FAILED=0
RUNNING=0
PIDS=()
NAMES=()

for s in "${SCRIPTS[@]}"; do
  bname="$(basename "$s" .py)"
  OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 IV_WORKERS=2 \
    "$PYTHON" -B -W error "$DIR/$s" >"$OUT/$bname.out" 2>"$OUT/$bname.err" &
  PIDS+=("$!")
  NAMES+=("$s")
  RUNNING=$((RUNNING + 1))
  if [[ "$PY_JOBS" -gt 0 && "$RUNNING" -ge "$PY_JOBS" ]]; then
    if wait "${PIDS[0]}"; then
      echo "  PASS: ${NAMES[0]}"
    else
      echo "  FAIL: ${NAMES[0]}"
      cat "$OUT/$(basename "${NAMES[0]}" .py).out" "$OUT/$(basename "${NAMES[0]}" .py).err"
      FAILED=1
    fi
    PIDS=("${PIDS[@]:1}")
    NAMES=("${NAMES[@]:1}")
    RUNNING=$((RUNNING - 1))
  fi
done

for i in "${!PIDS[@]}"; do
  if wait "${PIDS[$i]}"; then
    echo "  PASS: ${NAMES[$i]}"
  else
    echo "  FAIL: ${NAMES[$i]}"
    cat "$OUT/$(basename "${NAMES[$i]}" .py).out" "$OUT/$(basename "${NAMES[$i]}" .py).err"
    FAILED=1
  fi
done

for id in v61_100d v62_allp v62_allp_100d; do
  cert="verify/certificate_${id}.json"
  if cmp -s "$OUT/verify_${id}_iv.out" "$DIR/$cert"; then
    echo "  PASS: byte-identical replay of $cert"
  else
    echo "  FAIL: missing or different $cert" >&2
    FAILED=1
  fi
done

echo
echo "=== Part 2: Paper source and PDF integrity"
"$PYTHON" -B -W error - "$DIR" <<'PY'
import pathlib, sys
root = pathlib.Path(sys.argv[1])
tex = root / "paper" / "paper.tex"
pdf = root / "paper" / "paper.pdf"
assert tex.is_file() and tex.stat().st_size > 100_000, "Missing or truncated paper.tex"
assert tex.stat().st_size <= 580 * 1024, f"paper.tex exceeds 580 KiB ({tex.stat().st_size} bytes)"
assert pdf.is_file() and pdf.stat().st_size > 100_000, "Missing or truncated paper.pdf"
assert pdf.read_bytes().startswith(b"%PDF-"), "Invalid PDF header"
print(f"  PASS: paper.tex ({tex.stat().st_size} bytes) and paper.pdf ({pdf.stat().st_size} bytes)")
PY

echo
echo "=== Part 3: Lean 4.37.0 companion library integrity"
"$PYTHON" -B -W error - "$DIR/lean" <<'PY'
import hashlib, pathlib, re, sys
root = pathlib.Path(sys.argv[1])
sums = root / "SHA256SUMS.txt"
assert sums.is_file(), "Missing lean/SHA256SUMS.txt"
checked = 0
for raw in sums.read_text().splitlines():
    line = raw.strip()
    if not line:
        continue
    expected, rel = line.split(None, 1)
    actual = hashlib.sha256((root / rel.strip()).read_bytes()).hexdigest()
    assert actual == expected, f"SHA-256 mismatch in lean/{rel}"
    checked += 1
lean_files = [
    "Section33Fortress.lean",
    "PhaseMapAndLambertW.lean",
    "JammedAndFractionalCore.lean",
    "BoundaryAndSteinCore.lean",
    "Audit.lean",
]
for name in lean_files:
    txt = (root / name).read_text()
    assert txt.splitlines()[0].strip() == "module", f"lean/{name}: line 1 must be 'module'"
    no_comments = re.sub(r"--[^\n]*", "", re.sub(r"/-.*?-/", "", txt, flags=re.S))
    for pat in (r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b", r"\bunsafe\b", r"^\s*(?:public\s+|private\s+)?axiom\b"):
        assert re.search(pat, no_comments, flags=re.M) is None, f"lean/{name}: forbidden token {pat}"
print(f"  PASS: lean/ static integrity ({checked} SHA-256 checksums, 5/5 module headers, 0 forbidden tokens)")
PY

LEAN_STATUS="static checks only (--python-only)"
if [[ "$LEAN_MODE" == "require" ]]; then
  echo "  Running full 4-gate Lean verification (lean/verify_all.sh)..."
  bash "$DIR/lean/verify_all.sh"
  LEAN_STATUS="full 4-gate Lean verification PASSED"
elif [[ "$LEAN_MODE" == "auto" ]]; then
  if command -v "${LAKE:-lake}" >/dev/null 2>&1; then
    echo "  lake detected; running full 4-gate Lean verification (lean/verify_all.sh)..."
    bash "$DIR/lean/verify_all.sh"
    LEAN_STATUS="full 4-gate Lean verification PASSED"
  else
    echo "  NOTE: lake not installed; skipped Lean compilation/replay (use --with-lean with Lean 4.37.0 installed)."
    LEAN_STATUS="static checks passed; lake build skipped (lake not installed)"
  fi
fi

if [[ "$FAILED" -ne 0 ]]; then
  echo "VERIFICATION FAILED" >&2
  exit 1
fi

echo
echo "EVERYTHING PASSED (${#SCRIPTS[@]} of ${#SCRIPTS[@]} scripts + 3 certificate replays + paper integrity + Lean: ${LEAN_STATUS}, $((SECONDS / 60))m $((SECONDS % 60))s)."
