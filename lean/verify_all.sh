#!/usr/bin/env bash
# verify_all.sh: 4-gate deterministic verification of the Paper II Lean 4.37.0 companion library.
# Gates:
#   1. SHA256SUMS integrity, Palomar module header (line 1 = module), and source hygiene scan.
#   2. Strict compiler build: lake build --wfail (0 errors, 0 warnings).
#   3. Independent kernel replay: lake env leanchecker --fresh -v Audit (exit 0).
#   4. 100% axiom audit: all 114 / 114 public theorems depend strictly on
#      [propext, Classical.choice, Quot.sound].
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

PYTHON="${PYTHON:-python3}"
LAKE="${LAKE:-lake}"

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found." >&2; exit 1; }
command -v "$LAKE" >/dev/null || { echo "$LAKE not found. Install Lean 4.37.0 via elan." >&2; exit 1; }

echo "=== Gate 1: SHA-256 checksums, Palomar module headers, and source hygiene"
"$PYTHON" -B -W error - "$DIR" <<'PY'
import hashlib, pathlib, re, sys

root = pathlib.Path(sys.argv[1])

# 1a. SHA256SUMS verification
sums_file = root / "SHA256SUMS.txt"
assert sums_file.is_file(), "Missing SHA256SUMS.txt"
checked = 0
for raw in sums_file.read_text().splitlines():
    line = raw.strip()
    if not line:
        continue
    expected, rel = line.split(None, 1)
    target = root / rel.strip()
    assert target.is_file(), f"Missing checksummed file: {rel}"
    actual = hashlib.sha256(target.read_bytes()).hexdigest()
    assert actual == expected, f"SHA-256 mismatch for {rel}: expected {expected}, got {actual}"
    checked += 1
assert checked >= 7, f"Expected at least 7 checksummed files, got {checked}"
print(f"  PASS: SHA256SUMS.txt verified ({checked} files)")

# 1b. Palomar module headers and forbidden-token hygiene
lean_files = [
    "Section33Fortress.lean",
    "PhaseMapAndLambertW.lean",
    "JammedAndFractionalCore.lean",
    "BoundaryAndSteinCore.lean",
    "Audit.lean",
]
forbidden = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"\bunsafe\b", "unsafe"),
    (r"^\s*(?:public\s+|private\s+)?axiom\b", "custom axiom"),
]
total_pub = 0
for name in lean_files:
    path = root / name
    txt = path.read_text()
    lines = txt.splitlines()
    assert lines and lines[0].strip() == "module", f"{name}: line 1 must be 'module'"
    # Strip block comments (/- ... -/) and line comments (-- ...) before checking code tokens
    no_block = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    no_comments = re.sub(r"--[^\n]*", "", no_block)
    for pat, label in forbidden:
        m = re.search(pat, no_comments, flags=re.M)
        assert m is None, f"{name}: forbidden token '{label}' found in code"
    if name != "Audit.lean":
        pub = re.findall(r"^(?:public\s+)?(?:theorem|lemma)\s+(\S+)", no_comments, flags=re.M)
        total_pub += len(pub)

assert total_pub == 114, f"Expected 114 public theorems across 4 modules, found {total_pub}"
print(f"  PASS: 5/5 files start with 'module', 0 forbidden tokens, {total_pub} public theorems")
PY

echo
echo "=== Gate 2: Strict Lean build (lake build --wfail)"
"$LAKE" build --wfail
echo "  PASS: lake build --wfail (0 errors, 0 warnings)"

echo
echo "=== Gate 3: Independent kernel replay (lake env leanchecker --fresh -v Audit)"
"$LAKE" env leanchecker --fresh -v Audit
echo "  PASS: leanchecker --fresh -v Audit (exit 0)"

echo
echo "=== Gate 4: 100% standard-axiom audit (114 / 114 public theorems)"
AUDIT_OUT="$(mktemp)"
trap 'rm -rf "$AUDIT_OUT"' EXIT
"$LAKE" env lean Audit.lean >"$AUDIT_OUT" 2>&1
"$PYTHON" -B -W error - "$AUDIT_OUT" <<'PY'
import pathlib, re, sys

out = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
for line in out.splitlines():
    if "error:" in line.lower() or "warning:" in line.lower():
        raise AssertionError(f"Audit.lean emitted error/warning: {line}")

seen = []
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out, flags=re.S):
    decl = m.group(1)
    ax = {a.strip() for a in m.group(2).split(",") if a.strip()}
    bad = ax - allowed
    assert not bad, f"Disallowed axiom(s) on {decl}: {bad}"
    seen.append(decl)
for m0 in re.finditer(r"'([^']+)' does not depend on any axioms", out):
    seen.append(m0.group(1))

assert len(seen) == 114, f"Expected 114 audited declarations, got {len(seen)}"
assert len(set(seen)) == 114, "Duplicate audited declaration in Audit.lean"
print(f"  PASS: {len(seen)}/114 distinct public theorems strictly within [propext, Classical.choice, Quot.sound]")
PY

echo
echo "ALL 4 LEAN GATES PASSED (114 / 114 theorems, $((SECONDS / 60))m $((SECONDS % 60))s)."
