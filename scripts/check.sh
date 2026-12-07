#!/usr/bin/env bash
# Project health check. Run before finishing any change:
#   scripts/check.sh                      full check
#   scripts/check.sh --update-signatures  regenerate scripts/signatures.expected
#                                         (ONLY after the user approved a statement change)
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

fail=0
red()   { printf '\033[31m%s\033[0m\n' "$*"; }
green() { printf '\033[32m%s\033[0m\n' "$*"; }
section() { printf '\n== %s ==\n' "$*"; }

# Lean output on Windows may carry CRLF.
lean_out() { lake env lean "$1" 2>&1 | tr -d '\r'; }

if [[ "${1:-}" == "--update-signatures" ]]; then
  lake build Refl >/dev/null || { red "build failed; fix it first"; exit 1; }
  lean_out scripts/Signatures.lean > scripts/signatures.expected
  green "scripts/signatures.expected regenerated; review 'git diff' and commit it."
  exit 0
fi

section "build"
if build_log=$(lake build Refl 2>&1); then
  green "Refl builds"
else
  echo "$build_log" | grep -E "error" | head -40
  red "build FAILED"
  exit 1
fi

section "forbidden constructs"
# `axiom` declarations, unsound escape hatches, disabled kernel checks.
pattern='^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]|native_decide|implemented_by|@\[extern|unsafe[[:space:]]|debug\.skipKernelTC|maxHeartbeats[[:space:]]+0|maxRecDepth[[:space:]]+[0-9]{6,}'
if hits=$(grep -rnE "$pattern" Refl ReflTest 2>/dev/null); then
  echo "$hits"
  red "forbidden constructs found"
  fail=1
else
  green "none"
fi

section "frozen statements"
lean_out scripts/Signatures.lean > .lake/signatures.actual
if diff -u scripts/signatures.expected .lake/signatures.actual; then
  green "unchanged"
else
  red "frozen statements CHANGED (diff above). Revert, or get the user's approval and run --update-signatures."
  fail=1
fi

section "axioms of main results"
axioms=$(lean_out scripts/Axioms.lean)
echo "$axioms"
bad=$(echo "$axioms" | grep -oE '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound|sorryAx' | sort -u)
if [[ -n "$bad" ]]; then
  red "unexpected axioms: $bad"
  fail=1
else
  green "only standard axioms (+ sorryAx while unfinished)"
fi

section "tests"
if grep -qE '^def lt : Term → Term → Bool := sorry' Refl/OT/Order.lean; then
  echo "SKIPPED: Term.lt is not implemented yet"
elif test_log=$(lake build ReflTest 2>&1); then
  green "ReflTest passes"
else
  echo "$test_log" | grep -E "error|Found a counter-example|failed" | head -40
  red "tests FAILED"
  fail=1
fi

section "sorry count"
grep -rcw "sorry" Refl --include='*.lean' | grep -v ':0$' | sort -t: -k2 -rn
total=$(grep -rhow "sorry" Refl --include='*.lean' | wc -l)
echo "total: $total"

echo
if [[ $fail -eq 0 ]]; then green "CHECK PASSED"; else red "CHECK FAILED"; fi
exit $fail
