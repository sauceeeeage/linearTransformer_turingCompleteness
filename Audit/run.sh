#!/bin/sh
# Run every machine check of the project, in order. Usage (from anywhere): Audit/run.sh
# Takes about two minutes when everything is already built. See Audit/README.md.
set -eu
cd "$(dirname "$0")/.."

echo "== 1/4  lake build: the project, including the #guard_msgs axiom audits"
echo "        in LinAttnTC/Statements.lean and Minsky/Unconditional.lean"
lake build

echo "== 2/4  lake build Audit: the challenge (expect 13 'declaration uses sorry' warnings:"
echo "        the challenge states the theorems without proofs, on purpose)"
lake build Audit

echo "== 3/4  comparator: Audit/Compare.lean"
lake env lean --run Audit/Compare.lean

echo "== 4/4  axiom audit of every declaration: Audit/Axioms.lean"
lake env lean Audit/Axioms.lean

echo "All checks passed."
