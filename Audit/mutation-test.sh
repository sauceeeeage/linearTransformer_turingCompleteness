#!/bin/sh
# A test of the comparator itself. Each mutation below changes the challenge so that a statement
# would mean something else (a `fun _ => true` where a real definition should be, a weaker
# conclusion, ...). The comparator must reject every one of them. The challenge files are
# restored afterwards, also on Ctrl-C.
#
# Usage (from anywhere): Audit/mutation-test.sh    (a few minutes)
set -u
cd "$(dirname "$0")/.."

FILES="Audit/Challenge.lean Audit/Challenge/CounterMachine.lean"
BACKUP=$(mktemp -d)
for f in $FILES; do mkdir -p "$BACKUP/$(dirname "$f")"; cp "$f" "$BACKUP/$f"; done
restore() {
  for f in $FILES; do cp "$BACKUP/$f" "$f"; done
  rm -rf "$BACKUP"
  lake build Audit >/dev/null 2>&1
}
trap restore EXIT
trap 'exit 130' INT TERM

rejected=0
problems=0

# mutate <description> <file> <perl substitution, applied once to the whole file>
mutate() {
  cp "$BACKUP/$2" "$2"
  perl -0777 -pi -e "$3" "$2"
  if cmp -s "$BACKUP/$2" "$2"; then
    echo "[ERROR]  $1: the substitution did not change $2"
    problems=$((problems + 1)); return
  fi
  if ! lake build Audit >/dev/null 2>&1; then
    echo "[ERROR]  $1: the mutated challenge does not compile"
    problems=$((problems + 1)); cp "$BACKUP/$2" "$2"; return
  fi
  out=$(lake env lean --run Audit/Compare.lean --no-replay 2>&1)
  status=$?
  cp "$BACKUP/$2" "$2"
  if [ "$status" -ne 0 ]; then
    echo "[ok]     $1: rejected"
    echo "$out" | grep '\[FAIL\]' | cut -c1-200 | sed 's/^ */           /'
    rejected=$((rejected + 1))
  else
    echo "[MISSED] $1: the comparator accepted the mutated challenge"
    problems=$((problems + 1))
  fi
}

mutate "decoding stops after every token (stop := fun _ => true)" Audit/Challenge.lean \
  's/  stop := stop\n/  stop := fun _ => true\n/'
mutate "every token counts as output (isOut := fun _ => true)" Audit/Challenge.lean \
  's/  isOut := isOut\n/  isOut := fun _ => true\n/'
mutate "a delta-rule head also counts as vanilla" Audit/Challenge.lean \
  's/(def IsVanilla : Head D K Vd → Prop\n  \| lin h => h\.normalized = false\n  \| delta _ => )False/${1}True/'
mutate "the FFN may skip its ReLU" Audit/Challenge.lean \
  's/fun i => relu \(\(f\.W1 \*ᵥ x\) i \+ f\.b1 i\)/fun i => (f.W1 *ᵥ x) i + f.b1 i/'
mutate "more than one layer allowed" Audit/Challenge.lean \
  's/T\.IsVanilla ∧ T\.layers\.length = 1 ∧/T.IsVanilla ∧ 1 ≤ T.layers.length ∧/'
mutate "a weaker headline theorem (... ∨ True)" Audit/Challenge.lean \
  's/: LinAttnComputable f := sorry/: LinAttnComputable f ∨ True := sorry/'
mutate "the input is put in every counter (counter machines, second file)" \
  Audit/Challenge/CounterMachine.lean \
  's/⟨M\.start, Pi\.single 0 n, 0⟩/⟨M.start, fun _ => n, 0⟩/'

echo "$rejected mutation(s) rejected, $problems problem(s)."
[ "$problems" -eq 0 ]
