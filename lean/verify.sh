#!/usr/bin/env bash
# Build the project without warnings in the proof, check the axioms and compare Solution.lean with
# Challenge.lean. The comparison replays the proofs in Lean's kernel and in the independent kernels
# NanoDa and con-ron, which are part of the Lean toolchain. It needs Linux and bubblewrap (bwrap).
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/SpecialFunctions/Pow/Real.olean ]]; then
    echo "Fetch the pinned dependencies with lake exe cache get." >&2
    exit 1
fi
lake env lean --version
lake build --wfail WeightedUnionClosed Solution
lake build Challenge

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cat > "$work/axioms.lean" <<'LEAN'
import Solution
#print axioms WeightedUnionClosed.threshold_existsUnique
#print axioms WeightedUnionClosed.threshold_bounds
#print axioms WeightedUnionClosed.theoremA
#print axioms WeightedUnionClosed.theoremA_strict
#print axioms WeightedUnionClosed.bound_attained
#print axioms WeightedUnionClosed.corollary_1_1
#print axioms WeightedUnionClosed.corollary_1_2
#print axioms WeightedUnionClosed.theorem_2_1
LEAN
lake env lean "$work/axioms.lean" | tee "$work/axioms.txt"
names=$(sed -n 's/^#print axioms //p' "$work/axioms.lean")
if ! diff <(sort "$work/axioms.txt") <(for name in $names; do
        echo "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    done | sort); then
    echo "Unexpected axioms." >&2
    exit 1
fi

prefix=$(lake env lean --print-prefix)
python3 - comparator.json "$work/comparator.json" "$prefix" <<'PY'
import json
import sys
source, target, prefix = sys.argv[1:]
config = json.load(open(source))
config["external_kernels"] = {
    "nanoda": [prefix + "/bin/nanoda_bin"],
    "con-ron": [prefix + "/bin/con-ron"],
}
json.dump(config, open(target, "w"))
PY
lake comparator --config "$work/comparator.json"
echo "PASS  Theorem A, Corollaries 1.1 and 1.2"
