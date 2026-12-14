#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet THEOREM-SOURCES.sha256
lake build
lake env leanchecker --fresh TwoSaddlePairs.Main
log=$(mktemp)
trap 'rm -f "$log"' EXIT
lake env lean Verify.lean | tee "$log"
lake env lean AuditSemantic.lean | tee -a "$log"
python3 - "$log" <<'PY'
import pathlib
import re
import sys

content = pathlib.Path(sys.argv[1]).read_text()
expected = {
    "TwoSaddlePairs.theorem_1_1",
    "independent_loop_witness",
    "independent_all_periodic_maps",
    "independent_exact_two_has_witnesses",
    "independent_every_finite_family_counted",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
by_name = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", content))
for name in sorted(expected):
    if name not in by_name:
        raise SystemExit(f"Missing axiom report: {name}")
    actual = {s.strip() for s in by_name[name].split(",") if s.strip()}
    if not actual <= allowed:
        raise SystemExit(f"Unexpected axioms in {name}: {sorted(actual - allowed)}")
print("Main theorem and four independent checks use only the allowed axioms.")
PY
