#!/usr/bin/env bash
# Build the project, report sorry / axiom status, check the names the documentation cites, that no
# comment or doc carries stale "work outstanding" wording (the status lint), the work Factor does
# outside its charges (the glue audit), the map of Factor against the paper (docs/factor-vs-paper.md)
# and the coin use of the sampler witnesses; exits nonzero if the build, the audit, the glue audit,
# the doc-reference check, the status lint, the map check or the coin check fails. Last, it prints
# the report of unused declarations (scripts/Unused.lean), which never fails the run.
# Usage: scripts/status.sh
set -eo pipefail
cd "$(dirname "$0")/.."
lake build 2>&1 | { grep -E "^(error|✖)|Build completed" || true; }
# The checkers are independent read-only runs over the built environment: run them concurrently and
# print their outputs in the fixed order below. Every checker runs to completion; the exit status is
# nonzero iff the build or a gating checker failed (Unused.lean never gates).
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
gating=(Audit GlueAudit DocRefs StatusLint FactorMap WitnessCoinCheck)
for c in "${gating[@]}" Unused; do
  ( rc=0; lake env lean "scripts/$c.lean" > "$out/$c.out" 2>&1 || rc=$?; echo $rc > "$out/$c.rc" ) &
done
wait
rc=0
for c in "${gating[@]}"; do
  cat "$out/$c.out"
  if [ "$(cat "$out/$c.rc")" -ne 0 ]; then echo "scripts/$c.lean failed (exit $(cat "$out/$c.rc"))"; rc=1; fi
done
cat "$out/Unused.out"
[ "$(cat "$out/Unused.rc")" -eq 0 ] || echo "scripts/Unused.lean failed (a report: status.sh does not gate on it)"
exit $rc
