#!/usr/bin/env bash
# Build the project, report sorry / axiom status, check the names the documentation cites, the
# work Factor does outside its charges (the glue audit), the map of Factor against the paper
# (docs/factor-vs-paper.md) and the coin use of the sampler witnesses; exits nonzero if the build,
# the audit, the glue audit, the doc-reference check, the map check or the coin check fails. Last,
# it prints the report of unused declarations (scripts/Unused.lean), which never fails the run.
# Usage: scripts/status.sh
set -eo pipefail
cd "$(dirname "$0")/.."
lake build 2>&1 | { grep -E "^(error|✖)|Build completed" || true; }
lake env lean scripts/Audit.lean
lake env lean scripts/GlueAudit.lean
lake env lean scripts/DocRefs.lean
lake env lean scripts/FactorMap.lean
lake env lean scripts/WitnessCoinCheck.lean
lake env lean scripts/Unused.lean || echo "scripts/Unused.lean failed (a report: status.sh does not gate on it)"
