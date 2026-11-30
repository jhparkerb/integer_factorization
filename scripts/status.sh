#!/usr/bin/env bash
# Build the project, report sorry / axiom status and check the names the documentation cites;
# exits nonzero if the build, the audit or the doc-reference check fails. Usage: scripts/status.sh
set -eo pipefail
cd "$(dirname "$0")/.."
lake build 2>&1 | { grep -E "^(error|✖)|Build completed" || true; }
lake env lean scripts/Audit.lean
lake env lean scripts/DocRefs.lean
