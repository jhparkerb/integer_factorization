#!/usr/bin/env bash
# Build the project and report sorry / axiom status; exits nonzero if the build or the audit
# fails. Usage: scripts/status.sh
set -eo pipefail
cd "$(dirname "$0")/.."
lake build 2>&1 | { grep -E "^(error|✖)|Build completed" || true; }
lake env lean scripts/Audit.lean
