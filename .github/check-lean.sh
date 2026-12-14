#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
checker="$PWD/.github/check-axioms.py"
case "$1" in
  practice)
    lean +"$(cat sum-of-cubes/lean-toolchain)" -DwarningAsError=true LeanPractice.lean |
      python3 "$checker" LeanPractice.lean
    ;;
  riemann-hypothesis)
    cd "$1"
    lake --no-cache build Main
    lake env lean scripts/PrintAxioms.lean | python3 "$checker" scripts/PrintAxioms.lean
    ;;
  *)
    cd "$1"
    lake --wfail build
    lake env lean -DwarningAsError=true Walkthrough.lean | python3 "$checker" Walkthrough.lean
    ;;
esac
