#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -x .local/toolchain/bin/lake ]]; then
  export PATH="$PWD/.local/toolchain/bin:$PATH"
fi
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
lean --version
echo '[1/3] Building the Lean project'
lake build Kawasaki
echo '[2/3] Checking the manuscript index, project axioms and proof dependencies'
lake env lean Audit.lean
echo '[3/3] Replaying the imported declarations in a fresh Lean kernel environment'
lake env leanchecker --fresh -v Kawasaki
echo 'Project audit and fresh Lean kernel replay passed.'
