#!/usr/bin/env bash
# Linux only. Run once from the independent Lean project, with the pinned Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
[[ $(uname -s) == Linux ]] || { echo 'Use the Linux build VM.' >&2; exit 2; }
export JOBS=${VERIFY_JOBS:-4}
[[ $JOBS =~ ^[1-9][0-9]*$ ]] || { echo 'VERIFY_JOBS must be positive.' >&2; exit 2; }
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
export NUMEXPR_NUM_THREADS=1 BLIS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 RAYON_NUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1 PYTHONUTF8=1 LC_ALL=C TZ=UTC
export GIT_OPTIONAL_LOCKS=0 GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_NOSYSTEM=1
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH PYTHONPATH COMPARATOR_BWRAP
exec python3 -B scripts/verify.py "$@"
