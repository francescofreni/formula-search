# Set up the packed Lean environment on local disk and export LEAN_PATH.
# Source it inside a job:  source code/experiments/lean/env.sh
# Uses LEAN_ENV_ARCHIVE (default: the archive written by lean_pack.sbatch),
# LEAN_ENV_IR (the .ir archive of lean_pack_ir.sbatch)
# and LEAN_ENV_DIR (default: $SLURM_TMPDIR/lean-env).
LEAN_ENV_ARCHIVE=${LEAN_ENV_ARCHIVE:-/scratch/qiyahang/lean-idtheory/lean-env.tar.zst}
LEAN_ENV_IR=${LEAN_ENV_IR:-${LEAN_ENV_ARCHIVE%.tar.zst}-ir.tar.zst}
LEAN_ENV_DIR=${LEAN_ENV_DIR:-${SLURM_TMPDIR:?}/lean-env}
if [ ! -x "$LEAN_ENV_DIR/toolchain/bin/lean" ]; then
  mkdir -p "$LEAN_ENV_DIR"
  zstd -dc "$LEAN_ENV_ARCHIVE" | tar -xf - -C "$LEAN_ENV_DIR"
  zstd -dc "$LEAN_ENV_IR" | tar -xf - -C "$LEAN_ENV_DIR"
fi
export PATH="$LEAN_ENV_DIR/toolchain/bin:$PATH"
LEAN_PKG_PATH=$(find "$LEAN_ENV_DIR/packages" -maxdepth 5 -type d \
  -path '*/.lake/build/lib/lean' | tr '\n' ':')
export LEAN_PKG_PATH="${LEAN_PKG_PATH%:}"
export LEAN_PATH="$LEAN_ENV_DIR/toolchain/lib/lean:$LEAN_PKG_PATH"
