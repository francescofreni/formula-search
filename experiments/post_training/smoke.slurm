#!/bin/bash -l
#SBATCH --job-name=grpo-smoke
#SBATCH --account=aip-rgrosse
#SBATCH --partition=gpubase_l40s_b1
#SBATCH --gres=gpu:l40s:1
#SBATCH --cpus-per-task=4
#SBATCH --mem=16G
#SBATCH --time=00:15:00

set -euo pipefail
repo_root="${1:?Expected repository root}"
run_dir="${2:?Expected results directory}"
module load StdEnv/2023 gcc/12.3
cd "$repo_root"
export PYTHONPATH="$repo_root/src${PYTHONPATH:+:$PYTHONPATH}"
export PYTHONUNBUFFERED=1 OMP_NUM_THREADS=4 TOKENIZERS_PARALLELISM=false
export HF_HOME="$run_dir/hf-cache"
export TRITON_CACHE_DIR="$run_dir/triton-cache"
export UNSLOTH_COMPILE_LOCATION="$run_dir/unsloth-compiled-cache"
python_bin="$repo_root/experiments/post_training/.venv-smoke/bin/python"
"$python_bin" -m pip freeze > "$run_dir/requirements.txt"
nvidia-smi --query-gpu=name,driver_version,memory.total --format=csv
command=("$python_bin" "$repo_root/experiments/post_training/smoke.py" "$run_dir")
printf 'Command:'
printf ' %q' "${command[@]}"
printf '\n'
srun "${command[@]}"
