#!/bin/bash
#SBATCH --job-name=search_info
#SBATCH --cpus-per-task=1
#SBATCH --mem=10G
#SBATCH --output=logs/info_%A_%a.out
# The representatives of v_0 of class C = array task id (1..7): one JSON line in out/info_C.json.
#   sbatch --partition=short --time=01:00:00 --array=1-7 info.slurm
cd "$SLURM_SUBMIT_DIR" || exit 1
mkdir -p logs out
echo "host $(hostname) class $SLURM_ARRAY_TASK_ID start $(date)"
./bin/emitconfsearch info $SLURM_ARRAY_TASK_ID > out/info_$SLURM_ARRAY_TASK_ID.json
echo "exit $? end $(date)"
