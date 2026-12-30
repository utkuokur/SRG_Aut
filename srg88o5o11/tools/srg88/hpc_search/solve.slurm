#!/bin/bash
#SBATCH --job-name=search
#SBATCH --cpus-per-task=2
#SBATCH --mem=14G
#SBATCH --output=logs/search_%A_%a.out
# The configuration search: array task r runs line r+1 of tasks.txt ("C V A B") with solve_task.sh.
#   sbatch --partition=medium --time=12:00:00 --array=0-N%100 solve.slurm
cd "$SLURM_SUBMIT_DIR" || exit 1
mkdir -p logs
LINE=$(sed -n "$((SLURM_ARRAY_TASK_ID + 1))p" "${TASKS:-tasks.txt}")
[ -n "$LINE" ] || { echo "no task line $SLURM_ARRAY_TASK_ID"; exit 1; }
export TMPDIR=${TMPDIR:-/tmp}
./solve_task.sh $LINE
