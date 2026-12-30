#!/bin/bash
# The environment of the generators of the catalogue data (Sage with PARI and GAP, nauty, numpy, sympy), for option B
# only (tools/regen_data.sh); it is not needed to check a proof.  Prints the path of its python on the last line.
#   tools/sage_env.sh
# Builds SAGE_ENV (default: runs/sage_env in the project folder, not in git) from tools/sage_env.lock, the exact
# packages of the environment in which the authors computed the data, when the folder is missing or the lock has
# changed since it was built; otherwise does nothing.  Needs internet access when it builds (micromamba 2.9.0 from
# GitHub, then about 1.5 GB of conda-forge packages; 5.5 GB on disk; 5 to 15 minutes).  SAGEPY=PATH: that python is
# used instead, and nothing is built (on the authors' PC: ~/.local/micromamba/envs/sage/bin/python).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
if [ -n "${SAGEPY:-}" ]; then echo "$SAGEPY"; exit 0; fi
ENV=${SAGE_ENV:-$HERE/../runs/sage_env}; LOCK=$HERE/sage_env.lock
want=$(sha256sum "$LOCK" | cut -d' ' -f1)
if [ -x "$ENV/bin/python" ] && [ "$(cat "$ENV/.lock.sha256" 2> /dev/null)" = "$want" ]; then echo "$ENV/bin/python"; exit 0; fi
echo "sage_env: building $ENV from $LOCK (5 to 15 minutes)" >&2
MM=${MICROMAMBA:-$(command -v micromamba || true)}
if [ -z "$MM" ]; then
  MM=$ENV.micromamba; mkdir -p "$(dirname "$MM")"
  [ -x "$MM" ] || { curl -fsSL -o "$MM.part" https://github.com/mamba-org/micromamba-releases/releases/download/2.9.0-0/micromamba-linux-64 \
                    && chmod +x "$MM.part" && mv "$MM.part" "$MM"; }
fi
rm -rf "$ENV"
MAMBA_ROOT_PREFIX=$ENV.root "$MM" create -y -q -p "$ENV" -f "$LOCK" >&2
"$ENV/bin/python" -I -c 'import sage.all, cypari2, numpy, sympy' >&2 && [ -x "$ENV/bin/dreadnaut" ]
rm -rf "$ENV.root/pkgs"                                   # the downloaded packages, no longer needed
echo "$want" > "$ENV/.lock.sha256"
echo "sage_env: ready" >&2
echo "$ENV/bin/python"
