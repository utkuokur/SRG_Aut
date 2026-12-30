#!/bin/bash
# python_env.sh VENV PACKAGE...   the Python environment of a project's generators and research tools (not needed
# to check a proof): builds the virtual environment VENV with exactly the packages NAME==VERSION when the folder is
# missing or the list has changed since it was built; otherwise does nothing.  Each project calls it through its
# own tools/python_env.sh, which holds the list.  Needs python3 with the venv module, and internet access when it
# has to build (a few minutes).  VENV is not in git and can be deleted at any time.
set -eu
VENV=$1; shift
[ $# -gt 0 ] || { echo "python_env: no packages given" >&2; exit 1; }
want=$(printf '%s\n' "$@" | sha256sum | cut -d' ' -f1)
if [ -x "$VENV/bin/python" ] && [ "$(cat "$VENV/.packages.sha256" 2>/dev/null)" = "$want" ]; then exit 0; fi
echo "python_env: building $VENV ($*)" >&2
python3 -m venv "$VENV"
"$VENV/bin/pip" install --quiet --upgrade pip
"$VENV/bin/pip" install --quiet "$@"
echo "$want" > "$VENV/.packages.sha256"
echo "python_env: ready" >&2
