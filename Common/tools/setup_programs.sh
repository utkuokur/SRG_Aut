#!/bin/bash
# Installs the programs outside Lean that the referee scripts use (cake_lpr, cake_pb, cadical, roundingsat,
# veripb): builds the container image Common/ext/programs.sif from programs.def and writes one small launcher
# per program into Common/ext/bin.  Does nothing if they are already there.
#   Common/tools/setup_programs.sh
# Needs apptainer (or singularity) and internet access; 10 to 30 minutes and 3 GB of disk during the build.
# The referee scripts call this themselves when a program is missing.
set -eu
HERE=$(cd "$(dirname "$0")" && pwd); EXT=${EXT:-$HERE/../ext}; mkdir -p "$EXT/bin"; EXT=$(cd "$EXT" && pwd)
PROGS="cake_lpr cake_pb cadical roundingsat veripb"
all=1; for p in $PROGS; do [ -x "$EXT/bin/$p" ] || all=0; done
[ $all = 1 ] && exit 0
APP=$(command -v apptainer || command -v singularity || true)
[ -n "$APP" ] || { echo "setup_programs: apptainer (or singularity) is needed to build the programs" >&2; exit 2; }
if [ ! -s "$EXT/programs.sif" ]; then
  echo "setup_programs: building $EXT/programs.sif (10 to 30 minutes)" >&2
  # the second form is for machines where the helper newuidmap is not installed
  "$APP" build --force --fakeroot "$EXT/programs.sif.part" "$HERE/programs.def" > "$EXT/programs_build.log" 2>&1 \
    || "$APP" build --force --fakeroot --ignore-subuid "$EXT/programs.sif.part" "$HERE/programs.def" > "$EXT/programs_build.log" 2>&1 \
    || { echo "setup_programs: the build failed, see $EXT/programs_build.log" >&2; exit 1; }
  mv "$EXT/programs.sif.part" "$EXT/programs.sif"
fi
for p in $PROGS; do
  printf '#!/bin/sh\n# launcher written by Common/tools/setup_programs.sh\nexec %s exec "$(dirname "$0")/../programs.sif" /opt/bin/%s "$@"\n' "$APP" "$p" > "$EXT/bin/$p"
  chmod +x "$EXT/bin/$p"
done
echo "setup_programs: ready ($EXT/bin)" >&2
