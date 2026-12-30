#!/usr/bin/env bash
# Builds the blueprint from blueprint.tex.
#
#   ./build.sh            the PDF and the web version
#   ./build.sh pdf        the PDF only (blueprint.pdf)
#   ./build.sh web        the web version only (web/index.html, with the dependency graph)
#   ./build.sh serve      shows the web version at http://localhost:8000 (the graph page needs a web server)
#
#   REF=v1.0 ./build.sh   the Lean buttons point to that branch, tag or commit on GitHub (default: main)
#   REF=local ./build.sh  the Lean buttons open the declaration in this copy of the repository, in VS Code
#
# Every name in a \lean{...} is first looked up in the Lean sources of the repository; a name which does not
# exist stops the build. The web version needs plasTeX with the Lean blueprint plugin:
#   micromamba create -n blueprint -c conda-forge python=3.12 graphviz pygraphviz && \
#   micromamba run -n blueprint pip install leanblueprint
set -euo pipefail
cd "$(dirname "$0")"
DOC=blueprint
what=${1:-all}

if [ "$what" = serve ]; then exec python3 -m http.server 8000 --directory web; fi

python3 lean_index.py tex "$DOC.tex" --ref "${REF:-main}"

if [ "$what" = all ] || [ "$what" = pdf ]; then
  for _ in 1 2 3; do pdflatex -interaction=nonstopmode -halt-on-error "$DOC.tex" > pdflatex.log; done
  grep -E "LaTeX Warning: (Reference|Citation)|^!" pdflatex.log && { echo "see pdflatex.log"; exit 1; }
  echo "PDF: $PWD/$DOC.pdf"
fi

if [ "$what" = all ] || [ "$what" = web ]; then
  ENVBIN=${BLUEPRINT_ENV:-$HOME/.local/share/mamba/envs/blueprint}/bin
  [ -x "$ENVBIN/plastex" ] || { echo "plasTeX not found in $ENVBIN (see the head of this script)"; exit 1; }
  stray=../lean_decls; had=0; [ -e "$stray" ] && had=1      # the plugin writes this list one folder up
  rm -rf web
  PATH="$ENVBIN:$PATH" plastex -c plastex.cfg "$DOC.tex" > plastex.log 2>&1 || { tail -20 plastex.log; exit 1; }
  [ $had = 0 ] && rm -f "$stray"
  grep -E "could not be resolved|Traceback" plastex.log && { echo "see plastex.log"; exit 1; }
  echo "web: $PWD/web/index.html   (dependency graph: ./build.sh serve, then http://localhost:8000/dep_graph_document.html)"
fi
