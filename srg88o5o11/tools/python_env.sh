#!/bin/bash
# The Python environment of the scripts in tools/srg88 and of the research tools in
# provenance/srg88o5o11/research_tools (not needed to check the proof): srg88o5o11/.venv, made with Python 3.12.
#   numpy        most tools (vectors, Gram matrices)
#   ortools      the CP-SAT solver: census searches and the list of all solutions of a census formula
#   python-sat   a SAT encoding of one stratum formula
#   pynauty      canonical forms in the orbit-matrix search
#   sympy        exact linear algebra for one certificate
# (the files *.sage need SageMath in addition).  The shell scripts that call .venv/bin/python run this first.
#   tools/python_env.sh
HERE=$(cd "$(dirname "$0")" && pwd)
exec "$HERE/../../Common/tools/python_env.sh" "${VENV:-$HERE/../.venv}" \
  numpy==2.5.4 ortools==9.15.6755 python-sat==1.9.dev22 pynauty==2.8.8.1 sympy==1.14.0
