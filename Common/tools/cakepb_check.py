#!/usr/bin/env python3
"""Check one pseudo-Boolean refutation with CakePB and record the verdict.

The formula (OPB) and the proof elaborated by VeriPB are hash-pinned before and after the check, and so
is the verified checker binary.  The result is the receipt of an external verified checker; nothing
here is a Lean axiom.  Used by pb_solve.py and pb_replay.py.

Memory (run_cakepb): CakePB reserves a fixed heap and stack when it starts.  If it runs out of heap ("CakeML heap
space exhausted.") it is run again with twice the heap, up to CAKE_HEAP_MAX_MIB (default 64000); likewise for the
stack ("CakeML stack space exhausted.", up to 16384 MiB); if the memory cannot be reserved at all (exit code 3) it
is run again with the same sizes after a minute, at most twice.  These sizes only limit what CakePB can hold: a
larger heap cannot make a wrong proof pass.  Every run after the first holds a lock (the file CAKE_RETRY_LOCK,
default /tmp/cakepb_retry_<uid>.lock), so that of the jobs of one machine only one runs with more memory than it
was given; the referee scripts keep room for it when they choose how many jobs run at once (fit_jobs in
referee_lib.sh).
"""
import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

HEAP_MAX = int(os.environ.get('CAKE_HEAP_MAX_MIB', '64000')); STACK_MAX = 16384
LOCK = os.environ.get('CAKE_RETRY_LOCK', f'/tmp/cakepb_retry_{os.getuid()}.lock')

def _find_repo():
    # the repository folder: the first parent that has a folder Common (none on a cluster, where the
    # programs are named by the environment variables)
    d = os.path.dirname(os.path.abspath(__file__))
    while d != os.path.dirname(d) and not os.path.isdir(os.path.join(d, "Common")): d = os.path.dirname(d)
    return d
_REPO = _find_repo(); _EXT = os.path.join(_REPO, "Common", "ext")
CAKEPB = Path(os.environ.get('CAKEPB', os.path.join(_EXT, "cakepb/cake_pb")))


def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as f:
        for block in iter(lambda: f.read(1 << 24), b''): h.update(block)
    return h.hexdigest()


def run_cakepb(opb, proof, heap_mib, stack_mib, log=None, timeout=None, cakepb=None):
    """CakePB on the formula opb and the elaborated proof, run again with more memory when it runs out (see the
    top of this file).  Returns (verified, output of the last run, heap and stack of the last run, number of runs).
    With log (a path), the output of the last run is written there and that of each earlier run next to it
    (log.heap<MiB>.stack<MiB>).  cakepb: the checker (default: CAKEPB of the environment, else Common/ext)."""
    heap, stack, runs, alloc_fails, lock = int(heap_mib), int(stack_mib), 0, 0, None
    timer = ['/usr/bin/time', '-v'] if log and os.path.exists('/usr/bin/time') else []
    try:
        while True:
            if runs == 1:                                  # every run after the first: one at a time per machine
                try:
                    lock = open(LOCK, 'a'); fcntl.flock(lock, fcntl.LOCK_EX)
                except OSError:
                    lock = None
            runs += 1
            command = [str(cakepb or CAKEPB), f'--CML_HEAP_SIZE={heap}', f'--CML_STACK_SIZE={stack}', str(opb), str(proof)]
            result = subprocess.run([*timer, *command], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, errors='replace', timeout=timeout)
            text = result.stdout
            verified = result.returncode == 0 and 's VERIFIED UNSATISFIABLE' in text.splitlines()
            if verified:
                break
            if 'CakeML heap space exhausted.' in text and heap < HEAP_MAX:
                grow = ('heap', min(2 * heap, HEAP_MAX))
            elif 'CakeML stack space exhausted.' in text and stack < STACK_MAX:
                grow = ('stack', min(2 * stack, STACK_MAX))
            elif result.returncode == 3 and alloc_fails < 2:
                alloc_fails += 1; grow = ('wait', None)
            else:
                break
            if log:
                Path(f'{log}.heap{heap}.stack{stack}').write_text(text)
            if grow[0] == 'heap': heap = grow[1]
            elif grow[0] == 'stack': stack = grow[1]
            else: time.sleep(60)
    finally:
        if lock: lock.close()
    text += f'\n[cakepb_check: exit code {result.returncode}, heap {heap} MiB, stack {stack} MiB, run {runs}]\n'
    if log:
        Path(log).write_text(text)
    return verified, text, heap, stack, runs


def run(opb, proof, out, heap_mib, stack_mib, expected):
    out.mkdir(parents=True, exist_ok=False)
    opb, proof = opb.resolve(), proof.resolve()
    pins = {str(opb): sha(opb), str(proof): sha(proof), str(CAKEPB): sha(CAKEPB),
            str(Path(__file__).resolve()): sha(__file__)}
    for path, digest in expected.items():
        if pins.get(str(Path(path).resolve())) != digest:
            raise ValueError('input hash mismatch: ' + path)
    with proof.open('rb') as f:
        head = f.readline()
    manifest = {'inputs': pins, 'heap_mib': heap_mib, 'stack_mib': stack_mib,
                'proof_header': head.decode(errors='replace').strip(),
                'scope': 'external CakePB check of exact OPB constraints and kernel proof'}
    (out/'manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    started = time.monotonic()
    verified, text, heap, stack, runs = run_cakepb(opb, proof, heap_mib, stack_mib, log=out/'cakepb.log', timeout=6*3600)
    elapsed = time.monotonic()-started
    if not verified:
        raise RuntimeError('CakePB did not verify; inspect ' + str(out/'cakepb.log') + '\n' + text[-3000:])
    for path, digest in pins.items():
        if sha(path) != digest:
            raise ValueError('input changed during checking: ' + path)
    command = [str(CAKEPB), f'--CML_HEAP_SIZE={heap}', f'--CML_STACK_SIZE={stack}', str(opb), str(proof)]
    receipt = {'status': 'CAKEPB_VERIFIED', 'command': command, 'inputs': pins,
               'seconds': elapsed, 'exit_code': 0, 'runs': runs,
               'log_sha256': sha(out/'cakepb.log'), 'opb_sha256': pins[str(opb)],
               'proof_sha256': pins[str(proof)]}
    (out/'receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
    print(json.dumps({'status': receipt['status'], 'seconds': round(elapsed, 1), 'heap_mib': heap, 'runs': runs}), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--opb', type=Path, required=True)
    p.add_argument('--proof', type=Path, required=True, help='VeriPB-elaborated kernel proof')
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--heap-mib', type=int, default=14000)
    p.add_argument('--stack-mib', type=int, default=2048)
    p.add_argument('--expect', action='append', default=[], metavar='PATH=SHA256')
    a = p.parse_args()
    run(a.opb, a.proof, a.out.resolve(), a.heap_mib, a.stack_mib,
        dict(e.split('=', 1) for e in a.expect))
