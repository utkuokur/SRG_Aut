#!/usr/bin/env python3
"""A check that failed: keep the evidence, try again, and say what the probable cause was.

A solver or a checker can fail although the formula and the proof are good: the disk is full, a file is damaged on
the way to the disk, the container of the program does not start, the system stops the program.  (In the official
runs of 2026-12-13 one of 63,876 formulas failed in this way and passed 20 times out of 20 afterwards; its cause is
not known, because the messages had been deleted.)  So the tools that run checks (pb_solve.py, pb_replay.py,
solve_task.sh, lpr_ok in referee_lib.sh) do the following when a step fails:
  1. FAILED_DIR/NAME/tryT/ gets a report (report.json: the step, the exit code, the output, the state of the machine,
     size and SHA-256 of the files) and the files of the failed try;
  2. the check is made again from the start, at most three times in all and a minute apart;
  3. FAILED_DIR/NAME/summary.txt says how it ended and names the probable cause.  For this the files of the failed
     try are compared with those of the try that passed: the solvers write the same proof every time.
Another try cannot make a wrong proof pass: a formula counts only if the verified checker accepts a proof of it.  When
20 checks of a run have failed, the trouble is not a passing one: then nothing is tried again and nothing more is kept.

  failed_check.py save NAME STEP EXITCODE OUTPUTFILE [FILE...]         1. for a shell script (the files are copied)
  failed_check.py may-repeat NAME                                      exit code 0: it makes sense to try NAME again
  failed_check.py done NAME passed|failed [FILE...]                    3. for a shell script; prints the causes
Environment: FAILED_DIR (unset: no evidence is kept, but the check is tried again), CHECK_TRIES (3), CHECK_WAIT (60
seconds), FAILED_KEEP_MIB (4096: larger files of a failed try are not kept, only their size and SHA-256).
"""
import sys, os, re, json, time, hashlib, shutil, signal, socket

DIR = os.environ.get("FAILED_DIR") or None
TRIES = int(os.environ.get("CHECK_TRIES", "3")); WAIT = float(os.environ.get("CHECK_WAIT", "60"))
KEEP = int(os.environ.get("FAILED_KEEP_MIB", "4096")) << 20; MOST = 20

def sha(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 24), b""): h.update(b)
    return h.hexdigest()

def append_to(path):
    """the file, opened to append lines; a last line that was cut off when a run was stopped is ended, so that it does
    not spoil the next one (it is not valid JSON, so nobody counts it)"""
    f = open(path, "ab+")
    if f.seek(0, 2) and f.seek(-1, 2) >= 0 and f.read(1) != b"\n": f.write(b"\n")
    f.close(); return open(path, "a")

def passing(name):
    """the trouble can still be a passing one: fewer than MOST checks of this run have failed (or NAME is one of them)"""
    try: known = os.listdir(DIR) if DIR else []
    except OSError: known = []
    return name in known or len(known) < MOST

def signal_of(code):
    """the signal that ended a program: code -N (Python) or 128 + N (shell, container)"""
    n = -code if code is not None and code < 0 else code - 128 if code is not None and 128 < code < 160 else None
    try: return signal.Signals(n).name if n else None
    except ValueError: return None

def exit_code(text, default):
    """the exit code of CakePB, which cakepb_check.py writes at the end of CakePB's output"""
    m = re.findall(r"\[cakepb_check: exit code (-?\d+),", text)
    return int(m[-1]) if m else default

def machine(folders):
    """the state of the machine: load, memory (also of the job's control group) and room on the disks"""
    m = {"host": socket.gethostname(), "time": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "job": os.environ.get("SLURM_JOB_ID")}
    try: m["load"] = os.getloadavg()[0]; m["cpus"] = os.cpu_count()
    except OSError: pass
    try: m["memory_available_mib"] = next(int(l.split()[1]) >> 10 for l in open("/proc/meminfo") if l.startswith("MemAvailable"))
    except (OSError, StopIteration): pass
    try:
        path = next(l.split(":", 2)[2].strip() for l in open("/proc/self/cgroup") if l.startswith("0:"))
        while path not in ("", "/"):                       # the job's limit can be in a folder above
            g = "/sys/fs/cgroup" + path
            if os.path.exists(g + "/memory.max") and open(g + "/memory.max").read().strip() != "max":
                m["job_memory_mib"] = [int(open(g + "/memory." + f).read()) >> 20 for f in ("current", "max")]
                ev = dict(l.split() for l in open(g + "/memory.events"))
                m["stopped_for_memory"] = int(ev.get("oom_kill", 0)); break
            path = os.path.dirname(path)
    except (OSError, StopIteration, ValueError): pass
    m["disks"] = {}
    for d in folders:
        try: s = os.statvfs(d); m["disks"][d] = {"free_mib": s.f_bavail * s.f_frsize >> 20, "free_files": s.f_favail}
        except OSError as e: m["disks"][d] = str(e)
    return m

def load(name):
    """the reports of the failed tries of NAME, also those of an earlier start of the same run"""
    reps = []
    while DIR:
        try: reps.append(json.load(open(os.path.join(DIR, name, f"try{len(reps) + 1}", "report.json"))))
        except (OSError, ValueError): break
    return reps

def save(name, step, code, output, files, move=False):
    """the report of a failed try and its files (copied, or moved with move=True); returns the report"""
    attempt = len(load(name)) + 1
    rep = {"name": name, "try": attempt, "step": step, "exit_code": code, "signal": signal_of(code), "output": output[-4000:], "files": {}}
    for p in files:
        try: rep["files"][os.path.basename(p)] = {"bytes": os.path.getsize(p), "sha256": sha(p)}
        except OSError as e: rep["files"][os.path.basename(p)] = {"missing": str(e)}
    rep["machine"] = machine({os.path.dirname(os.path.abspath(p)) for p in files} | ({DIR} if DIR else set()))
    if not DIR or not passing(name): return rep
    try:
        d = os.path.join(DIR, name, f"try{attempt}"); shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
        with open(os.path.join(d, "report.json"), "w") as f: json.dump(rep, f, indent=1)
        room = KEEP
        for p in files:
            size = rep["files"][os.path.basename(p)].get("bytes")
            if size is None or size > room: continue
            room -= size; (shutil.move if move else shutil.copy)(p, os.path.join(d, os.path.basename(p)))
    except OSError as e: rep["not_kept"] = str(e)              # a full disk: the report is still in the result line
    return rep

def difference(bad, good):
    """how the file of the failed try differs from that of the good try"""
    a, b = os.path.getsize(bad), os.path.getsize(good); first = None; bits = 0; pos = 0
    with open(bad, "rb") as f, open(good, "rb") as g:
        while True:
            x, y = f.read(1 << 22), g.read(1 << 22); n = min(len(x), len(y))
            if n == 0: break
            if x[:n] != y[:n]:
                d = int.from_bytes(x[:n], "big") ^ int.from_bytes(y[:n], "big"); bits += bin(d).count("1")
                if first is None: first = pos + n - (d.bit_length() + 7) // 8
            pos += n
    if first is None: return f"cut off after {a} of {b} bytes" if a < b else f"{a - b} bytes too long"
    return f"{bits} bits differ, the first at byte {first}" + (f"; {a} bytes instead of {b}" if a != b else "")

def cause(rep, good):
    """the probable cause of a failed try, as a sentence; good: the files of the try that passed (name -> path)"""
    out, sig, code = rep["output"].lower(), rep["signal"], rep["exit_code"]
    has = lambda *w: next((x for x in w if x in out), None)
    full = [d for d, s in rep["machine"]["disks"].items() if isinstance(s, dict) and (s["free_mib"] < 64 or s["free_files"] == 0)]
    changed = []
    for n, f in rep["files"].items():
        if n not in good or not os.path.exists(good[n]): continue
        if "missing" in f: changed.append(f"{n} was missing"); continue
        if f["sha256"] == sha(good[n]): continue
        kept = os.path.join(DIR, rep["name"], f"try{rep['try']}", n) if DIR else ""
        try: how = difference(kept, good[n])
        except OSError: how = f"{f['bytes']} bytes instead of {os.path.getsize(good[n])}"
        changed.append(f"{n}: {how}")
    if w := has("no space left", "quota exceeded"): c = f"DISK FULL: '{w}' in the output"
    elif full: c = f"DISK FULL: no room left in {', '.join(full)}"
    elif w := has("input/output error", "stale file handle", "transport endpoint", "remote i/o"): c = f"DISK or network disk: '{w}' in the output"
    elif sig == "SIGBUS": c = "DISK or network disk: the program could not read a file it had opened (SIGBUS)"
    elif has("space exhausted") or (code == 3 and "cake" in rep["step"].lower()): c = "MEMORY: the checker could not get, or used up, the memory it reserves at its start"
    elif sig == "SIGKILL": c = f"STOPPED FROM OUTSIDE (SIGKILL), usually for memory; programs of this job stopped for memory so far: {rep['machine'].get('stopped_for_memory', 'unknown')}"
    elif w := has("cannot allocate memory", "out of memory", "resource temporarily unavailable", "too many open files"): c = f"MEMORY or a limit of the system: '{w}' in the output"
    elif has("fatal:") or code == 255: c = "THE CONTAINER DID NOT START, so the program did not run (Apptainer's message is in the output)"
    elif sig: c = f"THE PROGRAM CRASHED ({sig})"
    elif changed and all(x.endswith(" was missing") for x in changed):
        c = f"A FILE WAS NOT WRITTEN: the step ended with exit code {code} before it wrote its file (its message, if any, is in the output)"
    elif changed: c = "A FILE WAS DAMAGED, or written differently: storage or hardware"
    elif good: c = "NOT IN THE FILES: the same files passed later, so the trouble was in that one run of the program"
    else: c = "UNKNOWN: no try passed, so this may not be a passing trouble; read the output"
    return c + (f".  Compared with the good try: {'; '.join(changed)}" if changed else ".  The files are those of the good try" if good else "")

def done(name, reports, passed, files):
    """after the last try: the summary; returns the causes, one per failed try"""
    good = {os.path.basename(p): p for p in files} if passed else {}
    causes = [f"try {r['try']}, {r['step']} (exit code {r['exit_code']}): {cause(r, good)}" for r in reports]
    if DIR and os.path.isdir(os.path.join(DIR, name)):
        try:
            with open(os.path.join(DIR, name, "summary.txt"), "w") as f:
                f.write(f"{name}: {'passed on try ' + str(len(reports) + 1) if passed else 'NOT VERIFIED'}\n" + "".join(c + "\n" for c in causes))
        except OSError: pass
    return causes

def repeat(name, attempt):
    """The tries of a check.  attempt(t) makes try number t and returns (record, None, files) when it passed, else
    (record, (step, exit code, output), files); files: what the try wrote.  Returns the last record; the causes of
    failed tries are in its entry "failed_tries"."""
    reports = load(name); n = TRIES if passing(name) else 1
    for t in range(1, n + 1):
        try: rec, failure, files = attempt(t)
        except OSError as e: rec, failure, files = {}, ("reading or writing a file", None, repr(e)), []
        if failure is None: break
        reports.append(save(name, *failure, files, move=True))
        if t < n: time.sleep(WAIT)
    if reports:
        rec["failed_tries"] = done(name, reports, failure is None, files)
        if failure: rec["last_output"] = failure[2][-600:]
    return rec

if __name__ == "__main__":
    if len(sys.argv) >= 6 and sys.argv[1] == "save":
        name, step, code, log = sys.argv[2:6]
        try: text = open(log, errors="replace").read()
        except OSError as e: text = str(e)
        save(name, step, int(code), text, sys.argv[6:])
    elif len(sys.argv) == 3 and sys.argv[1] == "may-repeat": sys.exit(0 if passing(sys.argv[2]) else 1)
    elif len(sys.argv) >= 4 and sys.argv[1] == "done":
        reps = load(sys.argv[2])
        if reps: print("\n".join(done(sys.argv[2], reps, sys.argv[3] == "passed", sys.argv[4:])))
    else: sys.exit(__doc__)
