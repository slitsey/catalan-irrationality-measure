"""Group B driver: one closed segment of the pencil cover (MIDDLE s.5 tests (7), identification, (8)).
Usage: python -I certB.py LO HI STEP N R CAP OUTDIR
Runs pencil.runsegment (checked against MIDDLE ss.4-5) and writes an atomic JSON receipt.
Exit code nonzero on any failed cell (runsegment raises after bisection depth 5)."""
import sys, json, hashlib, time
from pathlib import Path
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
PENCIL_SHA = 'a09b5d84fbc39d2849b30f81c70573d81597404eee627ef5eed5fae709eb6951'
src = hashlib.sha256((here / 'pencil.py').read_bytes()).hexdigest()
if src != PENCIL_SHA:
    raise SystemExit('pencil.py hash mismatch ' + src)
from pencil import runsegment, ctx
lo, hi, step, n, r, cap, out = sys.argv[1:8]
lo, hi, step, n, cap = int(lo), int(hi), int(step), int(n), int(cap)
t0 = time.monotonic()
count, seen = runsegment(lo, hi, step, n, r, cap)
rec = dict(lo=lo, hi=hi, step=step, N=n, R=r, accepted=count, visited=seen, prec=ctx.prec,
           pencil=src, driver=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           seconds=round(time.monotonic() - t0, 1))
dst = Path(out) / ('B-%d-%d.json' % (lo, hi))
tmp = dst.with_suffix('.tmp')
tmp.write_text(json.dumps(rec, sort_keys=True), encoding='ascii')
tmp.replace(dst)
print('SEGMENT PASS', json.dumps(rec), flush=True)
