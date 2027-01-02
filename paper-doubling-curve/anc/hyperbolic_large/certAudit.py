"""Final binding audit for HYPERBOLIC-CERT-2026-12-31.
Checks: B coverage receipts; C full profile chain (clock_audit.final re-checks receipts, junctions,
limit comparison and recomputes the convex shell test); clock_grid and domain pass logs; E receipts
bound to the same graph bytes as the profile receipts; D pass. Exit nonzero on any failure."""
import sys, json, hashlib, subprocess
from pathlib import Path
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent
PY = sys.executable
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def need(t, m):
    if not t: raise SystemExit('AUDIT FAIL: ' + m)
out = {}
# ---- B
PENCIL = 'a09b5d84fbc39d2849b30f81c70573d81597404eee627ef5eed5fae709eb6951'
need(sha(ROOT / 'B/pencil.py') == PENCIL, 'pencil hash')
plan = [tuple(l.split()) for l in (ROOT / 'B/segs.txt').read_text().split('\n') if l.strip()]
pos, leaves, visits, secs = 1740, 0, 0, 0.0
for lo, hi, st, n, r in plan:
    rec = json.loads((ROOT / ('B/rec/B-%s-%s.json' % (lo, hi))).read_text())
    need(rec['pencil'] == PENCIL and rec['lo'] == int(lo) == pos and rec['hi'] == int(hi) and rec['step'] == int(st)
         and rec['N'] == int(n) and rec['R'] == r and rec['prec'] == 96, 'B receipt ' + lo)
    need(rec['accepted'] >= (int(hi) - int(lo)) // int(st), 'B leaves ' + lo)
    pos = int(hi); leaves += rec['accepted']; visits += rec['visited']; secs += rec['seconds']
need(pos == 10000, 'B coverage end')
out['B'] = dict(segments=len(plan), leaves=leaves, visits=visits, cpu_seconds=round(secs))
# ---- C: rerun the binding audit of the profile chain in the C directory
C = ROOT / 'C'
graphs = {i: sha(C / ('clock-%d.json' % i)) for i in range(9)}
for i in range(9):
    for f in ('uniform', 'extent', 'inverse', 'refined'):
        need((C / ('%s-%d.json' % (f, i))).exists(), '%s-%d missing' % (f, i))
    u = json.loads((C / ('uniform-%d.json' % i)).read_text())
    need(u['inputs']['clock-%d.json' % i] == graphs[i], 'uniform graph digest %d' % i)
    inv = json.loads((C / ('inverse-%d.json' % i)).read_text())
    need(inv['input']['inputs']['clock-%d.json' % i] == graphs[i], 'inverse graph digest %d' % i)
    need(inv['maxnorm'] <= 1200, 'B <= 1200 panel %d' % i)
r = subprocess.run([PY, '-I', str(C / 'clock_audit.py')], cwd=str(C), capture_output=True, text=True)
need(r.returncode == 0 and 'REAL CLOCK SEPARATION PASS' in r.stdout, 'clock_audit: ' + r.stdout[-2000:] + r.stderr[-2000:])
r2 = subprocess.run([PY, '-I', str(C / 'clock_check.py'), 'cover', 'audit'], cwd=str(C), capture_output=True, text=True)
need(r2.returncode == 0 and 'EXTENSION AUDIT PASS' in r2.stdout, 'extension audit')
need('WINDOW PASS' in (C / 'log-hcCgrid.out').read_text(), 'clock_grid check log')
out['C'] = dict(clock_audit=r.stdout.strip().splitlines(), graphs=graphs)
# ---- E
E = ROOT / 'E/rec'
lows = {}
for i in range(9):
    rec = json.loads((E / ('E-%d.json' % i)).read_text())
    need(rec['graph'] == graphs[i], 'E graph digest %d' % i)
    need(rec['script'] == sha(ROOT / 'E/certE.py') and rec['prec'] == 320, 'E script %d' % i)
    need(abs(float(rec['budget'].strip('[]').split()[0]) - 0.6) < 1e-12, 'E budget 3/5 panel %d' % i)
    need(len(rec['lower']) == 10, 'E ten margins %d' % i)
    lows[i] = rec['lower']
out['E'] = lows
# ---- D
r3 = subprocess.run([PY, '-I', str(ROOT / 'D/certD.py')], capture_output=True, text=True)
need(r3.returncode == 0 and 'GROUP D PASS' in r3.stdout and 'NEGATIVE CONTROLS PASS' in r3.stdout, 'certD')
out['D'] = r3.stdout.strip().splitlines()[-1]
print(json.dumps(out, indent=1))
print('CERT AUDIT PASS')
