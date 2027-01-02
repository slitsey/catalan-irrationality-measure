"""Coverage check: every K hypothesis of MAPPING.md is covered by a
passing record over its whole domain; every torus family's files have the mapped parameters (Nx >= n, radii, modes,
production predictor), the coarse arcs cover k = 0..Nz/2, every refinement used is licensed in MAPPING.md, no file
of a superseded run is read, every file in out/torus is classified, and every negative control failed.
usage: coverage.py final_dir out.json      (exit 1 on any gap; prints the gap list)"""
import sys, json, glob, re
from pathlib import Path

D = Path(__file__).resolve().parent.parent
O, T = D / 'out', D / 'out' / 'torus'
N_SP = 640
SH, SP = str(D / 'data' / 'pred_shape.npy'), str(D / 'data' / 'pred_spec.npy')
MAP = (D / 'MAPPING.md').read_text(encoding='utf-8')

# family: (agg name, coarse glob, coarse params, [(factor, globs, fine params, MAPPING licence heading)])
P = lambda Nz, Nx, rz='1001/1000', rx='1', env=False, res=False: dict(Nz=Nz, Nx=Nx, rz=rz, rx=rx, env=env, res=res)
FAM = {
    'base': ('agg_base', ['base16_*.jsonl'], P(16384, 1024),
             [(2, ['basefine_*.jsonl'], P(32768, 2048), 'Revisions for the fast code'),
              (2, ['baseref_*.jsonl'], P(32768, 2048), 'K8 outer bounds as ball expressions'),
              (2, ['basef4_*.jsonl'], P(32768, 4096), 'Band covers at 32768 x 4096')]),
    'envz': ('agg_envz', ['envzw_*.jsonl'], P(8192, 1024, rz='101101/100000', env=True),
             [(2, ['envzwf2_*.jsonl'], P(16384, 2048, rz='101101/100000', env=True), 'envz covers near z = -1'),
              (4, ['envzwf4_*.jsonl'], P(32768, 4096, rz='101101/100000', env=True), 'C1 revised: b = 1.010'),
              (8, ['envzwf8_*.jsonl'], P(65536, 4096, rz='101101/100000', env=True), 'C1 revised: b = 1.010')]),
    'envx': ('agg_envx', ['envx16_*.jsonl'], P(2048, 1024, rx='104/100', env=True),
             [(8, ['envxref_*.jsonl', 'envxrefm_*.jsonl'], P(16384, 2048, rx='104/100', env=True),
               'K8 outer bounds as ball expressions'),
              (16, ['envxf4_*.jsonl', 'envxf5_*.jsonl'], P(32768, 4096, rx='104/100', env=True), 'Band covers at 32768 x 4096')]),
    'resz': ('agg_resz', ['resw_*.jsonl'], P(4096, 1024, rz='101101/100000', res=True),
             [(4, ['reswref_*.jsonl'], P(16384, 2048, rz='101101/100000', res=True), 'Option B')]),
    'resx': ('agg_resx', ['resx16_*.jsonl'], P(4096, 1024, rx='112/100', res=True),
             [(4, ['resxref_*.jsonl'], P(16384, 2048, rx='112/100', res=True), 'Refinement covers for envz and resx')]),
}
XIW = {'base': 'xiw_base.jsonl', 'envz': 'xiw_envzw.jsonl', 'envx': 'xiw_envx.jsonl'}
SUPERSEDED = {   # never read by the verdict; reason
    'envzrefm_': 'not needed (arc mirror)', 'envz16_': 'b = 1.012 (pivot image leaves the disk)', 'envzref_': 'b = 1.012',
    'envzf4_': 'b = 1.012', 'envzf8_': 'b = 1.012',
    'base8_': 'Nx = 512 < n (checkpoint 17)', 'base_': '16384 x 1024 partial run of 12:00 (older code)',
    'envx_': 'Nx = 512 < n', 'envz_': 'Nx = 512 < n', 'resx_': 'Nx = 512 < n', 'resz_': 'z-ratio 1.02 (option A), Nx = 512',
}

gaps, table = [], []


def gap(msg):
    gaps.append(msg)


def files(globs):
    return sorted(set(sum((glob.glob(str(T / g)) for g in globs), [])))


def params(f):
    for line in open(f):
        d = json.loads(line)
        if 'params' in d:
            return d['params']
    return None


def check_params(f, want):
    p = params(f)
    if p is None:
        return gap(f'{f}: no params line')
    for k, v in want.items():
        pv = p.get(k)
        if k in ('env', 'res'):
            pv = bool(pv)
        same = str(pv) == str(v)
        if not same and k in ('rz', 'rx'):
            from fractions import Fraction
            same = Fraction(str(pv)) == Fraction(str(v))
        if not same:
            gap(f'{Path(f).name}: {k} = {pv}, mapped {v}')
    if p['Nx'] < N_SP:
        gap(f'{Path(f).name}: Nx = {p["Nx"]} < n = {N_SP}')
    if p['n'] != N_SP or Path(p['shape']) != Path(SH) or Path(p['spec']) != Path(SP):
        gap(f'{Path(f).name}: predictor or n differs from production')


def main():
    fin = Path(sys.argv[1])
    used = set()
    for fam, (aggname, cg, cp, refs) in FAM.items():
        cf = files(cg)
        used |= set(cf)
        if not cf:
            gap(f'{fam}: no coarse files {cg}')
            continue
        for f in cf:
            check_params(f, cp)
        ks = sorted(k for f in cf for k in (json.loads(l)['k'] for l in open(f) if l.startswith('{"k"')))
        want = list(range(cp['Nz'] // 2 + 1))
        if sorted(set(ks)) != want:
            miss = sorted(set(want) - set(ks))
            gap(f'{fam}: coarse arcs missing {len(miss)} (first {miss[:5]})')
        for fct, gl, fp, lic in refs:
            ff = files(gl)
            used |= set(ff)
            if ff and lic not in MAP:
                gap(f'{fam}: refinement {gl} not licensed (no MAPPING heading "{lic}")')
            for f in ff:
                check_params(f, fp)
                if params(f)['Nz'] != fct * cp['Nz']:
                    gap(f'{Path(f).name}: Nz not {fct} x coarse')
        if fam in XIW:
            xf = str(T / XIW[fam])
            used.add(xf)
            if not Path(xf).exists():
                gap(f'{fam}: xi-winding file {XIW[fam]} missing')
        aj = fin / f'{aggname}.json'
        if not aj.exists():
            gap(f'{fam}: aggregate {aj.name} missing')
            continue
        A = json.loads(aj.read_text())
        if not A.get('all_pass') or A.get('failing_arcs') or not A.get('arcs_complete'):
            gap(f'{fam}: aggregate fails (all_pass {A.get("all_pass")}, failing arcs {len(A.get("failing_arcs", []))})')
        aggfiles = set(map(str, map(Path, A['files'])))
        if fam in ('base', 'envz') and not A.get('z_winding_overlap', {}).get('pass'):
            gap(f'{fam}: z-winding chain has non-overlapping consecutive arcs')
        if fam in XIW and not A.get('xi_winding_file', {}).get('params_match'):
            gap(f'{fam}: xi windings not from the mapped one-arc file')
        if aggfiles != set(map(str, map(Path, cf))):
            gap(f'{fam}: aggregate read files other than the mapped coarse files')
        table.append((fam, f'{len(cf)} coarse files, {cp["Nz"]} x {cp["Nx"]}, refined arcs {len(A.get("refined_arcs", []))}',
                      bool(A.get('all_pass'))))
    for f in glob.glob(str(T / '*.jsonl')):
        if f in used:
            continue
        nm = Path(f).name
        if nm == 'xiw_envz.jsonl':              # b = 1.012, superseded
            continue
        if not any(nm.startswith(p) and re.fullmatch(re.escape(p) + r'[0-9a-z]+\.jsonl', nm) for p in SUPERSEDED):
            gap(f'unclassified torus file {nm}')
    # residual and inverse node files: parameters (coverage by angle is in cert_agg)
    for pat, which, Nx, prec in (('F_*.txt', 'F', 1536, 240), ('F16o_*.txt', 'F', 1536, 240),
                                 ('G_*.txt', 'G', 1024, 144), ('G8o_*.txt', 'G', 1024, 144)):
        fl = glob.glob(str(O / 'res' / pat))
        if not fl:
            gap(f'no residual files {pat}')
        for f in fl:
            h = open(f).readline()
            if f'which={which}' not in h or f'Nx={Nx}' not in h or f'prec={prec}' not in h or 'all_ok=True' not in open(f).read():
                gap(f'{Path(f).name}: header or result not as mapped')
    for f in glob.glob(str(O / 'res' / '*.txt')):
        if not re.fullmatch(r'(F|F16o|G|G8o)_[0-9a-z]+\.txt', Path(f).name):
            gap(f'unclassified residual file {Path(f).name}')
    # certificate records: every K hypothesis present and passing
    C = json.loads((fin / 'cert.json').read_text())
    R = C['records'] if 'records' in C else C
    KMAP = {'K1': ['K1_'], 'K2': ['K2_K3_K6_torus'], 'K3': ['K2_K3_K6_torus'], 'K4': ['K4_contour'], 'K5': ['K5_match'],
            'K6': ['K2_K3_K6_torus'], 'K7-H': ['K7H_', 'K7_'], 'K8': ['K8_'], 'K9': ['K9_'],
            'K10': ['K2_K3_K6_torus', 'K4_contour'], 'K11': ['K5_match'], 'K12': ['K5_match', 'K2_K3_K6_torus'],
            'C5': ['C5_analyticity_'], 'A3': ['A3_table_']}
    for K, pre in KMAP.items():
        recs = {k: v for k, v in R.items() if isinstance(v, dict) and any(k.startswith(p) for p in pre)}
        good = bool(recs) and all(v.get('pass') for v in recs.values())
        if not good:
            gap(f'{K}: records {sorted(recs)} missing or failing')
        table.append((K, ', '.join(sorted(recs)), good))
    for need in ('K8_F_nodes_cover', 'K8_rhoG_nodes_cover', 'K7_nodes_cover'):
        if not R.get(need, {}).get('pass'):
            gap(f'{need} not passing')
    # negative controls: each exits 1
    ex = dict(l.rsplit(' exit ', 1) for l in (fin / 'exits.txt').read_text().split('\n') if ' exit ' in l)
    negs = [k for k in ex if k.startswith('neg_')]
    ni = [json.loads(l) for l in open(fin / 'inv_neg.jsonl') if '"k"' in l] if (fin / 'inv_neg.jsonl').exists() else []
    if not ni or not all(max(d['E_0'], d['E_1']) > 0.0405 for d in ni):
        gap('negative control inverse (C x 1.01): node E not above .0405')
    for k in ('neg_cert', 'neg_agg_base', 'neg_agg_envz', 'neg_agg_resz', 'neg_resF', 'neg_resG',
              'neg_contour', 'neg_match', 'neg_wind_base'):
        if ex.get(k, '').strip() != '1':
            gap(f'negative control {k}: exit {ex.get(k)} (must be 1)')
    nr = [json.loads(l) for l in open(fin / 'neg_res_torus.jsonl') if l.startswith('{"k"')] if (fin / 'neg_res_torus.jsonl').exists() else []
    if not nr or not max(nr[0]['resF_rows'] + nr[0]['resF_scal']) >= 1e16:
        gap('negative control resneg (row 1 of F off by 1e17): outer bound not >= 1e16')
    for k, v in ex.items():
        if not k.startswith('neg_') and v.strip() != '0':
            gap(f'check {k}: exit {v}')
    out = {'gaps': gaps, 'table': table, 'negative_controls': {k: ex[k] for k in negs}}
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))
    for g in gaps:
        print('GAP', g)
    print('coverage', 'PASS' if not gaps else f'FAIL ({len(gaps)} gaps)')
    sys.exit(0 if not gaps else 1)


if __name__ == '__main__':
    main()
