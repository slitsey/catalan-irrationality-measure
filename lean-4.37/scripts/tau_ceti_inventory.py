import os,re,collections,sys
sys.path.insert(0,'C:/Users/seanl/AppData/Local/Temp/claude/s/186589406530/scratchpad')
R='CatalanCore'
def leans(d):
    out=[]
    for dp,_,fs in os.walk(d): out+=[os.path.join(dp,f).replace(os.sep,'/') for f in fs if f.endswith('.lean')]
    return sorted(out)
def head(p,n=25):
    with open(p,encoding='utf-8',errors='replace') as f: return ''.join(f.readline() for _ in range(n))
def src(p):
    m=re.findall(r'TauCeti/[A-Za-z0-9_/]+\.lean',head(p,25)) or re.findall(r'TauCeti/[A-Za-z0-9_/]+\.lean',open(p,encoding='utf-8',errors='replace').read())
    return ', '.join(dict.fromkeys(m)) or 'Tau Ceti (file names not recorded in the header)'
REV='c30e47e9292789d0adcc1e8e491a42a13bafa15a'
fams=[d for d in sorted(os.listdir(R+'/Carried')) if os.path.isdir(R+'/Carried/'+d)]
use={'Barnes':"Barnes's first lemma for a product of four Gamma functions (content evaluator)",
'Chebotarev':'the Chebotarev density theorem and its number-field prerequisites (nonvanishing: primes with prescribed Frobenius)',
'OrientedCutWinding':'winding numbers of oriented crosscuts of a disc (curve sign arguments)',
'PlanarSeparation':'inside/outside of planar Jordan curves and closed-disc crosscuts (curve sign arguments)',
'SimplyConnected':'a connected open plane set containing its filled hull is simply connected (logarithms on curve regions)',
'Stirling':"Stirling's formula for the Gamma function in a sector (content evaluator, decay classes)",
'Sturm':"Sturm's theorem on real root counts (curve root counts). Its files carry the Lean FRO copyright, as in Tau Ceti",
'WeakLaplacian':"the planar Laplacian, Newtonian kernel and Weyl's lemma (the logarithmic-gas decay theorem)",
'Winding':'the local argument principle and winding additivity'}
L=[]
L.append('# Tau Ceti code in this project\n')
L.append('Tau Ceti (https://github.com/TauCetiProject/TauCeti) is a Lean 4 library by the Tau Ceti contributors, released under the Apache License 2.0. Every Tau Ceti source used here is from the single pinned revision `'+REV+'`. Tau Ceti code enters in the ways listed below. Code copied verbatim (sections 1 and 2) is unchanged apart from module paths and imports. Code that was changed (section 3, and the single files marked \"generalized\" or \"adapted\") says how in its own header.\n')
L.append('This file is generated from the file headers by `'+os.path.relpath(__file__).replace(os.sep,"/")+'`. Regenerate it after any change to a carried or adapted file.\n')
L.append('## 1. Dependency (unmodified)\n')
if 'TauCeti' in open('lakefile.toml',encoding='utf-8').read():
    L.append('`lakefile.toml` requires Tau Ceti at revision `c30e47e929` as a Lake package. It is used unmodified, and its compiled outputs come from Tau Ceti\'s own cache. Declarations in the `TauCeti` namespace that are not in sections 2–4 come from this dependency.\n')
else:
    L.append('This project does not depend on Tau Ceti as a Lake package. Every Tau Ceti declaration it uses is in sections 2–4.\n')
L.append('## 2. Carried declarations (copied verbatim)\n')
L.append('These directories hold selected declarations copied from the pinned revision. Statements and proof bodies are unchanged and keep their names and copyright notices. Only the module paths, the import lines and the set of retained declarations differ from upstream. Each directory has a PROVENANCE.md or NOTICE.md naming its targets and a copy of the licence.\n')
L.append('| Directory under CatalanCore/Carried/ | Lean files | Used for | Provenance |')
L.append('|---|---|---|---|')
for d in fams:
    n=len(leans(R+'/Carried/'+d))
    pv=[x for x in ('PROVENANCE.md','NOTICE.md') if os.path.exists(f'{R}/Carried/{d}/{x}')]
    L.append(f'| {d}/ | {n} | {use.get(d,"")} | {", ".join(pv) or "file headers"} |')
L.append('')
single=[f for f in leans(R+'/Carried') if f.count('/')==2 and ('Tau Ceti' in head(f) or 'TauCeti' in os.path.basename(f))]
L.append('Single carried files in CatalanCore/Carried/:\n')
for f in single:
    h=head(f); tag=' (generalized: see header)' if re.search(r'Generali[sz]ed from',h) else (' (adapted: see header)' if 'Adapted from' in h else '')
    L.append(f'- `{f}`: {src(f)}{tag}')
port=leans(R+'/Uniform/Decay/Machine/RH/Airy/Port/TauCeti')
L.append(f'\nThe Airy function files in `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/TauCeti/` ({len(port)} files) are carried the same way, with namespaces and imports changed for the Riemann–Hilbert proof:\n')
for f in port: L.append(f'- `{f}`')
L.append('\n## 3. Adapted proofs (Tau Ceti copyright, changed)\n')
L.append('These files are in this project\'s own tree. Their proofs are adapted from the named Tau Ceti files, so they keep the Tau Ceti copyright line. Statements were specialised or renamed as the header of each file says.\n')
adapted=[];cited=[]
for f in leans(R):
    if '/Carried/' in f or '/Airy/Port/' in f: continue
    h=head(f)
    if 'Copyright (c) 2026 The Tau Ceti contributors' in h or re.search(r'Copyright \(c\) 2026 The Tau Ceti contributors',h): adapted.append(f)
    elif re.search(r'TauCeti/[A-Za-z0-9_/]+\.lean',open(f,encoding='utf-8',errors='replace').read()): cited.append(f)
for f in adapted: L.append(f'- `{f}`: from {src(f)}')
L.append('\n## 4. Own proofs that follow a Tau Ceti proof\n')
L.append('These files are this project\'s work. Their comments name a Tau Ceti file whose argument they follow or whose lemma they cite.\n')
for f in cited: L.append(f'- `{f}`: {src(f)}')
r7=leans(R+'/Uniform/Decay/Machine/RH/Airy/Port/R7')
L.append(f'\nThe {len(r7)} files in `CatalanCore/Uniform/Decay/Machine/RH/Airy/Port/R7/` are this project\'s Airy asymptotics with explicit error bounds. They are built on the carried Airy files above. The pinned Tau Ceti revision has no Airy asymptotic estimates (its Airy directory holds the definitions, the equation, Maclaurin and product formulas), so these files are not copies. Their headers say so.\n')
L.append('## Everything else\n')
L.append('Other files that use a `TauCeti.` declaration import it from section 1 or 2 and contain no Tau Ceti source. No other file contains Tau Ceti code.\n')
open('TAU-CETI.md','w',encoding='utf-8',newline='\n').write('\n'.join(L)+'\n')
print(len(adapted),len(cited),len(single))
