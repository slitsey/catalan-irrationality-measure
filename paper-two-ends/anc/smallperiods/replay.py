"""Replay the proof checks of Theorem 14 and Proposition B.7 on the saved decimal data.

Run from this folder:  python -I -B replay.py [core] [local] [scalar]
Each script is run with the current interpreter and must exit successfully;
compare the printed bounds with the saved .out files and the paper.
"""
from pathlib import Path
import os,sys,subprocess
folder=Path(__file__).resolve().parent
os.environ['OPENBLAS_NUM_THREADS']='1'
jobs={
    'core': ['transfer.py','extra.py']+
        ['bounds.py %d 2048 1.08 64'%j for j in [1,2]]+
        ['bounds.py %d 1024 1 128'%j for j in [1,2,0]]+
        ['inverse.py 48 36 %d 640 96'%j for j in [1,2,0]]+
        ['fold.py','real0.py'],
    'local': ['tipinverse.py 164 410','tipcheck.py 680 1510','gluetip.py',
              'specinverse.py 164 430','speccheck.py 1140'],
    'scalar': ['scalar_bounds.py'],
}
for group in sys.argv[1:] or jobs:
    for job in jobs[group]:
        print('Checking',job,flush=True)
        subprocess.run([sys.executable,'-I','-B','-X','utf8']+job.split(),cwd=folder,check=True)
print('All requested scripts exited successfully.')
