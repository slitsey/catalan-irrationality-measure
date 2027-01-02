"""Bounded proof ranges in units of 1/1000, using a single pencil."""
import sys,os,time,hashlib
from pathlib import Path
sys.dont_write_bytecode=True
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from pencil import runsegment
plan={
'a':[(1740,2400,4,34,'1.40',660),(2400,3000,2,38,'1.37',1200),(3000,4000,2,44,'1.32',2000)],
'b':[(4000,5000,2,56,'1.27',2000),(5000,6000,1,72,'1.24',4000)],
'c':[(6000,7000,1,82,'1.22',4000)],
'd':[(7000,8000,1,92,'1.205',4000)],
'e':[(8000,8500,1,104,'1.182',2000)],
'f':[(8500,9000,1,108,'1.175',2000)],
'g':[(9000,9500,1,112,'1.17',2000)],
'h':[(9500,10000,1,116,'1.16',2000)]}
if __name__=='__main__':
    tag=sys.argv[1]
    code=hashlib.sha256((here/'pencil.py').read_bytes()).hexdigest()
    print('checking',tag,code,flush=True)
    lines=[]
    for args in plan[tag]:
        result=runsegment(*args)
        lines.append(str((args,result)))
        body=code+'\n'+'\n'.join(lines)+'\n'
        tmp=here/('receipt-'+tag+'.tmp')
        tmp.write_text(body,encoding='utf8')
        tmp.replace(here/('receipt-'+tag+'.txt'))
    print('ALL PASS',tag,flush=True)


