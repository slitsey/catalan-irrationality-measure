"""Independent scalar arithmetic for the margins used in the proofs. No predictor generation."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bounds import B,ctx
ctx.prec=144
def mesh(k,d,n,y):
    e=B(k)*B('1.08')**(-d)/B('.08')
    return e+(B(y)+e)/(B.pi()*d/(2*n)).cos()
def ck(label,y,limit):
    print(label,y.str(11),'<',limit)
    assert y<B(limit)
for k,d,n,y,lim in [(300,825,1024,'1.26e-20','5e-20'),(10**7,825,1024,'2.84e-10','1e-9'),
   (10**7,300,640,'.881','1.3'),(10**8,900,1024,'1.62e-18','1e-17')]:
    ck('mesh '+str(d),mesh(k,d,n,y),lim)
for y,t in [('1.741','2.2'),('.305','.39'),('28.01','35'),('6.23','8'),('5.07','7')]:
    ck('multiplier',mesh(2000,245,640,y),t)
e=B(10**7)*B('1.08')**-400/B('.08')
ck('matrix remainder',e,'5.34e-6')
ck('product',(B('1e-12')+14*B('2.3e-6')+20*e)/(B.pi()*605/1280).cos()+20*e,'.002')
ck('tail g',B('.858')**48+5*(B('.649')**48+7*B('.524')**48)+25*(B('.719')**48+B('.577')**48)+B('1e-8'),'.00066')
ck('tail H',15*B('.402')**36+175*B('.669')**36+200*B('.697')**36,'.00066')
ck('inverse',540/(1-540*B('.00066')),850)
ck('shape iteration',850*1200*B('1e-16')/(B('1e-4')-B('1e-16'))**2,'.011')
ck('spectral iteration',850*(B('1.3e-9')+B('4e-5')),'.035')
ck('unit Cauchy angular error',5*B('.9')*(2/B('.08')**2+1/B('.08'))/1024**2,'.0014')
ck('tail multiplication inverse',B('1.41')*(1+B('2.63')*B('1.50')*(1+B('1.91')/B('.085'))),135)
ck('outgoing shape error',41700*B('1.06')**(-246),'.026')
ck('outgoing spectral error',377000*B('1.06')**(-266),'.071')
i=164
ck('tail k',(B('.672')*B('.862')**i/B('.163')+B('.669')*B('.085')*B('.903')**i/B('.141'))/B('1.221')+B('.777')**i+B('.085')*B('.884')**i+B('.898')**i+i*B('.552')**(i-1)/B('1.221')+B('.699')**i+B('.085')*B('.762')**i,'1e-6')
ck('defect on small disk',8*(B('1e-38')+B('6.14e-37'))+9*80*B('1e-40')/(1-B('1e-5')),'6e-36')
ck('small disk Lipschitz',900*320*B('6.2e-10')/(B('.03')-B('6.2e-10'))**2,'.20')
ck('difference error',80*B('1e-29')/B('.0005')**2/(1-B('1e-29')/B('.0005')),'3.3e-21')
ck('spectral defect on small disk',5*(B('8e-26')+B('2.84e-21')+B('3.3e-21'))+6*B('1e-20')/(1-B('1e-5')),'1e-18')
ck('small disk spectral Lipschitz',900*(5300*B('6.2e-10')/(B('.01')-B('6.2e-10'))+8*B('1.3e-9')),'.31')
print('PASS scalar arithmetic')
