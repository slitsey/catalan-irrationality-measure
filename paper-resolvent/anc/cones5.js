// cones5.js: the fixed ten-row inverse and the two majorants for the rows 6 to 15
// (Section 6 of the paper). Self-contained, standard library only. Run with:
//   node cones5.js     (compare with cones5.out)
// All bounds are exact BigInt computations at scale 10^94 with N = 120 retained
// polynomial coefficients; every polynomial ball carries an l1 error covering
// truncation, rounding and the unknown tail. It writes tmp120.json (the inverse
// branch h of the fixed-point polynomial, with r and u), which geo4.js reads.
// The script stops with an exception if an inequality fails.
"use strict";
const fs=require('fs');
if(process.argv.length!==2)throw Error("no options");
const precision = 94;
const SCALE = 10n ** BigInt(precision);
const N = 120; // number of retained polynomial coefficients

const abs = x => x < 0n ? -x : x;
const ceil = (x,y) => (x+y-1n)/y;
const toFixed = x => {
  const [m, e="0"] = String(x).split(/e/i);
  const [a,b=""] = m.split(".");
  const z=BigInt(a+b);
  const shift=precision+Number(e)-b.length;
  return shift>=0 ? z*10n**BigInt(shift) : z/10n**BigInt(-shift);
};
const num = x => Number(x)/Number(SCALE);
const limit = (ok,msg) => { if (!ok) throw new Error(msg); };
const sum = v => v.reduce((a,x)=>a+abs(x),0n);
const zero = () => Array(N).fill(0n);
function monomial(i,c=SCALE) { const v=zero();v[i]=c;return {v,e:0n}; }
const exact = x => monomial(0,toFixed(x));
function bounded(p,e) { return {v:p.v,e:p.e+e}; }
function norm(p) { return sum(p.v)+p.e; }
function add(p,q) { return {v:p.v.map((x,i)=>x+q.v[i]),e:p.e+q.e}; }
function neg(p) { return {v:p.v.map(x=>-x),e:p.e}; }
function sub(p,q) { return add(p,neg(q)); }
function mul(p,q) {
  const w=Array(2*N-1).fill(0n);
  for(let j=0;j<N;j++)if(p.v[j])for(let k=0;k<N;k++)if(q.v[k])w[j+k]+=p.v[j]*q.v[k];
  return {v:w.slice(0,N).map(x=>x/SCALE),e: BigInt(N)+ceil(sum(w.slice(N))+p.e*sum(q.v)+q.e*sum(p.v)+p.e*q.e,SCALE)};
}
function invConstant(a) {
  const c=a.v[0], r=a.e+sum(a.v.slice(1));
  limit(abs(c)>r,"reciprocal interval includes zero");
  return bounded(monomial(0,SCALE*SCALE/c),1n+ceil(SCALE*SCALE*r,abs(c)*(abs(c)-r)));
}
function evalPoly(c,x) {
  let y=exact(0);
  for(let j=c.length-1;j>=0;j--)y=add(mul(y,x),monomial(0,c[j]));
  return y;
}
function derivative(c) {return c.slice(1).map((x,i)=>x*BigInt(i+1));}
function power(x,n) {let p=exact(1);for(let j=0;j<n;j++)p=mul(p,x);return p;}
const initialCoefficients = [
  "1.000000000000000000000000000000000000",
  "-1.527632997036301454035890310160257274",
  "0.104815194787303733216742613800721845",
  "0.026705670525193354032652094943684040",
  "-0.003527409660908709170234190769227694",
  "8.160096654753174517219048644409929153e-5",
  "2.528508423396353617626255187639891203e-5",
  "-2.556317166278493846353254082873397693e-6",
  "-9.651271550891203216372576757785290330e-8",
  "2.819346397450409137075662725170123810e-8",
  "-2.773051160799011724373112613546088945e-10",
  "-3.028427022130566329838808729522333089e-10",
  "2.670589280748075553964724752184530209e-11",
  "9.962291641028482309516423739168010973e-13",
  "-3.624202982904156082231272346898124431e-13",
  "2.179657744827070432205070009794146076e-14",
  "1.529232899480963381203627084364627827e-15",
  "-3.184728789952787897482240499509023992e-16",
  "1.134672106212041869027732121254998821e-17",
  "1.881676056823266884120392068204541439e-18",
  "-2.275612564607025828877046177859444878e-19",
  "-9.822447655692829451550854440278704555e-22",
  "2.064129758497691866443758237300511212e-21",
  "-1.249320080686483994767933919304544697e-22",
  "-1.077061037704747445661811064127015493e-23",
  "1.872745632333891315931968019099972602e-24",
  "-2.577633488403802248302484645058637651e-26",
  "-1.554233189736463104356497580604304978e-26",
  "1.280662655153596881810676767000980457e-27",
  "5.575020579689061118926646173339452013e-29",
  "-1.523753513286678958880994208647025914e-29",
  "4.895530186338323538246392287984718933e-31",
  "1.062245256526710309532521356043940332e-31",
  "-1.129930672170938039709583095905246032e-32",
  "-2.445999891954820972814175236235576705e-34",
  "1.203633780629932725760127176101463261e-34",
  "-5.630129782011170796586083292576236906e-36",
  "-7.523740518543184709156389800556401582e-37",
  "1.034729036462367522938060502393519807e-37",
  "5.590271032513455699856048938451132100e-41",
  "-9.804442784749740441741750062085924943e-40",
  "6.745810188888879630875385868041282325e-41",
  "4.546496307807425281875682263130876826e-42",
  "-9.580972196082264239478077159518416777e-43",
  "2.517728193905753859162195803963359595e-44",
  "7.227639070634795496186672578467032811e-45",
  "-7.563927389948157378048566514064725732e-46",
  "-1.316892955819095928227272637024318261e-47",
  "8.025928429687551132382642773635684772e-48",
  "-4.595633222274571455087712930093557923e-49",
  "-4.121498443984379335390792876477923285e-50",
  "7.255722450584680244602518772335676128e-51",
  "-1.465310222330022497311592437829899121e-52",
  "-5.626575854021594071928096880082756868e-53"
].map(toFixed);
const coefficients = initialCoefficients;
function evalAt(coeff,x){return evalPoly(coeff,monomial(0,x));}

function main(){
const S=SCALE, n=N, unit=monomial(0), y=monomial(1);
const prod=(a,b)=>{let v=zero();for(let i=0;i<n;i++)if(a[i])for(let j=0;j<n-i;j++)v[i+j]+=a[i]*b[j];return v.map(x=>x/S)};
const plus=(a,b)=>a.map((x,i)=>x+b[i]),minus=(a,b)=>a.map((x,i)=>x-b[i]);
function rec(a){const v=zero();v[0]=S*S/a[0];for(let i=1;i<n;i++){let z=0n;for(let j=1;j<=i;j++)z+=a[j]*v[i-j];v[i]=-z/a[0]}return v}
function evalp(c,x){let v=zero();for(let i=c.length-1;i>=0;i--){v=prod(v,x);v[0]+=c[i]}return v}
const df=derivative(coefficients);
const cache=__dirname+'/tmp'+n+'.json';
let h,r,u;
{
h=exact('.693').v;
for(let k=0;k<11;k++){
 h=minus(h,prod(rec(evalp(df,h)),minus(evalp(coefficients,h),y.v)));
}
r=evalp(df,h);u=exact('.832').v;
for(let k=0;k<11;k++)u=minus(u,prod(rec(u),minus(prod(u,u),h)).map(x=>x/2n));
fs.writeFileSync(cache,JSON.stringify([h,r,u].map(a=>a.map(String))));
}
console.log('norms',...[h,r,u,rec(u),minus(prod(u,u),h),minus(evalp(coefficients,h),y.v)].map(a=>num(sum(a))));
limit(n===120&&precision===94,'parameters');
limit(sum(h)<toFixed('1.52')&&sum(minus(h,unit.v))<toFixed('1.2')&&h[0]>toFixed('.69')&&h[0]<toFixed('.7'),'h');
limit(sum(minus(evalp(coefficients,h),y.v))<toFixed('1e-50')&&sum(minus(evalp(df,h),r))<toFixed('1e-50'),'inverse residual');
limit(sum(r)<toFixed('1.63')&&sum(plus(unit.v,r.map(x=>7n*x/10n)))<toFixed('.3'),'slope');
limit(norm(evalAt(derivative(df),toFixed('1.53')))<toFixed(3),'curvature');
limit(u[0]>toFixed('.83')&&sum(u)<toFixed('1.65')&&sum(rec(u))<27n*S&&sum(minus(prod(rec(u),u),unit.v))<toFixed('1e-50')&&sum(minus(prod(u,u),h))<toFixed('1e-50'),'root');
function wt(v){return v.reduceRight((z,x)=>ceil(z*7n,4n)+abs(x),0n)}
limit(wt(h)<toFixed("2.5")&&wt(minus(h,unit.v))<toFixed("2")&&wt(plus(unit.v,r.map(x=>7n*x/10n)))<toFixed(".6")&&wt(minus(evalp(coefficients,h),y.v))<toFixed("1e-35"),"weighted");
const q=evalPoly(coefficients,exact(1)).v[0],G=r.map(x=>-x*q*q/S/S);
limit(abs(q+toFixed('.39953528'))<toFixed('1e-8'),'scale');
let a=prod(u,r).map(x=>2n*x),H=Array.from({length:n},()=>[]);
for(let j=0;j<n;j++){for(let i=0;i<n;i++)H[i].push(a[i]);a=prod(a,u)}
let F=H.map(row=>row.reduce((z,x,j)=>z+x*G[j],0n)/S);
{
const n=52;
H=H.slice(0,n).map(row=>row.slice(0,n));
let E=[S];for(let j=1;j<n;j++)E.push(E[j-1]*q/S);
H.push(E);H.forEach((row,i)=>row.push(F[i]||0n));
// n is the readout row and forcing column, t bounds omitted indices.
const t=n+1;
H.forEach(row=>row.push(0n)); H.push(Array(n+2).fill(0n));
const A=[S];for(let i=1;i<=n;i++)A.push(ceil(A[i-1]*124n,100n));
// Radii include true-profile uncertainty. The unused readout/forcing corner never enters a test.
const err=H.map((row,i)=>row.map((x,j)=>{
 if(j===n)return i===t?5n*S:toFixed('1e-9');
 if(i===t||j===t)return 6n*A[Math.min(n,j)];
 return ceil(A[j],10n**10n)
}));
const mag=(i,j)=>abs(H[i][j])+err[i][j];
for(let m=0;m<10;m++){
const p=S+H[m][m],dp=err[m][m],den=abs(p)-dp;limit(den>0n,'pivot '+m);
for(let i=0;i<=t;i++)if(i!==m){
 const b=H[i][m]*S/p,db=1n+ceil(err[i][m]*S+(abs(b)+1n)*dp,den);
 for(let j=0;j<=t;j++){
 err[i][j]+=2n+(db*mag(m,j)+abs(b)*err[m][j])/S;
 H[i][j]-=b*H[m][j]/S;
 }
}
for(let j=0;j<=t;j++){H[m][j]=H[m][j]*S/p;err[m][j]=1n+ceil(err[m][j]*S+(abs(H[m][j])+1n)*dp,den)}
}
const rows=Array.from({length:n+1},(_,i)=>i===n?t:i);
const max=v=>v.reduce((a,b)=>a>b?a:b);
const pw=k=>ceil(S*2n**BigInt(k),5n**BigInt(k)),up=(x,y)=>ceil(x*y,S);
const dot=(i,v)=>ceil(rows.reduce((s,j,k)=>s+mag(i,j)*v[k],0n),S);
for(const lower of [false,true]){
 const modes=lower?[6,7,8,9]:[10,11,12,13,14,15];
 function bound(i,j){
  if(i===t)i=n; // tail slot follows the forcing slot, first omitted degree is n
  if(!lower)return i<10?up(toFixed("1.23"),pw(j-i)):i<15?toFixed("1.20"):up(toFixed("1.23"),pw(i-15));
  if(i===j)return S;
  const b=up(toFixed("1.05"),pw(Math.abs(i-j))),odd=(i-j)%2!==0;
  if(i>j&&i<10)return odd?S:ceil(S*S,S-b);
  return ceil(S*b,odd?S+b:S-b);
 }
 const tail=(i,v)=>i===t?5n*v:v;
 const L=rows.map(i=>tail(i,max(modes.map(j=>bound(i,j)))));
 const x=rows.map(i=>tail(i,max(modes.map(j=>up(bound(i,j),mag(i,j))))));
 const y=rows.map((i,k)=>up(L[k],mag(i,n)));
 function solve(f){
   const step=v=>rows.map((i,k)=>f[k]+up(L[k],dot(i,v)));
   let v=f;
   for(let a=0;a<35;a++)v=step(v);
   v=v.map(z=>ceil(z*1001n,1000n)+100n);
   const z=step(v);
   limit(v.every((a,i)=>a>z[i]),"cone");
   return v;
 }
 const u=solve(x),w=solve(y);
 const min=v=>-max(v.map(x=>-x));
 const square=i=>BigInt(i*i);
 const bounds=[dot(n,u),min(modes.map(i=>H[n][i]-err[n][i])),
   max(modes.map(i=>mag(i,i))),max(modes.map(i=>dot(i,u))),
   max(modes.map(i=>square(i)*dot(i,w))),min(modes.map(i=>square(i)*(-H[i][n]-err[i][n])))];
 const thresholds=(lower?["2.31","2.91",".003",".033",".644",".657"]:
  ["1.94","2.06",".004",".011",".373",".605"]).map(toFixed);
 console.log(lower?"lower":"upper",...bounds.map(num));
 limit(bounds.every((b,i)=>i===1||i===5?b>thresholds[i]:b<thresholds[i]),"block bounds");
}
console.log("PASS fixed inverse");
}
}

main();
