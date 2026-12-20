// Exact BigInt bounds for the finite checks in PROOF.md.
// Run with Node.js as: node scripts/certify.js
// Decimal centers and the candidate inverse matrices are proposals.
// Every asserted bound is checked with integers at scale 10^94, or 10^180 and 10^400 in Round 2.
// Each polynomial ball stores its first N coefficients and an l1 error
// that includes the effect of truncation, rounding, and unknown tails.

"use strict";
const round2 = typeof process !== "undefined" && process.argv.includes("--round2");
const countSpectrum = round2 && process.argv.includes("--census");
const precision = countSpectrum ? 400 : round2 ? 180 : 94;
const SCALE = 10n ** BigInt(precision);
const N = round2 ? 185 : 145; // Number of retained polynomial coefficients.
const abs = x => x < 0n ? -x : x;
const ceil = (x,y) => (x+y-1n)/y;
const toFixed = x => {
  const [m, e="0"] = String(x).split(/e/i);
  const [a,b=""] = m.split(".");
  const z=BigInt(a+b);
  const shift=precision+Number(e)-b.length;
  return shift>=0 ? z*10n**BigInt(shift) : z/10n**BigInt(-shift);
};
function num(x) {
  if (!round2) return Number(x)/Number(SCALE);
  const digits = abs(x).toString();
  const head = digits.slice(0, 16);
  return Number(`${x < 0n ? "-" : ""}${head}e${digits.length-head.length-precision}`);
}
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
const coefficients = round2 ? refinedCoefficients() : initialCoefficients;

function refinedCoefficients() {
  throw new Error("--round2 needs a refined profile that is not part of this release");
}
function inverse(matrix) {
  const n=matrix.length;
  const a=matrix.map((r,i)=>[...r,...Array.from({length:n},(_,j)=>+(i===j))]);
  for(let i=0;i<n;i++){
    let k=i;for(let j=i+1;j<n;j++)if(Math.abs(a[j][i])>Math.abs(a[k][i]))k=j;
    [a[i],a[k]]=[a[k],a[i]];
    const d=a[i][i]; for(let j=i;j<2*n;j++)a[i][j]/=d;
    for(let k=0;k<n;k++)if(k!==i){const d=a[k][i];for(let j=i;j<2*n;j++)a[k][j]-=d*a[i][j];}
  }
  return a.map(r=>r.slice(n).map(x=>toFixed(x.toPrecision(16))));
}

function inverseFixed(columns) {
  const n = columns.length;
  const a = Array.from({length:n}, (_, i) => [
    ...columns.map(column => column[i]),
    ...Array.from({length:n}, (_, j) => i === j ? SCALE : 0n)
  ]);
  for (let i = 0; i < n; i++) {
    let pivotRow = i;
    for (let j = i + 1; j < n; j++) {
      if (abs(a[j][i]) > abs(a[pivotRow][i])) pivotRow = j;
    }
    [a[i], a[pivotRow]] = [a[pivotRow], a[i]];
    const pivot = a[i][i];
    limit(pivot !== 0n, "integer inverse pivot");
    for (let j = i; j < 2*n; j++) a[i][j] = a[i][j]*SCALE/pivot;
    for (let k = 0; k < n; k++) {
      if (k === i || a[k][i] === 0n) continue;
      const multiplier = a[k][i];
      for (let j = i; j < 2*n; j++) a[k][j] -= multiplier*a[i][j]/SCALE;
    }
  }
  return a.map(row => row.slice(n));
}
function applyMatrix(A,v) {return A.map(row=>row.reduce((z,x,j)=>z+x*v[j],0n)/SCALE);}
function matrixNorm(matrix) {
  let r=SCALE;
  for(let i=0;i<matrix.length;i++){const z=sum(matrix.map(v=>v[i]));if(z>r)r=z;}
  return r;
}
function maximum(a,b) {return a>b?a:b;}
function setup(radius,center=1) {
  const t=add(exact(center),monomial(1,toFixed(radius))), p=evalPoly(coefficients,t);
  const q=evalPoly(coefficients,exact(1));
  const A=mul(mul(q,q),t), inner=evalPoly(coefficients,A), S=mul(inner,inner);
  const fS=evalPoly(coefficients,S), fpS=evalPoly(derivative(coefficients),S);
  const alpha=invConstant(q), scale=invConstant(exact(radius));
  const xA=mul(scale,sub(A,exact(center))), xS=mul(scale,sub(S,exact(center)));
  const factor=mul(exact(2),mul(inner,fpS));
  return {t,p,q,A,S,inner,fS,fpS,alpha,scale,xA,xS,factor};
}
function rhoForIdentification() { return toFixed(round2 ? "4e-42" : "4e-24"); }
function innerAtQ(q) { return evalPoly(coefficients,power(bounded(q,rhoForIdentification()),2)); }
function fixedPoint() {
  const {t,p,q,A,S,inner,fS,alpha,xA,xS,factor}=setup(2.5);
  const n=32;
  const R=mul(alpha,fS);
  const scaleDerivative=sub(
    mul(exact(2),mul(factor,mul(t,evalPoly(derivative(coefficients),A)))),
    mul(alpha,R));
  const columns=[];
  let a=exact(1),b=exact(1);
  for(let j=0;j<n;j++) {
    let col=sub(add(mul(alpha,add(b,mul(factor,a))),j===0?scaleDerivative:exact(0)),monomial(j));
    columns.push(col);a=mul(a,xA);b=mul(b,xS);
  }
  const L=inverse(Array.from({length:n},(_,i)=>columns.map(p=>num(p.v[i]))));
  const ln=matrixNorm(L);
  let low=0n;
  for(let j=0;j<n;j++){
    const col=columns[j], b=applyMatrix(L,col.v.slice(0,n));b[j]-=SCALE;
    low=maximum(low,sum(b)+sum(col.v.slice(n))+ceil(ln*col.e,SCALE)+BigInt(n));
  }
  const high=norm(mul(monomial(0,ln),mul(alpha,add(b,mul(factor,a)))));
  const defect=norm(mul(monomial(0,ln),sub(R,p)));
  // Analyticity of R on the complex function ball of radius 1/1000.
  const pert=toFixed(".001");
  const qmax=norm(q)+pert;
  const slopeTail=ceil(toFixed("1.001")*norm(evalAt(derivative(coefficients).slice(1),toFixed("1.001"))),SCALE);
  limit(coefficients[1]+slopeTail+derivativeError(toFixed(".401"),rhoForIdentification())< -SCALE,"decreasing real branch and normalization");
  const exactQ = bounded(q,rhoForIdentification());
  limit(exactQ.v[0]-exactQ.e>toFixed("-.4")&&exactQ.v[0]+exactQ.e<toFixed("-.399"),"real scaling interval");
  const gAtScale=bounded(innerAtQ(q),rhoForIdentification());
  limit(gAtScale.v[0]-gAtScale.e>toFixed(".7"),"disjoint restrictive intervals");
  const dA=mul(monomial(0,ceil((2n*norm(q)+pert)*pert,SCALE)),t);
  const xAmax=norm(xA)+ceil(norm(dA)*toFixed(".4"),SCALE);
  const dInner=norm(mul(monomial(0,norm(dA)),evalPoly(derivative(coefficients),monomial(0,norm(A)+norm(dA)))))+pert;
  const dS=ceil((2n*norm(inner)+dInner)*dInner,SCALE);
  const xSmax=norm(xS)+ceil(dS*toFixed(".4"),SCALE);
  const Fmax=norm(evalPoly(coefficients,monomial(0,norm(S)+dS)))+pert;
  limit(qmax<toFixed(".41")&&abs(q.v[0])-q.e>toFixed(".399")&&xAmax<SCALE&&xSmax<SCALE&& Fmax<toFixed(3),"composition domains");
  const rho=rhoForIdentification();
  // Cauchy at radius 1/2000 about points at distance <= rho gives ||D²R|| <= 4*(3/.398)/(1/2000)^2.
  const lip=ceil(ln*toFixed("1.3e8")*rho,SCALE*SCALE);
  const k=maximum(low,high)+lip;
  limit(k<toFixed("1.5e-8")&&defect<toFixed("2.62e-24")&&defect<ceil((SCALE-k)*rho,SCALE),"Newton bounds");
  console.log(JSON.stringify({fixed_point:{low:num(low),high:num(high),defect:num(defect),inverse_norm:num(ln),lip:num(lip),xA:num(xAmax),xS:num(xSmax),radius:num(rho)}}));
  return rho;
}

function derivativeError(ratio,rho) {
  return ceil(rho*SCALE*SCALE*toFixed(".4"),(SCALE-ratio)**2n*SCALE);
}
function evalAt(coeff,x){return evalPoly(coeff,monomial(0,x));}
function absolutePower(x,j) {
  if (!round2 || countSpectrum) return norm(power(monomial(0,x),j));
  let bound = SCALE;
  let factor = x;
  for (let exponent = j; exponent > 0; exponent = Math.floor(exponent/2)) {
    if (exponent % 2) bound = ceil(bound*factor,SCALE);
    if (exponent > 1) factor = ceil(factor*factor,SCALE);
  }
  return bound;
}
function verifyBorder(j,rho,center,radius,n) {
  const {t,p,q,A,S,inner,alpha,xA,xS,factor,scale}=setup(radius,center);
  const qError=rho;
  const aError=ceil((2n*norm(q)+qError)*qError*norm(t),SCALE*SCALE);
  const innerError=rho+ceil(aError*norm(evalAt(derivative(coefficients),norm(A)+aError)),SCALE);
  const sError=ceil((2n*norm(inner)+innerError)*innerError,SCALE);
  const axError=ceil(aError*norm(scale),SCALE), sxError=ceil(sError*norm(scale),SCALE);
  const ax=norm(xA)+axError, sx=norm(xS)+sxError;
  limit(ax<SCALE&&sx<SCALE,"border composition domains");
  const sRatio=ceil((norm(sub(S,exact(1)))+sError)*toFixed(".4"),SCALE);
  const fpSError=derivativeError(sRatio,rho)+ceil(sError*norm(evalAt(derivative(derivative(coefficients)),norm(S)+sError)),SCALE);
  const fpS=evalPoly(derivative(coefficients),S);
  const factorError=ceil(2n*(innerError*(norm(fpS)+fpSError)+norm(inner)*fpSError),SCALE);
  const qActual=bounded(q,qError);
  const weight=invConstant(power(qActual,2*j+1));
  const F=bounded(p,rho);
  const fp=bounded(evalPoly(derivative(coefficients),t),derivativeError(ceil(norm(sub(t,exact(1)))*toFixed(".4"),SCALE),rho));
  const rawV=sub(power(F,2*j+1),mul(exact(2),mul(power(t,j+1),fp)));
  const e=mul(rawV,monomial(0,SCALE*SCALE/norm(rawV)));
  const rowX=mul(scale,sub(exact(1),exact(center)));
  const row=[];
  const cols=[];
  let a=exact(1),b=exact(1),rowTerm=exact(1);
  for(let k=0;k<n;k++) {
    const aerr=k===0?0n:ceil(BigInt(k)*axError*absolutePower(ax,k-1),SCALE);
    const berr=k===0?0n:ceil(BigInt(k)*sxError*absolutePower(sx,k-1),SCALE);
    const term=mul(weight,add(bounded(b,berr),mul(bounded(factor,factorError),bounded(a,aerr))));
    cols.push(sub(monomial(k),term));row.push(rowTerm);
    rowTerm=mul(rowTerm,rowX);a=mul(a,xA);b=mul(b,xS);
  }
  cols.push(e);row.push(exact(0));
  const support=cols.map((col,k)=>[...col.v.slice(0,n),row[k].v[0]]);
  const L=round2 ? inverseFixed(support) : inverse(Array.from({length:n+1},(_,i)=>support.map(col=>num(col[i]))));
  const ln=matrixNorm(L);
  let low=0n;
  for(let k=0;k<=n;k++){
    const col=cols[k], u=applyMatrix(L,support[k]);u[k]-=SCALE;
    low=maximum(low,sum(u)+sum(col.v.slice(n))+ceil(ln*(col.e+row[k].e),SCALE)+BigInt(n+1));
  }
  const high=ceil(ln*(ceil(norm(weight)*(absolutePower(sx,n)+ceil((norm(factor)+factorError)*absolutePower(ax,n),SCALE)),SCALE)+absolutePower(norm(rowX),n)),SCALE);
  const k=maximum(low,high);
  limit(k<toFixed(round2 && j >= 27 ? ".9" : ".099"),`border inverse at j=${j}`);
  const rhs=[...fp.v.slice(0,n),0n];
  const step=applyMatrix(L,rhs);
  const c=step[n];
  const approx={v:[...step.slice(0,n),...fp.v.slice(n)],e:0n};
  // Use the residual of the particular approximate solution, to avoid paying the operator norm error on large solutions.
  let resid=neg(fp), residRow=exact(0);
  for(let i=0;i<n;i++) {
    resid=add(resid,mul(monomial(0,step[i]),cols[i]));
    residRow=add(residRow,mul(monomial(0,step[i]),row[i]));
  }
  resid=add(resid,mul(monomial(0,c),e));
  let rest=sum(approx.v.slice(n));
  // Omitted columns act by identity plus a perturbation controlled by high.
  resid={v:resid.v.map((v,i)=>i<n?v:v+approx.v[i]),e:resid.e};
  const residHead=applyMatrix(L,[...resid.v.slice(0,n),residRow.v[0]]);
  const residual=sum(residHead)+sum(resid.v.slice(n))+ceil(ln*(resid.e+residRow.e),SCALE)+ceil(high*rest,SCALE)+BigInt(n+1);
  const error=ceil(residual*SCALE,SCALE-k);
  limit(abs(c)>error,`projection vanishes or is unresolved at j=${j}`);
  const endpoint=mul(exact(2),sub(power(qActual,2*j+2),exact(1)));
  const amplitude=mul(mul(bounded(monomial(0,c),error),monomial(0,SCALE*SCALE/norm(rawV))),endpoint);
  if(j===0) {
    limit(amplitude.v[0]-amplitude.e>toFixed(".32334733563037")&&amplitude.v[0]+amplitude.e<toFixed(".32334733563039"),"unit amplitude");
  } else {
    limit(amplitude.v[0]+amplitude.e<0n,`negative amplitude at j=${j}`);
  }
  console.log(JSON.stringify({j,n,center,radius,low:num(low),high:num(high),inverse_norm:num(ln),coefficient:num(c),error:num(error),amplitude_center:num(amplitude.v[0]),amplitude_error:num(amplitude.e)}));
}

function verifyW(rho) {
  const n=60, center=.56, radius=.33;
  const y=add(exact(center),monomial(1,toFixed(radius)));
  const half=exact(".5");
  const d=derivative(coefficients);
  const g=x=>evalPoly(coefficients,mul(x,x));
  const gp=x=>mul(exact(2),mul(x,evalPoly(d,mul(x,x))));
  const pre=invConstant(gp(half));
  const centerOnly=p=>({v:p.v,e:0n});
  let U=half;
  for(let i=0;i<42;i++) U=centerOnly(sub(U,mul(pre,sub(g(U),y))));
  const ur=toFixed("1e-13"), Ub=bounded(U,ur);
  const u2=mul(Ub,Ub);
  const ratio=ceil(norm(sub(u2,exact(1)))*toFixed(".4"),SCALE);
  const derivativeErr=derivativeError(ratio,rho);
  const trueGp=bounded(gp(Ub),ceil(2n*norm(Ub)*derivativeErr,SCALE));
  const contraction=norm(sub(exact(1),mul(pre,trueGp)));
  const defect=norm(mul(pre,bounded(sub(g(U),y),rho)));
  const ux=mul(invConstant(exact(radius)),sub(Ub,exact(center)));
  console.log(JSON.stringify({u:{contraction:num(contraction),defect:num(defect),uc:num(U.v[0]),ux:num(norm(ux)),radius:num(ur)}}));
  limit(norm(Ub)<SCALE&&ratio<SCALE&&contraction<toFixed(".601")&&defect<toFixed("1.09e-16")&&defect<ceil((SCALE-contraction)*ur,SCALE),"inverse branch enclosure");
  limit(norm(ux)<toFixed(".882"),"inverse branch composition");
  // The right side is -q^2 f'(u^2). The weighted composition factor is g'(u).
  const rhs=neg(mul(power(bounded(evalPoly(coefficients,exact(1)),rho),2),bounded(evalPoly(d,u2),derivativeErr)));
  const col=[];
  let a=exact(1);
  for(let j=0;j<n;j++){col.push(add(monomial(j),mul(trueGp,a)));a=mul(a,ux);}
  const L=inverse(Array.from({length:n},(_,i)=>col.map(p=>num(p.v[i]))));
  const ln=matrixNorm(L);
  let low=0n;
  for(let j=0;j<n;j++){
    const b=applyMatrix(L,col[j].v.slice(0,n));b[j]-=SCALE;
    low=maximum(low,sum(b)+sum(col[j].v.slice(n))+ceil(ln*col[j].e,SCALE)+BigInt(n));
  }
  const high=ceil(ln*norm(mul(trueGp,a)),SCALE);
  const k=maximum(low,high);
  limit(k<toFixed(".0016"),"W inverse");
  limit(ceil(ln*SCALE,SCALE-k)<toFixed("4"),"W inverse norm");
  console.log(JSON.stringify({inner_inverse_norm:num(ceil(ln*SCALE,SCALE-k))}));
  const w=applyMatrix(L,rhs.v.slice(0,n));
  const poly={v:[...w,...rhs.v.slice(n)],e:0n};
  let res=neg(rhs);
  for(let j=0;j<n;j++)res=add(res,mul(monomial(0,w[j]),col[j]));
  res={v:res.v.map((v,i)=>i<n?v:v+poly.v[i]),e:res.e};
  const resHead=applyMatrix(L,res.v.slice(0,n));
  const residual=sum(resHead)+sum(res.v.slice(n))+ceil(ln*res.e,SCALE)+ceil(high*sum(poly.v.slice(n)),SCALE)+BigInt(n);
  const error=ceil(residual*SCALE,SCALE-k);
  limit(error<toFixed("1.7e-11"),"W solution error");
  const l=exact(".8323672369"), r=exact(".8323672370");
  const y0=mul(exact(".5"),add(l,r));
  const u0=bounded(y0,toFixed("5.00000000000001e-11"));
  const left=bounded(g(l),rho),right=bounded(g(r),rho);
  console.log(JSON.stringify({root:{left:num(left.v[0]),right:num(right.v[0])}}));
  limit(left.v[0]>left.e&&right.v[0]<-right.e,"u(0) bracket");
  const u0x=mul(invConstant(exact(radius)),sub(u0,exact(center)));
  limit(norm(u0x)<SCALE,"u(0) inside W disk");
  const wAt=bounded(evalPoly(poly.v,u0x),error);
  const fpAt=bounded(evalPoly(d,mul(u0,u0)),derivativeErr);
  const w0=neg(mul(fpAt,add(power(bounded(evalPoly(coefficients,exact(1)),rho),2),mul(exact(2),mul(u0,wAt)))));
  console.log(JSON.stringify({W:{low:num(low),high:num(high),error:num(error),w0_left:num(w0.v[0]-w0.e),w0_right:num(w0.v[0]+w0.e)}}));
  limit(w0.v[0]+w0.e<toFixed("-.108")&&w0.v[0]-w0.e>toFixed("-.110"),"certified sign");
}


function verifyNegativeModes(rho) {
  const n=120, center=.65, radius=1.45;
  const {t,q,A,S,inner,xA,xS,factor,scale}=setup(radius,center);
  const aError=ceil((2n*norm(q)+rho)*rho*norm(t),SCALE*SCALE);
  const d=derivative(coefficients);
  const innerError=rho+ceil(aError*norm(evalAt(d,norm(A)+aError)),SCALE);
  const sError=ceil((2n*norm(inner)+innerError)*innerError,SCALE);
  const axError=ceil(aError*norm(scale),SCALE), sxError=ceil(sError*norm(scale),SCALE);
  const ax=norm(xA)+axError, sx=norm(xS)+sxError;
  limit(ax<SCALE&&sx<SCALE,"negative-mode composition");
  const ratio=ceil((norm(sub(S,exact(1)))+sError)*toFixed(".4"),SCALE);
  const fpS=evalPoly(d,S);
  const fpSError=derivativeError(ratio,rho)+ceil(sError*norm(evalAt(derivative(d),norm(S)+sError)),SCALE);
  const factorError=ceil(2n*(innerError*(norm(fpS)+fpSError)+norm(inner)*fpSError),SCALE);
  const fp=bounded(evalPoly(d,t),derivativeError(ceil(norm(sub(t,exact(1)))*toFixed(".4"),SCALE),rho));
  const rX=mul(scale,sub(exact(1),exact(center)));
  const e=exact(1);
  const raw=[];
  const row=[];
  let a=exact(1),b=exact(1),r=exact(1);
  for(let k=0;k<n;k++){
    const aerr=k===0?0n:ceil(BigInt(k)*axError*absolutePower(ax,k-1),SCALE);
    const berr=k===0?0n:ceil(BigInt(k)*sxError*absolutePower(sx,k-1),SCALE);
    raw.push(add(bounded(b,berr),mul(bounded(factor,factorError),bounded(a,aerr))));
    row.push(r);
    a=mul(a,xA);b=mul(b,xS);r=mul(r,rX);
  }
  row.push(exact(0));
  const qBall=bounded(q,rho);
  const fWeight=invConstant(qBall);
  const guess=[
    "-.123652712552687",
    "-.0573070210666818",
    "-.0101458056720885",
    "-.00162527816536660",
    "-.000258777247166394",
    "-.0000413111801044664"
  ];
  for(let m=2;m<=12;m+=2) {
    const middle=toFixed(guess[m/2-1]), halfWidth=toFixed(m<=10?"1e-12":"1e-15");
    function family(ctr,rad) {
      const weight=mul(fWeight,invConstant(bounded(monomial(0,ctr),rad)));
      const cols=raw.map((col,j)=>sub(monomial(j),mul(weight,col)));
      cols.push(e);
      const support=cols.map((col,k)=>[...col.v.slice(0,n),row[k].v[0]]);
      return {cols,support,weight};
    }
    const {support}=family(middle,0n);
    const L=round2 ? inverseFixed(support) : inverse(Array.from({length:n+1},(_,i)=>support.map(col=>num(col[i]))));
    const ln=matrixNorm(L);
    function enclosure(ctr,rad){
      const f=family(ctr,rad);
      let low=0n;
      for(let j=0;j<=n;j++){
        const col=f.cols[j], applied=applyMatrix(L,f.support[j]);applied[j]-=SCALE;
        low=maximum(low,sum(applied)+sum(col.v.slice(n))+ceil(ln*(col.e+row[j].e),SCALE)+BigInt(n+1));
      }
      const tS=absolutePower(sx,n);
      const tA=ceil((norm(factor)+factorError)*absolutePower(ax,n),SCALE);
      const high=ceil(ln*(ceil(norm(f.weight)*(tS+tA),SCALE)+absolutePower(norm(rX),n)),SCALE);
      const k=maximum(low,high);
      limit(k<toFixed(".95"), "negative-mode bordered inverse "+m);
      return {...f,k,high};
    }
    function solveBorder(enclosed,rhs,givenRow) {
      const R=[...rhs.v.slice(0,n),givenRow.v[0]];
      let step=applyMatrix(L,R);
      for (let it=0; it<3; it++){
        const delta=R.map((v,i)=>v-enclosed.support.reduce((a,col,j)=>a+col[i]*step[j],0n)/SCALE);
        step=applyMatrix(L,delta).map((v,i)=>v+step[i]);
      }
      let residual=neg(rhs), residualRow=neg(givenRow);
      for(let i=0;i<=n;i++){
        const part=monomial(0,step[i]);
        residual=add(residual,mul(part,enclosed.cols[i]));
        residualRow=add(residualRow,mul(part,row[i]));
      }
      const injected=rhs.v.map((v,i)=>i<n?step[i]:v);
      residual={v:residual.v.map((v,i)=>i<n?v:v+injected[i]),e:residual.e};
      const h=applyMatrix(L,[...residual.v.slice(0,n),residualRow.v[0]]);
      const normResidual=sum(h)+sum(residual.v.slice(n))+ceil(ln*(residual.e+residualRow.e),SCALE)+ceil(enclosed.high*sum(injected.slice(n)),SCALE)+BigInt(n+1);
      const error=ceil(normResidual*SCALE,SCALE-enclosed.k);
      return {w:{v:injected,e:error}, scalar:bounded(monomial(0,step[n]),error)};
    }
    const left=solveBorder(enclosure(middle-halfWidth,0n),exact(0),exact(1)).scalar;
    const right=solveBorder(enclosure(middle+halfWidth,0n),exact(0),exact(1)).scalar;
    limit((left.v[0]>left.e&&right.v[0]<-right.e)||(left.v[0]<-left.e&&right.v[0]>right.e),"root bracket at m="+m);
    const whole=enclosure(middle,halfWidth);
    const probe=solveBorder(whole,fp,exact(0)).scalar;
    limit(abs(probe.v[0])>probe.e,"pole amplitude at m="+m);
    // At a root, the derivative of the scalar equation is -1/lambda
    // times the scalar from solving against the normalized eigenvector.
    const eigenvector=solveBorder(whole,exact(0),exact(1)).w;
    const derivativeTest=solveBorder(whole,eigenvector,exact(0)).scalar;
    limit(abs(derivativeTest.v[0])>derivativeTest.e,"algebraic simplicity at m="+m);
    console.log(JSON.stringify({negative:{m,left:num(middle-halfWidth),right:num(middle+halfWidth),
      defect:num(whole.k), forcing:num(probe.v[0]),forcing_error:num(probe.e), no_chain:num(derivativeTest.v[0]), no_chain_error:num(derivativeTest.e)}}));
  }
}

function verifyCensus(rho, reciprocalCutoff, n, degree) {
  const center = .65, radius = 1.45;
  const {t,q,A,S,inner,xA,xS,factor,scale} = setup(radius,center);
  const d = derivative(coefficients);
  const aErr = ceil((2n*norm(q)+rho)*rho*norm(t), SCALE*SCALE);
  const innerErr = rho+ceil(aErr*norm(evalAt(d,norm(A)+aErr)),SCALE);
  const sErr = ceil((2n*norm(inner)+innerErr)*innerErr,SCALE);
  const axErr = ceil(aErr*norm(scale),SCALE), sxErr = ceil(sErr*norm(scale),SCALE);
  const ax = norm(xA)+axErr, sx = norm(xS)+sxErr;
  limit(ax<SCALE&&sx<SCALE,"census composition domains");
  const slope = evalPoly(d,S);
  const slopeErr = derivativeError(ceil((norm(sub(S,exact(1)))+sErr)*toFixed(".4"),SCALE),rho)
                   +ceil(sErr*norm(evalAt(derivative(d),norm(S)+sErr)),SCALE);
  const factorErr = ceil(2n*(innerErr*(norm(slope)+slopeErr)+norm(inner)*slopeErr),SCALE);
  const weight = mul(exact(reciprocalCutoff),invConstant(bounded(q,rho)));
  const cols = [];
  let a=exact(1), s=exact(1), traceNorm=0n, diffSum=0n;
  let determinantProduct=SCALE, cauchyProduct=SCALE;
  for (let j=0;j<n;j++) {
    const ae = j===0?0n:ceil(BigInt(j)*axErr*absolutePower(ax,j-1),SCALE);
    const se = j===0?0n:ceil(BigInt(j)*sxErr*absolutePower(sx,j-1),SCALE);
    const col = mul(weight,add(bounded(s,se),mul(bounded(factor,factorErr),bounded(a,ae))));
    const head=col.v.slice(0,n), v=sum(head), e=sum(col.v.slice(n))+col.e;
    cols.push(head);
    traceNorm=maximum(traceNorm,v);
    diffSum+=e;
    determinantProduct=ceil(determinantProduct*(SCALE+v+e),SCALE);
    cauchyProduct=ceil(cauchyProduct*(SCALE+4n*v),SCALE);
    a=mul(a,xA);
    s=mul(s,xS);
  }
  const omittedA=ceil(absolutePower(ax,n)*(norm(factor)+factorErr),SCALE-ax);
  const omittedS=ceil(absolutePower(sx,n)*SCALE,SCALE-sx);
  const omitted=ceil(norm(weight)*(omittedA+omittedS),SCALE);
  limit(omitted<SCALE/2n,"census omitted column sum");
  const detError=ceil(2n*determinantProduct*(diffSum+omitted),SCALE);
  const cauchyTail=ceil(cauchyProduct,3n*4n**BigInt(degree));

  // Trace powers of the exact rational matrix, with fixed-point rounding bounds.
  const matrix=Array.from({length:n},(_,i)=>cols.map(col=>col[i]));
  const traces=[0n], traceErrors=[0n];
  let powerMatrix=matrix, powerError=0n;
  for(let k=1;k<=degree;k++) {
    traces.push(powerMatrix.reduce((value,row,i)=>value+row[i],0n));
    traceErrors.push(BigInt(n)*powerError);
    if(k===degree) break;
    powerMatrix=powerMatrix.map(row=>cols.map(col=>row.reduce((value,item,i)=>value+item*col[i],0n)/SCALE));
    powerError=ceil(traceNorm*powerError,SCALE)+BigInt(n);
  }

  const coeff=[SCALE], error=[0n];
  for(let k=1;k<=degree;k++) {
    let centerSum=0n, errorSum=0n;
    for(let j=1;j<=k;j++) {
      centerSum+=traces[j]*coeff[k-j];
      errorSum+=abs(traces[j])*error[k-j]+traceErrors[j]*(abs(coeff[k-j])+error[k-j]);
    }
    coeff.push(-centerSum/(BigInt(k)*SCALE));
    error.push(1n+ceil(errorSum,BigInt(k)*SCALE));
  }

  // Exact decimal factors used only as the Rouché comparison polynomial.
  const negative = [
    "-.123652712552687","-.0573070210666818","-.0101458056720885",
    "-.00162527816536660","-.000258777247166394","-.0000413111801044664",
    "-.000006594","-.000001052"
  ];
  const eigenvalueProposals=[exact("4.6692016091"),exact(1),...negative.map(exact)];
  for(let j=1;j<=9;j++) eigenvalueProposals.push(power(exact(".399535280523"),2*j));
  let comparison=exact(1), lower=SCALE, roots=0;
  for(const proposal of eigenvalueProposals) {
    const value = -BigInt(reciprocalCutoff)*proposal.v[0];
    if(abs(value)>SCALE) roots++;
    lower=lower*abs(SCALE-abs(value))/SCALE;
    comparison=mul(comparison,add(exact(1),monomial(1,value)));
  }
  const coefficientError=sum(coefficientDifference())+sum(error)+comparison.e;
  function coefficientDifference() {
    return coeff.map((entry,i)=>entry-comparison.v[i]);
  }
  const total=coefficientError+detError+cauchyTail;
  console.log(JSON.stringify({census:{reciprocalCutoff,n,degree,roots,lower:num(lower),
    coefficientError:num(coefficientError),traceRounding:num(sum(error)),detError:num(detError),
    cauchyTail:num(cauchyTail),tailColumns:num(omitted)}}));
  limit(total<lower,"census determinant Rouché bound");
}
const rho = fixedPoint();
if (round2) {
  if (countSpectrum) {
    verifyCensus(rho,500,105,54);
    verifyCensus(rho,2000,125,68);
  } else {
    verifyW(rho);
    for (let j = 14; j <= 16; j++) verifyBorder(j,rho,.55,1.17,150);
    for (let j = 17; j <= 19; j++) verifyBorder(j,rho,.60,1.25,165);
    for (let j = 20; j <= 23; j++) verifyBorder(j,rho,.65,1.45,165);
    for (let j = 24; j <= 27; j++) verifyBorder(j,rho,.60,1.25,180);
  }
} else {
  verifyW(rho);
  if (typeof process === "undefined" || !process.argv.includes("--inner")) {
    for (let j=0; j<=9; j++) verifyBorder(j,rho,.5,.9,125);
    for (let j=10; j<=13; j++) verifyBorder(j,rho,.65,1.45,125);
    verifyBorder(14,rho,.55,1.17,125);
    verifyNegativeModes(rho);
  }
}
