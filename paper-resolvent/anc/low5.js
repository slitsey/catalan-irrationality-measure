// low5.js: the computer-assisted checks of Section 9 of the paper (fixed point,
// local inverse, shifted inverses, bordered systems). Self-contained, standard
// library only. Run with:  node low5.js     (compare with low5.out)
// All bounds are exact BigInt computations at scale 10^94. Each polynomial ball
// stores its first N coefficients and an l1 error that covers truncation,
// rounding and the unknown tail. It writes w4.json (the local solution W), which
// geo4.js reads. The script stops with an exception if an inequality fails.
"use strict";
const fs = require("fs");
const precision = 94;
const SCALE = 10n ** BigInt(precision);
const N = 145; // number of retained polynomial coefficients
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
// radius of the ball around the fixed point that the enclosure is proved for
function rhoForIdentification() { return toFixed("1e-15"); }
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
  // The approximate inverse is L on the first n coordinates and -I on the rest.
  // For j >= n the column of DH is alpha*(xS^j + factor*xA^j) - e_j, so the
  // column of I - L*DH is -L*alpha*(xS^j + factor*xA^j). Both normalized
  // arguments have norm below one, so each term is largest at j = n.
  const high=ceil(ln*norm(alpha)*(norm(b)+norm(mul(factor,a))),SCALE*SCALE);
  const defect=norm(mul(monomial(0,ln),sub(R,p)));
  // Analyticity of R on the complex function ball of radius 9/10000.
  const pert=toFixed(".0009");
  const qmax=norm(q)+pert;
  const slopeTail=ceil(toFixed("1.001")*majorant(derivative(coefficients).slice(1),toFixed("1.001")),SCALE);
  limit(coefficients[1]+slopeTail+derivativeError(toFixed(".401"),rhoForIdentification())< -SCALE,"decreasing real branch and normalization");
  const exactQ = bounded(q,rhoForIdentification());
  limit(exactQ.v[0]-exactQ.e>toFixed("-.4")&&exactQ.v[0]+exactQ.e<toFixed("-.399"),"real scaling interval");
  const gAtScale=bounded(innerAtQ(q),rhoForIdentification());
  limit(gAtScale.v[0]-gAtScale.e>toFixed(".7"),"disjoint restrictive intervals");
  const dA=mul(monomial(0,ceil((2n*norm(q)+pert)*pert,SCALE)),t);
  const xAmax=norm(xA)+ceil(norm(dA)*toFixed(".4"),SCALE);
  const dInner=ceil(norm(dA)*majorant(derivative(coefficients),norm(A)+norm(dA)),SCALE)+pert;
  const dS=ceil((2n*norm(inner)+dInner)*dInner,SCALE);
  const xSmax=norm(xS)+ceil(dS*toFixed(".4"),SCALE);
  const Fmax=norm(fS)+ceil(dS*majorant(derivative(coefficients),norm(S)+dS),SCALE)+pert;
  limit(qmax<toFixed(".41") && abs(q.v[0])-q.e-pert>toFixed(".398") && xAmax<toFixed(".497") &&
        xSmax<toFixed(".699") && Fmax<toFixed("1.994") && slopeTail<toFixed(".305"),
        "composition domains on the analytic ball");
  limit(low<toFixed("1.476e-8") && high<toFixed("2.855e-9"),"column bounds");
  const rho=rhoForIdentification();
  // Cauchy at radius 1/2000 about points at distance <= rho gives ||D²R|| <= 4*(1.994/.398)/(1/2000)^2 < 1.3e8.
  const lip=ceil(ln*toFixed("1.3e8")*rho,SCALE*SCALE);
  const k=maximum(low,high)+lip;
  limit(k<toFixed("4e-7")&&defect<toFixed("2.62e-24")&&defect<ceil((SCALE-k)*rho,SCALE),"Newton bounds");
  console.log(JSON.stringify({fixed_point:{low:num(low),high:num(high),defect:num(defect),inverse_norm:num(ln),lip:num(lip),xA:num(xAmax),xS:num(xSmax),radius:num(rho)}}));
  return rho;
}

function derivativeError(ratio,rho) {
  return ceil(rho*SCALE*SCALE*toFixed(".4"),(SCALE-ratio)**2n*SCALE);
}
function evalAt(coeff,x){return evalPoly(coeff,monomial(0,x));}
// The absolute majorant sum |c_i| x^i, which bounds the polynomial with
// coefficients c on the ball of radius x of the coefficient algebra.
function majorant(coeff,x){return norm(evalAt(coeff.map(abs),x));}
function absolutePower(x,j) { return norm(power(monomial(0,x),j)); }
function verifyBorder(j,rho,center,radius,n) {
  const {t,p,q,A,S,inner,alpha,xA,xS,factor,scale}=setup(radius,center);
  const qError=rho;
  const aError=ceil((2n*norm(q)+qError)*qError*norm(t),SCALE*SCALE);
  const innerError=rho+ceil(aError*majorant(derivative(coefficients),norm(A)+aError),SCALE);
  const sError=ceil((2n*norm(inner)+innerError)*innerError,SCALE);
  const axError=ceil(aError*norm(scale),SCALE), sxError=ceil(sError*norm(scale),SCALE);
  const ax=norm(xA)+axError, sx=norm(xS)+sxError;
  limit(ax<SCALE&&sx<SCALE,"border composition domains");
  const sRatio=ceil((norm(sub(S,exact(1)))+sError)*toFixed(".4"),SCALE);
  const fpSError=derivativeError(sRatio,rho)+ceil(sError*majorant(derivative(derivative(coefficients)),norm(S)+sError),SCALE);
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
  const L=inverse(Array.from({length:n+1},(_,i)=>support.map(col=>num(col[i]))));
  const ln=matrixNorm(L);
  let low=0n;
  for(let k=0;k<=n;k++){
    const col=cols[k], u=applyMatrix(L,support[k]);u[k]-=SCALE;
    low=maximum(low,sum(u)+sum(col.v.slice(n))+ceil(ln*(col.e+row[k].e),SCALE)+BigInt(n+1));
  }
  const high=ceil(ln*(ceil(norm(weight)*(absolutePower(sx,n)+ceil((norm(factor)+factorError)*absolutePower(ax,n),SCALE)),SCALE)+absolutePower(norm(rowX),n)),SCALE);
  const k=maximum(low,high);
  limit(k<toFixed(".9"),`border inverse at j=${j}`);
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
  if(j===0) {limit(c< -error,"unit");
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
  limit(norm(Ub)<SCALE&&ratio<SCALE&&contraction<toFixed(".601")&&defect<toFixed("1e-14")&&defect<ceil((SCALE-contraction)*ur,SCALE),"inverse branch enclosure");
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
  // Shifted inverses: the norm of the inverse after multiplying by the shift
  // polynomials p_h (p_{h+1} = (56 p_h + 33 x p_h)/89), for h = 5, 10, 15, 16.
  let p=[SCALE];
  for(let h=0;h<=16;h++){
    if([5,10,15,16].includes(h)){
      let worst=SCALE;
      for(let j=0;j<60;j++){
        let z=sum(L.map(row=>p.reduce((s,v,i)=>s+(i+j<60?row[i+j]*v:0n),0n)))+SCALE*sum(p.slice(60-j));
        worst=maximum(worst,ceil(z,SCALE-toFixed(".0016")));
      }
      limit(worst+10000n<toFixed(h===5?"1.62":h===10?"1.22":h===15?"1.07":"1.06"),"shifted inverse");
      console.log("shifted",h,num(worst));
    }
    p=Array.from({length:h+2},(_,i)=>((56n*(p[i]||0n)+33n*(p[i-1]||0n))/89n));
  }
  const w=applyMatrix(L,rhs.v.slice(0,n));
  const poly={v:[...w,...rhs.v.slice(n)],e:0n};
  let res=neg(rhs);
  for(let j=0;j<n;j++)res=add(res,mul(monomial(0,w[j]),col[j]));
  res={v:res.v.map((v,i)=>i<n?v:v+poly.v[i]),e:res.e};
  const resHead=applyMatrix(L,res.v.slice(0,n));
  const residual=sum(resHead)+sum(res.v.slice(n))+ceil(ln*res.e,SCALE)+ceil(high*sum(poly.v.slice(n)),SCALE)+BigInt(n);
  const error=ceil(residual*SCALE,SCALE-k);
  limit(error<toFixed("1.7e-11"),"W solution error");
  // the local solution W, read by geo4.js
  fs.writeFileSync(__dirname+'/w4.json',JSON.stringify(poly.v.map(String)));
}


function verifyNegativeModes(rho,index,rows) {
  const n=rows, center=.65, radius=1.45;
  const {t,q,A,S,inner,xA,xS,factor,scale}=setup(radius,center);
  const aError=ceil((2n*norm(q)+rho)*rho*norm(t),SCALE*SCALE);
  const d=derivative(coefficients);
  const innerError=rho+ceil(aError*majorant(d,norm(A)+aError),SCALE);
  const sError=ceil((2n*norm(inner)+innerError)*innerError,SCALE);
  const axError=ceil(aError*norm(scale),SCALE), sxError=ceil(sError*norm(scale),SCALE);
  const ax=norm(xA)+axError, sx=norm(xS)+sxError;
  limit(ax<SCALE&&sx<SCALE,"negative-mode composition");
  const ratio=ceil((norm(sub(S,exact(1)))+sError)*toFixed(".4"),SCALE);
  const fpS=evalPoly(d,S);
  const fpSError=derivativeError(ratio,rho)+ceil(sError*majorant(derivative(d),norm(S)+sError),SCALE);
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
  {
    const m=index;
    const middle=toFixed(guess[m/2-1]), halfWidth=toFixed(m<=10?"1e-12":"1e-15");
    function family(ctr,rad) {
      const weight=mul(fWeight,invConstant(bounded(monomial(0,ctr),rad)));
      const cols=raw.map((col,j)=>sub(monomial(j),mul(weight,col)));
      cols.push(e);
      const support=cols.map((col,k)=>[...col.v.slice(0,n),row[k].v[0]]);
      return {cols,support,weight};
    }
    const {support}=family(middle,0n);
    const L=inverse(Array.from({length:n+1},(_,i)=>support.map(col=>num(col[i]))));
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
    console.log(JSON.stringify({negative:{m,n,left:num(left.v[0]),right:num(right.v[0]),endpointError:num(maximum(left.e,right.e)),defect:num(whole.k),force:num(probe.v[0]),error:num(probe.e)}}));
  }
}

// Driver. Bordered systems: j = 0 with 6 rows, j = 2 with 16 rows (disk center .65,
// radius 1.45). Negative modes m = 2 and m = 4 with 19 and 20 rows.
const rho = fixedPoint();
verifyW(rho);
verifyBorder(0,rho,.65,1.45,6);
verifyBorder(2,rho,.65,1.45,16);
verifyNegativeModes(rho,2,19);
verifyNegativeModes(rho,4,20);
