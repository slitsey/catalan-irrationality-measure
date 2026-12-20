"use strict";
const fs=require("fs"), S=10n**50n;
const check=(b,s)=>{if(!b)throw Error(s)};
const h=JSON.parse(fs.readFileSync(__dirname+'/tmp120.json'))[0].slice(0,100).map(x=>BigInt(x)/10n**44n);
const d=h.slice(1).map((x,i)=>x*BigInt(i+1)),dd=d.slice(1).map((x,i)=>x*BigInt(i+1));
const W=JSON.parse(fs.readFileSync(__dirname+'/w4.json')).map(x=>BigInt(x)/10n**44n);
const abs=x=>x<0n?-x:x;
const real=x=>BigInt(Math.round(x*1e12))*10n**38n;
const num=x=>Number(x)/1e50;
const norm=(c,r)=>c.reduceRight((a,x)=>a*r+abs(x),0n);
console.log("norms",num(norm(d,2n)),num(norm(dd,2n)),num(norm(W,1n)));
check(norm(d,2n)<real(1.7)&&norm(dd,2n)<real(1.8)&&norm(W,1n)<S,"norms");
function mod(x,y){
 const s=x*x+y*y; let a=real(Math.hypot(num(x),num(y)))+real(2e-12);
 check(a*a>=s,"mod");return a
}
function ev(c,x,y){let a=0n,b=0n;for(let i=c.length-1;i>=0;i--)[a,b]=[c[i]+(a*x-b*y)/S,(a*y+b*x)/S];return [a,b]}
function step([x,y,r],extra=0n){
 const [a,b]=ev(h,x,y), [c,e]=ev(d,x,y);
 const z=Math.sqrt((Math.hypot(num(a),num(b))+num(a))/2),v=Math.sqrt(Math.max(0,(Math.hypot(num(a),num(b))-num(a))/2));
 const l=real(z),k=real(v),p=mod(l,k)-real(5e-12);
 check(p>real(.1)&&p*p<=l*l+k*k,"proposal");
 const err=mod(a-(l*l-k*k)/S,abs(b)-2n*l*k/S)+real(.000001)+(mod(c,e)+r+real(.00001))*r/S;
 // signs reflected to upper quadrant by conjugation
 return [l,k,err*S/p+10n+extra]
}
const size=([x,y,r])=>mod(x,y)+r,inside=([x,y,r])=>mod(x-real(.56),y)+r<real(.33);
const up=(x,y)=>(x*y+S-1n)/S,div=(x,y)=>{check(y>0n,"divide");return (x*S+y-1n)/y};
const lo=(x,y)=>mod(x,y)-real(5e-12);
function slope([x,y,b]){
 const [v,w]=ev(d,x,y),l=lo(v,w);
 check(l*l<=v*v+w*w,"lower");return l-2n*b-real(.00001)
}
const times=([x,y,b],[v,w,c])=>[(x*v-y*w)/S,(x*w+y*v)/S,up(b,mod(v,w)+c)+up(c,mod(x,y))+2n];
function Wval(z){
 const [x,y,b]=z;
 if(inside(z)){
 const X=(x-real(.56))*100n/33n,Y=y*100n/33n;
 const L=mod(X,Y)+4n*b;
 const der=W.slice(1).reduceRight((a,v,i)=>abs(v)*BigInt(i+1)+up(a,L),0n);
 return [...ev(W,X,Y),real(1e-9)+up(4n*b,der)]
 }
 const a=step(z), [v,w,c]=times(a,Wval(a));
 const [f,g]=ev(d,x,y),t=f*f+g*g;
 const A=real(.15963)+2n*v,B=-2n*w;
 const V=-(A*f+B*g)*S/t,U=-(B*f-A*g)*S/t;
 return [V,U,div(2n*c+real(.00001)+up(mod(V,U),2n*b+real(.00001)),slope(z))+3n]
}
let top=-S,bot=0n;
for(let j=0;j<=800;j++){
 let z=[0n,BigInt(j)*S/1000n,real(.000501)],a=step(z);
 check(size(a)<real(.94)&& (inside(a)||inside(step(a))),"return");
 if(!inside(a))check(size(step(a))<real(.55),'second');if(j<=320)check(inside(a),"early");
 const [v,w,e]=Wval(z);
 check(v+e< -real(.105)&&e-v<real(.12)+17n*(z[1]>z[2]?z[1]-z[2]:0n)**2n/(10n*S),'bank envelope');if(v+e>top)top=v+e;if(v-e<bot)bot=v-e;
 if(j%100===0)console.log(j,num(v),num(e));
}
console.log("bank",num(bot),num(top));
for(let j=0;j<=1000;j++){
 const x=S+BigInt(j)*S/1000n;
 const c=ev(d,x,0n)[0];check(c< -real(.612)&&c> -real(.658),"slope "+j+" "+num(c));
}
check(ev(h,2n*S,0n)[0]>-real(.639),"endpoint");
let mx=[0,0,0,0],mn=S;
const B=4000n, ms=[10,11,12,13,14,15,16,17,18,19,20];
let Wmass=0n;let mass=ms.map(()=>[0n,0n,0n,0n]);
for(let j=0n;j<B;j++)for(let sign of [-1n,1n]){
 const b=2n*B,k=2n*j+1n,t=b*b+k*k;
 let z=[sign*2n*S*(b*b-k*k)/t,4n*S*k*b/t,real(.000501)];
 let l=slope(z);if(l<mn)mn=l;
 for(let i=0;i<4;i++){
 z=step(z,i===0?real(.004):0n);
 mx[i]=Math.max(mx[i],num(size(z)));
 check(size(z)<(i?real(.94):real(1.65)),"circle "+j+" "+mx);
 if(!i){
 const r=size(z),v=z[1]-z[2];
 const w=div(2n*r,l),dt=div(200n*B*S,314n*(B*B+j*j)*S);
 Wmass+=up(up(dt,w),size(Wval(z)));const d=v>0n&&v>S/500n?div(2n*S,v):1000n*S;
 const R=r>real(1.1)?r:real(1.1);
 let p=S;
 for(let h=1;h<=40;h++){
 p=up(p,(R+1n)/2n);
 let a=ms.indexOf(h);if(a<0)continue;
 let e=up(up(dt,w),p);
 let dx=z[0]-z[2]-real(1.3);let den=dx>v?dx:v;check(den>0n,"early distance");mass[a][3]+=up(e,div(real(1.3),den));mass[a][0]+=e;mass[a][1]+=up(e,d);mass[a][2]+=up(e,div(2n*S,2n*S-R));
 }
 }
 if(inside(z))break;
 check(i<3,"return "+j+" "+mx)
 }
}
console.log("circle",num(Wmass),mx,num(mn));ms.forEach((m,i)=>console.log(m,...mass[i].map(num)));
check(mn>real(.599)&&Wmass<real(5.3),"circle bounds");
check(mass[ms.indexOf(16)].every((x,i)=>x<real([.01571,.521,.074,.060][i])),"moments");
console.log("PASS");
