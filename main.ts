import*as fs from'node:fs';
let E=process.env,I=E.MAKEFUN_INPUT_DIR??'/input',O=E.MAKEFUN_OUTPUT_DIR??'/output',A=Int32Array,U=Uint8Array,D=Float64Array,{abs,min,max}=Math,
S=(W,H,R,C,bd)=>{
let N=W*H,NL=H+W,M=(W>H?W:H)+2,ln=[],mK=1,i,k,p,s,r,c,L,K;
for(i=0;i<NL;i++){
r=i<H;c=r?R[i]:C[i-H];L=r?W:H;K=c.length;if(K>mK)mK=K;
let mn=new A(K),mx=new A(K);
for(s=k=0;k<K;k++){mn[k]=s;s+=c[k]+1;}
for(s=L+1,k=K;k--;)mx[k]=s-=c[k]+1;
ln[i]=[c,K,L,mn,mx,K?mx[0]:L,r?i*W:i-H,r?1:W];
}
let Km=mK+2,ce=new U(M),pE=new A(M),wf=new D(M),we=new D(M),pW=new D(M),F=new D(Km*M),B=new D(Km*M),dC=new A(M),cE=new U(M),dM=new D(M),
mR=new D(N),mC=new D(N),g=new U(N),tr=new A(N),q=new U(NL),lu=new A(NL),tl=0,wk=0,rg=0x9e3779b9,
rn=()=>(rg^=rg<<13,rg^=rg>>>17,rg^=rg<<5,(rg>>>0)/4294967296),
as=(p,v)=>{let u=g[p];if(u===v)return 1;if(u)return 0;g[p]=v;tr[tl++]=p;let r=(p/W)|0;lu[r]--;lu[H+p-r*W]--;return q[r]=q[H+p-r*W]=1;},
un=m=>{while(tl>m){let p=tr[--tl],r=(p/W)|0;g[p]=0;lu[r]++;lu[H+p-r*W]++;}},
dp=(li,bp,im,om,dm,cl)=>{
let[c,K,L,mn,mx,,ba,st]=ln[li],ch=1-cl,hf=0,i,p,k,v,b,ro,lo,hi;
for(pE[0]=0,pW[0]=1,i=0,p=ba;i<L;i++,p+=st){
v=ce[i]=g[p];pE[i+1]=pE[i]+(v===2);
if(v===1)hf=wf[i]=1,we[i]=0;else if(v===2)wf[i]=0,we[i]=1;
else if(bp){let x=im[p];x=x<cl?cl:x>ch?ch:x;wf[i]=2*x;we[i]=2-2*x;}else wf[i]=we[i]=1;
pW[i+1]=pW[i]*(v===2?1:wf[i]);
}
ce[L]=2;wf[L]=0;we[L]=1;
if(!K){if(hf)return-1;for(i=0,p=ba;i<L;i++,p+=st){if(!ce[i])as(p,2);if(bp)om[p]=0;}return 0;}
if(mx[0]<0)return-1;
F.fill(0,0,(K+1)*M);B.fill(0,0,(K+1)*M);wk+=(K+1)*(mx[0]+2);F[0]=1;
for(k=0;k<=K;k++){
ro=k*M;lo=k?mn[k-1]+c[k-1]+1:0;hi=k<K?mx[k]:L;
for(p=lo;p<hi;p++)if((v=F[ro+p])>0&&we[p]>0)F[ro+p+1]+=v*we[p];
if(k===K)F[ro+L+1]+=F[ro+L];
else for(b=c[k],p=mn[k];p<=mx[k];p++)if((v=F[ro+p])>0&&pE[p+b]===pE[p]&&we[p+b]>0)F[ro+M+p+b+1]+=v*(pW[p+b]/pW[p])*we[p+b];
}
let Z=F[K*M+L+1];if(!(Z>0)||!isFinite(Z))return-1;
B[K*M+L+1]=B[K*M+L]=1;
for(k=K;k>=0;k--){
ro=k*M;lo=k?mn[k-1]+c[k-1]+1:0;hi=k<K?mx[k]:L;
for(p=hi;p-->lo;)if((v=B[ro+p+1])>0&&we[p]>0)B[ro+p]+=v*we[p];
if(k)for(b=c[k-1],p=mn[k-1];p<=mx[k-1];p++)if((v=B[ro+p+b+1])>0&&pE[p+b]===pE[p]&&we[p+b]>0)B[ro-M+p]+=v*(pW[p+b]/pW[p])*we[p+b];
}
dC.fill(0,0,L+2);cE.fill(0,0,L+1);if(bp)dM.fill(0,0,L+2);
for(k=0;k<K;k++)for(b=c[k],ro=k*M,p=mn[k];p<=mx[k];p++)if((v=F[ro+p])>0&&pE[p+b]===pE[p]&&we[p+b]>0){
let bv=B[ro+M+p+b+1];if(bv>0){dC[p]++;dC[p+b]--;cE[p+b]=1;if(bp){let w=v*(pW[p+b]/pW[p])*we[p+b]*bv;dM[p]+=w;dM[p+b]-=w;}}
}
for(k=0;k<=K;k++)for(ro=k*M,lo=k?mn[k-1]+c[k-1]+1:0,hi=k<K?mx[k]:L,p=lo;p<hi;p++)if(F[ro+p]>0&&B[ro+p+1]>0&&we[p]>0)cE[p]=1;
let cn=0,ac=0,md=0,iz=bp?1/Z:0;
for(i=0,p=ba;i<L;i++,p+=st){
cn+=dC[i];if(bp)ac+=dM[i];
if(!ce[i]){
let cf=cn>0,e=cE[i]>0;if(!cf&&!e)return-1;
if(cf&&!e){as(p,1);if(bp)om[p]=1;}else if(!cf&&e){as(p,2);if(bp)om[p]=0;}
else if(bp){let pt=ac*iz;pt=pt<1e-6?1e-6:pt>1-1e-6?1-1e-6:pt;let nu=pt/wf[i],pe=nu/(nu+(1-pt)/we[i]),ol=om[p],nv=dm*ol+(1-dm)*pe;om[p]=nv;md=max(md,abs(nv-ol));}
}else if(bp)om[p]=ce[i]===1?1:0;
}
return md;
},
pr=a=>{if(a)q.fill(1);for(;;){let bi=-1,bs=1e9;for(let i=0;i<NL;i++)if(q[i]){let sc=lu[i]+ln[i][5]*2;if(sc<bs)bs=sc,bi=i;}if(bi<0)return 1;q[bi]=0;if(dp(bi,0,0,0,0,.02)<0)return q.fill(0),0;}},
bp=(it,rs,bd,cl,jt)=>{
if(rs){if(jt)for(let i=0;i<N;i++)mR[i]=.5+(rn()-.5)*jt,mC[i]=.5+(rn()-.5)*jt;else mR.fill(.5),mC.fill(.5);}
for(let t=0;t<it;t++){
let dm=t<2?.25:bd,md=0,d;
for(let r=0;r<H;r++)if(lu[r]>0){if((d=dp(r,1,mC,mR,dm,cl))<0)return 0;if(d>md)md=d;}
for(let c=0;c<W;c++)if(lu[H+c]>0){if((d=dp(H+c,1,mR,mC,dm,cl))<0)return 0;if(d>md)md=d;}
if(t>5&&md<.003)break;
}
return pr(0);
},
eg=mB=>{
let bt=0,ab=0,go=()=>{
if(tl===N)return 1;if(bt>=mB||wk>=bd)return ab=1,0;
let bp_=-1,bv=1,bk=1e9;
for(let p=0;p<N;p++)if(!g[p]){
let r=(p/W)|0,ru=lu[r],cu=lu[H+p-r*W],x=mR[p],y=mC[p],nu=x*y,de=nu+(1-x)*(1-y),pv=de>0?nu/de:.5,ky=min(ru,cu)*1e3+ru+cu-abs(pv-.5)*10;
if(ky<bk)bk=ky,bp_=p,bv=pv>=.5?1:2;
}
if(bp_<0)return+(tl===N);
let mk=tl;as(bp_,bv);if(pr(0)&&go())return 1;if(!ab)bt++;un(mk);if(ab)return 0;
as(bp_,3-bv);if(pr(0)&&go())return 1;if(!ab)bt++;un(mk);return 0;
};
return go();
};
for(i=0;i<NL;i++)lu[i]=ln[i][2];
if(pr(1)&&tl<N){
if(N-tl<=140)bp(8,1,.55,.02,0),eg(25e3);
let rm=tl;
for(let r0=0;tl<N&&wk<bd;r0++){
un(rm);
let dm=[.55,.7,.45,.8,.62][r0%5],cl=[.015,.03,.01,.05,.02][r0%5],jt=r0?[0,.15,.25,.1,.35][r0%5]:0,ns=r0?.015*(1+r0%4):0,bc=r0?(r0%3?6:1):12;
if(!bp(r0?24:34,1,dm,cl,jt))continue;
let mks=[],stp=0,lb=tl;
while(tl<N&&wk<bd){
let uk=N-tl;if(uk<=260){eg(1200);break;}
if(stp&&(tl-lb>=25||stp%5===0)){if(!bp(tl-lb>=80?4:2,0,dm,cl,0))break;lb=tl;if(tl===N)break;}
let cs=[],ba=-2;
for(p=0;p<N;p++)if(!g[p]){
let x=mR[p],y=mC[p],dr=x-.5,dc=y-.5,ag=dr*dc>=0?min(abs(dr),abs(dc)):-1,nu=x*y,de=nu+(1-x)*(1-y),pv=de>0?nu/de:.5,sc=(ag>=0?ag:abs(pv-.5)*.2-.1)+(ns?(rn()-.5)*ns:0);
if(ag>ba)ba=ag;if(sc>.44||cs.length<bc)cs.push([sc,ag,p,pv>=.5?1:2]);
}
if(!cs.length)break;
if(ba<.34&&uk<=700){eg(800);break;}
cs.sort((a,b)=>b[0]-a[0]||a[2]-b[2]);
let tk=ba>=.482?min(bc,max(1,(uk/100)|0),cs.length):1,mk=tl,ok=1,cn=0;mks.push(mk);
for(i=0;i<tk;i++){if(i&&cs[i][1]<.478)break;cn++;if(!as(cs[i][2],cs[i][3])){ok=0;break;}}
if(ok)ok=pr(0);
if(!ok){
un(mk);if(cn>1)as(cs[0][2],cs[0][3]),ok=pr(0);
if(!ok){un(mk);as(cs[0][2],3-cs[0][3]);if(!pr(0)){un(mk);if(mks.length>3)un(mks[(mks.length*.7)|0]),bp(6,0,dm,cl,0),eg(600);break;}}
}
stp++;
}
}
}
let out='';for(r=0;r<H;r++){let t='';for(c=0;c<W;c++)t+=g[r*W+c]===1?'#':'.';out+=t+'\n';}
return[out,wk];
},
it=fs.readdirSync(I).sort().map(id=>{
let ls=fs.readFileSync(I+'/'+id+'/puzzle.txt','utf8').trim().split('\n'),[W,H]=ls[0].split(' ').map(Number),pc=s=>s==='0'?[]:s.split(' ').map(Number);
return[id,W,H,ls.slice(1,1+H).map(pc),ls.slice(1+H,1+H+W).map(pc)];
}).sort((a,b)=>a[1]*a[2]-b[1]*b[2]||(a[0]<b[0]?-1:1));
let pl=7e8;
for(let i=0;i<it.length;i++){
let[id,W,H,R,C]=it[i],[out,wk]=S(W,H,R,C,max(5e7,(pl/(it.length-i))|0));
pl=max(0,pl-wk);fs.mkdirSync(O+'/'+id,{recursive:true});fs.writeFileSync(O+'/'+id+'/solution.txt',out);
}
