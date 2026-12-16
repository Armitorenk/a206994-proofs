import sys, json, time
import numpy as np
from lumped import terms_lumped
from a206994 import bm_mod
k=int(sys.argv[1]); N=int(sys.argv[2])
t0=time.time(); seq,D=terms_lumped(k,N); print("k",k,"lumped states",D,"terms",N,f"{time.time()-t0:.0f}s",flush=True)
def is_prime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
primes=[]; q=2**31-1
while len(primes)<400:
    if is_prime(q): primes.append(q)
    q-=2
off=200
d=bm_mod(seq[off:off+2*D+20],(1<<61)-1); print("order",d,f"{time.time()-t0:.0f}s",flush=True)
st=d+100
rows_=[[seq[n-i] for i in range(1,d+1)]+[seq[n]] for n in range(st,st+d)]
def solve_mod(p):
    A=np.array([[x%p for x in r] for r in rows_],dtype=np.int64)
    for col in range(d):
        nz=np.nonzero(A[col:,col])[0]; piv=col+nz[0]
        if piv!=col: A[[col,piv]]=A[[piv,col]]
        inv=pow(int(A[col,col]),p-2,p)
        A[col]=(A[col]*inv)%p
        f=A[:,col].copy(); f[col]=0
        A=(A-(f[:,None]*A[col][None,:])%p)%p
    return [int(x) for x in A[:,d]]
M=1; C=[0]*d; prev=None
for idx,p in enumerate(primes):
    cp=solve_mod(p)
    inv=pow(M%p,-1,p)
    C=[c+M*(((x-c)*inv)%p) for c,x in zip(C,cp)]; M*=p
    lifted=[c if c<=M//2 else c-M for c in C]
    if lifted==prev and idx>3: break
    prev=lifted
c=lifted; print("CRT stabilized with",idx+1,"primes; max coef digits",max(len(str(abs(x))) for x in c),f"{time.time()-t0:.0f}s",flush=True)
fails=[n for n in range(1+d,N+1) if seq[n]!=sum(c[i-1]*seq[n-i] for i in range(1,d+1))]
lo=max(fails)+1 if fails else 1+d
print("first coeffs",c[:8],"zero lags",[i+1 for i,x in enumerate(c) if x==0])
print("holds for n >=",lo,"(fails at",fails[-1] if fails else None,") verified to",N,"consecutive",N-lo+1,"needed",D,"PROOF OK" if N-lo+1>=D else "NOT ENOUGH",f"{time.time()-t0:.0f}s",flush=True)
json.dump({"k":k,"order":d,"coefficients":c,"valid_from":lo,"verified_to":N,"lumped_states":D},open(f"rec_k{k}.json","w"))
