import sys, math
from itertools import combinations
def cross(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def points(n):
    M=4*n; es=[]; lo,hi=1,n; r=0
    while lo<=hi:
        es.append(lo); lo+=1
        if lo<=hi: es.append(hi); hi-=1
    b={}
    for r,e in enumerate(es,1): b[e]=(-1)**(r+1)*M**(n-r)
    return [(i,b[i]) for i in range(1,n+1)]
def general(P):
    return all(cross(a,b,c)!=0 for a,b,c in combinations(P,3))
def count(P):
    n=len(P); full=(1<<n)-1; sep={0,full}
    for i in range(n):
        for j in range(i+1,n):
            L=R=0
            for k in range(n):
                if k in (i,j): continue
                c=cross(P[i],P[j],P[k])
                if c>0: L|=1<<k
                else: R|=1<<k
            for m in (L,L|1<<i,L|1<<j,L|(1<<i)|(1<<j),R,R|1<<i,R|1<<j,R|(1<<i)|(1<<j)): sep.add(m)
    ways={0:1}
    for m in sorted(sep,key=lambda x:bin(x).count('1')):
        if m==0: continue
        tot=0; mm=m
        while mm:
            low=mm&-mm; prev=m^low
            if prev in ways: tot+=ways[prev]
            mm^=low
        ways[m]=tot
    return ways[full], len(sep)
if __name__=="__main__":
    prev=None
    for n in range(2,int(sys.argv[1])+1):
        P=points(n); g=general(P) if n<=16 else None
        c,s=count(P)
        print(n,"general" if g else ("미확인" if g is None else "NOT-GENERAL"),"분리부분집합",s,"스위핑 수열",c, f"비 {c/prev:.2f}" if prev else "", f"c/n^2={c/n**2:.2f} c/n^3={c/n**3:.3f}", flush=True)
        prev=c
