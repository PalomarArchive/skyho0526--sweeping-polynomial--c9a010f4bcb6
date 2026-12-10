# 독립 검증: 부분집합마다 두 볼록껍질이 만나는지를 선분 교차·삼각형 포함으로 직접 판정해 분리 가능한 부분집합 수를 센다
import sys
from itertools import combinations
sys.path.insert(0,'.')
from sweep_count import points, count, cross
def seg_cross(p,q,r,s):
    d1,d2,d3,d4=cross(p,q,r),cross(p,q,s),cross(r,s,p),cross(r,s,q)
    return (d1>0)!=(d2>0) and (d3>0)!=(d4>0) and d1!=0 and d2!=0 and d3!=0 and d4!=0
def in_tri(p,a,b,c):
    s=[cross(a,b,p)>0,cross(b,c,p)>0,cross(c,a,p)>0]; return all(s) or not any(s)
def hulls_meet(A,B):
    if not A or not B: return False
    for a in A:
        if len(B)>=3 and any(in_tri(a,*t) for t in combinations(B,3)): return True
    for b in B:
        if len(A)>=3 and any(in_tri(b,*t) for t in combinations(A,3)): return True
    if len(A)>=2 and len(B)>=2:
        for s1 in combinations(A,2):
            for s2 in combinations(B,2):
                if seg_cross(*s1,*s2): return True
    return False
for n in range(2,10):
    P=points(n); sep=0
    for m in range(1<<n):
        A=[P[i] for i in range(n) if m>>i&1]; B=[P[i] for i in range(n) if not m>>i&1]
        if not hulls_meet(A,B): sep+=1
    print(n,"직접 판정 분리 부분집합",sep,"| 빠른 방법",count(P)[1],"일치" if sep==count(P)[1] else "불일치")
