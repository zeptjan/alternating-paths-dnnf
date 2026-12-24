"""Finite checks specialized to the supplied templates. No external libraries."""
from itertools import combinations, product
from math import prod, e
from random import Random
from collections import deque
from fractions import Fraction
import sys
assert __debug__
rng=Random(171)
# entry, exit, left link, right link, bridge, turn relation
patterns=[('0','0','10','01','1',{'01','10'}),
 ('a','b','aa','bb','c',{'aa','bb','ac','cb'}),
 ('a','b','dada','bebe','c',{'ad','da','be','eb','ac','cb','ed'}),
 ('a','a','baba','abab','b',{'ab','ba','bb'})]
def build(widths,edges,pattern,ordered=False):
    start,end,L,R,H,turns=pattern
    m=sum(widths);k=len(widths);q=m+len(edges)
    A=list(range(k+1));B=list(range(k+1,k+q+2))
    s=B[-1]+1;t=s+1;adj=[[] for _ in range(t+1)]
    def new():
        adj.append([]);return len(adj)-1
    def add(u,v,word,opt=0):
        for j,color in enumerate(word):
            dest=v if j+1==len(word) else new()
            adj[u].append((dest,color,opt if j==0 else 0))
            u=dest
    add(s,A[0],start);add(A[-1],B[0],H);add(B[-1],t,end)
    g=[i for i,w in enumerate(widths) for _ in range(w)]
    masks=[[z<<sum(widths[:i]) for z in range(2**w)] for i,w in enumerate(widths)]
    lanes={(i,z):[] for i,mz in enumerate(masks) for z in mz}
    tests=list(range(m))
    if ordered:
        tests=[sum(widths[:i])+j for i in reversed(range(k)) for j in range(2)]
        tests+=[v for v in range(m) if v not in tests]
    tokens=0
    for j,check in enumerate([(v,) for v in tests]+list(edges)):
        if j<m:add(B[j],B[j+1],R,1<<check[0])
        for v in check:
            u=B[j]
            for z in reversed(masks[g[v]]):
                if bool(z&1<<v)==(j<m):
                    a=new();tokens+=1
                    lanes[g[v],z].append(a)
                    add(u,a,R);u=a
            add(u,B[j+1],R)
    for (i,z),lane in lanes.items():
        for u,v in zip([A[i]]+lane,lane+[A[i+1]]):add(u,v,L)
    T=sum((1+sum(v in edge for edge in edges))*(1<<(widths[g[v]]-1)) for v in range(m))
    P=sum(map(len,masks))
    assert tokens==T
    assert len(adj)==k+q+4+T+len(H)-1+(T+P)*(len(L)-1)+(T+2*q)*(len(R)-1)
    arcs=[(i,j) for i,row in enumerate(adj) for j,_,_ in row]
    assert len(arcs)==len(set(arcs))==2+len(H)+(T+P)*len(L)+(T+2*q)*len(R)<2*len(adj)
    assert all(i!=j for i,j in arcs)
    assert sorted(o for row in adj for _,_,o in row if o)==[1<<v for v in range(m)]
    def acyclic(cut):
        deg=[0]*len(adj)
        for u,v in arcs:
            if u not in cut and v not in cut:deg[v]+=1
        Q=deque(v for v,x in enumerate(deg) if not x and v not in cut);n=0
        while Q:
            u=Q.popleft();n+=1
            for v,_,_ in adj[u]:
                if v not in cut:
                    deg[v]-=1
                    if not deg[v]:Q.append(v)
        return n+len(cut)==len(adj)
    assert acyclic(set(A[1:]))
    if pattern==patterns[0]:
        import variants
        variants.variants(adj,A,B,s,t,lanes,ordered)
    if not ordered and widths==[2,2] and edges==[(2,3)]:
        assert not acyclic(set()) and acyclic({A[2]})
        print('Ascending counterexample, N M blocks exact-k:',len(adj),len(arcs),k,1)
    # Enumerate literal simple route prefixes in just these tiny fixtures, all bits enabled.
    tally=[0]*(1<<m);stack=[(s,'',1<<s,0)]
    while stack:
        u,prev,seen,bits=stack.pop()
        if u==t:
            tally[bits]+=1
            continue
        for v,c,o in adj[u]:
            if not seen>>v&1 and (not prev or prev+c in turns):
                stack.append((v,c,seen|1<<v,bits|o))
    reach={(s,'')};Q=list(reach)
    for u,prev in Q:
        for v,c,o in adj[u]:
            if not o and (not prev or prev+c in turns) and (v,c) not in reach:
                reach.add((v,c));Q.append((v,c))
    assert (t,end) in reach
    for x in range(1<<m):
        got=sum(n for i,n in enumerate(tally) if i&x==i)
        want=sum((1<<(x^y).bit_count())*prod(((y>>a)&1)+((y>>b)&1) for a,b in edges)
                 for y in range(1<<m) if y&x==y)
        assert got==want and bool(got)==all((x>>a|x>>b)&1 for a,b in edges)
    return 1<<m
for p,pat in enumerate(patterns):
    c=n=0
    for m in range(1,5 if p==0 else 4):
        pairs=list(combinations(range(m),2))
        for h in range(1,m+1):
            widths=[h]*(m//h)+([m%h] if m%h else [])
            for mask in range(1<<len(pairs)):
                edges=[e for j,e in enumerate(pairs) if mask>>j&1]
                n+=build(widths,edges,pat);c+=1
    print('pattern',p,sorted(pat[-1]),'templates',c,'settings',n)
for widths in [[2,2],[3,2],[2,3],[2,2,2]]:
    for rep in range(5):
        edges=[e for e in combinations(range(sum(widths)),2) if rng.randrange(3)==0]
        build(widths,edges,patterns[0],True)
print('20 additional descending-order count tests passed')
import variants
print('Fresh-bit monomial comparison and binary tree projection:',variants.done)
# Independent budget checks by averaging exponent costs and directly solving for padding.
wcount=0
for k in range(1,7):
    for v in product(range(1,9),repeat=k):
        m=sum(v);cost=sum(t*2**t for t in v)
        h=m//k
        balanced=[h+(j<m%k) for j in range(k)]
        assert cost>=sum(t*2**t for t in balanced)
        H=0
        while k*(H+1)*2**(H+1)<=cost:H+=1
        assert m<k*(H+1)
        wcount+=1
scount=zeros=ones=0
for P in [2,3,4,9,17,127,2**20]:
    for n in range(2,601):
        for k in range((n+P-1)//P,(2*n-1)//3+1):
            D=2*n-3*k;j=D//(2*P-3)
            u=n-P*j;f=k-j
            assert 0<=f and 0<=u and 3*f<=2*u
            c=(2*u-3*f)//2;b=(2*u-3*f)%2;a=(f-b)//2
            assert min(a,b,c)>=0 and 3*a+2*b+c==u and 2*a+b==f
            assert 6*a+2*b+2*P*j-int(j>0)<2*n
            assert D<2*(2*P-3) or j*2*(2*P-3)>=D
            scount+=1;zeros+=j==0;ones+=j==1
for h in range(2,1001):
    T=25*h*2**(h-1)
    assert 3*T+2**h+1+39*h+4<=84*h*2**h<=(h+7)*2**(h+7)
print('widths',wcount,'splits',scount,'j=0',zeros,'j=1',ones,'fits',999)
u=Fraction(2719,1000)
assert (2*u)**4*(8*u)*Fraction(5,8)**48<Fraction(42,1000)**4
print('union bound bracket',2*e*(8*e)**.25*(5/8)**12)
# Direct independent subset calculation on the sharp family and random samples.
def audit(n,E):
    a=[0]*n;b=[0]*n
    for i,j in E:a[i]|=1<<j;b[j]|=1<<i
    dag=[True]+[False]*((1<<n)-1);alpha=0
    for mask in range(1,1<<n):
        sub=mask
        while sub:
            v=sub&-sub;sub-=v
            if not a[v.bit_length()-1]&mask and dag[mask-v]:
                dag[mask]=True;alpha=max(alpha,mask.bit_count());break
    q=sum(all(a[i]==b[i]==sum(1<<j for j in tri if i!=j) for i in tri)
          for tri in combinations(range(n),3))
    gap=14*alpha+2*len(E)+q-9*n
    assert gap>=0
    return alpha,gap
for t in range(3):
    n=2+6*t;E={(0,1),(1,0)}
    for start in range(2,n,3):
        E.update((x,y) for x in range(start,start+3) for y in range(start,start+3) if x!=y)
    E.update((x,x+3) for x in range(2,n,6))
    assert audit(n,E)==(1+2*t,0)
    print('sharp sample n M alpha',n,len(E),1+2*t)
for n in range(6,13):
    arcs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for _ in range(200):
        audit(n,set(rng.sample(arcs,rng.randrange(n,4*n+1))))
print('1400 additional random digraphs passed')
