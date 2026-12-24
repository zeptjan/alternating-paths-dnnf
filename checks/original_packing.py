"""Check explicit structural certificates for the block templates, ignoring colours."""
from itertools import combinations
from collections import deque
from random import Random
assert __debug__

def check(widths,edges,rng):
    k=len(widths)
    assert k>=1 and min(widths)>=2
    X=[(g,i) for g,w in enumerate(widths,1) for i in range(w)]
    tests=[(g,i) for g in range(k,0,-1) for i in (0,1)]
    other=[x for x in X if x[1]>=2]
    rng.shuffle(other)
    tests+=other
    def A(i):return ('A',i)
    def B(i):return ('B',i)
    fixed=set()
    optional=set()
    part={}
    def link(u,v,colour,bit=False):
        mid=('private',len(part))
        assert (u,v,colour) not in part
        part[u,v,colour]=mid
        (optional if bit else fixed).add((u,mid))
        fixed.add((mid,v))
    fixed.update([('s',A(0)),(A(k),B(0)),(B(len(X)+len(edges)),'t')])
    lanes={(g,z):[] for g,w in enumerate(widths,1) for z in range(1<<w)}
    slots=[[(v,1)] for v in tests]+[[(u,0),(v,0)] for u,v in edges]
    routes={}
    for j,slot in enumerate(slots):
        if j<len(X): link(B(j),B(j+1),'right',True)
        for b,((g,i),value) in enumerate(slot):
            masks=[z for z in range(1<<widths[g-1]) if (z>>i)&1==value]
            rng.shuffle(masks)
            r=[B(j)]
            for z in masks:
                token=('token',j,b,z)
                lanes[g,z].append(token)
                r.append(token)
            r.append(B(j+1))
            if j<len(X): routes[g,i]=r
            for u,v in zip(r,r[1:]):link(u,v,'right')
    for (g,z),r in lanes.items():
        r[:]=[A(g-1)]+r+[A(g)]
        for u,v in zip(r,r[1:]):link(u,v,'left')
    def side(g,i,arrival):
        z=1<<i
        lane=lanes[g,z]
        r=routes[g,i]
        token=next(v for v in r if v[0]=='token' and v[-1]==z)
        assert lane[1]==token
        if arrival:
            return [(r[:r.index(token)+1],'right'),(lane[1:],'left')]
        return [(lane[:2],'left'),(r[r.index(token):],'right')]
    used=set()
    for i in range(1,k+1):
        path=[A(i)]
        if i==k:path.append(B(0))
        for vs,d in ([] if i==k else side(i+1,1,False))+side(i,0,True):
            assert vs[0]==path[-1]
            for u,v in zip(vs,vs[1:]):path.extend((part[u,v,d],v))
        assert path[-1]==path[0] and len(path)>=3
        assert all((u,v) in fixed for u,v in zip(path,path[1:]))
        assert len(set(path))==len(path)-1 and used.isdisjoint(path)
        used.update(path)
    # Worst case for the upper bound is all optional arcs installed.
    all_edges=fixed|optional
    verts={x for e in all_edges for x in e}
    cut={A(i) for i in range(1,k+1)}
    deg={x:0 for x in verts-cut}
    adj={x:[] for x in deg}
    for u,v in all_edges:
        if u in deg and v in deg:
            deg[v]+=1; adj[u].append(v)
    pending=deque(v for v in deg if deg[v]==0)
    done=0
    while pending:
        u=pending.popleft(); done+=1
        for v in adj[u]:
            deg[v]-=1
            if deg[v]==0:pending.append(v)
    assert done==len(deg) and len(optional)==len(X) and len(all_edges)<2*len(verts)
    return len(verts)

rng=Random(593)
counts=[]
for widths in [[2],[3],[4],[2,2],[2,3],[3,2]]:
    V=[(g,i) for g,w in enumerate(widths,1) for i in range(w)]
    pool=list(combinations(V,2))
    for mask in range(1<<len(pool)):
        E=[e for i,e in enumerate(pool) if mask>>i&1]
        rng.shuffle(E)
        counts.append(check(widths,E,rng))
print('All labelled graphs for six block partitions:',len(counts))
for k in range(1,65):
    for j in range(3):
        widths=[rng.randint(2,5) for _ in range(k)]
        V=[(g,i) for g,w in enumerate(widths,1) for i in range(w)]
        E=set()
        for _ in range(3*len(V)):E.add(tuple(sorted(rng.sample(V,2))))
        E=sorted(E);rng.shuffle(E)
        counts.append(check(widths,E,rng))
print('Randomised cases for k=1..64:',64*3)
print('Total:',len(counts),'largest vertex count:',max(counts))
print('Verified k disjoint fixed cycles and full-template deletion certificate in every case.')
